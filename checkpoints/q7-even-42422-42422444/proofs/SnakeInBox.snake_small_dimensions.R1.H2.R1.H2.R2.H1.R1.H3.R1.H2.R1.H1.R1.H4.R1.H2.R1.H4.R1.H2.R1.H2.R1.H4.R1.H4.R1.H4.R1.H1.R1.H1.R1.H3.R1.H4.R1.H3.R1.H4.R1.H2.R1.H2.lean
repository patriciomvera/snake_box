import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1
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
private def s22374 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8456699928) (lf 57349) (lf 57349)) (node (lf 8486322024707295297670) (lf 1053967665184194660) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12618104422856248672326) (lf 7674638250666331865110) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3211583)) (node (node (lf 1138699) (lf 8456699932) (lf 1138699) (lf 1138699)) (node (lf 35737416605713) (lf 6125057697579801018376) (lf 35737416605713) (lf 35737416605713)) (node (lf 13208400242012121219142) (lf 999900283084193824) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3391859)) (node (node (lf 3422724115) (lf 119852807749684) (lf 3422724115) (lf 3422724115)) (node (lf 12819292335) (lf 8191020978444014092300) (lf 12819292335) (lf 12819292335)) (node (lf 202317723713616) (lf 7674728336952530599984) (lf 202317723713616) (lf 202317723713616)) (lf 125351036878855)) (node (node (lf 4228128799) (lf 131948912115776) (lf 4228128799) (lf 4228128799)) (node (lf 15772377291) (lf 828750302298767380) (lf 15772377291) (lf 15772377291)) (lf 3195149) (lf 4832067608))) (node (node (node (lf 1335429) (lf 5771788316) (lf 1335429) (lf 1335429)) (node (lf 15637881009) (lf 6272523563778688778248) (lf 15637881009) (lf 15637881009)) (node (lf 23354621980) (lf 6051252716781923729434) (lf 23354621980) (lf 23354621980)) (lf 3293511)) (node (node (lf 253969) (lf 1035927976698888236) (lf 253969) (lf 253969)) (node (lf 12282388627) (lf 8781397851398063046664) (lf 12282388627) (lf 12282388627)) (node (lf 9076843046387410583718) (lf 7305658340891777351716) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3441023)) (node (node (lf 29138736029715) (lf 131948912230452) (lf 29138736029715) (lf 29138736029715)) (node (lf 13624729795) (lf 6272586616372495335436) (lf 13624729795) (lf 13624729795)) (node (lf 1666396739890462770) (lf 1071967774337515594) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 128649974513675)) (node (node (lf 14966579351) (lf 1053967664244621376) (lf 14966579351) (lf 14966579351)) (node (lf 7449747535) (lf 6494019607249497178132) (lf 7449747535) (lf 7449747535)) (lf 3277079) (lf 100059182432280))) (node (node (node (lf 2483134469) (lf 5771886620) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131661) (lf 1044916486537379848) (lf 26941055131661) (lf 26941055131661)) (node (lf 7181475939) (lf 828759098794573850) (lf 7181475939) (lf 7181475939)) (lf 3490135)) (node (node (lf 1302663) (lf 128649974579244) (lf 1302663) (lf 1302663)) (node (lf 135802505339063) (lf 936849886690279432) (lf 135802505339063) (lf 135802505339063)) (node (lf 131407411765419) (lf 1044928583178731558) (lf 131407411765419) (lf 131407411765419)) (lf 126452897726488)) (node (node (lf 86871553228934) (lf 128650914381876) (lf 86871553228934) (lf 86871553228934)) (node (lf 15369543813) (lf 6494019602851450667020) (lf 15369543813) (lf 15369543813)) (lf 7986798647) (lf 9060728904)) (node (node (lf 6644097059) (lf 1080983764853276744) (lf 6644097059) (lf 6644097059)) (node (lf 16040845519) (lf 7674755343157132083220) (lf 16040845519) (lf 16040845519)) (lf 3244321) (lf 1035927976698888216))) (node (node (node (lf 73735) (lf 1026940568519524380) (lf 73735) (lf 73735)) (node (lf 7449468967) (lf 828747002958528520) (lf 7449468967) (lf 7449468967)) (node (lf 195719848542276) (lf 7231871362397781671968) (lf 195719848542276) (lf 195719848542276)) (lf 3457383)) (node (node (lf 5436088337) (lf 1080992560946429996) (lf 5436088337) (lf 5436088337)) (node (lf 1564827) (lf 1044949471886704648) (lf 1564827) (lf 1564827)) (node (lf 69826438291503) (lf 1044943976341749798) (lf 69826438291503) (lf 69826438291503)) (lf 100059182366727)) (node (node (lf 10671579283) (lf 1080963973643829302) (lf 10671579283) (lf 10671579283)) (node (lf 126457193447558) (lf 6051207677487115059220) (lf 126457193447558) (lf 126457193447558)) (lf 3260675) (lf 125353654681700)) (node (node (lf 10773348923200854310916) (lf 119855223881814) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5839151171) (lf 7231844335302459260950) (lf 5839151171) (lf 5839151171)) (lf 3391789) (lf 126450683002904)))) (node (node (node (node (lf 548869) (lf 4832198684) (lf 548869) (lf 548869)) (node (lf 12416589991) (lf 1053968764695822438) (lf 12416589991) (lf 12416589991)) (node (lf 1794139) (lf 936849887629803542) (lf 1794139) (lf 1794139)) (lf 3350935)) (node (node (lf 614411) (lf 119852807651372) (lf 614411) (lf 614411)) (node (lf 11215908654132681342992) (lf 7231862342004387381256) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 128108608643271) (lf 7305793446681575456800) (lf 128108608643271) (lf 128108608643271)) (lf 3408249)) (node (node (lf 5570224147) (lf 131948912050228) (lf 5570224147) (lf 5570224147)) (node (lf 175926223028272) (lf 6051207673089068548108) (lf 175926223028272) (lf 175926223028272)) (node (lf 132507192074417) (lf 8781541988576371720240) (lf 132507192074417) (lf 132507192074417)) (lf 100060390408199)) (node (node (lf 6375596059) (lf 126450683002944) (lf 6375596059) (lf 6375596059)) (node (lf 14027415693) (lf 8191075026037589147668) (lf 14027415693) (lf 14027415693)) (lf 3326221) (lf 128649974218776))) (node (node (node (lf 1204363) (lf 128649974415388) (lf 1204363) (lf 1204363)) (node (lf 1044936280432230564) (lf 1044912088490803208) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 69825364418591) (lf 7305631313796454940698) (lf 69825364418591) (lf 69825364418591)) (lf 3162443)) (node (node (lf 385031) (lf 100064014286892) (lf 385031) (lf 385031)) (node (lf 169328347856932) (lf 7453250292487068925960) (lf 169328347856932) (lf 169328347856932)) (node (lf 15638257893) (lf 828759099465662500) (lf 15638257893) (lf 15638257893)) (lf 9060286475)) (node (node (lf 10000416900) (lf 1080983764853276724) (lf 10000416900) (lf 10000416900)) (node (lf 15235375299) (lf 8781343810401557757964) (lf 15235375299) (lf 15235375299)) (node (lf 1859795) (lf 8191246189211708604484) (lf 1859795) (lf 1859795)) (lf 119855827861576)) (node (node (lf 35736342732825) (lf 126451891093568) (lf 35736342732825) (lf 35736342732825)) (node (lf 6375989319) (lf 7674638249566820237332) (lf 6375989319) (lf 6375989319)) (lf 3408153) (lf 119852807651352))) (node (node (node (lf 4630814725) (lf 8053587996) (lf 4630814725) (lf 4630814725)) (node (lf 1351106279510458380) (lf 6124994647185017716744) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7181459523) (lf 909828290133966874) (lf 7181459523) (lf 7181459523)) (lf 3244383)) (node (node (lf 1695903) (lf 125351037157420) (lf 1695903) (lf 1695903)) (node (lf 105015642841239) (lf 7305766411889671651336) (lf 105015642841239) (lf 105015642841239)) (node (lf 130857655943338) (lf 882806693175001126) (lf 130857655943338) (lf 130857655943338)) (lf 2953019403)) (node (node (lf 18143619768341) (lf 8456699956) (lf 18143619768341) (lf 18143619768341)) (node (lf 56629748359235) (lf 7453250294686092181516) (lf 56629748359235) (lf 56629748359235)) (lf 25233924214) (lf 126450683002891)) (node (node (lf 15235063971) (lf 125352379449416) (lf 15235063971) (lf 15235063971)) (node (lf 1513254010252492816) (lf 5903651740395191353366) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3227941) (lf 4832362520))) (node (node (node (lf 1122439) (lf 119854821228572) (lf 1122439) (lf 1122439)) (node (lf 12819243183) (lf 6051252706886319079432) (lf 12819243183) (lf 12819243183)) (node (lf 128108474425509) (lf 7305676353091263610912) (lf 128108474425509) (lf 128108474425509)) (lf 3539307)) (node (node (lf 11879456909) (lf 131949851967532) (lf 11879456909) (lf 11879456909)) (node (lf 12819259547) (lf 5682263784414951669772) (lf 12819259547) (lf 12819259547)) (node (lf 132507192090855) (lf 1071984265803972646) (lf 132507192090855) (lf 132507192090855)) (lf 9060401196)) (node (node (lf 18143888236565) (lf 1053942375477067830) (lf 18143888236565) (lf 18143888236565)) (node (lf 40136939708425) (lf 7231799298206673846292) (lf 40136939708425) (lf 40136939708425)) (lf 3449251) (lf 126451891093515)) (node (node (lf 1368103) (lf 128650914381910) (lf 1368103) (lf 1368103)) (node (lf 1728659) (lf 1044923084546768918) (lf 1728659) (lf 1728659)) (lf 3178801) (lf 1080983764853276696)))) (node (node (node (node (lf 548875) (lf 126450682658844) (lf 548875) (lf 548875)) (node (lf 15637733513) (lf 128651317149802) (lf 15637733513) (lf 15637733513)) (node (lf 12765570287405265141786) (lf 7305793441184017317910) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3522881)) (node (node (lf 1663115) (lf 131948911951916) (lf 1663115) (lf 1663115)) (node (lf 16174686353) (lf 8781388844198808289288) (lf 16174686353) (lf 16174686353)) (node (lf 131407277777063) (lf 8781532972581023940640) (lf 131407277777063) (lf 131407277777063)) (lf 3506553)) (node (node (lf 14161191059) (lf 126450682888244) (lf 14161191059) (lf 14161191059)) (node (lf 5033730115) (lf 828744804203675660) (lf 5033730115) (lf 5033730115)) (node (lf 132507124957360) (lf 891820490707484740) (lf 132507124957360) (lf 132507124957360)) (lf 1026920777309929483)) (node (node (lf 10805829787) (lf 8456421440) (lf 10805829787) (lf 10805829787)) (node (lf 114362766885004) (lf 6493992585651732906004) (lf 114362766885004) (lf 114362766885004)) (lf 3260687) (lf 4295327768))) (node (node (node (lf 1597587) (lf 100060390408220) (lf 1597587) (lf 1597587)) (node (lf 1044936280432214152) (lf 6124985639985762959368) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 14967070879) (lf 6272640667264605274138) (lf 14967070879) (lf 14967070879)) (lf 3342667)) (node (node (lf 1187979) (lf 126450682822700) (lf 1187979) (lf 1187979)) (node (lf 30239992635415) (lf 7231916385199915925512) (lf 30239992635415) (lf 30239992635415)) (node (lf 1925227) (lf 1071957877390688292) (lf 1925227) (lf 1925227)) (lf 9328558104)) (node (node (lf 30238650343447) (lf 1053967664244621364) (lf 30238650343447) (lf 30238650343447)) (node (lf 55530236715013) (lf 7674566187574735667212) (lf 55530236715013) (lf 55530236715013)) (node (lf 8523817079) (lf 1044957172494745668) (lf 8523817079) (lf 8523817079)) (lf 125353654517832)) (node (node (lf 10625612834976808796176) (lf 8456699968) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14027448519) (lf 7305766418486741418004) (lf 14027448519) (lf 14027448519)) (lf 3195163) (lf 131948911951896))) (node (node (node (lf 13221568645) (lf 131948912115740) (lf 13221568645) (lf 13221568645)) (node (lf 3288719403) (lf 7231799291609604079624) (lf 3288719403) (lf 3288719403)) (node (lf 15369789603) (lf 1044946174559731738) (lf 15369789603) (lf 15369789603)) (lf 3375461)) (node (node (lf 1140957193) (lf 1035953265466703916) (lf 1140957193) (lf 1140957193)) (node (lf 7010591510958326464662) (lf 8781532959386884407304) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69826572574827) (lf 999900283486847014) (lf 69826572574827) (lf 69826572574827)) (lf 4832067595)) (node (node (lf 1261025489527685140) (lf 1035927976698970166) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 56630687883331) (lf 891813890684928012) (lf 56630687883331) (lf 56630687883331)) (lf 69826438225983) (lf 1026940568519524363)) (node (node (lf 8338730055520019054755) (lf 126451891093576) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1712335) (lf 7453178242589612261398) (lf 1712335) (lf 1712335)) (lf 3260711) (lf 119852807815192))) (node (node (node (lf 1122313) (lf 1080989262411497500) (lf 1122313) (lf 1122313)) (node (lf 16040452267) (lf 7010483398720960593928) (lf 16040452267) (lf 16040452267)) (node (lf 1044961022799544484) (lf 7305703374689027883040) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3342703)) (node (node (lf 14026940553) (lf 100061329932340) (lf 14026940553) (lf 14026940553)) (node (lf 1564735) (lf 6272559594774731063308) (lf 1564735) (lf 1564735)) (node (lf 1080995317913796814) (lf 7453376411968333201450) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 128649974349835)) (node (node (lf 18143888187405) (lf 8855464076158700388406) (lf 18143888187405) (lf 18143888187405)) (node (lf 1663051) (lf 1044917586854330388) (lf 1663051) (lf 1663051)) (lf 3383707) (lf 128650914381835)) (node (node (lf 10846928735012479320070) (lf 1026940569861783642) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1728661) (lf 1044925283570057238) (lf 1728661) (lf 1728661)) (lf 3309873) (lf 1053967664244621336)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8456077340) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416491657) (lf 5682227753418909384712) (lf 12416491657) (lf 12416491657)) (node (lf 122060489244826) (lf 8191246163922941165590) (lf 122060489244826) (lf 122060489244826)) (lf 3162439)) (node (node (lf 9887652990688889487364) (lf 100060390408236) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3557187619) (lf 7231871349203642138632) (lf 3557187619) (lf 3557187619)) (node (lf 135805726941383) (lf 7674755349754201849888) (lf 135805726941383) (lf 135805726941383)) (lf 3416479)) (node (node (lf 12013756563) (lf 8456306740) (lf 12013756563) (lf 12013756563)) (node (lf 13356277955) (lf 8191029985643268849676) (lf 13356277955) (lf 13356277955)) (node (lf 974899) (lf 936857586492899398) (lf 974899) (lf 974899)) (lf 119852807749643)) (node (node (lf 10671579287) (lf 1080983764853276736) (lf 10671579287) (lf 10671579287)) (node (lf 1695823) (lf 828753600833699860) (lf 1695823) (lf 1695823)) (lf 3227925) (lf 126450682658840))) (node (node (node (lf 1409359877) (lf 1035927976698888220) (lf 1409359877) (lf 1409359877)) (node (lf 10994736874783047434250) (lf 7305577260705321746440) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1712289) (lf 8191102050933888303130) (lf 1712289) (lf 1712289)) (lf 3260753)) (node (node (lf 1695889) (lf 5771952172) (lf 1695889) (lf 1695889)) (node (lf 11437512784544503578646) (lf 8781442887394336833544) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1630363545428901930) (lf 7674737337554715590692) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 9060401176)) (node (node (lf 84023517438318590189256710) (lf 1080990361923141684) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 15369543875) (lf 7453223273088327909388) (lf 15369543875) (lf 15369543875)) (node (lf 8523800679) (lf 1044957172628963398) (lf 8523800679) (lf 8523800679)) (lf 131950455947336)) (node (node (lf 2617548835) (lf 131948912230472) (lf 2617548835) (lf 2617548835)) (node (lf 14966972619) (lf 7453376399873705295892) (lf 14966972619) (lf 14966972619)) (lf 3326235) (lf 100060390408216))) (node (node (node (lf 11074183301) (lf 125351037157404) (lf 11074183301) (lf 11074183301)) (node (lf 3154468903) (lf 1044917586049024008) (lf 3154468903) (lf 3154468903)) (node (lf 15772442819) (lf 7010501426313609642016) (lf 15772442819) (lf 15772442819)) (lf 3539301)) (node (node (lf 2214731785) (lf 125352782102572) (lf 2214731785) (lf 2214731785)) (node (lf 9076653869361651826838) (lf 8781541966586139164680) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69826572574799) (lf 7674728331454972461094) (lf 69826572574799) (lf 69826572574799)) (lf 128649974218763)) (node (node (lf 1269787) (lf 981884780365283382) (lf 1269787) (lf 1269787)) (node (lf 98531217821735768226848774) (lf 7305766414088694906892) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 3162371) (lf 1035953265466703883)) (node (node (lf 55528894341157) (lf 128651317035080) (lf 55528894341157) (lf 55528894341157)) (node (lf 16174948497) (lf 6125039690877872898070) (lf 16174948497) (lf 16174948497)) (lf 3195179) (lf 131948912115736))) (node (node (node (lf 79791760533807327459983364) (lf 126451891093532) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8781505959783715651750) (lf 7674566185375712411656) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 61029808365639) (lf 882806692772347936) (lf 61029808365639) (lf 61029808365639)) (lf 3457393)) (node (node (lf 7674638256168252833928) (lf 1080963973643681844) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 69823350956079) (lf 7231790286609372577804) (lf 69823350956079) (lf 69823350956079)) (node (lf 1080995317645164718) (lf 891813893100847152) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 4832264199)) (node (node (lf 10477894764999764770828) (lf 1035927978309894198) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 14698537163) (lf 1044919785877618708) (lf 14698537163) (lf 14698537163)) (lf 3260681) (lf 131949851967499)) (node (node (lf 12282290339) (lf 119855224127578) (lf 12282290339) (lf 12282290339)) (node (lf 47834326425623) (lf 7674593214670058078230) (lf 47834326425623) (lf 47834326425623)) (lf 3522869) (lf 1080990361923141656))))) (node (node (node (node (node (lf 90117) (lf 3490021404) (lf 90117) (lf 90117)) (node (lf 11879637157) (lf 1080989262948466788) (lf 11879637157) (lf 11879637157)) (node (lf 12618104422856248672278) (lf 1044931880639922198) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3277119)) (node (node (lf 106507) (lf 100059182432300) (lf 106507) (lf 106507)) (node (lf 62126769446957) (lf 6272631650169745866760) (lf 62126769446957) (lf 62126769446957)) (node (lf 13208400242012121219110) (lf 127555698163744) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3506547)) (node (node (lf 5570207763) (lf 125351036977204) (lf 5570207763) (lf 5570207763)) (node (lf 12819292319) (lf 1044916486805815308) (lf 12819292319) (lf 12819292319)) (node (lf 202317723713584) (lf 8191237171017337569328) (lf 202317723713584) (lf 202317723713584)) (lf 125353654517812)) (node (node (lf 6375612447) (lf 8053653568) (lf 6375612447) (lf 6375612447)) (node (lf 129207314768067) (lf 7231844334202947633172) (lf 129207314768067) (lf 129207314768067)) (lf 3244301) (lf 119852807454744))) (node (node (node (lf 1597573) (lf 119852807651356) (lf 1597573) (lf 1597573)) (node (lf 15637815433) (lf 6493884492663606050824) (lf 15637815433) (lf 15637815433)) (node (lf 1826911) (lf 6125039693076896153626) (lf 1826911) (lf 1826911)) (lf 3342663)) (node (node (lf 385041) (lf 1053942375476805676) (lf 385041) (lf 385041)) (node (lf 1466531) (lf 6494019600652427411464) (lf 1466531) (lf 1466531)) (node (lf 9076870068535266164902) (lf 8781397866791225835556) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473791)) (node (node (lf 29139004465171) (lf 8053768244) (lf 29139004465171) (lf 29139004465171)) (node (lf 14161600707) (lf 828747003226963980) (lf 14161600707) (lf 14161600707)) (node (lf 2023651) (lf 999913478834339920) (lf 2023651) (lf 2023651)) (lf 131948912050187)) (node (node (lf 14966841503) (lf 1080989262411497536) (lf 14966841503) (lf 14966841503)) (node (lf 5302214727) (lf 7453250299084138692628) (lf 5302214727) (lf 5302214727)) (lf 3293463) (lf 4295393304))) (node (node (node (lf 4630618117) (lf 125351036977180) (lf 4630618117) (lf 4630618117)) (node (lf 24741897609229) (lf 5682272789415183171592) (lf 24741897609229) (lf 24741897609229)) (node (lf 6778806339) (lf 7305703371390492999706) (lf 6778806339) (lf 6778806339)) (lf 3391835)) (node (node (lf 1433735) (lf 131948912115756) (lf 1433735) (lf 1433735)) (node (lf 101717107859607) (lf 999900281473581064) (lf 101717107859607) (lf 101717107859607)) (node (lf 129207851638955) (lf 828759099599880230) (lf 129207851638955) (lf 129207851638955)) (lf 131950455947288)) (node (node (lf 100065692762246) (lf 128651317035060) (lf 100065692762246) (lf 100065692762246)) (node (lf 15369543813) (lf 828755799320117260) (lf 15369543813) (lf 15369543813)) (lf 7986667575) (lf 119855827861590)) (node (node (lf 11208532131) (lf 119854821228616) (lf 11208532131) (lf 11208532131)) (node (lf 1712209) (lf 1044946174157078548) (lf 1712209) (lf 1712209)) (lf 3277089) (lf 1053942375476805656))) (node (node (node (lf 188423) (lf 1035947767908483100) (lf 188423) (lf 188423)) (node (lf 7449600047) (lf 7305604282303086018568) (lf 7449600047) (lf 7449600047)) (node (lf 195719848542244) (lf 7305658338692754096160) (lf 195719848542244) (lf 195719848542244)) (lf 3359083)) (node (node (lf 5436219409) (lf 128650914381868) (lf 5436219409) (lf 5436219409)) (node (lf 1466539) (lf 1044957168468213768) (lf 1466539) (lf 1466539)) (node (lf 110621361578709332567638062) (lf 8781541983078813581350) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 4295327755)) (node (node (lf 14698143899) (lf 100063611781174) (lf 14698143899) (lf 14698143899)) (node (lf 126457663250566) (lf 6124994653782087483412) (lf 126457663250566) (lf 126457663250566)) (lf 3293443) (lf 125352782102535)) (node (node (lf 15369281699) (lf 1035953265466703958) (lf 15369281699) (lf 15369281699)) (node (lf 5839151123) (lf 7305631311597431685142) (lf 5839151123) (lf 5839151123)) (lf 3440941) (lf 8053768216)))) (node (node (node (node (lf 548871) (lf 5771722780) (lf 548871) (lf 548871)) (node (lf 15637815463) (lf 1080990362460094566) (lf 15637815463) (lf 15637815463)) (node (lf 6376087627) (lf 999900282413105174) (lf 6376087627) (lf 6376087627)) (lf 3408193)) (node (node (lf 1155211) (lf 125351036878892) (lf 1155211) (lf 1155211)) (node (lf 11216124826914795126800) (lf 7305649318299359805448) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 128108608643239) (lf 7674728328156437577760) (lf 128108608643239) (lf 128108608643239)) (lf 3424633)) (node (node (lf 10134659219) (lf 8456241204) (lf 10134659219) (lf 10134659219)) (node (lf 175926223028256) (lf 6124994649384040972300) (lf 175926223028256) (lf 175926223028256)) (node (lf 132507191877809) (lf 8191291214212866113584) (lf 132507191877809) (lf 132507191877809)) (lf 100064618414134)) (node (node (lf 4228112407) (lf 128649974693952) (lf 4228112407) (lf 4228112407)) (node (lf 13624713357) (lf 1044923084412551188) (lf 13624713357) (lf 13624713357)) (lf 3162383) (lf 8053293080))) (node (node (node (lf 1335435) (lf 131948911951900) (lf 1335435) (lf 1335435)) (node (lf 1044931881714614408) (lf 5534689829625983565832) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 12913148743045081579550) (lf 7453205266386399789082) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3195211)) (node (node (lf 385055) (lf 4832362540) (lf 385055) (lf 385055)) (node (lf 169328347856916) (lf 7674611221371986198536) (lf 169328347856916) (lf 169328347856916)) (node (lf 16175145191) (lf 8781442902787499622436) (lf 16175145191) (lf 16175145191)) (lf 9060401163)) (node (node (lf 1237015) (lf 119854821228596) (lf 1237015) (lf 1237015)) (node (lf 8338874188302428700867) (lf 6272613637970259607564) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859763) (lf 1044943978355015748) (lf 1859763) (lf 1859763)) (lf 125351037042695)) (node (node (lf 35736342732817) (lf 126452293746752) (lf 35736342732817) (lf 35736342732817)) (node (lf 7449731143) (lf 891813891221798932) (lf 7449731143) (lf 7449731143)) (lf 3490073) (lf 125351036878872))) (node (node (node (lf 9463472261) (lf 8456241180) (lf 9463472261) (lf 9463472261)) (node (lf 1351104630041640972) (lf 6272568599774962565128) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 15504023779) (lf 127555698114586) (lf 15504023779) (lf 15504023779)) (lf 3277151)) (node (node (lf 1695919) (lf 126450683002924) (lf 1695919) (lf 1695919)) (node (lf 105015642742935) (lf 1044939576281907208) (lf 105015642742935) (lf 105015642742935)) (node (lf 129207784521898) (lf 891813892429758502) (lf 129207784521898) (lf 129207784521898)) (lf 3489890315)) (node (node (lf 13745439023113) (lf 100060390490166) (lf 13745439023113) (lf 13745439023113)) (node (lf 47834058006599) (lf 7674611223571009454092) (lf 47834058006599) (lf 47834058006599)) (lf 25233924214) (lf 131948912230411)) (node (node (lf 11476983971) (lf 125352782102600) (lf 11476983971) (lf 11476983971)) (node (lf 12396716465226540187664) (lf 6125012669280108625942) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3162407) (lf 119852807749656))) (node (node (node (lf 1237127) (lf 119855223881756) (lf 1237127) (lf 1237127)) (node (lf 16040468655) (lf 6125039683181291503624) (lf 16040468655) (lf 16040468655)) (node (lf 128108474179749) (lf 7453250305681208459296) (lf 128108474179749) (lf 128108474179749)) (lf 3260783)) (node (node (lf 14026940557) (lf 8456699948) (lf 14026940557) (lf 14026940557)) (node (lf 12819194011) (lf 5903624713299868942348) (lf 12819194011) (lf 12819194011)) (node (lf 132507192090831) (lf 828759099868315690) (lf 132507192090831) (lf 132507192090831)) (lf 119852807585803)) (node (node (lf 18143888236557) (lf 8412697182392592056374) (lf 18143888236557) (lf 18143888236557)) (node (lf 44535120453641) (lf 7305586274501646270484) (lf 44535120453641) (lf 44535120453641)) (lf 3482023) (lf 126453166309478)) (node (node (lf 30239724199971) (lf 131949449314390) (lf 30239724199971) (lf 30239724199971)) (node (lf 14698569923) (lf 6272631657866327261206) (lf 14698569923) (lf 14698569923)) (lf 3211569) (lf 119854821228568)))) (node (node (node (node (lf 286739) (lf 128649974349852) (lf 286739) (lf 286739)) (node (lf 12416589989) (lf 131949852033136) (lf 12416589989) (lf 12416589989)) (node (lf 122610245066955) (lf 7674728322658879438870) (lf 122610245066955) (lf 122610245066955)) (lf 3547567)) (node (node (lf 1155085) (lf 8053489708) (lf 1155085) (lf 1155085)) (node (lf 131953275027600) (lf 6272640657369000624136) (lf 131953275027600) (lf 131953275027600)) (node (lf 135805324288199) (lf 7674737335355692335136) (lf 135805324288199) (lf 135805324288199)) (lf 3539321)) (node (node (lf 10403111059) (lf 128649974579252) (lf 10403111059) (lf 10403111059)) (node (lf 5033746499) (lf 7231799293808627335180) (lf 5033746499) (lf 5033746499)) (node (lf 132507124760752) (lf 936856486981271620) (lf 132507124760752) (lf 132507124760752)) (lf 9060286528)) (node (node (lf 10805829783) (lf 1026940568519524416) (lf 10805829783) (lf 10805829783)) (node (lf 13960298636) (lf 7305649324896429572116) (lf 13960298636) (lf 13960298636)) (lf 3293455) (lf 4832198680))) (node (node (node (lf 1597603) (lf 100061329932316) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 6493920521460625080328) (lf 1400875) (lf 1400875)) (node (lf 122610177917086) (lf 828753601236353050) (lf 122610177917086) (lf 122610177917086)) (lf 3178833)) (node (node (lf 1187975) (lf 128649974513708) (lf 1187975) (lf 1187975)) (node (lf 34638307581975) (lf 7305703361494888349704) (lf 34638307581975) (lf 34638307581975)) (node (lf 61030076604459) (lf 7305793448880598712356) (lf 61030076604459) (lf 61030076604459)) (lf 4832034823)) (node (node (lf 47830836387863) (lf 1080989262411497524) (lf 47830836387863) (lf 47830836387863)) (node (lf 1459205866317692932) (lf 8191075021639542636556) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 8121147495) (lf 1071984267817238596) (lf 8121147495) (lf 8121147495)) (lf 126452897726536)) (node (node (lf 10625612834976808763408) (lf 125351037157448) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 14966989007) (lf 1044939577087213588) (lf 14966989007) (lf 14966989007)) (lf 3244315) (lf 8053489688))) (node (node (node (lf 10000375941) (lf 8053653532) (lf 10000375941) (lf 10000375941)) (node (lf 3288719399) (lf 7305586267904576503816) (lf 3288719399) (lf 3288719399)) (node (lf 15772475619) (lf 8781587012478017601562) (lf 15772475619) (lf 15772475619)) (lf 3391845)) (node (node (lf 2214731789) (lf 1053967664244621356) (lf 2214731789) (lf 2214731789)) (node (lf 9076653869361651925158) (lf 7674737322161552801800) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 62129856929871) (lf 127555698212902) (lf 62129856929871) (lf 62129856929871)) (lf 125351036682247)) (node (node (lf 1261021641035644936) (lf 1053942375476887606) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 56630687948871) (lf 936849886958714892) (lf 56630687948871) (lf 56630687948871)) (lf 1720444884563640414) (lf 1035947767908483083)) (node (node (lf 1351717) (lf 126452293746760) (lf 1351717) (lf 1351717)) (node (lf 16174948559) (lf 8191048005539336503318) (lf 16174948559) (lf 16174948559)) (lf 3309863) (lf 125351037042712))) (node (node (node (lf 40133852209157) (lf 125352379449372) (lf 40133852209157) (lf 40133852209157)) (node (lf 12819226791) (lf 7231844327605877866504) (lf 12819226791) (lf 12819226791)) (node (lf 125909249589412) (lf 7674638256163890004000) (lf 125909249589412) (lf 125909249589412)) (lf 3375473)) (node (node (lf 11879587985) (lf 981884780365135924) (lf 11879587985) (lf 11879587985)) (node (lf 35738356211759) (lf 6493920523659648335884) (lf 35738356211759) (lf 35738356211759)) (node (lf 1080995317913796782) (lf 7674737340853250474026) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 9060679724)) (node (node (lf 2214830101) (lf 1026920779055136822) (lf 2214830101) (lf 2214830101)) (node (lf 12175256455500754599946) (lf 7305604288900155785236) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 3178761) (lf 128652189565034)) (node (node (lf 10847144907794593103878) (lf 1026940570264436826) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1613973) (lf 828753600967917590) (lf 1613973) (lf 1613973)) (lf 3391797) (lf 1080989262411497496)))) (node (node (node (node (lf 1106053) (lf 100059182432284) (lf 1106053) (lf 1106053)) (node (lf 15637880997) (lf 5903588682303826657288) (lf 15637880997) (lf 15637880997)) (node (lf 122060489179290) (lf 1044943975268007958) (lf 122060489179290) (lf 122060489179290)) (lf 3211591)) (node (node (lf 9887652997286160605194) (lf 100061329932332) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 3557187603) (lf 7305658325498614562824) (lf 3557187603) (lf 3557187603)) (node (lf 131407143297191) (lf 1044949473497317408) (lf 131407143297191) (lf 131407143297191)) (lf 3359103)) (node (node (lf 7748434236364146507923) (lf 119852807929908) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 13624713411) (lf 1044917586317459468) (lf 13624713411) (lf 13624713411)) (node (lf 811091) (lf 999907981276201030) (lf 811091) (lf 811091)) (lf 125351036977163)) (node (node (lf 12819095707) (lf 119854821228608) (lf 12819095707) (lf 12819095707)) (node (lf 5436465227) (lf 7305658332095684329492) (lf 5436465227) (lf 5436465227)) (lf 3162391) (lf 128649974349848))) (node (node (node (lf 2483101701) (lf 1053942375476805660) (lf 2483101701) (lf 2483101701)) (node (lf 15771984035) (lf 7453151213295266594824) (lf 15771984035) (lf 15771984035)) (node (lf 14899871904) (lf 6494019610548032061466) (lf 14899871904) (lf 14899871904)) (lf 3342673)) (node (node (lf 1302667) (lf 119852807815212) (lf 1302667) (lf 1302667)) (node (lf 11437512780695877238806) (lf 855785093397463048) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1630361895557480490) (lf 8781541981979301953572) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 119852807421959)) (node (node (lf 84023517546408279848181766) (lf 126451891093556) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 15369543875) (lf 8781388846397831544844) (lf 15369543875) (lf 15369543875)) (node (lf 8523800663) (lf 1071984267951456326) (lf 8523800663) (lf 8523800663)) (lf 131948912115723)) (node (node (lf 2885984291) (lf 8053768264) (lf 2885984291) (lf 2885984291)) (node (lf 16040714443) (lf 7674737328758622568468) (lf 16040714443) (lf 16040714443)) (lf 3391773) (lf 100061329932312))) (node (node (node (lf 13221666949) (lf 126450683002908) (lf 13221666949) (lf 13221666949)) (node (lf 4228243499) (lf 5903651732698609958920) (lf 4228243499) (lf 4228243499)) (node (lf 15772442787) (lf 7674584212968361459744) (lf 15772442787) (lf 15772442787)) (lf 3359079)) (node (node (lf 3288473609) (lf 1053968763756265516) (lf 3288473609) (lf 3288473609)) (node (lf 9076653868811560468630) (lf 1044946173351772168) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69826438324327) (lf 8191237165519779430438) (lf 69826438324327) (lf 69826438324327)) (lf 8053293063)) (node (node (lf 10404098780955983101962) (lf 1026920777310076982) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 98531217821735768159698950) (lf 1044942875085275148) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 3187075) (lf 1053967664244621323)) (node (node (lf 55528357404677) (lf 131949449314376) (lf 55528357404677) (lf 55528357404677)) (node (lf 16174948497) (lf 6493974572352735019030) (lf 16174948497) (lf 16174948497)) (lf 3244331) (lf 8053653528))) (node (node (node (lf 9740205138888510980100) (lf 128650914381852) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1450033) (lf 8191075019440519381000) (lf 1450033) (lf 1450033)) (node (lf 56631493189671) (lf 891813892027105312) (lf 56631493189671) (lf 56631493189671)) (lf 3482023)) (node (node (lf 1204243) (lf 100064014286900) (lf 1204243) (lf 1204243)) (node (lf 69823350956063) (lf 7305577262904345001996) (lf 69823350956063) (lf 69823350956063)) (node (lf 1076488969238724782) (lf 909828291610361904) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 9060286516)) (node (node (lf 1302559) (lf 1053942376416755766) (lf 1302559) (lf 1302559)) (node (lf 15772278987) (lf 6051252713483388846100) (lf 15772278987) (lf 15772278987)) (lf 3293449) (lf 8456699915)) (node (node (lf 15503515811) (lf 8855473108646722584676) (lf 15503515811) (lf 15503515811)) (node (lf 65427317907527) (lf 1044926383081701398) (lf 65427317907527) (lf 65427317907527)) (lf 3359031) (lf 126451891093528))))) (node (node (node (node (node (lf 155653) (lf 100059182366748) (lf 155653) (lf 155653)) (node (lf 12416508069) (lf 1080989263351119972) (lf 12416508069) (lf 12416508069)) (node (lf 12618104419007622332438) (lf 882806692101259286) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3309887)) (node (node (lf 221195) (lf 4832264236) (lf 221195) (lf 221195)) (node (lf 62125695672337) (lf 6493992579054663139336) (lf 62125695672337) (lf 62125695672337)) (node (lf 13208400238163494748198) (lf 7305766425083811184672) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3252619)) (node (node (lf 1812127763) (lf 126450682822708) (lf 1812127763) (lf 1812127763)) (node (lf 105015575691422) (lf 8781316788803793485836) (lf 105015575691422) (lf 105015575691422)) (node (lf 202317723467824) (lf 8781532981377116962864) (lf 202317723467824) (lf 202317723467824)) (lf 131948911951883)) (node (node (lf 2080595991) (lf 8456306752) (lf 2080595991) (lf 2080595991)) (node (lf 8634058124478159274122) (lf 7305631310497920057364) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3260685) (lf 125351036682264))) (node (node (node (lf 1204359) (lf 125351036878876) (lf 1204359) (lf 1204359)) (node (lf 15637880969) (lf 828739306377019400) (lf 15637880969) (lf 15637880969)) (node (lf 69825364451415) (lf 6272613645666841002010) (lf 69825364451415) (lf 69825364451415)) (lf 3457353)) (node (node (lf 647185) (lf 1080963973643681836) (lf 647185) (lf 647185)) (node (lf 1466515) (lf 828755799051681800) (lf 1466515) (lf 1466515)) (node (lf 9076870067985174806694) (lf 828755800930730020) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539327)) (node (node (lf 29139004497941) (lf 1026940568519524404) (lf 29139004497941) (lf 29139004497941)) (node (lf 15235342531) (lf 7305604284502109274124) (lf 15235342531) (lf 15235342531)) (node (lf 2023635) (lf 127557308973136) (lf 2023635) (lf 2023635)) (lf 8053587979)) (node (node (lf 1318945) (lf 125352379449408) (lf 1318945) (lf 1318945)) (node (lf 6375989323) (lf 7305703368091958116372) (lf 6375989323) (lf 6375989323)) (lf 3326231) (lf 4832264216))) (node (node (node (lf 2483200005) (lf 126450682822684) (lf 2483200005) (lf 2483200005)) (node (lf 26941055082509) (lf 5903633718300100444168) (lf 26941055082509) (lf 26941055082509)) (node (lf 6778806307) (lf 7453277323980437848090) (lf 6778806307) (lf 6778806307)) (lf 3178845)) (node (node (lf 1695879) (lf 8053653548) (lf 1695879) (lf 1695879)) (node (lf 135802102669479) (lf 127555697967112) (lf 135802102669479) (lf 135802102669479)) (node (lf 130857656139978) (lf 7305703377987562766374) (lf 130857656139978) (lf 130857656139978)) (lf 9060679704)) (node (node (lf 100066162565254) (lf 131949449314356) (lf 100066162565254) (lf 100066162565254)) (node (lf 1630279) (lf 7010528436916257636364) (lf 1630279) (lf 1630279)) (lf 16577781943) (lf 125353386082390)) (node (node (lf 11476967587) (lf 1053967664244621384) (lf 11476967587) (lf 11476967587)) (node (lf 62127843434569) (lf 8191291198819703324692) (lf 62127843434569) (lf 62127843434569)) (lf 3326241) (lf 1080963973643681816))) (node (node (node (lf 319495) (lf 1053962166686400540) (lf 319495) (lf 319495)) (node (lf 11879702699) (lf 7453178234893030866952) (lf 11879702699) (lf 11879702699)) (node (lf 1603336999258325028) (lf 7674593220167616217120) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3391851)) (node (node (lf 9731940489) (lf 128651317035052) (lf 9731940489) (lf 9731940489)) (node (lf 1400987) (lf 1071984263790706696) (lf 1400987) (lf 1400987)) (node (lf 110621361578709332299202606) (lf 8781559997477323096102) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 4832198663)) (node (node (lf 14698111123) (lf 100064014434358) (lf 14698111123) (lf 14698111123)) (node (lf 1035941177349128326) (lf 6493929535256949604372) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 3318163) (lf 125352782102539)) (node (node (lf 15369281669) (lf 1080989262411497558) (lf 15369281669) (lf 15369281669)) (node (lf 1794259) (lf 7674566193072293806102) (lf 1794259) (lf 1794259)) (lf 3457325) (lf 1026940568519524376)))) (node (node (node (node (lf 155659) (lf 119852807585820) (lf 155659) (lf 155659)) (node (lf 12416508041) (lf 126452293894246) (lf 12416508041) (lf 12416508041)) (node (lf 6107521051) (lf 8191210135125922136086) (lf 6107521051) (lf 6107521051)) (lf 3440961)) (node (node (lf 1269899) (lf 126450682724396) (lf 1269899) (lf 1269899)) (node (lf 11216124835161333678096) (lf 7674584199774221926408) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 135805726957799) (lf 8191237162221244547104) (lf 135805726957799) (lf 135805726957799)) (lf 3449251)) (node (node (lf 10403094675) (lf 5771952180) (lf 10403094675) (lf 10403094675)) (node (lf 175926222913568) (lf 6272568601973985820684) (lf 175926222913568) (lf 175926222913568)) (node (lf 132506789224625) (lf 1071984266475061296) (lf 132506789224625) (lf 132506789224625)) (lf 100060390408203)) (node (node (lf 6375596055) (lf 131948912230464) (lf 6375596055) (lf 6375596055)) (node (lf 14027366541) (lf 6125057704176870785044) (lf 14027366541) (lf 14027366541)) (lf 3211535) (lf 3490021400))) (node (node (node (lf 1597579) (lf 8053489692) (lf 1597579) (lf 1597579)) (node (lf 1044936279761125512) (lf 5903624711100845686792) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 12913288357382577569822) (lf 1044923084815204378) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3244363)) (node (node (lf 647199) (lf 5771886636) (lf 647199) (lf 647199)) (node (lf 169328347742228) (lf 8781415865796572561416) (lf 169328347742228) (lf 169328347742228)) (node (lf 16175145189) (lf 891813892295540772) (lf 16175145189) (lf 16175145189)) (lf 9059926040)) (node (node (lf 30238247673875) (lf 119855223881780) (lf 30238247673875) (lf 30238247673875)) (node (lf 1613893) (lf 828750301761896460) (lf 1613893) (lf 1613893)) (node (lf 1728691) (lf 8191291225207982391364) (lf 1728691) (lf 1728691)) (lf 125353386082376)) (node (node (lf 35736342700049) (lf 128650914381888) (lf 35736342700049) (lf 35736342700049)) (node (lf 7449862223) (lf 936849887495585812) (lf 7449862223) (lf 7449862223)) (lf 3522841) (lf 126450682724376))) (node (node (node (lf 10000343173) (lf 125351037042716) (lf 10000343173) (lf 10000343173)) (node (lf 1351106279510409228) (lf 6493929528659879837704) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 15772459235) (lf 8191246166121964421146) (lf 15772459235) (lf 15772459235)) (lf 3318163)) (node (node (lf 7600842271574581133446) (lf 8053768236) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 135802505322663) (lf 8191237149027105013768) (lf 135802505322663) (lf 135802505322663)) (node (lf 1957999) (lf 909828290939273254) (lf 1957999) (lf 1957999)) (lf 4295196683)) (node (node (lf 18143619768329) (lf 100061330014262) (lf 18143619768329) (lf 18143619768329)) (node (lf 56630151028807) (lf 1044928581433901068) (lf 56630151028807) (lf 56630151028807)) (lf 25233924214) (lf 9060679766)) (node (node (lf 12013887651) (lf 1053968763756265544) (lf 12013887651) (lf 12013887651)) (node (lf 1513271052884099088) (lf 6272586621870053474326) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 3211559) (lf 125351036977176))) (node (node (node (lf 1368199) (lf 1035953265466703900) (lf 1368199) (lf 1368199)) (node (lf 11745452199) (lf 6493974564656153624584) (lf 11745452199) (lf 11745452199)) (node (lf 127558718603460) (lf 1044928582776078368) (lf 127558718603460) (lf 127558718603460)) (lf 3285391)) (node (node (lf 10805715081) (lf 100059853537332) (lf 10805715081) (lf 10805715081)) (node (lf 12013887643) (lf 6051198665889813790732) (lf 12013887643) (lf 12013887643)) (node (lf 132507192090799) (lf 127555698245674) (lf 132507192090799) (lf 132507192090799)) (lf 125351036813323)) (node (node (lf 2214830107) (lf 8486529194683838267446) (lf 2214830107) (lf 2214830107)) (node (lf 44535120437257) (lf 7674521155976508391444) (lf 44535120437257) (lf 44535120437257)) (lf 3514795) (lf 126452293746699)) (node (node (lf 56628540137507) (lf 131949851967574) (lf 56628540137507) (lf 56628540137507)) (node (lf 14698569875) (lf 6493992586751244533782) (lf 14698569875) (lf 14698569875)) (lf 3244337) (lf 119855223881752)))) (node (node (node (node (lf 548883) (lf 131948911886364) (lf 548883) (lf 548883)) (node (lf 11879620745) (lf 5460866824533992112136) (lf 11879620745) (lf 11879620745)) (node (lf 122610245001371) (lf 8781532967083465801750) (lf 122610245001371) (lf 122610245001371)) (lf 3195205)) (node (node (lf 80999653353768227677749252) (lf 8456142892) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1466419) (lf 6494001586253917896712) (lf 1466419) (lf 1466419)) (node (lf 128108608413863) (lf 1044943975939096608) (lf 128108608413863) (lf 128108608413863)) (lf 3187075)) (node (node (lf 12013723795) (lf 131948912115764) (lf 12013723795) (lf 12013723795)) (node (lf 5570617411) (lf 7305586270103599759372) (lf 5570617411) (lf 5570617411)) (node (lf 132506722107568) (lf 127556503666756) (lf 132506722107568) (lf 132506722107568)) (lf 4832362507)) (node (node (lf 12819112095) (lf 1035947767908483136) (lf 12819112095) (lf 12819112095)) (node (lf 13557596300) (lf 7674584206371291693076) (lf 13557596300) (lf 13557596300)) (lf 3326223) (lf 119852807585816))) (node (node (node (lf 7158066364012550996100) (lf 981884780365135900) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994466657705893576714) (lf 828743704423596040) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1827025) (lf 7231871359099246788634) (lf 1827025) (lf 1827025)) (lf 3211601)) (node (node (lf 1302673) (lf 8053588012) (lf 1302673) (lf 1302673)) (node (lf 65424633159703) (lf 7674638242969750470664) (lf 65424633159703) (lf 65424633159703)) (node (lf 1630363545429098570) (lf 7674728330355460833316) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 9060286488)) (node (node (lf 47832447000599) (lf 125352782102580) (lf 47832447000599) (lf 47832447000599)) (node (lf 11953940559313576148996) (lf 6272631652368769122316) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8121147479) (lf 8191291226307494019142) (lf 8121147479) (lf 8121147479)) (lf 128651921014856)) (node (node (lf 10805821584) (lf 126450683002952) (lf 10805821584) (lf 10805821584)) (node (lf 16040730831) (lf 7305793440084505690132) (lf 16040730831) (lf 16040730831)) (lf 3277083) (lf 8456142872))) (node (node (node (lf 11074117765) (lf 8456306716) (lf 11074117765) (lf 11074117765)) (node (lf 4228259887) (lf 7674521149379438624776) (lf 4228259887) (lf 4228259887)) (node (lf 15504007363) (lf 8781650062872800903194) (lf 15504007363) (lf 15504007363)) (lf 3424613)) (node (node (lf 3288473613) (lf 1080989262411497516) (lf 3288473613) (lf 3288473613)) (node (lf 9076653869361651925142) (lf 8191246156226359771144) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69826572574823) (lf 1071957877524906022) (lf 69826572574823) (lf 69826572574823)) (lf 125351036682251)) (node (node (lf 1261025489527685128) (lf 1080963973643763766) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 98530627489893313900199942) (lf 127555697999884) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1720444884563640382) (lf 1080983764853276683)) (node (node (lf 55528357404707) (lf 1080992560946430024) (lf 55528357404707) (lf 55528357404707)) (node (lf 1974481) (lf 8781343815899115896854) (lf 1974481) (lf 1974481)) (lf 3326247) (lf 126450682888216))) (node (node (node (lf 40133852274697) (lf 125352782102556) (lf 40133852274697) (lf 40133852274697)) (node (lf 16040452263) (lf 7305631303900850290696) (lf 16040452263) (lf 16040452263)) (node (lf 127558718357668) (lf 8191147090228696973344) (lf 127558718357668) (lf 127558718357668)) (lf 3408241)) (node (node (lf 14027071633) (lf 1026920777309929524) (lf 14027071633) (lf 14027071633)) (node (lf 35738356211743) (lf 828743704692031500) (lf 35738356211743) (lf 35738356211743)) (node (lf 8855513644349823500462) (lf 7674755355251759988778) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 8053424139)) (node (node (lf 2214830093) (lf 8634112154473037873206) (lf 2214830093) (lf 2214830093)) (node (lf 12175328513094792527882) (lf 7453178241490100633620) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 3211529) (lf 128651317035019)) (node (node (lf 10847144912193109417990) (lf 1035947769116541018) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14094467220) (lf 7231871356900223533078) (lf 14094467220) (lf 14094467220)) (lf 3424565) (lf 125352379449368)))) (node (node (node (node (lf 1138821) (lf 4295393308) (lf 1138821) (lf 1138821)) (node (lf 15637717129) (lf 6051162634893771505672) (lf 15637717129) (lf 15637717129)) (node (lf 120410617757850) (lf 1044949472826228758) (lf 120410617757850) (lf 120410617757850)) (lf 3227975)) (node (node (lf 9731940485) (lf 981884780365135916) (lf 9731940485) (lf 9731940485)) (node (lf 1499315) (lf 7674593206973476683784) (lf 1499315) (lf 1499315)) (node (lf 9076870068535266394278) (lf 1071984265401319456) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3383707)) (node (node (lf 1220629) (lf 126450683002932) (lf 1220629) (lf 1220629)) (node (lf 14161584323) (lf 6051225687487578062860) (lf 14161584323) (lf 14161584323)) (node (lf 811059) (lf 127556637884486) (lf 811059) (lf 811059)) (lf 126450682822663)) (node (node (lf 14966579355) (lf 119855223881792) (lf 14966579355) (lf 14966579355)) (node (lf 5436465223) (lf 7674593213570546450452) (lf 5436465223) (lf 5436465223)) (lf 3211543) (lf 8053424152))) (node (node (node (lf 4630585349) (lf 1080963973643681820) (lf 4630585349) (lf 4630585349)) (node (lf 1053937981793255562) (lf 7674512142180183867400) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1859683) (lf 828755800259641370) (lf 1859683) (lf 1859683)) (lf 3359063)) (node (node (lf 1433739) (lf 125351037042732) (lf 1433739) (lf 1433739)) (node (lf 105015777091751) (lf 882806691161735176) (lf 105015777091751) (lf 105015777091751)) (node (lf 131407411962059) (lf 8191291207615796346916) (lf 131407411962059) (lf 131407411962059)) (lf 119852807421963)) (node (node (lf 84023517546408279781031942) (lf 126452293746740) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1876165) (lf 828753600296828940) (lf 1876165) (lf 1876165)) (lf 8523800631) (lf 9060679752)) (node (node (lf 2886000675) (lf 8456421448) (lf 2886000675) (lf 2886000675)) (node (lf 14966972615) (lf 8191246162823429537812) (lf 14966972615) (lf 14966972615)) (lf 3178785) (lf 981884780365135896))) (node (node (node (lf 13221798021) (lf 128649974693916) (lf 13221798021) (lf 13221798021)) (node (lf 7449468971) (lf 6125012661583527231496) (lf 7449468971) (lf 7449468971)) (node (lf 8634112179769926238370) (lf 1044925284241145888) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3408231)) (node (node (lf 5435957257) (lf 1080990361923141676) (lf 5435957257) (lf 5435957257)) (node (lf 1515702) (lf 8781559980984648679432) (lf 1515702) (lf 1515702)) (node (lf 69826438324271) (lf 8781532975879558823974) (lf 69826438324271) (lf 69826438324271)) (lf 8053293067)) (node (node (lf 85232590831888008332066826) (lf 1035927976699035702) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 113263053914246) (lf 8781541968785162420236) (lf 113263053914246) (lf 113263053914246)) (lf 3195139) (lf 1080989262411497483)) (node (node (lf 55528894275589) (lf 131949851967560) (lf 55528894275589) (lf 55528894275589)) (node (lf 1728595) (lf 828750302432985110) (lf 1728595) (lf 1728595)) (lf 3260715) (lf 8456306712))) (node (node (node (lf 9740205143287027277830) (lf 128651317035036) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 35737416622125) (lf 1044923083607244808) (lf 35737416622125) (lf 35737416622125)) (node (lf 61029808136231) (lf 909828290536620064) (lf 61029808136231) (lf 61029808136231)) (lf 3539313)) (node (node (lf 1543675923) (lf 4832362548) (lf 1543675923) (lf 1543675923)) (node (lf 11732417495893667069982) (lf 7453151215494289850380) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1974385) (lf 1071957878195994672) (lf 1974385) (lf 1974385)) (lf 9060401204)) (node (node (lf 2214846491) (lf 5771952192) (lf 2214846491) (lf 2214846491)) (node (lf 14698504387) (lf 6125039689778361270292) (lf 14698504387) (lf 14698504387)) (lf 3326217) (lf 9329164408)) (node (node (lf 15503646887) (lf 1035953266674679908) (lf 15503646887) (lf 15503646887)) (node (lf 52232641372183) (lf 6494019608349008805910) (lf 52232641372183) (lf 52232641372183)) (lf 3424567) (lf 128650914381848))))) (node (node (node (node (node (lf 286725) (lf 4295327772) (lf 286725) (lf 286725)) (node (lf 15637733541) (lf 125352782266468) (lf 15637733541) (lf 15637733541)) (node (lf 12618104422856248573974) (lf 891813891356016662) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3326271)) (node (node (lf 352267) (lf 5771788332) (lf 352267) (lf 352267)) (node (lf 62126769446929) (lf 828752500516749320) (lf 62126769446929) (lf 62126769446929)) (node (lf 131407277777123) (lf 1044939577892519968) (lf 131407277777123) (lf 131407277777123)) (lf 3375481)) (node (node (lf 3422740499) (lf 128649974513716) (lf 3422740499) (lf 3422740499)) (node (lf 35738356162593) (lf 5903633720499123699724) (lf 35738356162593) (lf 35738356162593)) (node (lf 132507192074449) (lf 7674737344151785357360) (lf 132507192074449) (lf 132507192074449)) (lf 131950724382772)) (node (node (lf 4228112411) (lf 125351037157440) (lf 4228112411) (lf 4228112411)) (node (lf 14027415749) (lf 7674566191972782178324) (lf 14027415749) (lf 14027415749)) (lf 3293453) (lf 126450682527768))) (node (node (node (lf 1335431) (lf 126450682724380) (lf 1335431) (lf 1335431)) (node (lf 828759099600830600) (lf 7305541231908302716936) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 69825364418639) (lf 828750302701420570) (lf 69825364418639) (lf 69825364418639)) (lf 3490121)) (node (node (lf 253963) (lf 100063611633708) (lf 253963) (lf 253963)) (node (lf 29140480991253) (lf 7305676339897124077576) (lf 29140480991253) (lf 29140480991253)) (node (lf 132506789404901) (lf 7453250307880231714852) (lf 132506789404901) (lf 132506789404901)) (lf 9059893259)) (node (node (lf 10182728842672787832836) (lf 1035947767908483124) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 14161633475) (lf 7453178237092054122508) (lf 14161633475) (lf 14161633475)) (node (lf 2023603) (lf 130857454469230) (lf 2023603) (lf 2023603)) (lf 9060401224)) (node (node (lf 35736342749213) (lf 125352782102592) (lf 35736342749213) (lf 35736342749213)) (node (lf 7449731147) (lf 7453277320681902964756) (lf 7449731147) (lf 7449731147)) (lf 3375385) (lf 5771788312))) (node (node (node (lf 4630683653) (lf 128649974513692) (lf 4630683653) (lf 4630683653)) (node (lf 1351106279510458404) (lf 6051207670890045292552) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7181492323) (lf 855785094605422618) (lf 7181492323) (lf 7181492323)) (lf 3195229)) (node (node (lf 1433759) (lf 8456306732) (lf 1433759) (lf 1433759)) (node (lf 135802102669463) (lf 1071957875511640072) (lf 135802102669463) (lf 135802102669463)) (node (lf 130857656139946) (lf 855785095410728998) (lf 130857656139946) (lf 130857656139946)) (lf 9060728856)) (node (node (lf 819742003734659206) (lf 131949851967540) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 47833655337027) (lf 7305676342096147333132) (lf 47833655337027) (lf 47833655337027)) (lf 16577773750) (lf 125351037157387)) (node (node (lf 12013838499) (lf 1080989262411497544) (lf 12013838499) (lf 12013838499)) (node (lf 62127843385361) (lf 1044949472692011028) (lf 62127843385361) (lf 62127843385361)) (lf 3195173) (lf 100063611633688))) (node (node (node (lf 581639) (lf 1080983764853276700) (lf 581639) (lf 581639)) (node (lf 11879702695) (lf 8781343808202534502408) (lf 11879702695) (lf 11879702695)) (node (lf 1603336999258325028) (lf 8191102054232423186464) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3441003)) (node (node (lf 10805715085) (lf 131949449314348) (lf 10805715085) (lf 10805715085)) (node (lf 12819259563) (lf 5534689831825006821388) (lf 12819259563) (lf 12819259563)) (node (lf 110621361574202983892762670) (lf 8191291208715307974694) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 9060286508)) (node (node (lf 981871590588432522) (lf 1026920777310191670) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 44535120453701) (lf 828744804740546580) (lf 44535120453701) (lf 44535120453701)) (lf 3350935) (lf 1053968763756265483)) (node (node (lf 125355399856260) (lf 1080990361923141718) (lf 125355399856260) (lf 125355399856260)) (node (lf 1728707) (lf 8191075027137100775446) (lf 1728707) (lf 1728707)) (lf 3522861) (lf 1035947767908483096)))) (node (node (node (node (lf 286731) (lf 125351036813340) (lf 286731) (lf 286731)) (node (lf 15637880999) (lf 1080992561483350122) (lf 15637880999) (lf 15637880999)) (node (lf 52232909840411) (lf 1044939577221431318) (lf 52232909840411) (lf 52232909840411)) (lf 3473729)) (node (node (lf 1400971) (lf 128649974415404) (lf 1400971) (lf 1400971)) (node (lf 16174686383) (lf 1044925282630533128) (lf 16174686383) (lf 16174686383)) (node (lf 131407277777095) (lf 1044942876427452448) (lf 131407277777095) (lf 131407277777095)) (lf 3473785)) (node (node (lf 12013707411) (lf 119852807815220) (lf 12013707411) (lf 12013707411)) (node (lf 4765294659) (lf 6493929530858903093260) (lf 4765294659) (lf 4765294659)) (node (lf 132507124957392) (lf 909831590682116158) (lf 132507124957392) (lf 132507124957392)) (lf 100061329932299)) (node (node (lf 6375858207) (lf 8053768256) (lf 6375858207) (lf 6375858207)) (node (lf 13960298692) (lf 6272631656766815633428) (lf 13960298692) (lf 13960298692)) (lf 3244303) (lf 100059182366744))) (node (node (node (lf 1335443) (lf 8456142876) (lf 1335443) (lf 1335443)) (node (lf 1044936280432230536) (lf 6051198663690790535176) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 14967070927) (lf 7453223280784909303834) (lf 14967070927) (lf 14967070927)) (lf 3260747)) (node (node (lf 81605370723245044590002182) (lf 119852807749676) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1499191) (lf 828759097586614280) (lf 1499191) (lf 1499191)) (node (lf 131957033582820) (lf 936849888569327652) (lf 131957033582820) (lf 131957033582820)) (lf 9060057112)) (node (node (lf 47830433718291) (lf 1035953265466703924) (lf 47830433718291) (lf 47830433718291)) (node (lf 55530236715075) (lf 7305631306099873546252) (lf 55530236715075) (lf 55530236715075)) (node (lf 135255098540210) (lf 1044949475913236548) (lf 135255098540210) (lf 135255098540210)) (lf 125351037042699)) (node (node (lf 10625473221738958618640) (lf 131949449314368) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 14027448523) (lf 127555698065428) (lf 14027448523) (lf 14027448523)) (lf 3162395) (lf 128649974415384))) (node (node (node (lf 11074084997) (lf 128649974579228) (lf 11074084997) (lf 11074084997)) (node (lf 1433647) (lf 828744803935240200) (lf 1433647) (lf 1433647)) (node (lf 15369789635) (lf 8781541976481743814682) (lf 15369789635) (lf 15369789635)) (lf 3514795)) (node (node (lf 1187857) (lf 119854821228588) (lf 1187857) (lf 1187857)) (node (lf 135802505322647) (lf 1044942874816839688) (lf 135802505322647) (lf 135802505322647)) (node (lf 62129856929895) (lf 936849888703545382) (lf 62129856929895) (lf 62129856929895)) (lf 9060286492)) (node (node (lf 18143619751945) (lf 1026920777310011446) (lf 18143619751945) (lf 18143619751945)) (node (lf 56630687899719) (lf 7231916387398939181068) (lf 56630687899719) (lf 56630687899719)) (lf 3080313) (lf 9060728918)) (node (node (lf 15235113123) (lf 1080990361923141704) (lf 15235113123) (lf 15235113123)) (node (lf 12396716465226540187664) (lf 7305604289999667413014) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3227943) (lf 8053587992))) (node (node (node (lf 1630343) (lf 1053967664244621340) (lf 1630343) (lf 1630343)) (node (lf 12819226795) (lf 828750301493461000) (lf 12819226795) (lf 12819226795)) (node (lf 127558718603428) (lf 7231916398394055458848) (lf 127558718603428) (lf 127558718603428)) (lf 3309935)) (node (node (lf 11879456905) (lf 100060390408244) (lf 11879456905) (lf 11879456905)) (node (lf 104465551409306) (lf 6124985642184786214924) (lf 104465551409306) (lf 104465551409306)) (node (lf 132507192058031) (lf 7674728333653995716650) (lf 132507192058031) (lf 132507192058031)) (lf 126450682658827)) (node (node (lf 15944730714125) (lf 8634103147273783115830) (lf 15944730714125) (lf 15944730714125)) (node (lf 1477224663142137864) (lf 8191029990041315360788) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 3547567) (lf 1080992560946429963)) (node (node (lf 56628540203047) (lf 8456699990) (lf 56628540203047) (lf 56628540203047)) (node (lf 1728709) (lf 7674584207470803320854) (lf 1728709) (lf 1728709)) (lf 3260721) (lf 1035953265466703896)))) (node (node (node (node (lf 548899) (lf 8053424156) (lf 548899) (lf 548899)) (node (lf 15637815461) (lf 5534653800828964536328) (lf 15637815461) (lf 15637815461)) (node (lf 122060489244874) (lf 7674737329858134196246) (lf 122060489244874) (lf 122060489244874)) (lf 3227973)) (node (node (lf 9887580933094851559428) (lf 100059853537324) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3691421747) (lf 828753600028393480) (lf 3691421747) (lf 3691421747)) (node (lf 131407143526599) (lf 8781541979780278698016) (lf 131407143526599) (lf 131407143526599)) (lf 3219847)) (node (node (lf 14161207443) (lf 8053653556) (lf 14161207443) (lf 14161207443)) (node (lf 6644359235) (lf 7453160222693544607756) (lf 6644359235) (lf 6644359235)) (node (lf 974947) (lf 1071964475802632260) (lf 974947) (lf 974947)) (lf 5771886603)) (node (node (lf 14966595743) (lf 1053962166686400576) (lf 14966595743) (lf 14966595743)) (node (lf 13960249484) (lf 6494001592850987663380) (lf 13960249484) (lf 13960249484)) (lf 3195157) (lf 125351036813336))) (node (node (node (lf 872488965) (lf 1026920777309929500) (lf 872488965) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 7231790284410349322248) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1826977) (lf 7674593216869081333786) (lf 1826977) (lf 1826977)) (lf 3244369)) (node (node (lf 1433745) (lf 8456241196) (lf 1433745) (lf 1433745)) (node (lf 11437512784544503578662) (lf 1044931879700398088) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1630363545429098538) (lf 8781532974780047196196) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 4832034827)) (node (node (lf 84022336846697872777953286) (lf 1053968763756265524) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1614019) (lf 7010501415318493364236) (lf 1614019) (lf 1614019)) (node (lf 8121147447) (lf 1044949476047454278) (lf 8121147447) (lf 8121147447)) (lf 131948912115719)) (node (node (lf 1335331) (lf 128649974693960) (lf 1335331) (lf 1335331)) (node (lf 13893198023) (lf 8191237155624174780436) (lf 13893198023) (lf 13893198023)) (lf 3293467) (lf 100059853537304))) (node (node (node (lf 13221601413) (lf 119852807929884) (lf 13221601413) (lf 13221601413)) (node (lf 7449485359) (lf 8191029983444245594120) (lf 7449485359) (lf 7449485359)) (node (lf 15504007331) (lf 6272631663363885400096) (lf 15504007331) (lf 15504007331)) (lf 3457381)) (node (node (lf 5435957261) (lf 125352379449388) (lf 5435957261) (lf 5435957261)) (node (lf 9076626847213796245654) (lf 1044943974328483848) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 62129856897071) (lf 7305793449980110340134) (lf 62129856897071) (lf 62129856897071)) (lf 126450682527755)) (node (node (lf 1261025489527668744) (lf 100061330079798) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 98531217785703672605851654) (lf 1071957875780075532) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1720444884563509310) (lf 119854821228555)) (node (node (lf 55528894275619) (lf 128650914381896) (lf 55528894275619) (lf 55528894275619)) (node (lf 1712273) (lf 6051252714582900473878) (lf 1712273) (lf 1712273)) (lf 3162411) (lf 128649974579224))) (node (node (node (lf 9739988966106397196292) (lf 1053968763756265500) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16040583343) (lf 7453205256490795139080) (lf 16040583343) (lf 16040583343)) (node (lf 1892455) (lf 1044931881311010848) (lf 1892455) (lf 1892455)) (lf 3441009)) (node (node (lf 14027202705) (lf 1035927976698888244) (lf 14027202705) (lf 14027202705)) (node (lf 69823350956087) (lf 7010429357724455305228) (lf 69823350956087) (lf 69823350956087)) (node (lf 1080995317913600174) (lf 882806693846089776) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 4295393291)) (node (node (lf 1946329101) (lf 8855473083357955145782) (lf 1946329101) (lf 1946329101)) (node (lf 99740291233317385788735498) (lf 8191048004439824875540) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3227913) (lf 131949449314315)) (node (node (lf 88859811120685952352403462) (lf 1080983765390327898) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 52232641470535) (lf 7305658333195195957270) (lf 52232641470535) (lf 52232641470535)) (lf 3473717) (lf 125352782102552)))) (node (node (node (node (lf 1204357) (lf 4832264220) (lf 1204357) (lf 1204357)) (node (lf 12416589961) (lf 6124949611188743929864) (lf 12416589961) (lf 12416589961)) (node (lf 745501) (lf 1071984264730230806) (lf 745501) (lf 745501)) (lf 3260743)) (node (node (lf 79174300680324) (lf 1026920777309929516) (lf 79174300680324) (lf 79174300680324)) (node (lf 12282388643) (lf 1044926382142177288) (lf 12282388643) (lf 12282388643)) (node (lf 8781695141208057757862) (lf 828753601907441700) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3408255)) (node (node (lf 15944596496403) (lf 128649974693940) (lf 15944596496403) (lf 15944596496403)) (node (lf 15235326147) (lf 6125012663782550487052) (lf 15235326147) (lf 15235326147)) (node (lf 679987) (lf 1071965575314260038) (lf 679987) (lf 679987)) (lf 126450682822667)) (node (node (lf 12819095703) (lf 1035953265466703936) (lf 12819095703) (lf 12819095703)) (node (lf 6376005711) (lf 1044926382947483668) (lf 6376005711) (lf 6376005711)) (lf 3227927) (lf 8456077336))) (node (node (node (lf 1409392645) (lf 4832362524) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131685) (lf 8191020976244990836744) (lf 26941055131685) (lf 26941055131685)) (node (lf 6913040483) (lf 7453250302382673575962) (lf 6913040483) (lf 6913040483)) (lf 3408215)) (node (node (lf 1695883) (lf 126450682888236) (lf 1695883) (lf 1695883)) (node (lf 105015777091735) (lf 891813890416492552) (lf 105015777091735) (lf 105015777091735)) (node (lf 131407411962027) (lf 828755801064947750) (lf 131407411962027) (lf 131407411962027)) (lf 125353386082328)) (node (node (lf 819742003734659206) (lf 1080992560946430004) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1613957) (lf 7305658327697637818380) (lf 1613957) (lf 1613957)) (lf 7986798679) (lf 8053653515)) (node (node (lf 3422871587) (lf 1026940568519524424) (lf 3422871587) (lf 3422871587)) (node (lf 16040714439) (lf 1044943975133790228) (lf 16040714439) (lf 16040714439)) (lf 3211553) (lf 1026920777309929496))) (node (node (node (lf 1105927) (lf 8053768220) (lf 1105927) (lf 1105927)) (node (lf 4228243495) (lf 6272586614173472079880) (lf 4228243495) (lf 4228243495)) (node (lf 1876069) (lf 828753601639006240) (lf 1876069) (lf 1876069)) (lf 3424615)) (node (node (lf 3288604689) (lf 126451891093548) (lf 3288604689) (lf 3288604689)) (node (lf 1564843) (lf 8191291192222633558024) (lf 1564843) (lf 1564843)) (node (lf 69826438291535) (lf 7674737338654227218470) (lf 69826438291535) (lf 69826438291535)) (lf 3490021387)) (node (node (lf 10404368998033136959498) (lf 1053942375476953142) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1035941177349128326) (lf 5903633724897170210836) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 3227907) (lf 125353386246244)) (node (node (lf 10773132750418740527108) (lf 8456699976) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 6107619411) (lf 7010483406417541988374) (lf 6107619411) (lf 6107619411)) (lf 3375405) (lf 125351037157400))) (node (node (node (lf 79174032212100) (lf 131949449314332) (lf 79174032212100) (lf 79174032212100)) (node (lf 62125695688749) (lf 8781370829800298774536) (lf 62125695688749) (lf 62125695688749)) (node (lf 65427854647335) (lf 936849888300892192) (lf 65427854647335) (lf 65427854647335)) (lf 3359091)) (node (node (lf 1812111379) (lf 5771886644) (lf 1812111379) (lf 1812111379)) (node (lf 11732696719070564040734) (lf 7674512144379207122956) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 62129856716849) (lf 7305793455477668479024) (lf 62129856716849) (lf 62129856716849)) (lf 119852807651339)) (node (node (lf 2214846487) (lf 125351037042752) (lf 2214846487) (lf 2214846487)) (node (lf 15772246211) (lf 6493974571253223391252) (lf 15772246211) (lf 15772246211)) (lf 3178765) (lf 3489890328)) (node (node (lf 127005875298467) (lf 8855491123045232099428) (lf 127005875298467) (lf 127005875298467)) (node (lf 65426780905495) (lf 7453250300183650320406) (lf 65426780905495) (lf 65426780905495)) (lf 3522871) (lf 131949449314328))))))
set_option maxRecDepth 524288 in
private def p22374 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x57e042815e86af019c1ab4095810602521bac08906e90d56033835486b7019c1ad435980ce0d620fbc06503ed07d603281f4827b018c09e413980c604e209dc063027504de031813686e702241b940978106025a04dc083013508e6043823886ef02241bb46558d1a197a2fec68d0bf9193e34686548bc31a642f045bb8d3216ea2afc6850abd172634285c88b331a142cc46298d2a37ba2acc6950ab1184e34a86288c23184c30845f98c2617e22f3c6130bcd16b630985ac8c83193c32046278c9e189a330c67b0cc1189633d86248caf19ec32b46458d3a191232dc69d0cc5193634e865a8c131824338463b8c1218ea325c64d0cdd191e336864a8b8719b42e145618d2e15822aec6970ab9185634b86148b8f1a5c2e345218d061482322c67f0a41108632284208ac3191c21040198ac200622afc55f003115762ae80188ab3156400c4d8b80ca362a6d1c10500c6368a713c0590251056e0be815a9be70ec46f94d6f811e35ba6a8c06f1aa108060368200847b023c11e414780d6051a04fc08b013d0506035814082cf02340b3436180de0d821b1c06f06c5357e1908d5e9c4b01446ab467984ee19e26ccc06b1b31056e04280ff02d2056a711c4590069371e085814380d6050a2cbc03901b6371c2ba86970b2e049a710c5f70bcb19ec2f2463181b6371a0a2c06b028904fe0358193027d17ae08a82ee8bb317ac2ec45778aee1a142e081ae86cb01bc1b246058c9a18122e9c6090c6116be34a85ae8ac700642b185d29c3f03f40a481369c3b02340ce8e149c37064c0664dd39ba608e270cc0511aa5164613884fa83e701940f940af8b2202ba46ec0d311b9385e07b83b10199385607b8e13876603322e5c5cb01310a3e14780cc9c23021c6e74e078c3215ca2b2c061011215946fd461b8b62186a6f9c06d092a0d8a6d8c3131be536be6d780ae9b1709646c5462b8d2e18aa2c5c061015e162c34a857300f6001c6c6461d815e36c409c458f815e162c2c786950d0a15cc30e8e0706a90e1604883849c1f18cc1e44e0d80da099c0664e0b86da0f22700c187010a3802704c4ff0795381e004807a9c0b0c1c41f4e03876610ca6cbc2b31b2d380608282b31b9d37fe01b80989bf70e6c03083131bf537f60308dfb86d60d5a6c8cd91015d16562ca80ae9bf3154417f4df7815e162c34a857300f537d6030814d027137ce25983769be3374431b4def8b1602ba6f6c36b079136366c681f28d031a6434085209bd301846f445ed9ba217b26f5c0d900fb018403e4de9807601da6f3c14d01b2094c6cb4dbb80c236926cbc0611b7619342e981f10026001c6cb4dbb80c215ec2d18dba9b5f36bc0fa46038cda180a6cdc0af1b3606ca6cfc019015e367c2ae4de58216378e03581a10281185e34286168c47182431145cb8b9602ba2c6c58d015d355605783cf1aaa162a6f0c26b0a1d08d604382349bbf18ec30485889bbb1a2c30645638c9a158a321c6990c851a2e346868a8b27164c0574ddb82920aaa6eccd7f0551375e1ea85129bab039c6d44679876a0332025c0e5009502ee05a80bb0cf1374e0578d9f0bb1175e34a85d68b9f1a142e74dd18d0a15da6e3c0651b8d373e03180af1b6204f26e6c31b072d372e0418245013137266bf854a9b8f00e403b45818d2e16022f4c5e9051536fe34b85d89b5f36bc2e74dab80ca36fa46ec17d02d602bc04b85cb8b161a542bf404b8116012c04f456789a223722b2c623015e159c2ca455b8b96174c2ad85650ae618846d54dc58b1e02ba6d5cdab00f5370e342861c9b830ee42194dbf837a07ca6dec31307fa0d6a6ddc077000a04da6dcc095051216042f5c6970bd536de0488db5875e03326d9cdb1015d36b66d680ae8b3f1a142cf4db18b3e36be342858e9b5b16446b081368be315942f84dab80120d5a19cc33908d936a604586788b371a542cd4da780c600ec06c814d1b4b01dc6c4c0af1b1215ca2dac66d0b69364e6c985ca9b47061409b4da18d2a172a2d8c6970b61186634a86189b3f1a5c2c64d9d8b7a06ba6c8cd910b25366e6c485bc9b33042c09f45a18b4219b42e84d97826e01dc6cac59b1b271a542b94d5d812235726c8c1f11b1f15942e946658d3219926c6c5d3015e15942c94d8b837a07c22f4c0af0bd2362634a858a8cf3014c04f456b8ad619e26c3c33d08d9352e1e1838e8bff14c46a5456f8ade17fa34dc5311b0615c62b8869a9b0b14cc2a44d838a62155a6c0c54d055635fe34485f38d3217ca2b4c68b0ad2183418445718ae21a1c2a64d7d8a7e0d3c2004d7b823a0aaa6bcc5310a9935de29e85568bf71a742fd45f58bea0c2c2b4860c9aeb0a5c15545ab826a0ae22b6c56d0b5518f634e863c9ae71a342fa4d71805e00c422e4287850e06b41864d6f84da08f26b6c33d071d35ae1c0838e9ad314f417b82b69acf043c0944d6581220edc19083849ac7172c34a85e886bb01bc1ae4d618cda16820e4c489092614ba0e3c1c7039214ba6afc06f076e0d726aec3b90709356e1e080cc9ab30e6c1e64d5781da01fe034807e9aab1a54319435f80de0c641af4d5380d203c403f4d5187620d726a7c54b08c6353634486538d32194a6a5c54b0aaa1a1c6a4c69d0d35351e29a854c9a8b14dc2a64d4387ce0fa401a4d418a9a14641544d3f8506141269ec283048d) (ReplayFast.packedGroup 6 0x15cc30c83549a370dac68d41ef9bd215cc0f786289cef0c3c73b45ed8bda0a2a7a2c2f105b53d0679f8f41146a01ac0348f438292293a7a0c06b1e7e01a45374f3f9e7e05340a78b669e7f2e040a58bdc9e7b07dc2d0813c9e77052c0a68b889e7301ac0348a5714f6052451f46a5861218443524f378be60aaa79ac14d029e2db2603c06f00d601a46038abf029a31ea360c6c10d6a0d3c35c4f338af2187c1b58355001201e209dcd9502753cc6129869c8ab7156c0f94f2f83320502796c1b91e5709840f94e29879238a431b4f2987360dcc19986170c593c9e1df83649e4b02e405b84fa9e47103c0af4df9831e098c6fc4f21830a041409e4f1f865214ba78ec25903ed3a6e74d854e9e370dc425a4f1980d6050401480cc9e2f1a2432984609e2b11042304f1387020e523a4cd730c9e1d24155475389a211043a984b49e231104328865b09693c3e267844709693c3617b830a9c9302440478e489e17345c56383691a3d3c2654b8cc906d2332a259ccbf199a12cc66a46d78882118c36b86589b27364c03d4f078c7a100a782c2451685106e048808d08353c0e1898d9e9e03118c77fc6570bed3bf614b8125055513961d384e50c96164a77dc09101160f541c945ab8882118a2a1c5430b553be6048808d1cd53bde243852e8a37145c28d8400839f07340e7852e9deb01940dc85589de70e9c189847d06b53bc6082861c9ddf02241d286289ddb097c0c78dc49dd7035406f8a1a9dd314e42aa4ee781e63b960ca80cc9dc703cc0cb80cc9dc30efc1b14d418d16350276fc04f00fd3b7626a89da9db711046a74ed99a9a152a76bc5030ad61a3a76ace9b1a8939d673a83549da703d40738afe9da308fc11a4ecd832a3b32767c40f06e53b3605b83049d970c641c84ec99bde160a763c08f04de0332762c0fd020a2ba2761c55d0ae91876031861c9d8309040de82349d7f017401a4eb988aa3ac62a2852e8bb302e405b84f68513094414485d9046908de12881bb047e08da757c1990226051a756c3bd06c51d661db87589b6705fc6d9813a8edb10fc231476989a21552124c2490ed11d6619083648ea7118432786668daf17e415442498eda09243448d7884931b5c3ac86651d620924757875284930924321876d0a620f546b583811d5a0cfc20b83930846027c2a480e90d0e144c6a48eb88e93147423042498dae1d64321865304921db404280891d5a0fd419684610e9210f428d8eb70ea63af61c084cb098a105c138842f09f13ab63b6808501120f741f28ead0ea53ade21284108daf092436b841f1d6d3aee1f283f48ecf14c42268381082e1d9c2624eb9899a154a75bc7531d6b0f9419e83f48ecf133438fc4230aa50ae614b82f705711bbe1c0841c84931db4298854d0dae3abc3a983e5023a02140448083010e1a2434385bb0bc219946a481790dde092c12481d30e3e0e043b38e9109761d6421e8eb3867a11ca38fceaf0ea61db429884170846155c183871e9d633a443b34eaf883e1b5a756c411084a1d2225cc4d109713aae22684c49d530e0420b4ea39d460aaa753c32d08c13a96228844f00693a8e28c854c9d430f9420b4e9f8112021c25c4e9d8a9a3a6e6ee830a9d330a0c1244e9787be104274ac5e704953a4e0e2823c9d2302240438e889d1f1524746c68b0ccd3a2e345854c9d13110425d4e8780ca18846e18d8f1d0b371400781f29d07022c07380cc9d030c641ae4dcd9b9a0e1273fc3571c0e01ea73ec19701ea384a73dc453098939e612a83070b26181417e4e77807a0da41ab8e759c0e01e209fc113027d39ce0c582b3026d39c618c8e369cdf160404c45638ac607ca6c8c08500ca097c0c38d909cdb067c0a04e2388b6388a24bc497093214ba735c3e5083939a622e852e864b0c94191852e9ba7021c12d8dd29b27364c0f94e67856603f46c585a1026d39961d883649cc706e46f48e619b2607c272fc3bd06c939761cf86289cb701ac0cf80cc9cb311342364e1b80d6386a72bc04d00fd395606381b49ca700dc6dc4e5181a200dc03b4e4f8812057a726c269034638526adc1a31ab5392e27c84f71c93114c2654e47861e0d52275c4eb019919e60cf806b0cf139160a08e4380620d72720c1af012e16042df4e178782385a6adc2771ab538fe22684ca9c7b37c41e44e3b833e38e608581409c6f0ef41ae4db99b7201da00cc1391ac2006271ac41d086536763148d9c9c6700bc0f34dbd834636f2718c4cb089a116c0f34e2f855e0b72716c19f028938ae0e381e69c53374403d4e1f88d608ba70bc27709f1382e18783569b4f039c04f46419b4e18d2290c6410a4138066e8807c9bff374403b4dfd829a15de2bb80769beb170c0d74def8b32049a18fcd9500ed0c7618f831d0a5d379e0c486289b7b09dc1824d8d81aa01041228d8c9b7315d42c080969b63042c71342d98b9e07c2168c2d10a4e0b626d7c2af037a362c2e68da79b7e08e26c6c0831b71172e04185ca8d3b01946c6469980ca36ba2b2c3a30ac9156e033855a8d2f05fc6d3469581ba382a346c39f079d1a160448db08d07097c700467f874a36f233dc17f1c3d19c60378e168cdf05fc6fa466d82fe379a331c39d1bf9197e0418dfe80f7018403d407780c201da03cc06100f107c603281f08133020c04c4237810e08da0aec08502b9)) (q (ReplayFast.packedGroup 6 0x1bf603486fd04363dd452046fd87fa1bf43af8a308dfb01a454784750dd21bf40ec8744946328bc11080691eea28ca517c6e900d23dd4517824514291d36096806d00d2009400d8129146104b6037806d00d604b43a6836d16be332c5fb8cdf19c210e4631814d00da01bc10d875f04421abc6508b3f048a33125afc74d007a04b4083806f16be10e45b0818316c63dd45d54b6380de009400d8b6302522efa5b1cf7500de02cc00d809f15f601ac5b5814d174a03646fe8d9702d62ec41708b7296c301bc012801b02522e125afc74d06da04b40378f75177528ee159866c8e9b04b409d806f1eea2ed2355c6250d8a0fde347854e825b04ec037806b06d20dac1fb812d1ed61d34602412d87ee01d41b58369020e0ea409d806d00d628ec6098cd91a5e06341fe86ab043608840964a3b87ee0da409d806b08723dd45b4814d17050fde083813b06d20dac1fb86c387fa1ae21fdc2211a010fde1d4806d00d6304c5fa86a70d8a0f54361854f08721a3c3438be10ad603640c186c108ee1ae41fd83f702123cc42824a2d855e1a62096ccb51a0206e4096474d829a0ad621c8c78825b04b41a48f3082770fcc09d41c180d601a40c1818d148904ee0838b8107522d9c036805f056a28b41fe813b1e9a2f1c5cf8387071a10e45e18b0317160224068814d038236cc5bc82e1176504ee0838b8116ce0ad451683fd065a04ec1b786250d1e16b62a7874c82772d9c0838b81056a28b41fe818d075201b4110813b0b5a0e341c58b9d17522f040448313025916b6036805f15fe2bbc579838708722bf45758089029a2e1a09dc3a9145a063411083fd00da017c04180d10b5a0e1c21c821b16be2e5c5bf8b91147605346f481ef02752d7e0688037010601b402f8b5f029a2e1c03b8b8d0aea09147374b5f80da017c5be874f16f528ee02f8b7f174e2e440a6867f1c0e37a22d6c5ad175128b60358b6d071a10e45b88ae716be060c516822116c928b603580691456034401b8b7100da2d8c02f874f04362d82096c25301b6017c5c38dc500e6370c096835b002607b46e745ad81a200dc0368b9d00be1d3c5ca42b5867a2e041b58b6700d2290415a810700d628ac1fe818d00da28c41d485ad09fa0f1c257847704363a1c517835b0372004434e45ad80d2290415a806b1456063402f85ad145a03841e686331dde18a451d8083071628522d6c1a50d721d340ab85ad0d26153a5c0cb67020e01bc5c083f3177601bc0348a39177e2e940358b6b031a0e7c06e806d1736017c5dc8dc50b2a173c31d8c8b079a13f42578477043607cc0dc8b92991711ac5c981b91c5e07c2644c1b903e12e96036806f1736094c1108ba4977301bc041808915f60e2c5dc4bc589aa12025dec4d505ee3ba25c0c10707e601bc21c8b8500d201bc51c806b16d606341c3838d07aa2ee457d8089074a07045b9806900de28e406c806b16d601b45cd80c30166017c170829317622e941598e78838305340e04b67977a041c037806b07e62eac5b383fd178a10e45c04bc580d62d9c0348a35029a1ae25dec06f00d20fcc5dbca3517560dac5d641c181b207025c3c0db04a618a430e8573000a01da5bbc1bd0d3928fe12c8daa8e9f094c0dc82450e9d1d7e059801b013d1d3e2e58099069a160c2e781f28a3714dc6e48d74820f3dd4083447f99120dac64543179a5a10e464643158442340a083c10700de01a451c831517760db406e8a3700d201bc51c806b16d62ef421b8b85029a01b45cd86c50d4e017c19e86b90d7e14d42a486890d0e194c31e851b080211941f083e3007606e47618de8862b01bc08384351779041e083836906d601ac18a8435086e2e1c06c8f3500da2e740358b6d0d721a9c362834f07f20ffc1a585490d0e0424158826104be3dba18ac06b178a2dbc5db843917123cec1c3831516ee3d6c1f78416862b03641c68b01038305ac729410780d228fc034806d146201ac5158a35086e28b40bf8435147a28dc7a6839d06ce0384083834f07f20ffc0e082b50562020c0448a15071628ea15ac06900da28c4129822114650706034806d146206e40e08109145e1944343846b08ca15243af42b182fe1a72084c1c1037e1912083c06900da28c40358a2b00be1aac3a682b10e9e097c1598dc51b9e370c00a810702120d6c23f847b1eed0ac623e82611b8a370c1ad8015062e0c546e782b505623dde2a486450d0d1d3e2ff874e9eeb009400d81288c4f153c1b786270d2104b6129805f0b1a164c798855d1b1e11fc23d8107021207c4322812d0d0e152436248dd810a23727b9c3730c5617327b8c25f1b2d3dbe2ff86c6894717cc156449f8946148c24f4b9584362e527b6c17f18453dae68c8d1386d2344a764c1711d913da67b48c2902de2cba7b4c17102d22c927b3c51f0a3210027b2c06f00d62f8c0a58b849ec714c42a94f61870213126d9c2b304be36ca7afc1b91e613d7618983729de306147784f5b818200940b34f59818603041824f578442144a7aac5f305513d4e21f84609ea33d4450d816f14b53d460b8816914313b2676480969e9f344455f463f8ca618fa7a6c069148139fe00b80071cfd3d2e035806914b13d260348a7c946f01bc51b836b06da2ed251bc06f00d228e41b38a369e8301ac0348f40825b04c40968d9e9a230dac1b68d109e8f) (q (ReplayFast.packedGroup 6 0xd1c1fe8ce7197a3bd42b986310442342a2b1c439004e0cb42cb806906de1894347843715be0ff42d642d980da01a402f814b14d629e41c68221143629b401f8eeb05b10d2e034806d14d6094c04184351e7206341d483fd1b9e0abc2b842b5804e03141a582b50296158a363c419070915c67ac82b314e1158e0348ae1087229f21a5c0c502920ad6362859700de01b435c86c107fa0ffc24f84cd0a921a1c6a482b18aa61b1a061c5710aa5009e062802702921a9c070817f0b2e0dac0f5806d00d204240618a29153e0e2c56d82b5156e0ac40228213151d0ad60a4825306950ac62cb831300d20dac0368a9f018a05240bf80e10d4e03f40f58ab704262a3c77a85bd1575042601f8a2a81870314013814903d61b1435380e102fe165c1ce836b01fa017c35c834f068e0ffc1fc85490d0e1a4c308821b0186011408482b11dea2a942de825f061206ca158c06d00d22a52084c17f00da01a47af875f143d030e0368069150208840848a8504a60ac2013c2b50b2e07ac0628a2f06d601a47a48027008a030a013c06906d6286c1c58a7706263d241ce83c301fa35b4044806900da29ac1108a6d04a6038c2b184fd079a18d410d80268ac701a40368a6b00be12bc23b821b0ac629a215ac3c301260ad41c942d985b2030a15ac59706d60ad45178f48856b28bc062859703d60dac034806d14d6035c01f80930786017c21d822114da086c53482d9056a10547ad42d98372094c6e5874f0b0604c416c4a9584422a521a5c0e102fe03f402f834b157705cc0d74aa581c205fc1ce834b1b5a06cc15983088ac706e42b14a93882a059a061c21b14d1009e036806900be18ac2ae83750962009c06181bd03762a02061c06d00d22a4c0dc8a82804f030c013823c94eb05fc06f861c94330214041808700d21d7c50c82e514410d2e2e085bd0b3e18a41a58138949f01a41108a7c8cf718c42ba85810072026407e86310ae6166c73985750b0200e402f867b012e09040b78a4f043630b464382eb18d9293e62c8c5705d6308218ac17f01fa0c542cf85c1035e05c45ad8221169d0c7e06c838d063e0c5653983151a611d160bf80d901fa18c412985731ba2166c6d0866f069e0d2c742467b810619ea356c36906d600e407e806f00da017c23f8c6519361ab4598808301a2086c62d867b837219ec6f483471d851ab6356821b18b51ab60368c650072017c0dc838b04423264639808906263b0c318467b8372020c0688de90ae6166c6d08ef502720d2405581f2856b01a47a886ac83d707ac062811d145e3d020f5c06903d601ac52785970d860ad40f58069086e2b0a15ac1eb00d20ad45608597073a03140358a4f01fa01b454b80c30182017c53786a701c21d142cf8e730cf62aec530c2af06091d16034806b149e05fc0368a9700be17046e281af04be09640b48abb0e8a2a9215ac06900d607ac52785970d720ff421a8ac283d707ac06c80d10b2e0da45308a75071a0ad253ac439165929860f580d10b2e0dac059801b013e2d4a0f5c0c5007201dc2b9859b0b2e0dac062806b03d6298460480fd086e29cc6914a61887207ae53080c500d61a9c2b9859b0aea165c1b5803900da017c63f8c09199e19ec0bf80fd02720d1c1a581eb0ab929862bc85c3018a01ac21a8a6117ba302c0c181af02e21d7c5884a61818a1a9c2b9859b0b2e03f45308c8114e706341fe813894c3031407e85730b3615d401c859700da017c337867b02fe0d1c1fe834b0aba33440f5c1eb0c51025612280948b2f28bc2cb4a3985060c32513cd2b06da34da2cbc06f147231ec2cb8c7100de088464a4597818a01bc0358a3917c603f40368c63023a289c7b2863104a615cc2eb859b1ce632142cb875f165e3da41758ec118d1165e037806b17c603f408e8f6500da165c6314a418c62094c6c44a399472031403780b3003610ec5308a41013e3da2530ca27018a053c51c843b01b200e4037806b148201dc2bc85c3035e05fc0be8bce94833d6c3af8415072528f60bf80d91bf928e651c817f00d601bc0c18435183128e651380c5029e036401c8a391bfe170251cca27018a053c06c806f00da01ac0d781710ebe2cfc7b48b1505c20b945ac8e67168d289e0378069018a030c0598a2f14ea28e45698a2701be2acc1ea8292944f01a4037806b14a605245134a3980d201bc0358a53029203845134a3782e2034c04b4a338b3216ca517c0c1016606d2513c06900de01ac529817f01fa01b454d8a27035e17042df859f0b6239cc56482e102b6298a513c06f00d205c43af8a26945705c4720474d807e034c76446fd867a11b409dc52907e904b60378069020f29cc53c836714e90316096813b020e01bc03480c50dfa28cc034874d087229f4515822114d928ae034806b0e9a10e452283fd14fa086c3af8a2e8e9b3dd451546fd818a04b409d806f00d22afc55e8a6f06ce10e456040c58e9a04b409d810700de01a40c186fd157e2af41d48ac506ce0c3c56080c5146e1d7c5124a378b1201a402f808301a6010c2ca825f04b22aec552809702d61d161758a60818b01a40378abf00d6293c1fe83a9018a030c311835b08ee11f43a28ac68dfb04b403780690dfa28ce7ba8a388dfb041c09d812d0df928c61b38a54945701a451b8a3c8e8b141c27c46fd80d601a437e8f751455) (ReplayFast.packedGroup 6 0xfd25cdc34f0d812e5e0ec853117252a0654082ac972b0b2c1774b939af2353c344851d1ea92b7e6968d3506d22b7a451c8a31dfa1e6a374c96f1dfa1fc22fac125035217d221dc6e908752e362a284570a5d2dee0298b6381d2027a5b0c32d16c510ee1ea843b16c203245bd4b8b87ca0cf45c583f488df11440f1846e97170f5421d8dd5072d129e22584a708d91ba61f2841902c60de41ea843b036a02dc07985130dd214525c1c6890a9d2e062a28b7f83fa0b6a0fdc1fb08ae07425bdc0b9075e2de60da843a96e33c041564b6d81be3d7a5b5c3e500ba2da602c83f4943f287c11e45698ad2152a5b3c4cd04f6144a5b2c29d05dd2d8e76c8f14943f114450f4b61870a37340118da696bf136c29c855296b70a5c7bb4ad383fa2b4a5acc34f16b21532326c64d0d0d2d66347866109012d3e21f85331a9d150614b85410c892cfe22384db14512cce126817506192cc66f08514965f12b428a4b2d853a2c6e2a282d69633076454aca951a892c5e1ea843a962b0f54287428f85220a3a564cac912152c4e266851296230a5c1544b0b864e3c7a583c1d905592b6e22384db09692b4e2a285629593136c48245f585ee17d24c8c53513210ca6194845c957f12b42364abb875e0eec2894aab87da059420c4aa5853a3ae254fc3bb09f52a5614b8dd8948329042a64a819afe153a53ec385075e0e5a53dc1a914e1199e333864f1e2929e6086812894ef009c39e4713804e1c4a538c2f71da929b613d830c94d714f417b855494d30ca41c24a5b86520c6c2364a578a663a3c7874a5589aa17fa527c1990226059a526cdd90a9d17d62fa8d749497199c345854e94931994523c6750a01291629c84d50aa5290e26884db139d29062518688946f18441844a2b861a37742a54a29869e1202513c4d10185287e0e2847286970d2c4ea4a1b895211ba50cc4d10bfd285e0c880cc939b12b4237475f8d42154a3a7c4d501851bee01386fa8e8b009c36747439d1a12e2379c2710a211ba625584fa8db314c429b88fa8d8b037471446c3830e374a084c0d302111b0629c8bc48d7f037479946b986223ca2357c0651dd9159606e856487f70f0c1fd46ad8082372a355c1891e451a9e06b80968d1b09a4773468587be3ada33fc0e10d1919ee1d186848cd3019c33f42b587360ad232fc19d152518c6074812c8c4f00fc51b4625832605022e4c1131e5d171e17b8d768b5b034432f45718106021c36c86c90ae21b522cbccf319de0da4555444588fa11122bbc1d9049515c674881d91d2a19a22b1c29d05a5156e226846e89e7036c22244f19b2a01e223dc3bb04e2130427a44459cfe156a1ffc1bd1e390fee1b58a2686df0d2c4e984cf13b10d2e26a84d113990d260dc825f03e10c7e1f28418862f115c01a40c38a62030a16cc3191aa10ad6188837283d7123c79341cb839635ba0efc45906fe13120e1c1c30401070627880cb09e504b602b809e80a3014403f40c58a6610fc78b854a812b11f47954027804e07ac2cb80c5025a070421a843900d602540ef817d0302060c5e982e11819077e0358be70312063c5e482e117bd02561b48039086a10e4035806d00be0ad45f08bd917d22f9c1c6822107522c1c5ed808301a2094c2c686290b02171c2b9807704362f5c0dc8245012a04940ef42b586d210d403580d9029e0ad416c875f16250b66035806d00be0e341c38b1b16162c6458b8221075202245208b0e856b053c06c803902e215da0e0c06b00d2009c3af8a19142e01ac0348027025a165c0f58439086a295c0e083a9148a031401f80d302e22964034806b00da292402f8221149a094c2c68581012a086c523412d804e04b42cb806b00d229540f58f4b018a0884526806d1492086c52381b905b20114071839d00be1d7c50b82450de61abc15a86e8862b160c0f0c5c903c10b660358069010e021452582e514850ad6129834f068e14d479881f30a92173434386910aba18f42b6810302aa060c201412d8b2e009c03580c5023a0dac5178be51e6a0364013859700d60dac60e81eb0d8a04b41108c00825b1a9c013806b0b2e0dac0368bf9183a031401c81eb00be094c3188573043636845f781b91cc607cc29b834908f615242ac86890206040434040278b2e01bc013812d06d20dac15a831508fe10dc16c8316862b07ac2cb812d06d20dac01382b51a5e01b466c80c50296017c3a283fa856b10e4062812d02961a9c2cb83690072009c07e81eb00da017c21a82b501b20b6466d8745063e0c5216cc0c5025a052c3618596856b01b402f8c8d18c2323c0c683a907fa08845c38c6e85630d9c56f412d818a165c0f580270562047407e814907ea0f9415a8a2f02590ad60348439086a29ec52783fd14da1d0c7ad8a5b081e29dc1c48a1b1dd60d2a158c6c5004e165c062811d00de01b435c86c107fa0ffc1fa85490a4a14a434384a51a9213341584027818a0cb401382d902921b1431382d901b2031401c82b502921b14353832d01fa165c02f86b90d820d1c1ff85490d12194c03b84a90ae61afc2ac844508c10b660f582b5018a165c013856305b20cb42b886ab06dd15c6062859703d6009c15a856305b201b4356838d04421ae421a83fd18ce31d459980db0cf5158e0f582b5004e165c06284390436158c0a586a7007203f403684370d72)))) (q (q (ReplayFast.packedGroup 6 0x8fc1454f2985862bd2791c3b9064d3c7e15e8af48d3b357c57d437780ca165434e85d3002e0dda5bbc08716ed3c7621a8b009e033c3c7804f17802e0252787c0e304c20dac2224d2f87460e7457e8aff012234ba783c38715f13c16043808515e20bac5744f0384a61a740de82df15e13c0650a8d9384322bd2685c003001e364a320c48f160502ae0558af7030e062c5748d0b15cd02ae1dc80a10156385c29e84fd096213041e5864115e13536579825701c60dac2228aef1a9a3bfe1028af49a9b2bcc1b5839d01c62bb401d807b0afa18ec6a64ef7841e2bd277ac17b02893bc67578ae89ddb089457a4bed88fa0c3c1d5835a961f123477b49f390ea107c4f942319b0a193458741c3838608c2587c43f09092c265848243047e2c3a584cb0904822fb2775c32307e93b9e12a8d4a9beb06146fa449d89d2127200ac01506a93b8e0788e56959f0dac1b38ace9db313041c94ed7867a32f2725c0e305112e46121824117212dce72584c8950b0e8c6a54a8387463c0a511cf6916e528765418a85143a08fc5114a858482090c5424aa38122023c265466982d606ba30dc6690c361aaa541ca2115060914551413b867a04ec759442f86f210bc20b4ec9811e024471f41238536048c1554ec383d2089a760c4231d5106fe0dc81bf05513ae628e82a89c0f381c6964eb784a607ca758c39d07913a560c58c869d1f037435f4e8b828e00bc10044ef89de1442742c54505b5104e22984c6864f0c9c209838498f70b4c16b819f18f6050273fc1d907ed361e254844b1b0d2cc61e08b309cf30f041dc8e7a9ceb0a641554e6f80c2036c12880ae9b1b0c1c12a8d8c9ccf134425b4e65878213da729c3a11a9939062e685810d5904460868111083138ce1ea838e9c5313a473d444587561112709c0d100f537fe1d883629bfb147c2024b7395f62e140b58b7297632ec428243158082091418a86ac89ef09dc27b4df7805e04a209cc1050271378608781288b8b171431d83c89b3709546cd4dd9821604a26e9c03700f137361b884169b9706840a24b21810e021459045bf8b6216fa144c1bb047e0a226e4c14915e936d60d084329b6705140a180b5003e01fa6d6c0111b57005c34e4a1b8896286a6cbc3ad09cd36260318065057517b606d85ed00f5017602e81e69aff14cc26d8552893b114c24e4d7b8cc21a8a524ca49096935de02e86069adf11f468e44f384a613ca6a7c191011a03d46da4d4d81c638226a5c0611bed34d624a835e9a5f03c403481a31c2534b61d1831306a934ae07f817d02b9342e089865e9a0f11342634cef81b601ea5f3c11d1d752e261788cee96df01ac79c8be7171205345b74be78296053c5f343e381fa0f8c2014d0386d234ba680cbb10a0533ce761807a99df01bc036806b09431514250852b05b5336e0a48cda8d5b03543564ceb821618920f7c06503dd139604484e499cf018c6d64ce1830239e266dc17f190d1afe1b6803d00f119be0a686bf06d635843378015000a39d2662c1251b012cc61358ee2818f031c06484f6953f12b419e83d51662143c253846d071e113454f4cbd811602441ca4ca5811a024420e4ca18eb239941c742c1858214ba5e9c44b174b15140fe8ba48673113c19c434386862f4a64cc52b0a460b5264ac5b10ae912862a284a0991f3c942894a6f858e14ba51acf3f14de3d0c51a49ef869e27ba646c33d072d322e19d83e707e91a9e6758f051949181e04886068c13010c3534607863600d2271c4e30c12181a643c0fd0271321616b8e6d05a530b605a8c2c8a7b09dc27d42b98a7a0ae2640c3fd1de12ad655a8d0106d2341a63fc54518ea14ba63dc2d718f3045c2974c75853e0a8401a4a5994b20ff456b4b8780ca2e1a564cac9120d31ce1ef84251af931c621180c28bfb17f4350410f821e044429746c3837a1b0a5b8c1d916e1304e17b85fe98231a7c3298f1494a3304c528836b1821155e2a281fd0aad31be298853513d91b9e01386e698db237c0ec893a98d30c641b04c67888212d2526c22f1dbe08a22abc53b0aad0fde526851d07ed318e17b830898c30f0c2824a29899e28a262dcddf0799316647381d91289291e3298a4698af18ac31a4c2d817210ca22ac3d707a2033218bc455062d30861f38c0c8aaf18f46a483df084a100c2ab8c1d82563d121fbc3f708c530667838686972707645c944678c9e35cc15682a9023a147423383f497eb2fd41564c0d866e0fd2605cddf07913016309857e87ef195c1fb46678cce2fda600cc010a9d17a612b85e896b714dc5ad4c019a9a16aa5fcc0591c65119e196846697ef110425b456789b6159a5faceff0b551b5e0ec86d697df2f9418445a98be616a2585c3bb16160e125f2c56b0c1d2f8e1b88d4a97c313445d44bdf86e20cb41c74bdd89a229aa5edc2830a0508d60dd855f0bb608d2238c44b08e12f5e2258eb097a712b40f2847497930a0c2b442b7852e14dc15b4bc788fa3cc235ac0270d6925e629885370a6625e25e2c45103c611ca5e1c447099e12da5e0c2d10a8d2efe15182a5006929f653e839497770a0c1844bb984ca08f25dac4d11ec52ece2a281fd089612a424e4b9d87ba147c5ce46a58d4a15525d8ce8b0ced2eae268850097533b5c6bc4ba789aa14025d2c4a1093a0efe1df835c973f10942a94b9d9af6) (q (ReplayFast.packedGroup 6 0x2ba40c38085040209645778065074e02bc014802502f60e6406684e7160217bc2e8802f15fe3b4c70a8aeb15e60c1c14684fd085a2bec1d18afd09f211dc51f8af1098208f2273c3a915f610b624b8f26874f0094014817b019e36cc06683b515fd02960898ae9030e09645778201004a00a4017817b160a0e9c0678db3019a2bfc1d883b3075e2bec5808afd08fa154420780a50cd618bc6cb867b096208f457840a59b662bfc1d98b01075e2bf420780a50c8e10b21d3cb0509ce0e9a325cdab06b50e9e0898ae9010a08040c3825915de01941d385930c9600c45168b011b9611f41b08afa9b9715441008d97096237b2516c3a70062397c57d8dcb04b22bbc23e811315d20214100818714590e9e1d583a71ed62bea273cb0504b22bbc0328113006211dc6f68d4d096211dc5828ae9030e02141008593015e192c2da84e70aa22c0473c818701f605ec72784329bdb044c574818704b22bbc100802f047a2bc45bb80311a9b0e841d58aff1aa22bea12ccf2904b112467a58d4c84b305ec0a24201849e37b4582802f04b237d424882009beb09647a58af304aa3c7a6f6cf4d04b135565808b878d562bf2537c36b1ec91a0e0e582ee84b32bbc12c8af104be0b7c57b46718afa18ec34a45a1830635522c5c03d0d8913c613083fd08fa16821ffc3a107560e9c57f8afb15fa024433842a18542045c53742d9844a2c0a0cfcd8f07fd05ee7b2817b05b22bfc3418afb01920db40cace8115f105ee16c8aff02f60e6c57e86830d3905ee0ca8a1505b22bfc6d98b87033e3bdc577817b016a3b7c5768f5f1e65067e3418afb0192022457e832106b906560ca8aeb05b22bfc6d98ef715de067c0428003001a2ba40cc819b15ce2bdc0a684f11ce5067e0ca8aeb05b22bfc6d98b871dee2bbc0bd858b04be2bdc0cf819b1ede2b9c574807d0af205b46fa419585b22bfc6d98b871dee2bbc0bd8d530322065450a8ae915ee021412f858a9b6703747b24b8788ee1a0c57d82d901920d943ac8eca89f7130427d468385b22bfc3418ae703262bac070839d03322ba4042817b1dee2bbc032819f15ee097c3148633170e37b450a4b879dee2bbc03282d915fe1a0c573819315d603841ce819915d202140bd819f15ee097c6e285cf170e0abc6d94ec586ce391a341c2d915fe0e7477b8aef00ca05ec3418aeb01c23d541fe8b010346067457b8ae91d8a097c15980851b8a339c2e7814d142a2e1e77b8aef016a3b7c5c34f5b960608946e44f5585b22bfc3418aeb073a03843378f648d070b6457f839d1dee2bbc6a98191032e065450a8ae916022bdc06e83fd0d050b6616c8b029b470ea47aa8afa970f0d2457642d985b23bb450a42d99dee2bbc032817b1606368c57b81950336068c7b78aeb15d22c0406c8085170e2bec7aa8af504420b645798af904a600f46d24f55875a0e945828f5515f92e1e6d18af703362ba4042819515d603640d18b01033e2b9c7628f6f16063bdc577817b07520ff45398b871ac22bcc2bc8de91ef13d5619081ea9b47368c573819315d603640cc8ae9010a06845808ef715de097c581806502f6032457a8f5515f60ea405785c304422bcc1838f5a9b47368c0a68e6388722baa6d1cef715de0acc12f8b031eee368c57580d91476398c7ba4f79842e2bb27bbc5a31b1e3bdc57782b3160605ec7b8834901b63dd6576821715e53dbe0ca819f15d605345734f6b8eb22bf27b4c0db1ecb354c50a4da3832606445738da315d13c7e78f8af69eb705b40d84f59841e2bba7aace811dd60d727a8c3ab074e2bec6af8afc86b30ff41ac4ef79dee2c0a7a6c2571e793d2e1048af49e933d0c6dd4f4581ba352a0a3c19f028d3d0e01d8ef29e830e6c18883749e7b2c0c1058af29e43083457a41f784422bd2009c18b00c60acc7908dc51b9e173c00981f69e4300340078f3c9ac713fc071824f04e609bc5778af11e022bb451f8d631e5516860fb85a11e413cfe79d81b298f3045463c4f3b829a3642768c2511da13c1e1fe8d90892312445814d55873e355271ac4c11c690a2e27f828a9de72bd41028aec9b27364c5764bed9de62fb47838afc8a1311dc27c850916053ce603480ef01993bc621a8afe9ddf060412a86289dcf021c12d8dc49d7f3b4c758c39d07360e8457d8afd160a19043ac4e8b86423542704c31d1d7d354e7768b02827f06e4129839d00ce038c05c83c107762c0457e8089027e2bac0c186290c663ac41b3805115f104fe044839d00ce3cbc6a986211b86363c6e281f1031a06241578ae7027e2ba26a9cd5316050b2e797806715e6038c01d807b0ae636841658aef04a606e478781f1160a0abc1e083bb16022bf4777818d03123bc457342cb9e5e2bcc071803b00f615f431d85730c320e6470484771a9a2c141e083bb16022bf40448d2d07fa2b9c74585c905962ba457b81871dcd38261cc80e31bf62bf41dd8e0916093c660768ed3142a3cbc01d8f349b23051c5734d2f875234bc5804d5386260e8c69683571aa62c1423e821115dd354e79c8d9115ce064c6a94d9187fa10dc5804d5381da05042e481451e32007c57482af04d609dc13882751aa62bcc57b8af115de2bfc07181bd1b213ce606483c116020ff457381411aaf007c6ab4f3581ba01ea799caf3043e2bd2797c36b06ce28547128af89e57) (ReplayFast.packedGroup 6 0x5ec1d78b05078203340b28c2c875f0ebc7908a15081a124457d43b382fe11121d7c21f075d0e9e012802902f6033c6d980cd07662bfa10fc21f06b73bdc577421f8ba22bac1ad8af3081a2bec1d38b0508fa0294573820115ea17ac06c821e8bd706341fe83048ba30d6c57980f302f606d21d3c35b15e605ec24a83a715d603cc0da4495812a2ba40188494874f0d6c579826b074e0294573818d081a2bec1fe820101f618740a68dc9043f087c50a435b9ed20294573818d081a2bec1fe809515d20804018830508fa2c141ad8495810e02245788afd077613040b2838486b702945738201031a2bd42068afb07fa03ec7178dce860b3a1c6d6835a812b103457d80a515ce018c1008085030a3bdc577809515e60c147b48477092a2c041fe83a90b2a188c3254495892a2bdc014809515e61744012817b1ed217ac0668ef715de02942068afb15ce17bc1ce8d2f1da628545758a610cd917be014809515e61744012817b1ed217ac06680a515ce06140428063040203ec2c685b102be10246164495812a2bcc77b8aef014a2b9c1598494812b02545828ef715de02945738185010a103457d820101f60094014817b04d60e9c2f580cd1e7203cc07b8a1515d62bfc0a6839d1902339c58082af056636f457b45eb812a2c140528ae7030a02142068afb00c608041cc83bb07820ed42ca8afd16022bfc311831307fa29bc1aa4305814a2b9c77b8aef0bd60acc57b82af15e6174418245eb95e6174477b8aef081a2bec0528ae7004a00a40bd849515ee17ac1cc839d1a5e03347698a150cda2baa2f5caf3092a2bdc7b48095160a02945738185010a103457d820101f600940148dcf07fa2c046ad8e17086a10dc07c8eed0a2912562e88f691dee2bbc24a840d15f602945738025005205ec1cc839d019a2bfc0788ed3142a28ec57545d19ed202545828ef715de0294573840d15f609dc57b82b3092a13c61d4839d075f3bc458040959dee2bbc0528ae7030a103457d820108fa0eac04a83af15e63da42e882b30bd62bda1d7c095081a2bec77b8aef014a2b9c132826915e22bdc0de82b309e21744580828d9b663bc204ac40d15f63bdc577847d014a2b9c07d8025005205ec04a80cf1b66033457f83b3075e2c0430d8afc812b103457d83ab1dee2bbc23e80a515ce061404280630402164c2ca8d8f0c4617442f78af3051a025450a8017000e0d6c09a8da48bdf02945738ef715de2bd42068afb07560614100808500c6164c6c7847d04263cb457645d1881a2bec1d580a515ce061410080851dee2bbc23e8698892b103457d80a515ce02140c280fb0402373c1fe8b0100c63384222c43715d51036222840d15de1254581440d814a2b9c018840d031a38dc580440d814a2b9c20682b315ee080422284770ba217ac157830582f60c122f5c26904de2bcc5788f6916ed1746018839906b9139e0528ae7004a00a40bd8e4d01ee2bdc70682b315dd125e1758af0888b00c41b0440d80620d8472183bd160202945738399031a0ec457f8db304020edc57e808900c6164c6c78477160612540fa8aee86ef34d45814289851201ea1b2ccef0513001c0f84187856607c2052c0a5030e2c141388277022617aa0c3c0a5030e2bcc089826904ca17aa0c3c18715de02941398af704da2bc405b817b05120c1c0da8aea85133da41448ef2851b3da423e8f5f1b25061e0188d4d1ed2061c0898ae9010a080405280cb006205ec1ae8afb08fa1a641578144830f029406580b702262ba408b8115040200c40128029014206240be818716022bac57b8d5b1aa61a341398b05142a2bcc577836515f61114787836915fe2be41c3841d1b69029608b811500620a340528afb06cb0d940e48b0284b32bf423b8758814b0ddc5828029004a05ec14680cd019e029457b825915de044c574820108fa0eac24b8aeb02fa103224bc0cf1aa63b4c216cf2f088a28521bbc17b014a2bdc12c8aef022e0454100842d09620ddc29784bf060a36bc578437782f602941bb8af6885b0a340528af7022e045429e8b0f160510360428699055e38b21bbc2cf06090a361468db315fe354c50a80d91cc50a360528af7051a2bd415f8ef4851b0e6412c8aef00ca044c57480850402007c05785931b8a16d46c78dc3051a2c1420683b7075e2bec57f847d1e2e02e43318376881b044c574808504020e6412c8aef00ca02bc2da828d160a37146e180b901f6007c57e86ab16020ef41d98afb15fe11f46fd837780fe2852146c0fb081902960898ae901f6029414685b506ee10361e083bb1aa90dde14685b5014a0e9c0898ae9030e09645778085022e0454100802f02f6103423b849715f6139c578823d085a12c42608b0115fa0ea4207837689cf061c10080fb006206f45bb8a3f02be0e8c2e6840915fa36fc1c284b1047110b671a823c881b00a4012817b019a0a342da80a5074e044c574818704b22bbc07d8031085a17442068afd09ce393c6ae440d82262ba40c3828d0b6a03ec206815e8ba302941d3811315d209645778031022e00a4012817b019a10b414685b501f62c045c38ae90d8e139e03284b109821b0c578442d9e4e2bec1ce8aff07b213e2146c0a5074e044c574818704b22bbc0328085022e045410080af051a0e741cd8afb15fa125c3ac428d8062045408b80a50226))) (q (ReplayFast.packedGroup 6 0x2b9c06580cf1aa6285457b818b001e2bcc0798aeb029a029479e800f8196033c6a98a1500c202ac5738af70316003c6e285cf0c5215cc0ca80b9012a2be40098aef05663dc434c8365037a11dc039826706be2bea009cd53142a3d0c0ca80ab15ce2bdc0c58d53142a018406580cf001e18a42b9809515f2004c0bd8da51e762bac57a8205033e2bb204acd53142a00f40fa400f832a2bdc0558ae7019602cc00980870112000c0078af115fa025457681c51aee2be40fa85731b42061c77f8aee83eb032c0678d53142a004c0bd826900ee3b4c132409581122bf40ca80ab15ce2bdc065809515d63bdc57782b3069236842b98f190d3902566a98a1501562b9c0c580cb019e004c0bd814d060e37a404a8578832b06541ad419f819602e40cf4137826e36546f441bd8196033c6a98a1500c22bfc76980f715d63384579419f9e320ddc57d419581562b9c57b818b0196033c6a98a151ee20abc0558ae715ee062c06580cf0172354c50a814d15d63b4c0798af3032a2be47408afb06d6001c001800f1cc233ba0cac03d04d20db46a58573001e04fe6d081f08197032c57d81bd032a0ef409f8b00832b032c57d819f1dee2bbc0de80ab15ce062c57b817b030a2ba4046806f031a2c046ad8b05160607d457f84ff1d8e2bc41298f69032a15ec2f88f2b15ea086c576419583ea2bfc0658afb1aa62854134819483ef18dc1e441bd83ea2bfc0de80cb15f6067c77b8aef04a6354c50a8f6903ee2be401e836d1a96342c044825883ef032c57d831901962bec1ae81bd01962bec0cf8ef715de3da41db8afd01120d8423b81f71e062bda134c03d06da3cd20fbc1bd033e3bdc57782531ed2004c0bd826f0d3106f67a88b0501962bec3208ee082630abc009817b02623642065c0cb03ea2bfa065c345033e3bdc57782531aa628547b4817b1e1e032c1b5839d160a06f4578808f04e203340358ae703ee1aa4003c0610c5237146a5858f0ae6173c003807d026a07c20fbc18b03ee2bda0decef715de354c50a819f1e1e2c141a280cb002609a457b8277037a07dc5738e5b011a2ba40c48de3160107de0c282e115d106f677b8aef037a021c1ce8d53142a0dac0cf82531ed20184009817b0c5237142c785730b9e01f40f8813503ed09a677b8aef037a021c1ce8d53142a067c1298f6900c2004c0bd82691b8a173c0f8826f856607da134c01302f6062c0fb419f833e2bca133c36b1e69099679d8aea843f0e741b38e0a81972bec577821f15da032c5828f0f1ec9087e12980671b660e64009817b1e022c141dd83c115fa2c04044831314de04fc2c986291b8a363c2b98dc316060d5478382af05120eba09fc18d01562b9a065c25304f60eec57e83c1160229bc0448db30732032c0bd813f142a00ec1658d4b03062baa100c44d08e507de0a08ae683eb2bd45818f591606067c5798af5044a086c50a8aed04a610e457584351602368c0558ae714761a5c7828af6833f07dc58140ab802605ec0a040a59ee22bba04ac5c31e7d004e2068afb09e2025457480a515ce080407d8025005205ec10f8b0103ea004c0cf8b05092a0f0406680ab15fe3b4c70e80f115d62bcc50a814d14e902ae009821f1602067c5828495074e07d42068afb014a2b9c10080fb01562bac0bf866f0c3a3d6c50a40ab8026067c5828495043e2c041d381f504ce2bbc2068afb014a2b9c0318201004a00a46a98b311e5e2854579858f015618843118d8f0afa0d94098807c8157103457d826715de3cbc0148025033e2c1410f8b0116622bcc6a98a1509e611dc0528ae70402018c0fa8013074e12542c78d2d06aa2bf400b80aa833f004c10f8b01004a0254574819f15e6387457f840d15f6099c577847d074e07d40528ae704020c140bf8aeb1aa610b20cfc40d15f6099c577847d043e2c0400983a703ea02945738201004a00a4182817f15d6354c73e8a151e1e2bfa009c1f504ce2bbc2068afb014a2b9c100819f04e62c1423e801315ee09a41378af315e2358c51f8aff0baa188c5f6419f819607d41338aef043e2c042068afb014a2b9c07d80a11b663da457f8af309ce09ac132813d160a2bc42d1847d033d09ce0fa826715de0294573820101f609dc1388af715e2062c1598e1083eb087c580828d014a2b9c10f8b010766099c577840d15f6124457b81f504d209bc13b8af315e22c1404381bd178d07d613980a515ce07d409a849115ee103457d8063040237146e8827504ce2bbc04a8ae904022ddc24b4275869e01f47b241f589222bdc0528ae7043e2c0410080fb004a00a40fa8275160a12541e08435086e356c673844515d614246e482d901f112462068afb014a2b9c1338aef00c608041598275160a12546e28dd10b9e11141a78b0306920a241d78aec888b0804133869915dd0ebe10e8a1484eb07d41338aef081a2bec100847d0d3209ce10f8b01012a2ba4012802902f6022457e83b9082a30b406641f5843e2c0404a8ae902f6032c0fa808915fa09b620a843283eb099c57780a515ce018c1008dc50b9e07d458282711b162bc20fac40d15f6080423e81f484cf087c58083af04da2bc413a8b05010e08041338af31ed20294573806304e62bdc0c585950ba61114065817b0865111604a8ae9081a2bec20484150cf62bf21d7c21f1602025457480250052) (q (ReplayFast.packedGroup 6 0x6c0da874502522dbc0d48429084e3a6c0a88b8516fa055c17c800680d7009c38986b500da01ac16d82f1061606a4367440d94ee009c3938027081a28bc3a0440d8e52009c389806d00d61d042068c130e151ca601384ab0e72351c3438d49099a1d042688ad70e6a10942298f610e512b5e013871300da01ac34d85c70e170bc4385829d1d0928be036806f093e13340138713182617fc5c4870a85a3047409d40a1814201e2034c6fb145e29dc35a8ad7023a009c036806b00d2139c60387270a6a360414b870b05a22cb417887330e8211f42ff4ad780d601a451a86b4959f3d842948ea8950720c458c881e94eb0bb42974a6f87f62b846818d3687f70fec5678ad6835b06b451580db02ad101e211840689a7134c1e28500942f023450b4a47948e0f32530c08301122c9a52fc88110d2109442f4a5987360f24523cddf013128fe6a183f494772fa46078307180528b629783ed87da0fac01a44b78a961a243328d01047e12da1edc3db0a25288e3358c9500ed285655b84ff15c1284e52c8ae293c327840be818517b127867b68bca928702146f349419b0a3a345e1406580c601945fd435591721e4c44c888506aa202249fcb91001d0b0663a82c080ef00e406c814f00ed15ee04382511b8914262bd8508926f021c0418b4692630f5448fc515072603a4096c393025a0e3a489c3811cf5241e20f89288d871b0c40e488f861a28ac30585191e6d20a620f890e8fd723cc20f881a8f5f0c2c6ee8d788d8f1fac20f878a8d7f1afc41746c3883e240235fc41f12591aae185860b0c1a17cc3458ea2846314cc118426b84d61ffa34ecc3b184a30c45e6866d14bd18be12f825b197d051e08a814681eb05f431740a581ea0292279c53909e50d661d483588d33021c737468d87463d7207bc39d1d89025607b80948cf703446e9466f806e384a335c1691a5519a60418b208cc714d45ac464b853e2e32323c4b10875190618c8eea8387070c117462f81a619a209cc185027118860cd8ec68c3710546ae45ef84e2130474945eb9e9e34622e9c43b1d4117462668bb28b7304d414941ff83fe0742139c273128116a660c854884e7250c6bc82730d2618444148907061a06a43d74273920e09cc49f8283111d168e2e48e84825f04cc0978d9e814b0ed4052427384e62c5c1ea843b1c660e4c2cac0571b4d163e1f3826f181909ce1ea85950a1e25042c786890ca612b42558931126e10fc230832d1c660ee413945959282108c2ca42739282108c139850f0b2b13340618942864f0cf42534273923e0c9c19f8e71122610dc1f9827307262504211859484e70e2c13984151052288c1a784ab126d0c9e4a08423072e0e3c19383f500a616564a180c3099a2d8c289458f9af2250a2bdc57b1416136c507457b89a213545044509941a284c2678a1089e7111c26d848289e313445238f14898b132c262827109f10ebe1d78b0916190d5609a835489d708ec0e844e798be2fcc0a68a968937107c45d4497873a0f2a24ac1d90ca617cc75c84628923061c29486ee88bb018c0308154888b0dc4750442d9c46132a206c02714ee17fc3a043ff873a19ba1dbc17f035d0ece137845d1ae20084094417b889a061c1008f13038a01540bd4273877209ca1d7c09316122fac1228bfc874f024c12086a6864b0c941ae4399816e39521bbc3a51d9d0d96133839d1e8d0d7e0448a8286b704340b34355824a05442d48d74868b116c0c3430587ce2e9216cc4ed09d50b4e19f83f4859706a474d42938a9e05442b68690851b0f5428a42898a6214d44f0427597de140a139c31b070909be0188023025109ae43f8125128909966048bad02962b0212cc3e50a622d841fa41f5852e33120f7ce21055106f62678500833f13346834195806a116c11d81878702132a0bdc09f016e03ac6b5823c82630e3c1ca80f981d6027a065c52b0a460b4a056c2d10b922d92055c39f031e18a2052c2771dc900261cf80d7081e05742dc85b50ba616141b98009012d0256135850b052501f60708e5c8027015c303400f86b62bd4007825315e60884581400f8196003c75f800f1aa6004c06580f900fa2bf4278869c80fb0e9478e401380fa003c05680ab15ce032c06780b71aa628540bd80f701e60ffc57f8aeb160a0e7c009814d16022bbc6de8f7115ed01f600782af00fa2bbc75880ab15ce032c6a98a1515fe3b4c07b8aeb0cda2bca03ec4f115f6004c57f8df31605004e2788afb073e0e845808b0509363ab2007c01315de003c0558ae70196354c50a807d029a2bd457582bd1d9901f6052807d0ae6175c0558ae7030a2ba4007801315de3c1404a8af305d62bc477981bb1da10296007801315de3c1406580cf1aa63d2450a40139aa628540c38aed0372032c067800f002615cc6d081f10262175c0528af31da22bc40f980ab15ce3c1417581ef030a2ba2098c18715da06e400985731b4207c400780cb019e354c50a806102623c143144013830e2bb46a98a15007602ac57380cb019e02e403b814d15d63b4c134826700262be20c3caf504362c0a03ec0cb01562b9c0bf8aeb1da6063458080cf1aa6285435f807d15f23cbc7388afa814b003c782809581562b9c06580f315d605fc07b8aff019e02e46a98a1500c218a46d28573007a01f457c836b00273a0457d400f8156) (ReplayFast.packedGroup 6 0x1844343863d0d1e1984202878907aa0d3c3318485099a144c13d8291061204b415984070c8d20f642c874510411e264388815092a20aa0f9c84f0c7a17ec423878910ee21741a781f305ee21f23e0c8a10f8228a44bb44e5907a20cc0378838850306a4165830d14e2117417a82f3050208fc74484e517ed10162b58661099e01bc5ed880a87bb101408e83dd07e91e5e47a88f711e211043cb866282ab06a416582b302a9223e3cb84829107209c3a2886c8f2f0f5458946e192e225b44b7806f12cd06c607081b087ff03641ff42c987aa0e5a0a3c08514c104be164814680c7018c097435f80ce0d7a1b2c36b06c907d629b81f4874f09ec1d3457181be3bba03ec18300f900260c480088363060c0d8406f8a7e01ba090c0450bf60a5c6c4812088870cbc221846084bf361c451847704be12ac370854f0d1219942b882b70f7e259c41b8535198a147420045718e8a2a5428d85370a9e1a4c30886870ae204940b987cd14da0a32370c6d90a921a2433288a304be12ac37082b711e91b8645186d90a921a24332825f09560adc3d5882512060b2c17b8934856f1104200425f91460adc23b854f0d26184412f878503ae25c444f87bf129e28a441b41d78a9e1a4c308868f0ad61a2433286531cfe16ac78a8e9103ae229444b878f100a1b8444d81dd065e134c14382cb0352049444747858a9e1a4c30886890be61a1c29b851b16221d142b8812502e61fcc3e68a390f2d15c602285fb052e36243c288590ae204823a2c54f0d1217cc32984410e8a3c5212fc54f0d2618442a1825f11161eac41289331452240a12fc54f0d26184434486531e2a0cb412f811d1d762b8420f817312023c34496454391da23e444187a11452206a12fc54f0d26184457085431212097c48545438a861ed455287b08a87150c0d48aa515c728e444a4ae1903a20ac552882e8dd3153c34485f30dd1228e139854f0d1217cc6c386e9914639fc374886e9147228c409488f911e0a4c12a812e95af345468e83671a49143e139851b12a61f0c287883a88e312a423849ed9abe0e3a2f4cd331a760da4572455d9a6234e41b48ae28a870b2c0d482f70b7227b2224c7f7134e0b2c43a43e1906e107c4b542bb89a2340212fc5370a921a3c2b586890cca3b6c22084d117c217a473341f3826a37f42a14121824217ec09a8543057606e412f81f30b9a157422483e10c892a962688c129447103c5114a7782c6107251fc059006928be19e84748fa71f4c4e5497f8a621552182c305154a2f4a4adc33d1cb10fb61f68416917b07940f1803490ab2b6c2118dcc907f03241e08b7887b3042c0868a2e87a70f641e980cc88032c5420089308a1f06a45154401899a3c6a1a8c1a91a8e1a4c308830b05f60be4348856d0d0e18f434485f30a660494662812302ae06b45208e750a3e00ec6798d4b06a2109c20044e989d2143a3e4c3e50a5d1ebe35a872c8ac70c0418180cc85ab0a742b182d50d051cee21184448e6f0f9439b45ed84aa17b40ab473796d638aa16bc10b05ad1b465358b6718c517a67258500856f256c42a85371af21a1c3498d490bf6184445e82b70e761cdc4c0891510a20bdc53585c717260ae47868309075a06340d585e8856f35e434485f3056e20fc47e8efd0f910ade6bc86930c221a1c2fd8d490d1217cc17b8a6b0b8e2ef43d78309075a28fc0c18a951aea0adc0b986d116d922f64e388bd12fd215648c829710a9126e24d8808917b35e4349861118c60a0c45e4a3f947e22124adc96512b623bc5cb88988fa721344bf8a7b0fa5215629b88551232360409287dc947f0a0c6314a3d807628f2252c4a51cf528be34182da8fa3107c3e84a2d86e21072514c1a91471285e08d82d300692566418841f12b122ee2978b0b07de0e3a3d2c0b9019206d23a2c32d173a2d6a116cc0104e508a6116822901de01fa3a0cb4f12210c162948304800f001c51f473d800e285a39cc00714590fb600383ec8583001c16040a5800e0292310c0070c410a3e003828e885b001c2164317800e0c5a16cc00705b11cd60038db68027001c0094733800e3822396c00718fd1ca60038ea48e4f001c6a74713800e2cc2303c0070c0d115600384548e17001c63a46fb800e2efa373c0071d051b3e0038d5a819b001c0664035800e00d235ac0071a850b562e482d4894b357c25246a9883e2132270ce7f1175061e26f8525030d137e1c0844d09960b943774429866e0cfc0ca440d813a0e4a0c3c0071d9211340c3817a85c719d45ed4187830e0d0411d82e31459100e3d281d90fa50d5640f81d910990cce455879306aa06a44044195800e1bbc0b2819483b714bc0cfc0071c4504de51c8be517b504ce119819e820b036c09b40c198f20502059c36919b101be2238a2880db0c3c199406b86d2324a034c4cf17b5017e6d0857319dd00960828024804f00dc36240258812057200dc089010a2f42003c0270d6a1bec00381250d9d001e0348027081a1ccc16e873d0e2614cc2a686890be61bec3a082ab05360a5428f86910ada1ad40d68e7514821a4c30886870c7a1c9c0358523000e074c29980270d52017c211874f0186100c200873909be13840998351139a37142af872d03b61b9a003c713004e1034399873d0a6615343a086910ada1ad40d686a9018202cc037806d004a))))) (q (q (q (ReplayFast.packedGroup 6 0x1b0e03483d51df610a46bc86870d26352431e86110d861b4427488368da301a41ea8efb085212ac6bc86930c221a1c31e8d49106d1b0e6bc86930c221a1c6a483d5172e1fac36886c2906f20ec41b8898907720ec36888af116231cc456483b913a2284639889a88530f942148d6a907312ac27448378da222aa419ce7f115120c66bc86871a921cb473f88a5148a22823eac7f91cfe1f5444e47f991e61f561f287d39ec23aa42668c708e5b23e447988f7148a0f9476044578546115a275c4530e59136654a829718260ae463182f70b8e35a426c818d16da3b5222bc45b09d507fe22b81fe8f8b1f2445d47c39842285a2d0c0b9107d0f6607085a0854b0a941ec43ed8c0e0fb214fc0d714b107e60fc84ea83ff0a7c0ff473981ae291a262c3811ec2131432783b5025916a629a85a88e531ca439c451587a614523e0c7591e4e1322252c4530949071e0e38e6880ab3ad402a47bf98ba2fc40a68a8e8a87042c642436f956a150c1b747bb93de277a08fcd1d1a2a047c56b4341868211ca3dcc021013d1ede53e805301f2027c1c780b914d1099e01d82668f4f24fc5c7447f852211fa3cbc09f01d211fa3c3c43d1d4d10b63c38aa2870700d41c1842c837b06f45f18a568f1f10fc241478989aa2f6a3c3c52919491e161ea8f5716290d4e1a98d4a88ff3c941ed41078eb23ab4750406b820e11fc1b6806a8e8b06a409b470f8846133456743af875e052c50e46e9883e21ca370c4d1026d1b5e3fe87ff09a22002326c64d07e91a0e6488c9706d229fa340c7fb09aa2002327c0b7017213e2326c52915461ad2323c64f0a3a118a2f5c1c105a2349a2dcc3691971150e1b6836b19fd15061c7875914dd144e6af8ee11d550f762898a96869729441ee8a3114a50b461a582d08a27332c1b58cce85632b341588ad4880f32b41b58cae816702cc203450f89260c92272ca8b151a0d9c5444407880e2a7225bcf110b55101e54c8367153502ce059836d06d6335a059c0b319bd100e01c8037001d0dbe558836715650d2e1b7834a836703640d943dd86da0da460b435f942a2b92199c5eb0666344c56043518372390475b434d8a762cfa1a5ca4313b90cce688836715790bd6048839085e7346c69142d186962762159c28f165d03ae326854a80ab04ec19e8c8b14fa015404f80b901d60e146b642818ca6199478a8bdf18cd097e29884d1096d08d6210861306e507b65f38a8083af3a446338e8904ba08d20e1c0e11b390556483882a8243357421d411f9dc60da4562406984be25e42a4868f0cc21a242f982dd00d2047c0908155129623b43db889712a225340928e7f00de0ab44a7895503a606b619e8159895a11d20aac25f00d225e42a4868f0cc20b7408f815511de255c3dc870d12ba1c241a8896482ab097c03489790a921a3c33082dd023e04840aa8a9f05ba05643df878f1cfe1e820acc9790a921a2434986110d2215b434786610be606a4165830d04f609543cb8123024a331415681ad02ae054428e81d300e2062c11381e902b212141a7834d0e1e373a0acc8a11cfe25b20aac25f12f21524347866105ba01a408f868902421a4c30885f30a861f042238155067a2e743408295053205643dd806f0f89056622f89790a921a4c30886910ada1a242f985bb03520b2c092830d05e20ab40ab827b062a074c0388179044e0564341415592f21524347866103ae1b82090c2dd12f21524348856d0d1e198434485f304e625d43e1895312d2257c0928cc503520d3c156850f02ae147424281d304f601c4761411f92f2201440d8833107220ec41884e51cfe0d3c2238837090a12042568d6f06720d82034c25f12f21524347866105a2047c03481f311fa2a7c47f890500de2422034c11f04be25e42a4812105a205541998a9f0d1e15ac0e187d500d21f620e1c6930c221a242f98efd035228e448a4155823e048412f897905a22a7c2a486930c221a3c33081550386111c2a087b100de1e9a0e1c7ad0ff21e6428d816d82e628e20aac5490d261844343863d0d1e198434485f31dfa06a419e815502da28e4490834f026a0f742dc416d910e01bc4484155927228e4446411f8242097c4bc82d1023e05b40aa88fc82db07d43a287cc82ab240c47f890508822b245ac411f84be25e42a4868902420b44329811f0fa60ccc2d58e7f080629ec48c411f8242097c4bc85490d1217cc16886930c221a442b686871a921994329828102da0f54368811f0f6a1d143fb411f888e152434486930c221a442b6868f0cc219940d482cb061a0bd4179827b111e144c0f681550566133406d807302a212d4240811f06bd05b616e89790a921a4c30884af038605cc0ba816d175e2d54625840580a629e20e1c30d190609ec1cc87a50872070c1b18e2515ad0a0620284fd05021eb43a287ee85033bf4446892f050216aa202c785111a24e451487ac85a309cc37481f3952a146c0e982d08243097c4bc85490d0e07cc090881d100e2a5428d82970dae074c08e813b10850486203825f12f2152434381f30242111c202881f0a830cf42a04405880e097c4bc85490d0e07cc09084470d1e101419e8541153e20aa2a0c6890be61a1c5ce854082430924413885b0f0e2a54090851a880f097c4bc85490d0e07cc44184070fa62a0c1994407907a111c2a486890d26) (ReplayFast.packedGroup 6 0x334c04c883f013202e466a848d1d023322246c797199e0e84067836d152e03bc0728cc3167a13fc62d848c81331e5c66780cf07ba332c07780e501da019c1ce836719862cf462f8cc919a6020c24685810132335412b858d02fa05fc23dcc33046f17245f9409981de330c0338797199e0e740768c5f01ca2cf4041848d0afe15c466385890c76184c067809919a208dc666831306ea12c473284fd1ab108de0778cc301da317c0728b3d010615c4663831b0b9632fc11b847a813303bc66180e5167a1e5c66780ed18be12342c4863b073a033c0c183cd09fa02622e5c4c105ce3c8c5878f24846f01042eb80830f2e333c05c8251046e237403e84b11866334420a8384891b1ab423dc21d193d02663cb8ccf073a019c2e58ccd01ca2cf404180ed18be03bc66180cf043a327c020824508f615fc04c447b8f2e033c2b88629198e094465f84c108f60b9c24684870f89172e0728b3d010603b462f80ef19861e5c667839d00ce033c05c80b70626087464f80410d5a09142bf85cb0c2615c41288375198e32fc25884f505ce0fbc587483b82d630cc0868a928ff70bac61947eb89ce053c6f28b988f7f19ec273876b829e1daa3d3c09904821e961758cbe8f2f02d405b80b108a91e3e273876b9c722e623a2c43519a11cf61f98b988e73317c54b84e7029e36645cc4515851e14521ccc8551afd046e3d283990e7a386c08d44df8156383a233c879083e27d41f2846707aa1ce419e84df072e3aec02987968e7321e4233893b07aa1ce420f89f50ed627f42148c6d17ea2822233c879083e27d41f288df1352282c141893b0e8a27f463684670bc618345994745941621e420f89f511be26a426285090e8a1fea39cc8790ff6049449d438382ca0e0a2adc53b09a22e7a238c20108e20702288c39f0e710b0e1888377180a025a106c511127a14cc102854b0d2618444858209041a083c16e87b5057a0b0c3df855b051a251a2adcae3121514462988209041a081410781e90a961a3c33087a7057a0b0c3f584f304e6156c41d89030f1e133426a8511121120ee298854b0d1e198427982730ab620ec3d5878f099a135428887b0907714c42a5868f0cc213cc13987bf10761e3c26a80c5065a0a340aa87d587023c4c3ea8eba907714c42a586930c22156c4458a39051a24ca3f5c9050f5a1efc48285310a961a4c308888d14720a3449c47bf834a20ec0d487bf147628f456547a780d2156c3d384d9125d1e9e034855b0a62152c3438d490f4e136448188f514d6133428847a789b2240c47a8bbd12650ebe1d787eb0f4d22460108df68aa312c41ba44e384c60eb46fc855109c5221e0de827290a3113475947d990a2245444389c7067a276c20f89c102f60f9475d89d510fa31bc08e854b1b02146c3ec868f0d0e147414a89610cc235245eb89cf13ba0b444c08b5f090206a41fe8292910f276c73f88c291073b744e8487d921a25f44de887d136a221c26a84db137226dc44189b3111f12b44ad4887910e26e44dd8d790d1e15ac5ed88b8910f220c54f89b29107220c45c42e3892a0b8a43ec8b9121a21f44d98883937a2e5c4dd487d860a24344ab829710fa1a242f982a903a6286a43ec9bb1af226f21b5ca21168e0dac5a548778a9635e429989d28807100c03c485d8df60bba1d5c47d07563cc242cc253191108b61fb822c909f07140f348478d2a315c15a483f891e3b8234ac39b0d29125e1b38496802b166c30c83fd07520054539483d807a01e474780d918c920ee51d8307029a2ada41bcb51144a0dac5a942d784de04a438582d685e70bcc5614833853a17245ca47d580a604c227cc3b509f1149629287d49063332c1d48cd0903b326c64e84ff18ed09de13b851085632b7c158836b06da34a240dc9ed06dd2056406880b084a2062396cc2d0e59201e10e8472900b1d646ff8c69071d131622684c48a931524347856b037911be256846f06860ce401a48038a762d7c6bd8b3e860b12a418247f9889a3d8202ec1e700ba2da22a1c5450a851fae007893f048a2e82320c26f0c811f56294852d18f515562688c110aa912762a281fd09391eee46381d912311e466598cb506d613923c3c7bb1419150e2a18b1a8e5b370409646d98a6226420fcc29d03f11276255849c8da3079c0e28e308d731ae463341db8d6a076a361c1df098e08ec01a45fb98420f94169819489b31b0c03486d90a6e152c34485f30da239fc26c87eb1031136603486c30db21b4429b854b1cfe1a4c30886890be6146c26c8efd02e63c343c844d99cfe14dc2a586930c221a1c2fd8d4909b2201a368c5370a961a4c308872d0faa251c48588950a961a3c2b586890ca62f6c3688d3f099a0e041e18f610f0e0e3a3eac5370a961a4c30886871a921f5420f87f90b8e318c53584230506133456788888ff324041c083e51d421f4c2118453148a24123eac9090b8e29ac21184cd159e0552396c81d105e20ac631828310051b6636c8e7f11521b6473f872d0d8601a420f889d0faa0e041f2841708a6108c418472d9cfe201236cc6c300d21b6447d881b0a961a1c6a4841f0ff2114c39644d990321b2440a8bbd09b11c3e535870f0b8d198e21f86628d871b0c298853710661b62361c0691df60f5421486c30a961b443448819112a22a42f987eb9dfa1e7a368ce7f0d7d)) (q (ReplayFast.packedGroup 6 0x102420c8797199e004c668839f000a02d41748cc705da0a740c78cbf004a2cf407280e901ce2a5c6618c5f0d320c1c2e1873903650096002802505da32fc04382e9198e18bc0098cd1031e03cc54b80ed02ba317a079c797199e004c668839f013200dc7a240c1822a1892012c0c118be0094077cb3d00260a7c66840c1804a2cf43cb8ccf002633441cf80050132033c0c180c1198e04bc5f980ef199203cc21586490b3e336c39e40f38026334405c83fd1d02332a077cc0b0c1103060098cd103061e5c66781a5000a033c05a80c1035e06c41838cc301de139c08a81408183004c6688797199e0e7c04c80cf0b8900963cb8ccf002633441cf80050132039407480e7152e330c62f8061004a04bc663830703620ddc2de402581ce317c07280cf17e6139c1db85c11ba20f62009c00501321e5c067843718be07340098cc9004a2a5c060883d0af2170c0d780f3167a10dc62f8119186605a45cc80531ace001208cc013199202643cb8437004a030454b883d0ae6184c0028ccf016a04640b3865f091903ce0098cc901321e5c21b802501822a5c41e85730c26317c0028ccf016a05ac0798c33199a04640b384090569009621b8c5f000a039459e802502bb05c45cc804d1acd00960098cc90f2e333c0728b3d000a10dc62f81cd0c1215fc2d7815d025e0ba46168bf3004a30ca0aec0ef086e02641e74013886e317c0098a9701ca2cf40fb80ef000a02641e7812f17e605743c043cf9986317c7028cc683ef05c439e41cd830205fc663812f17e503ce0b880f2802710dc62f84f517e605fc03880c100c200143cb8ccf019e39c4665839d03ee03a466183cf1ba215ec65f81cd0a1e02240428ccd18660464009450f800a01c421b8c5f1ce2332c0fb80e91986018427a8bf302fe1e5c667839d019e03041e78dd10af632fc28782e7198d143e038843718be39c466581f701d2330c3cb8ccf073a030403085710ae60f6227ac005022a378a060c437000a14ac29380b50182139a246c409056a33321ecca97079f02646f5435985ce32fa0aec26701da057462f4267952e052c39e415d82921cf2079c83b1731002e1ad8c32800b0f3c1338b3d01e6332c00580ed18be1e5c667839d0132033c05a8c2d08120f2431a85b10c5616041ac868d0c4e00146668b99082a20ec6f28c3313c205721e7c267167a03cc6658a970f2e333c1ce8099019e38f433741f7967a2a5c3cb8ccf073a07da1acc0cf016a189c04b868d0919099e005809901ca039c54b8c5f04ce37ac3cb8ccf01e6332c1ce8099019e15cc2be863b0796186400580f301ca039c13383591992317c0748cc3152e1e5c6678ccb073a019c04c84fd09fe33541bb8cc71c2e11dc6fd838b19990dde18387150ae10d660738c5f01d2330c0728a970f2e333c665839d00ce026406780b9016e00f473b807908ee15cc2be8dd10c2618ec1ac84fd09fe335470b84f5198e12c40c08ee71e8232fc2608ccc86b31e5c667839d0132033c1e7426798be1fac54b40f38172002c669850f1d59002e668800b1996099c59e80f318be0a7e07685ca81e7020c0338797199e0e7c04c80cf053e03cc3cb8ccf073e0d6454b80ef198609541288cc7197e20fc31a862b0b020f64666831306ee1fea1ecc0b709821ab47498c9e86b31e5c667839f03ef026406781f700e2069404c80b50ac909a61f98cc881e733541348cc301de2a5c0798c5f00ce02643cb8ccf016a0f641ac867f0c6e15966e887be86b309a466180f318be03bc54b8797199e0e7c04c80cf09ae07dc04c80b51b8637441ac867b0ed62fca1eccc5f01061e5c667839f0132033c14fc07d1c1d09a604180670f2e333c1cf8099019e095c27f8e5307b218d43198c5f0b0202ac4a180ed198e30cc54b80370f4d099e0058ccb00ce334404c8797199e03a40738cc318be09a4666808904ce335412b84ff07b1099e0728a970f2e333c6688099053e099c664429f873e162a133cccd0112039c62f818301d2330c0728a9700ce1e5c667809904ce32fc1288565053e0f62133c057199a03a40728a970f2e333c2eb82671c3e213a133ca9704ce327a2ebc797199e0e7c04c80cf0ae615f430c863b1bf60f3c14fc47709fa193a134c2690afa18ec04c8797199e0e7c3e2426981ca2a5c3cb8269199d002e3cb8ccf19a20e7c00585d7199a0a7c59e80e5152e20fc31b8dd104d30e2c134429f99a21e5c667839f053e162431d883e853f334400585d7199a0c84058829f152e03bc0768cc318be095c1288cd5197e13046b286ad0c4e327c5cc8111038a28fa3c7cdd10cdd175e3cb8ccf073e026405a883f0c6e18d46e8862b0b02175c66180e901e603bc59e8c5f152e189c3c7867a8baf1e5c667825504a2331c65f88550bae332242ac2b5081e1fea2ebc0b91d0109a61348cc880171e5c6678cd1073e002c59e80e501ce20fc54b806118be1e5c667839f0132033c31985d71286139c2e48c32907f02643cb8ccf0f8b033c1e445d780c218dc3198dd100fa000c03c400b8f2e333c668839f0132002c62f80ed004e2a5a2e5ca97053f00dc3cb8ccf073e0264362400b81061e5c6678cd1073e026405b85cb0c2601f4030800100162a5c0778cc31abe333414f8375048a09042588c9f1d2632fa2e5c0990f2e333c0678e0e891b2e6441d8ccc8133) (q (ReplayFast.packedGroup 6 0x10d466780e1004e0f2454b86350b02189c069409b833a056c619406d877a0d7419180091ce20fd2027c09b167a01b462f8009173205c40278094813703240368c5f0712333c0048b99000a02c4619808502fa05a406a809b01a20244000824f019a068c66382630c5e335426087b9047903561ce8067038502c6068809b033a09b204dc389199e02c46648367073a01b462f80e100122e640028cd10136060c0d783c902d218dc6198dc3008203da068c389199e02c46648367073a01b462f80e100122e6400283b906f2334404d8183035e0f240b48633186600545278bf2813703242de809b000a02c466485c11ba23a3c54b8dc319a201b462f800901ee010400a8025804a2fca04dc0b119920d9c064406d81a22cf41c48ccf019200140588cc901aa2a5c747857d0c7615cc30c8dd101ba018410f806d17e6026c0c98c33010a03bc0c480a481df0e740588cc9012200046e2824f019a0eec66a84d7092d01b603680050162332406a8a971d1e15cc2cd8a73014901b60048b9901f603f403640d581a2034e0258b3c81a300245cc80d1186605bc21c809481a3020c0048b99000a026c5f980fd086e33440c680d30e4e093c6af8ccb10620ff430e80d101aa2a5c06bccc30446334a069c09b17e610dc6688009173203f40588cc9000a333c06080c99abe332a060c367073a29cc1fe85a50c46391a058c009173200141c58b3d1abe332c1c38ccf012a035c0b8816f18be30cc7128a9707ba100c2b9809b17e60054052c43719a1026e08986248133381c03c409581320254000805081332a5c0048b99199e035c01f80051b7102566678009173200fc0028cc90c12160c2cc812700122e6407e80ff08f501f60048b9902e200fc0028bf301fa37bc0048b990b06189a027c389009e2cf42c185850b02020c069859f0b8602546198e8b00f9025600280f480fb01f40ce84151c0501f6665806700122e64002800119a220c40c180410b1a321c1278bf303321cd203bc00900ee2e62027c00917320e24021c627167901061fe8236806f000404786cf19a200245cc8005014a0ed462f862101be060c6198169081e06bc2df866a804f3a3c6f88694801309a40008e57152e010459e803701a200140048ccf087210d462f8cd10306010c66683a50622009c619807d03660254027862c812b33341b9837508120d6c0cd8cc7060e330c04a82e5096501f600285c1009f3744728402782d60b0a004c0090002395c54b80270736357c66640439abe0022020c0011b5100260008e57152e332c0208ccf07ba0e7406e83c9001218da020c2690872317c21a8cd10306000472b8a9701b220c46658067000a0da401e80790ae615e46e880150b862fcc0d98e3b0d6e331c6e282f90fb9009e00286711d1d004e66a82571985002654b8e01000b00246678005001710e462f40098012001462f800b0096004c54b400b8012012c0058ccb000a317c0c98bf3032e33441fe83c307ba21f2009cdd51b4e2e6400f814b02822fca005c009009600240028c5f001637545cc400b952e002c664800518be052c5f981930b9230cc6af8e45199a0ef4668840f108d002e0028c5f07e62e640a58bf3032603040a2852518d207246694009801633240048bf304ce002c0138cc88013002c6648041004e2a5c00483c307ba001462f80131679009e0028e2518bd004e0c981410052004c0134009800a317c6758b99167a1724619816f0326050407d800b199239c46af8cd100123332020c00b1992001462f8e25001633241178a9700862cf40028c5f07e62e640a58bf30082332c1ce802680830c6406083ef0081010e1e1800518be00045268051152e0f7418c83ef07e62e640a58bf301820102005cb3d01ae0004005836706da332c54b8cd3043a01fc1118c9f0046330c12286ad03d6161c66a85f104ae0a2a005cb3d065a0f0c005804f05ea2a5c021800518be004c362404f80162a5c6618b3d0f1e160c31686370b5a1ab47298241193e335465f81c50bde09c411e8ccd09623d02020c1c906c1002e59e800b0046013c64f804119a501b63128bf28083010c1118cc30d5a160c2c486170c76394c66a81eb00da332a009c3a1073e33543898cd0800b00145f9814900262e62002c5c9000a2a5c0098025804a045c000805107e900965cc8001186605a476f804b193e2cf46698223198636347368cc68027001454b804d0017000403f4005834a01c40a784e71732042c002800b028605042a180c906c5002e0a78b9900e20fcc6648f09199600f406c800b0aea01ea005c61500d9001603881a5029e2e64273829d1b8d000605880b5000a149c0778c5f00022cf40728a970016053c39c8b9900a60b5a005c001167a039454b80e91986004c66880ef18be1e5c6678099019e00940058cbe804b01840c1839f0af637446f5400b80022cf40728a9700c203a4661801319a203bc62f81830f2e333c1cf80050a56149c29680cf14ea0b9c6198cc7010a0c1c6cd4001802633440778c5f0f2e333c1cf8099019e020c1e486350c6618e42c085c3001606c404b8001008200dc03e8c9f152e0854661827d0135002e0798b9901de317c01280b502d6002a079c797199e004c66880ef18be0e7c04c80cf007e05c4605809681df02d405b80b90dce03ba073c359198d009600980050a5a) (ReplayFast.packedGroup 6 0x9e41e94027971600840f184ad00520f9425683390042079465286fb08de059420e82ef06f2068c14782770a2900860108187139a12b40ac83430a5214ac2918451005232943948165155610741778379070e068c1594021804e008401bc381085a12441a284c90706058c27682d907a61032010c021126212ac01083d5005b0e4c1c78057013e03a46474021804e02441bc837d0876105401c802d00420a8c0fd885d006e068c1478dd6807310ec048852705de068c1478039006e375a016c43b06f202440168431007312ac28a828f09dd00b6194843b1e460df4048852f0df60b4c19f80530591009e013838106f200b421d8f2305be00e42558379070216446eb40398956072c0478bb9051e08840e781a1178100b6013838106f2023c21d8431051e0a32014c23d17721bca013c2e51cd500960c782fc8027251c6bc86890d0e05543328d4907ca004c499876704e60e64012401382aa0f94217858f06ba24546bc86871a921a24332865310561364221801304e608b41cc89390a8a009c14e87c8804f151412c811d1af21a243298f150f62245449086650e0a1c1c2958027062e0134014848b121206a41658c1d052500a6196804914de10d42ae8ea1063e109c1b885c918ce3a2450984dd037601d41b480631835009e295854502160444211869b05e22dfa009c15507ca004c22987d2802735e434381551a920f941c08ea11d7a1d9c211852b12661a6c26c82f1002500966c389388047107c3bf401980d20abc13987a30a6235e4344868f0d0e194c33286610ad6352400c87ab0b56110401187ad09b613cc7748b5f09022b6c1a483a90626102c7b9402384e61e346bc86890ca61e8c03486650d1e15ac3438d4900321eac2d5844104be1ec40348d790d1209cc3d186650d1e15ac3438d4900321eac22084ab080209ca00cc78d0d6200643d6854503fa286c5d9844b03c613345ed897f0f620bc42538ad3053a1ccc15082da803309cc5af8adb08460dc42058ea10f51005617880150f420bdc3d14015853a1ecc1f280138dde1f4c2e4852308a6326410682da801314cc0758482800b00cc01181e680030004002835d0646004c00483f4800b004c664800b152e00040278ccd000a0ec40138cce80270004669831918d20d742498489067e0fbc05f86fb0a5d002e005801318be013c712804b0721002e009800a8003004c62f8015001200043128029022e045408d40159996004c62f8bf3003200540278ccd199600942ce862b0d1a10240168cd1081e30cc0098c5f0322355c0b34037878214f2016c013086e317a012c04f199a332c5f98313074600540048b9901fa019c044800514e604e474a8cd11866331c669821d193e011401283750c5a157c0dd87a4804b000404686cf009e0bac259401597e6332c0278ccd00122e640028a970072009401680151a5900b60098c5f08720f72012cbf31996004c62f801987fa029200ac61f0c4635842be80a1190d004e0098095167a005466480570002027a00ac013012a2cf4667804f199a00140138018802700245cc80511992011c021804f199a00140098c3301fe05a42078015024d004e021818300122e640028109167a004c06c801980962a5a009c00500122e64021818302122cf400c8bf30096004c0048b9900a23324023804f199a010c1d28183084602240028a9700c237146e88a4f00f2105c78483eb1aa1006600980091732013c6668043074a060c0448005000203f43a6861d167a0ff46658d510046027a00aca330cd5004e0098a970032000400a8ccb1aa2008c03f40158086002402083fd0049004e038805100263c2466983b106c6123c2498cd5064a098c12e80e6802701440048cc90086004c6658c211aa1004e00280091732011c05180790ae6093c0278ccd074a39dc00a847717e600dc66180130a1613e2009ccd509ae334c00987d88033028c0048b9900a23324023804f199a001400c8bf300da2a5c0168ccb1e120262016c24f00020ec46a88363005a396c6698cc7091e098c66a406d80322fcc06b8037800209541288257198e32fc66a808f0cf10066054824f009e33340288cc9062200245cc804700860e940c18089000a03f466d80190b3a18ac0368a9700ee00dc6614077836e013c6668215193e06ec65f8551047900de0278ccd04aa094412b8cc7197e00dc66a406d9ac215e403b40138a1a141c009405180fa013c6668043074a060c04480091732001470c8a97007203640288c33033236ec0468001049e03341da8cd504c609743d28cc680a32a5c0048b99009e3334511804399a201b40218745012a034c1ee404399a200245cc80050162014454b803901b201e42ba858101160e34021408b800a00245cc8cd100a22a5c01c80d900f215f431d85730b5e01b46658ccf012a2cf40458bf302fe026c064408b99a202c404a8b3d00ae022c667887d00da332c0278ccd07460c4c00280091732014454b803901b201e42b9861906ae14fc2be863b00ce022400081a1019205f40e681811866331c0898eaf0d9e0b3c66a831d08f200d40db85590202040c29083e28193022c0278ccd07460c4c30c835700ce02240008629049e03341e08cd509ae0f2a04ac009173205c404a405180020144058407d871a01f459e40b19992013c666806d19960e8c0048b99000a)))) (q (q (ReplayFast.packedGroup 6 0x67a05ec0cd01020dec1c5820101b600bc01a810d013e02ec17780b70179036e06e809081a30a5c28e8091010204ec06880db0716001c01780dd89b21c4206dc089010e329c1538ba281a3020c0438b35054e003a017c091019a0204017845708b607fc36181e90492133400440a38d0e35242f980cd01020aac08e813b014614a41f486b50d86133402f80d5012213643888a6b0ec9028e2f982ab023a04ec04080d9019a021404483f501b608ec01a80dd0716034417287c305ba13ac1508c51097e028a068c0d5010a02246248da705d618c406840dd810a020c06e82e51645037604080cd047600d42f982ab023a036417287c3028e130c15082dc81b717cc155811d07ea1a1c06d80cd010602240438b4906f617cc06a82ab023a0fd404080d91d0206541c38669168603740cf803502ce07440cd819104122d1459583071681037604380830cd2293c5868937169617cc155816101ba2cac0da80ed06d628840a5807a81bb021c0418b430be6190c04280891bb603741fe8e970d790376041808707fe28841128b4c81b703340488081010a0224043838b071a30fc2658cf51b4e10f4229819f18d609243e081130a6633c40258bff0c8a2aa41fc83fe81b314b414a82ab023a308416986fa819b033404880d914963a4206cc0cd012209cc73f86f0819b024406c87751af21a242f080db019a1bc206dc0d9153e1d6a06cc0911496024403480d90492037406d8e9f0ba21d9206ec09100d203641248545010a022406e875d0ef2112c6bc86890c860a743e487550d0a1d2a06ec09101b2092406e85170a961a243218327010a02243b280050ea21a143a340dd8112021c25d40d98112021c22384ba8117022c58840d58dee035439186e30122020c0438e7f0e36036434485e10496074c50d82491282214439040db8122022404387431af10366048854b0a6a1c5a06ac0d50d99035e2a7809081ab001420f871881a71bfc20f86ca81231bd4048877b0e4a034c3bb80810112020c04382831d32177c2f3865b0cfa12e43b88c610851024604886dc81a7034c002875681a7107c36e40d19a1e31f41838cfa819b020c043876f1d321c82065cc55187211f462640bf88fa2c9205ec081019a0abc04280870cd230f437380e501d20afc15e869c8123107c3ab405b80b60652047c08f012202f405f8b728193002c48b40a9895e047c05440b18f2213941b685b8815312bc2f540a58c820d72051c785095d02862a284a4813729bc110833281332fe471340958b1e1eda046cc1515a20534648407d8b5609ca03dc0150fb601ec03687dd172e1e4a03dc07b0fae113403e808b83a63aca03ec45f0fb62a54005407b8fb61adc359807b0fb21f7403bcd7909a22f8434785ff018609542b580770a0101ee3c080050fa101e60ac847080bf116c0fc403d80262512013c41b07d9005e1da85a0801701b419e800180da2a7c036802300f2000422587d905a2070403e8475004e002c108820f158e345c65880db009201ec2ba8615066a0c3c1888d1f0eb23482005c06d0896005c01e8225001632c442c8e4100962d5a01eca9115a22a8442c80490b9a185419a830f06222b643ac8adc802f036c00b8cdd1946012403d85750c2a0cd4187831119c61d64672401784a6017c65b803d002e33ba02fc03b00be2162013c06d089610f40458221044a34146558ab90092140c33a86770cfa199434586550c2221dc39f89df1306275c23380270fb612d436082fb05f20a1c542408b99fa082c06582f1004e21dc2ff8693146e2612013c9df1306009c233407d889601e40e082d108d201f469382131a1901f60e082d10fb2349c10c820500fa21dc6998ae519d21a2401e8cef04a617cc2b981bf027d01f64c18283118900060368abf08e611b425482170436081c10e82d1038200045638cfd1a2e00f46778253002f15cc2ba8da10c2a07c400b833480f3113454f87d900f21cfc4ef898300fa2314141833d1cb211cc25482170436087409b827508ce2abc67b818105f221f4289803d01b20d4c67c407d899a2ecc441407990fa0cf429a854b0d1217cc2268bc508e6074c0f282ad023a1932011c06d004601c654f87d8804701b44b289630e1a1c24038802303a6286c4ae40239af21a3c2b584d50bfe1d3c01c8023174d01de071839f09bd01c619e81ed12b101b603680050d5226fa036c9c913961f64298854b0d0e3524347856b0e561cc4397884d083e26fc03389c509a21da45da8be100461402033c3e5085210d47544061887e135434f86a10d46194c32a856b1ea61b041b3850080af101c54340518a961a2434785e10ad6013e69e813317b5011e02381d90506093402781770559013e2f9860b02ea28e2023c1d90bc617946b9860f02da0ab2021c6ad02be05e201cc4d5175100de002812080470e7c12a80e309bd00661f284191d762dac53c40158f6a1e8c3d980190f1a005401187a8802b14c40028013002a2f22016c56300d100a620f8852804f14e43524021889e11ca002c021000a00dc0c38046800b008401380050ba600b41bc861b1e4600a42558043038e00e4023cb6b109d010e29387368053174c0168021004e001430d8379005200e439b40418ac62d92014c1c5005100b649880271df200842558217040e0f945b58a77083a213c170802d0a0e) (q (ReplayFast.packedGroup 6 0xa4011800b00da000c02740519e2a13445d5855b0d71000e73f849b1cfe23043728003000a1f62027c06d0f760fda005c0290046013c22f81f30015013e54f87d90df209cc00189188047008c027802900da023c028841f00ce01c202dc05b0fa901c6270890e80a3202473f881e809f008c036802909b200a4011806d0087010c03d40238052008c02880710a9e1a3c2b586890bc2022c42881d3009e23f2045c44d00023aca028c023055e117c00588848047223c22680290fb2022c0118537014e3acc0e98050814f00a42268eb303a6008c54a88848047117c011408b814e1a242f9845f0046113404588fc814f00a422f8d45004500a648b8853118a260c01487d9008e03244c189df0bea0042014c0050052270a015c1e506810076015801d03cd0256759813b067a0252051c8071cb1009e5558026813f09c455d84fa8047008c477408994d6171c1d682f7052e18442fc856f06120c2c5888d6901be060c0444087810e278c46584671cfe2472043c8cb08ce2a7c4f3854f0d2618443f0885b14522622004c4d5087e0abc2a780090e9e00e45a785ff0d1e2164330856b0b9e1b045d3839d01c6021a010c33b0041025e4d38a191341020e0fe85a280ef1afc73f89f2807f06041d080e1004b0bfc30280828003074c03b85e30cee013c0008233048e092c13f8285012e074c03b86a10db2152c34485f305520ab428e829902ee00fc012409783a601dc33b8501099a2ecc03b86770db2152c34485f3055a05dc4228ba71095009636c854b0d1e198404982af078613fc04b85830afe173c0f884831db22ecc4d5871d12fe0244061400183a601dc2f18677009e39fc1578d071c7e1334281850104fe0a141e180010db2152c34485f305520ab414c8025049605dc01f80970b06173c0f8809f08d633b41028cc0804b074c03b85e30cee013c68384cd0a0609fc012409f889a11b400581eb043a081c0594001855e0c8452d831b043608741998000804b12c40e980770d420abc36c854b0d121a3c2f986610552147414c82390bb617742e786031b16120c04f897f004a030a04fc305135501de6b98d408007000c03b409980060eaa031c00300c5024600180aa8113000c7af408780061aba042c003015d020e00185928103000c2af405980061a5a021c059008602040ee81d9093a21dc34986110d2215b427e88ab101204940d482cb0bda0c32040c45f00b212740218911110a031419680810faa243a040c41f06a9016602c8081123235e4344866504e6110425584008103016402181d90956231c6bc86890cca0adc460405990ee1a1c6a486890cca016448c827312222d7c56d842306e23a8443e8425121d016643b8689008607641ea87bb118222fc26d828080870fdc48c8d790d12010c44280591c52207c1c0882880b339fc3a040438ca601f42d584951181010619f86b4806707bc69e4031933a24b44fc87ed0512153434486910d2616ec2f9856d0c2221ac77e81a9024a048c5158151061629040c5825505fe18042d88581008500be35383a7048632a200dc87f10f6134444040118f9e1b1c00888008033319c39d85528023005400887f5000a1ffc3c580470f39004600c865d000a1ffc3ce828300220c2417b87c7053a0f9419e8bd70fc601ec3ea846700de1ff200cc0050ffe1e74141878b00220c2417b87c7053a0bc451c85e102ea0f9474c8bd70fc60cf411984670d0213140e0880500f63aec5b2834f080a2d72008c0050ffe183c2b5833d0faa1b5c5ed400d953e01646d882190436084c6c3833d001a00441cb8e59086e150404f82d10fb201ec2ec881d06be053460f4011843610d40068098801f10d41e883d7067a36a41ca800d040e11a46c380591dae163c6f08019025229f4086810b001e13040208546801f131c16f8bc0801b0cf423a846d1cb20ce400c87b6800702445c180d70006178406a8083010e1b7c74c8705000a034a001c0cd0106021c001800d067e0cf4368884f07162d3410d8b42801b17cc00181d3055a0474610808107ea3aec1f488bd0019000e0668003067e08040078381001b178404180870019003e19f85e10106021c1ca80531d76003600685770dd6107c364400d8ea2107c36a4003810217cc06c80cd000600cc01883e703be0dfc22c83370656076c24c8804800702042f980d501b21a3c33086430bc2194c06684b1010a022404180870146147428f8297005e08ec35a80030276001c1968195001a003c153846516722c74376875109820bac74c84111676138c59b400d81020334017823b000e021404482e507162dd41538c2e8007020406680d9005e08ec01a86b5052e0034053808501120474086810b055a1bbc05e8dd501f2027c0258b7b017602e40018c2b00362994622814d0209000e085810d019a004400180850982130c1c58eb3021e036c2a284330eb2092406880cb018202fc6298bd5189e299c1fe83648183146428e80c10909034606a8085058a0b346138c47060e3102060c00d010a032c5e58c3514ba30dc611814d018102fe23e8a6318522f3c3368c42817b0204066823b006a04340428083028e2c8c26084c305ba2ca43d7810f04920b143ac80bf163d00be14b851d019a020406880dd017a19a4086819f006a3acc01780da81bb033404080850112021c61f84cb021a) (ReplayFast.packedGroup 6 0x10bc759852300f228bc76b802d0051004e00f80130056000a009c01f0a9e1a1c6a4868f0ad61a2433285f3067a015408e83f100260ab40e98095008600ec1cc81bd11d100ee00f8055023a153c34485f300260ab40e9809508120aac14d8e751b0e1a442b685bb001222c43cc803b1021010e00f8055023a153c34485f300260ab40e9809508120aac14d8e750d2215b42dd80091166204c3cd803b8352055c0a8803b03c2010a009c01f067a361c2a7868f0ad6004c443888c805b0f5c21a802d063e0b541728163041e088413c845480570cf45e28d87100a1134100895b0056028c10d80490029007e014854f0d1e15ac004806910861b4c4078871003e0a0c5ed85310f12013c266804d10d901a6014854f0d1e198414e80030012107c0008083010201dc4d189a100d2269c04b806f144e0bc44cf842300f901de04180770052153c348856d0d1e198414e8003001201ec4ff89e5140a0d344fd854503fa1fcc09281a9059630740a840818052002420f800101060a7446a808111a5020e77c8066810300a42a7841f00021a1c6a4868f0cc2000c00488c911b214d40378a270ed2234421182f100fb020c18f407b9df200a42a786930c221a3c2b58009050634fc51c83c3035210a403d8763003d01ee0048be10fe101de014854f0d1e15ac00487030e022094481888b00260a0c69f801f083e2f841e18001085209ca03ac009089101963f787df18e61fda026c1fd014100fe14e852e803f0abc2a7868f0d2615ac3088bdb1a7e28e45dd8263007d005665e8006801313642a786871a921a24329829d002a01d41f28ef9085e0294033822d001215143e4843d08c20cb475d801f02522aac152842305e2360c3cf8819059622da00fcebb03fa3be414e801f00a6013474280831bc60c7a026c303060211541cb400983a613642a786890ca6000c002845f1df2019c221858f07ca1a3c2b58665053a12bc00481c11e2a0cb41988ebb015222441d987c9058a0b1c0328077006a013411583fb0bd209ec2b3850511d101de07d8165145a075a03ac01509b20a74001800109b2153c343863d1a92107c4058819102a0f7c6398d830b5201d4408401589b2153c34486530d0e0a7422f8495002a03142308f15087a09cc5518067000201dc20f88210aae209a00ac00309b2153c3448495002a1a4c308829d065a01ec3ea800504e608b4009844104be20bc514890a80f713642a78689092a1a1c31e8d4908be000403b841f10420f7c2128c731b0616a4413807585e204ac5c04073872e012c199405b8dd200044d2887300b606a43fa405b940e1d840028a0300b617ec50086e111ad016e46b8873140e00444d281a907ca09bc3b0800514061b8402d8a0080e3338c6848cbb06a22d72036c005000101a64c78069130e23fc73f88ac80d3210454f898d0a9e1a3c2b5841f00020cf40bd802913160c140de8086809f21c443a82bb10dd002646d88e111a600244724039940631642d54029809e00e4014804b1dbe03c4646406184de322a027c039005201a42c7833d1dae000c72c821b03ca078c6c38007194201260078332807300a442880688053136401c8029129d00e6014806912e6227c4b38d470d1e15ac01c897117b613541f084cd122625b201cc00507c100c60308a44804b134413940018002004400080250a9e1a2401884950f2900c60008014804b000400a80010f0600c454f828900021fa43e586bb0f2a0a0c2a581f3176234042b486930f7a0e841318611060a0c343f381ab034e00e401240318fca00060018049009e27c4000899b035200c409288cf03b20ab42fb85f30cae182c3b68a3908ce27dc028c58f09560f5458a893109d2005c1c2404f800201244cd81a90062049454f89f7009e074c15685f30c1628e4467404f8b1e0cf409d8eb304021eda024c001006204941448049009e06a452086ab145615340fa8cc504aa1a24343869105320a6c2dd863d0ada11740ab8151062a01cc03a818b02f2057c2d985b70b6a167c0408605010a04f41a382ff084e3d9a027c28913262a7c4cc8a4103a6286c759833d132a11342a489968093000401881250a9e1a2434886530b7617cc24a84a30ada048c73a81dd009206a4457404988ba055c0a8804308860202021c5830b6616b40bc818502bd00c64958289120215343498611000206a4515827b0062249454f892914722222018c91b1202222451c8929051a375c25584cd0cc6249a000c00110d20a242a68689104600c41828861092a2032000c85710d2218c01882af069e0a242a6868f0cc21a242f9882300022184331823104c206fc0f885610b9900060188823153e219c0378865089a3acc000880c8063208c01881f3106900c626c892512d6218428d81250fc900a6157802909b2210c48181f50f9900a615784d9005221d4021841f0061010e29b82af09b201a4014887511b2001450282830a962ec46808689078613342f0841f00620e0426483930466024c74c4029855e01a426c85370052152c34386931a920224412841f0e1e2492014c2f714aa14dc34d8e9d0846069458b82af09b221c401e81730a35008e26081ca801704d45ee85fd0571000e0148023001601b4034854f0d12194c001807d123209cc78a80490a9e1a2432986871a921a3c2b5866510fa014402187d88007))) (q (ReplayFast.packedGroup 5 0x20140088061001a001c239813b040210f400e84cf001e083c11082250f6e01e401a83c3086a11145244035867a11cc21e813b00060e5c6b6881b016202cc0298da706e2094c6ec868314920d2c04683c500b20d9c56c400f800601cc77180791e15001e19e8bc500063b5c0f2821b001e001a006c003067a11d437e800d023d00760268003006a012c02d8049003a010c0088041035228e4305860d0be619541398047024a17d420f80090556011400080d90a3a0f945eb8b9b00ed016e026841f00d90026004805a8073002401c401b8012006a008c009002101ee0048a5e80ef0024233407580121e1a037c00904d501ae004850880d3002436d406580121df202fc00913d50176004892280af00244d74055801221fa027c009102d0136004887a809700244d640498012283a022c00912f5010e0048772808300244f4403b8012239a01bc009116900d600488e2805f0024475402d801226c2015c009129100a600488a6804b0024424402380122202010c0091199007e0048892803b00245084017801220b200ac00910bd004e0048949004a00f2004c013002a06b400983d500420cfc0048393025a369c05a801e80130054014858f00263bec010833f0e1600743c28017000600242a786870c7a0e2c00280370002127402f84c1097a13b4032860700820a8416082ef021a05841478515044a0ebc20f880e804300542c78029002600743c283bf099a0f542a786871a920abc00184fd00120e5c719804b14de026c0588005006e12ac107836f013e000425880b304a621640dc85cd0baa36fc31d82390b2e038c1e6839f1ec6107c43a401d80260f54001801d1c66357c039401d802a00a4009833f004200740fe84ab0451008619f801307aa01fc05a80ed003f2c5c002872c803b0054014858f06c2004c77d833f0e16000c00483d50a9e1a1c31e84fd00ae0fcc1f78bb7000a01140008065003a017c01a801f0b2a10dc08d8393106e0bcc14883db044e008c419802f0a22099200fc013000a0f5458b8a3503421cb200ec01307aa11fc01b812c802b004c54f80290a9e1a1c6a4801d002a086c1038217003e07146eb80ad099a0bc44bf8074803f007400a821b0052004c1038a9f0a4a017200ec013153e007200ac02900260a3458a83d5123e0a4410982030bde0eec2b180ac8027007c6c3833d002607940988759178a0054001800d001f003c03940138006007c19e8d87002600a4157813b004228bc1008079194200ac6468073009636a404e8b7b1b4e376410780b306de0d2c03580b1016e033c11f866d02fe06e450f8aad01322a9a015c01f067a080404a813b07e2) (q (ReplayFast.packedGroup 4 0xe00e8441000e107c0008003001600ac02e80130a76007c007832d06620cbc75d811d0022005432885a70ce6118c2698bab0a0607541e3836d04fe018c0a940159a92196c00c400f888211843a9865106e2352438f8ea08017001c0088125001e00742208b71005e0084014800b006d003e00e84410006001c20f800107ca00343258011024a2dc42a2842f053a0c9401f845f0e6e07f400784d1004200dc29d81a900363aec00a8487018e13dc71c84a080370cb419f80270e92108c3af401583fa127c23b8ebb0a8608841128683087210dc6ea8ceb056201c41fe834a801f00bc023802c800f005c02a8003000e002400e8441002a01a4011801b001e0cbc018865108c6076402740318a76352432d855b0aa6319c2138234801f14ec220846109e2199c2aa8651078e096c6a4855b0aa60244210400d800601dc0078a9f000e0cf4402805500be004402b841f069e06a400084c51d7600340e08c9708723754646400f800601dc0048035003a0104002810700d60704007834f00ea017c010805d006207642118445096d0106000841f004601ec4018014806b002403b80350106000420f804f002a000420f8003087e10941ef801703b2118c31f8d7c806b0194011841f00ce0002007c4af1a75003626687f900d5001e19e8d8700ee) (ReplayFast.packedGroup 2 0x1800d1c9200146c3800900ce000420f8055002e009402781d905c6133420982331a7a00cc32385e2800b000c00683d51071000e0068003000a0142001c00d0006361c0044003800600f400386590bf201bc583803a800f000c00e845f0071))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22374 : (runProg 6 (evenMask 217) (s22374,get4 s22374 0) p22374).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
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
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h84 h93 h94 h102 h106 h108 h112 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u112 (R u108 (R u106 Z2269 106) 108) 112)
  have u100 := (R u112 (R u108 (R u106 Z2279 106) 108) 112)
  have u124 := (R u112 (R u108 (R u106 Z2280 106) 108) 112)
  have u76 := (R u112 (R u108 (R u106 Z2281 106) 108) 112)
  have u110 := (R u46 Z2348 46)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u96 := (R u126 (R u94 (R u93 Z1530 93) 94) 126)
  have u90 := (R u126 (R u94 (R u93 Z1533 93) 94) 126)
  have u86 := (R u126 (R u94 (R u93 Z1535 93) 94) 126)
  have u78 := (R u126 (R u94 (R u93 Z1536 93) 94) 126)
  have good : Claims4 f s22374 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4903 u76 76) u124 124) u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z969,(R Z5858 u124 124),Z969,Z969⟩,⟨(R Z2210 u44 44),Z7243,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3608⟩,⟨⟨Z194,(R (R (R Z5056 u78 78) u124 124) u127 127),Z194,Z194⟩,⟨Z1196,Z6793,Z1196,Z1196⟩,⟨(R Z2634 u52 52),(R Z7450 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3835⟩,⟨⟨(R u1 Z395 1),(R (R Z5344 u90 90) u96 96),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u93 Z1590 93),Z6898,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7707,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R Z4289 u90 90)⟩,⟨⟨(R u7 Z713 7),(R (R Z5595 u96 96) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u102 Z1905 102),(R Z7072 u28 28),(R u102 Z1905 102),(R u102 Z1905 102)⟩,Z3373,(R (R (R Z4739 u76 76) u78 78) u100 100)⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R (R Z4943 u78 78) u90 90) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1014 84),Z6719,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R (R u46 (R (R Z2370 u38 38) u42 42) 46) u48 48),Z7293,(R (R u46 (R (R Z2370 u38 38) u42 42) 46) u48 48),(R (R u46 (R (R Z2370 u38 38) u42 42) 46) u48 48)⟩,Z3649⟩,⟨⟨(R u7 Z304 7),(R Z5217 u86 86),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1277 121),Z6817,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2663,Z7494,Z2663,Z2663⟩,Z3883⟩,⟨⟨Z443,(R (R Z5387 u90 90) u107 107),Z443,Z443⟩,⟨(R u65 Z1698 65),Z6920,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7758 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4455 u96 96)⟩,⟨⟨(R u71 Z749 71),(R Z5639 u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u7 Z1987 7),Z7107,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3427,(R (R Z4784 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4982 u78 78) u96 96) u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1079,(R Z6746 u52 52),Z1079,Z1079⟩,⟨(R u57 Z2512 57),(R Z7343 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3722⟩,⟨⟨(R u71 Z327 71),(R (R Z5254 u86 86) u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1374,(R Z6843 u28 28),Z1374,Z1374⟩,⟨Z2761,(R Z7576 u52 52),Z2761,Z2761⟩,(R Z4030 u76 76)⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5413 u90 90) u124 124),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u102 Z1757 102),Z6971,(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R u57 Z3033 57),(R (R Z4510 u100 100) u127 127)⟩,⟨⟨(R u1 Z827 1),(R Z5684 u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u71 Z2023 71),Z7158,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3471,(R Z4808 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5030 u78 78),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1148 7),(R Z6769 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7415,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3789⟩,⟨⟨(R u7 Z343 7),(R Z5307 u86 86),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u94 (R u93 Z1476 93) 94),(R Z6876 u52 52),(R u94 (R u93 Z1476 93) 94),(R u94 (R u93 Z1476 93) 94)⟩,⟨Z2843,(R Z7616 u52 52),Z2843,Z2843⟩,(R Z4193 u86 86)⟩,⟨⟨(R u93 Z637 93),(R Z5451 u100 100),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R (R Z1815 u100 100) u107 107),Z7039,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,Z3323,(R Z4688 u124 124)⟩,⟨⟨(R Z887 u20 20),(R (R Z5795 u107 107) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u57 Z2097 57),Z7194,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3528,(R (R Z4871 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4925 u78 78) u86 86) u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1001 84),(R Z5864 u124 124),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2295,(R Z7252 u28 28),Z2295,Z2295⟩,Z3613⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5200 u86 86) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1203 u20 20),Z6798,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2642,Z7461,Z2642,Z2642⟩,Z3859⟩,⟨⟨(R u1 Z402 1),(R (R Z5349 u90 90) u96 96),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6903,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2911,Z7717,Z2911,Z2911⟩,(R Z4321 u100 100)⟩,⟨⟨(R u7 Z720 7),(R (R Z5620 u96 96) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u102 Z1954 102),Z7079,(R u102 Z1954 102),(R u102 Z1954 102)⟩,Z3380,(R (R Z4747 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4948 u78 78) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1018 84),(R Z6729 u52 52),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z2420,Z7300,Z2420,Z2420⟩,Z3661⟩,⟨⟨(R u7 Z312 7),(R (R Z5221 u86 86) u127 127),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6823,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u84 Z2696 84),(R Z7512 u28 28),(R u84 Z2696 84),(R u84 Z2696 84)⟩,(R Z3927 u100 100)⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R Z5394 u90 90),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R u65 Z1704 65),Z6931,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2961 121),Z7800,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4482 u100 100)⟩,⟨⟨Z770,(R (R Z5645 u96 96) u124 124),Z770,Z770⟩,⟨(R u7 Z1995 7),Z7123,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3433,(R (R Z4791 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4989 u78 78) u96 96) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1100 u30 30) u54 54),Z6751,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u57 Z2524 57),(R Z7356 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3753⟩,⟨⟨(R u71 Z331 71),(R (R Z5279 u86 86) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1379,Z6849,Z1379,Z1379⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7589 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R (R Z4055 u78 78) u86 86)⟩,⟨⟨Z547,(R (R (R Z5417 u90 90) u124 124) u127 127),Z547,Z547⟩,⟨Z1768,Z6976,Z1768,Z1768⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z4603 u107 107)⟩,⟨⟨(R u65 Z847 65),(R (R Z5696 u100 100) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z2052 u38 38) u48 48),Z7173,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,Z3491,(R (R (R Z4826 u76 76) u96 96) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5034 u78 78) u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1163 71),Z6779,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2590,Z7427,Z2590,Z2590⟩,Z3809⟩,⟨⟨(R u71 Z363 71),(R (R Z5311 u86 86) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u93 Z1485 93),Z6885,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2852,(R Z7632 u52 52),Z2852,Z2852⟩,(R (R Z4218 u86 86) u107 107)⟩,⟨⟨Z653,(R Z5477 u107 107),Z653,Z653⟩,⟨Z1822,Z7045,Z1822,Z1822⟩,Z3333,(R Z4703 u124 124)⟩,⟨⟨Z917,(R (R Z5812 u107 107) u124 124),Z917,Z917⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7200 u52 52),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3545,(R Z4880 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4932 u78 78) u86 86),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z1006 84),(R (R Z5871 u124 124) u127 127),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z2321 u61 61),Z7265,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3619⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5205 u86 86) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1227 84),Z6805,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2646,Z7467,Z2646,Z2646⟩,Z3863⟩,⟨⟨(R u65 Z422 65),(R (R Z5358 u90 90) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u1 Z1666 1),(R Z6907 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2926 u118 118) u128 128),(R Z7741 u28 28),(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩,Z4347⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5624 u96 96) u107 107) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R u102 Z1972 102) u110 110),Z7084,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,Z3386,(R (R (R Z4771 u76 76) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4954 u78 78) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1022 84),Z6735,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u112 Z2431 112),Z7320,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3670⟩,⟨⟨(R u71 Z318 71),(R (R Z5242 u86 86) u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1355,Z6831,Z1355,Z1355⟩,⟨Z2719,(R Z7530 u28 28),Z2719,Z2719⟩,(R (R Z3988 u76 76) u90 90)⟩,⟨⟨Z499,(R Z5404 u90 90),Z499,Z499⟩,⟨Z1728,Z6941,Z1728,Z1728⟩,⟨(R u57 Z3019 57),(R Z7815 u52 52),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4492 u100 100)⟩,⟨⟨(R Z782 u48 48),(R (R (R Z5652 u96 96) u124 124) u127 127),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R u71 Z2010 71),Z7138,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3443,(R (R Z4796 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4999 u78 78) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1132 7),Z6756,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2542 121),(R Z7386 u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3775⟩,⟨⟨(R u7 Z335 7),(R Z5298 u86 86),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1388,Z6862,Z1388,Z1388⟩,⟨Z2827,(R Z7594 u28 28),Z2827,Z2827⟩,(R (R Z4075 u78 78) u100 100)⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z5438 u96 96),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1779,(R Z6994 u28 28),Z1779,Z1779⟩,Z3231,Z4627⟩,⟨⟨Z859,(R (R Z5700 u100 100) u124 124),Z859,Z859⟩,⟨(R u112 (R u102 Z2058 102) 112),Z7182,(R u112 (R u102 Z2058 102) 112),(R u112 (R u102 Z2058 102) 112)⟩,Z3503,(R (R Z4841 u76 76) u100 100)⟩⟩,⟨⟨⟨Z141,(R Z5044 u78 78),Z141,Z141⟩,⟨(R u71 Z1171 71),Z6784,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2610 u122 122),Z7437,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3825⟩,⟨⟨(R u71 Z367 71),(R (R Z5318 u90 90) u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1553,Z6889,Z1553,Z1553⟩,⟨(R Z2872 u127 127),Z7667,(R Z2872 u127 127),(R Z2872 u127 127)⟩,(R Z4239 u86 86)⟩,⟨⟨Z663,Z5496,Z663,Z663⟩,⟨Z1871,(R Z7051 u52 52),Z1871,Z1871⟩,Z3341,(R Z4715 u124 124)⟩,⟨⟨(R Z938 u20 20),(R Z5826 u124 124),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z7213 u52 52),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,Z3550,(R Z4890 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4936 u78 78) u86 86) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1010 84),Z6715,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7275,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3642⟩,⟨⟨(R Z270 u38 38),(R (R Z5210 u86 86) u100 100),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u57 Z1244 57),Z6810,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2656,Z7474,Z2656,Z2656⟩,Z3875⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5362 u90 90) u100 100) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1689 65),Z6914,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2941 57),(R Z7749 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4439 u96 96)⟩,⟨⟨(R u71 Z742 71),(R Z5629 u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1977,(R Z7097 u28 28),Z1977,Z1977⟩,Z3415,(R (R Z4779 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4961 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1049 u29 29),Z6741,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u112 (R u108 Z2498 108) 112),Z7329,(R u112 (R u108 Z2498 108) 112),(R u112 (R u108 Z2498 108) 112)⟩,Z3692⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5249 u86 86) u100 100) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1364 u28 28),Z6838,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7547,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨Z515,(R Z5409 u90 90),Z515,Z515⟩,⟨(R u102 Z1744 102),Z6953,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u57 Z3029 57),(R Z7830 u52 52),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4502 u100 100)⟩,⟨⟨(R u1 Z814 1),(R (R Z5677 u100 100) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2018 71),Z7152,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3449,(R (R Z4801 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5023 u78 78) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1141 7),(R Z6762 u52 52),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2550 121),Z7402,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3783⟩,⟨⟨(R u7 Z339 7),(R (R Z5302 u86 86) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1392,Z6868,Z1392,Z1392⟩,⟨Z2833,Z7607,Z2833,Z2833⟩,(R Z4107 u78 78)⟩,⟨⟨Z599,(R Z5446 u100 100),Z599,Z599⟩,⟨Z1790,Z7002,Z1790,Z1790⟩,Z3317,Z4675⟩,⟨⟨Z882,(R (R Z5704 u100 100) u127 127),Z882,Z882⟩,⟨(R u102 Z2072 102),Z7189,(R u102 Z2072 102),(R u102 Z2072 102)⟩,Z3519,(R (R Z4846 u76 76) u100 100)⟩⟩,⟨⟨⟨Z163,(R (R Z5049 u78 78) u124 124),Z163,Z163⟩,⟨Z1177,Z6788,Z1177,Z1177⟩,⟨Z2625,(R Z7445 u28 28),Z2625,Z2625⟩,Z3829⟩,⟨⟨Z386,(R Z5324 u90 90),Z386,Z386⟩,⟨Z1562,Z6893,Z1562,Z1562⟩,⟨(R Z2876 u127 127),(R Z7690 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R (R Z4265 u90 90) u100 100)⟩,⟨⟨(R Z673 u30 30),(R Z5502 u127 127),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u102 Z1899 102),(R Z7066 u52 52),(R u102 Z1899 102),(R u102 Z1899 102)⟩,Z3355,(R Z4727 u127 127)⟩,⟨⟨(R u84 Z945 84),(R (R Z5837 u124 124) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z2204,Z7222,Z2204,Z2204⟩,Z3570,(R Z4895 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4921 u78 78) u86 86) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z997 84),(R Z5860 u124 124),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z2212 u44 44),(R Z7246 u52 52),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3610⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5193 u86 86) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1197,Z6794,Z1197,Z1197⟩,⟨(R Z2635 u52 52),(R (R Z7451 u28 28) u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3840⟩,⟨⟨(R u1 Z396 1),(R (R Z5346 u90 90) u96 96),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u93 Z1591 93),(R Z6899 u52 52),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7709,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R Z4292 u90 90)⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5596 u96 96) u100 100) u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1914,Z7074,Z1914,Z1914⟩,Z3375,(R (R Z4743 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4944 u78 78) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1015 84),Z6720,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z2401,Z7294,Z2401,Z2401⟩,Z3651⟩,⟨⟨(R u7 Z305 7),(R Z5218 u86 86),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z6818,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2664,Z7500,Z2664,Z2664⟩,Z3884⟩,⟨⟨Z446,(R (R (R Z5388 u90 90) u107 107) u124 124),Z446,Z446⟩,⟨(R u65 Z1700 65),(R Z6922 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2955 121),(R Z7760 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4459 u96 96)⟩,⟨⟨(R u71 Z751 71),(R Z5640 u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u7 Z1990 7),Z7112,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3428,(R (R (R Z4786 u76 76) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4985 u78 78) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1082,Z6748,Z1082,Z1082⟩,⟨(R u57 Z2515 57),Z7346,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3735⟩,⟨⟨(R u71 Z328 71),(R (R Z5255 u86 86) u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1375,(R Z6845 u28 28),Z1375,Z1375⟩,⟨Z2764,(R Z7578 u28 28),Z2764,Z2764⟩,(R Z4038 u76 76)⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z5414 u90 90) u127 127),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u106 Z1758 106),(R Z6972 u28 28),(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R u57 Z3034 57),(R Z4590 u107 107)⟩,⟨⟨(R u65 Z840 65),(R (R Z5685 u100 100) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2030,(R Z7161 u52 52),Z2030,Z2030⟩,Z3472,(R Z4809 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5031 u78 78),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1149 7),Z6772,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7416,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3801⟩,⟨⟨(R u7 Z344 7),(R (R Z5308 u86 86) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u94 (R u93 Z1478 93) 94),(R Z6881 u52 52),(R u94 (R u93 Z1478 93) 94),(R u94 (R u93 Z1478 93) 94)⟩,⟨Z2849,Z7617,Z2849,Z2849⟩,(R (R Z4203 u86 86) u96 96)⟩,⟨⟨(R u93 Z641 93),(R (R Z5452 u100 100) u124 124),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R (R Z1816 u100 100) u107 107),Z7040,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,Z3325,(R Z4689 u127 127)⟩,⟨⟨(R u84 Z894 84),(R Z5802 u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u57 Z2099 57),Z7195,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3530,(R (R (R Z4874 u76 76) u107 107) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4928 u78 78) u86 86) u107 107),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z1003 84),(R Z5866 u124 124),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u46 Z2297 46),(R Z7254 u28 28),(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3615⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5202 u86 86) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1205 u20 20),Z6799,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2643,Z7463,Z2643,Z2643⟩,Z3860⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5351 u90 90) u96 96) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6904,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2914,Z7724,Z2914,Z2914⟩,(R Z4322 u100 100)⟩,⟨⟨(R u7 Z722 7),(R (R Z5621 u96 96) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u102 Z1957 102),(R Z7080 u52 52),(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z3382,(R (R (R Z4749 u76 76) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4949 u78 78) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1019 84),Z6731,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z2423 u48 48),Z7301,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3663⟩,⟨⟨(R u7 Z314 7),(R (R (R Z5235 u86 86) u96 96) u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6824,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u84 Z2699 84),Z7521,(R u84 Z2699 84),(R u84 Z2699 84)⟩,(R Z3939 u107 107)⟩,⟨⟨Z493,(R (R Z5395 u90 90) u124 124),Z493,Z493⟩,⟨Z1706,Z6934,Z1706,Z1706⟩,⟨(R u121 Z2962 121),(R Z7801 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4489 u100 100)⟩,⟨⟨Z772,(R (R Z5646 u96 96) u127 127),Z772,Z772⟩,⟨(R u7 Z1996 7),(R Z7130 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3437,(R (R Z4793 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4990 u78 78) u96 96) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z6752,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2535 121),(R (R Z7360 u28 28) u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3754⟩,⟨⟨(R u71 Z332 71),(R (R Z5280 u86 86) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1384,(R Z6854 u52 52),Z1384,Z1384⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7590 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R (R Z4059 u78 78) u90 90)⟩,⟨⟨Z548,(R (R Z5431 u96 96) u100 100),Z548,Z548⟩,⟨Z1770,Z6977,Z1770,Z1770⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4611 u107 107)⟩,⟨⟨(R u65 Z849 65),(R (R Z5697 u100 100) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z2053 u38 38),Z7175,(R Z2053 u38 38),(R Z2053 u38 38)⟩,Z3498,(R (R Z4830 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5035 u78 78) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1165 71),Z6780,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2602,Z7428,Z2602,Z2602⟩,Z3822⟩,⟨⟨(R u71 Z364 71),(R (R (R Z5312 u86 86) u124 124) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u93 Z1487 93),Z6886,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2854,(R Z7633 u28 28),Z2854,Z2854⟩,(R Z4223 u86 86)⟩,⟨⟨Z654,Z5482,Z654,Z654⟩,⟨Z1825,Z7046,Z1825,Z1825⟩,Z3335,(R Z4704 u124 124)⟩,⟨⟨Z928,(R (R Z5814 u107 107) u124 124),Z928,Z928⟩,⟨(R u121 Z2126 121),Z7203,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3546,(R (R Z4881 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4933 u78 78) u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1007 84),(R (R Z5872 u124 124) u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z2332,Z7267,Z2332,Z2332⟩,Z3620⟩,⟨⟨Z247,(R (R (R Z5206 u86 86) u90 90) u124 124),Z247,Z247⟩,⟨(R (R Z1232 u86 86) u96 96),Z6806,(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨Z2647,Z7469,Z2647,Z2647⟩,Z3864⟩,⟨⟨(R u65 Z424 65),(R (R Z5359 u90 90) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u1 Z1672 1),Z6909,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z7743 u28 28),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩,(R (R Z4422 u96 96) u100 100)⟩,⟨⟨(R u71 Z736 71),(R Z5626 u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),Z7088,(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,Z3388,(R (R (R Z4772 u76 76) u86 86) u100 100)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4957 u78 78) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,Z6737,Z1023,Z1023⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7322 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3689⟩,⟨⟨(R u71 Z319 71),(R (R Z5243 u86 86) u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1358,Z6832,Z1358,Z1358⟩,⟨Z2735,Z7539,Z2735,Z2735⟩,(R (R Z4001 u76 76) u100 100)⟩,⟨⟨Z500,(R Z5405 u90 90),Z500,Z500⟩,⟨(R (R Z1734 u38 38) u42 42),Z6943,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u57 Z3020 57),(R Z7817 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4494 u100 100)⟩,⟨⟨(R Z783 u48 48),(R (R Z5674 u100 100) u107 107),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R u71 Z2012 71),(R Z7143 u52 52),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3445,(R (R (R Z4797 u76 76) u90 90) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5000 u78 78) u100 100) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1135 7),Z6757,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2544 121),Z7391,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3776⟩,⟨⟨(R u7 Z336 7),(R Z5299 u86 86),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1389,Z6864,Z1389,Z1389⟩,⟨Z2828,(R (R Z7595 u28 28) u52 52),Z2828,Z2828⟩,(R Z4097 u78 78)⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z5439 u96 96),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1782,(R Z6996 u28 28),Z1782,Z1782⟩,(R (R Z3232 u61 61) u64 64),Z4631⟩,⟨⟨Z864,(R (R Z5701 u100 100) u127 127),Z864,Z864⟩,⟨(R u102 Z2059 102),Z7185,(R u102 Z2059 102),(R u102 Z2059 102)⟩,Z3505,(R (R Z4843 u76 76) u100 100)⟩⟩,⟨⟨⟨Z156,(R (R Z5045 u78 78) u124 124),Z156,Z156⟩,⟨(R u71 Z1172 71),Z6785,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7439,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3826⟩,⟨⟨(R u71 Z368 71),(R Z5319 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1558,Z6890,Z1558,Z1558⟩,⟨(R Z2873 u127 127),Z7668,(R Z2873 u127 127),(R Z2873 u127 127)⟩,(R (R Z4246 u86 86) u124 124)⟩,⟨⟨(R u46 Z665 46),(R Z5498 u127 127),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R Z1893 u38 38),Z7061,(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z3351,(R Z4716 u124 124)⟩,⟨⟨(R Z940 u20 20),(R Z5827 u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z7217 u28 28),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,Z3564,(R Z4891 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4937 u78 78) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1011 84),Z6716,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7276 u52 52),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3644⟩,⟨⟨(R Z271 u38 38),(R (R Z5213 u86 86) u107 107),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u57 Z1245 57),Z6811,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2658,(R Z7481 u52 52),Z2658,Z2658⟩,Z3880⟩,⟨⟨Z436,(R (R Z5382 u90 90) u107 107),Z436,Z436⟩,⟨(R u65 Z1692 65),(R Z6915 u52 52),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2945 57),(R Z7751 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4447 u96 96)⟩,⟨⟨(R u71 Z745 71),(R (R Z5630 u96 96) u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u7 Z1981 7),Z7100,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3422,(R (R Z4780 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4962 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1067 93),Z6742,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R (R u112 (R Z2504 u110 110) 112) u128 128),Z7332,(R (R u112 (R Z2504 u110 110) 112) u128 128),(R (R u112 (R Z2504 u110 110) 112) u128 128)⟩,Z3696⟩,⟨⟨(R u71 Z324 71),(R (R Z5250 u86 86) u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1365 u28 28),(R Z6839 u28 28),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7551,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4017 u76 76)⟩,⟨⟨Z518,(R (R Z5410 u90 90) u124 124),Z518,Z518⟩,⟨(R u106 Z1746 106),Z6958,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u57 Z3030 57),(R Z7832 u52 52),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4503 u100 100)⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5678 u100 100) u107 107) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2019 71),Z7153,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3452,(R (R Z4804 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5024 u78 78) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1143 7),Z6764,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2551 121),Z7406,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3784⟩,⟨⟨(R u7 Z340 7),(R Z5303 u86 86),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1393,(R Z6872 u52 52),Z1393,Z1393⟩,⟨Z2836,Z7609,Z2836,Z2836⟩,(R (R Z4113 u78 78) u124 124)⟩,⟨⟨(R Z620 u29 29),(R Z5448 u100 100),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1791,(R Z7014 u52 52),Z1791,Z1791⟩,Z3318,Z4679⟩,⟨⟨Z883,(R (R Z5705 u100 100) u124 124),Z883,Z883⟩,⟨(R u112 Z2076 112),Z7191,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3521,(R (R (R Z4847 u76 76) u100 100) u124 124)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5052 u78 78) u124 124),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1182,Z6790,Z1182,Z1182⟩,⟨Z2629,(R Z7446 u28 28),Z2629,Z2629⟩,Z3830⟩,⟨⟨Z387,(R (R Z5326 u90 90) u127 127),Z387,Z387⟩,⟨Z1563,Z6894,Z1563,Z1563⟩,⟨(R Z2877 u127 127),(R Z7691 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩,(R (R Z4266 u90 90) u100 100)⟩,⟨⟨Z705,(R Z5504 u124 124),Z705,Z705⟩,⟨(R u102 Z1900 102),Z7068,(R u102 Z1900 102),(R u102 Z1900 102)⟩,Z3357,(R (R Z4731 u124 124) u127 127)⟩,⟨⟨(R u84 Z947 84),Z5854,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z2206,(R Z7225 u52 52),Z2206,Z2206⟩,Z3572,(R (R Z4896 u76 76) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4922 u78 78) u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z998 84),(R Z5861 u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z2213 u44 44),(R Z7249 u28 28),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3611⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5196 u86 86) u90 90) u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1198,Z6795,Z1198,Z1198⟩,⟨(R Z2637 u52 52),Z7454,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3854⟩,⟨⟨(R u1 Z398 1),(R (R Z5347 u90 90) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1604 u96 96) u127 127),Z6900,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7711,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R Z4303 u90 90)⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5597 u96 96) u100 100) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1923,Z7075,Z1923,Z1923⟩,Z3376,(R (R Z4745 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4946 u78 78) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1016 84),(R Z6721 u28 28),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2413,Z7295,Z2413,Z2413⟩,Z3656⟩,⟨⟨(R u7 Z306 7),(R Z5219 u86 86),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z6819 u28 28),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2665,(R Z7502 u28 28),Z2665,Z2665⟩,Z3886⟩,⟨⟨Z452,(R Z5391 u90 90),Z452,Z452⟩,⟨(R u65 Z1701 65),Z6925,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2956 121),(R (R Z7761 u28 28) u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4463 u96 96) u124 124)⟩,⟨⟨Z758,(R (R Z5641 u96 96) u124 124),Z758,Z758⟩,⟨(R u7 Z1992 7),Z7121,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3430,(R (R (R Z4787 u76 76) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4986 u78 78) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1088,Z6749,Z1088,Z1088⟩,⟨(R u57 Z2516 57),Z7347,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3742⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5256 u86 86) u100 100) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1376,(R (R Z6846 u28 28) u52 52),Z1376,Z1376⟩,⟨(R (R Z2766 u118 118) u125 125),Z7581,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R (R Z4042 u76 76) u124 124)⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z5415 u90 90) u124 124),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1765,Z6973,Z1765,Z1765⟩,(R u121 Z3059 121),(R Z4598 u107 107)⟩,⟨⟨(R u65 Z843 65),(R Z5694 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2036,Z7164,Z2036,Z2036⟩,Z3475,(R Z4810 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5032 u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1158 71),Z6773,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7418,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3803⟩,⟨⟨(R u71 Z361 71),(R (R Z5309 u86 86) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u94 (R u93 Z1481 93) 94),(R Z6883 u52 52),(R u94 (R u93 Z1481 93) 94),(R u94 (R u93 Z1481 93) 94)⟩,⟨Z2850,Z7622,Z2850,Z2850⟩,(R (R Z4205 u86 86) u100 100)⟩,⟨⟨(R u93 Z644 93),(R (R Z5453 u100 100) u127 127),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R Z1817 u107 107),Z7042,(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z3326,(R Z4691 u127 127)⟩,⟨⟨(R u84 Z906 84),(R Z5804 u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z7197,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3531,(R Z4877 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4929 u78 78) u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1004 84),(R (R Z5868 u124 124) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u46 Z2304 46),Z7262,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3616⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5203 u86 86) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1207 u20 20),Z6801,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2644,Z7465,Z2644,Z2644⟩,Z3861⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5354 u90 90) u100 100) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6905,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2923,(R Z7732 u52 52),Z2923,Z2923⟩,(R Z4323 u100 100)⟩,⟨⟨(R u7 Z723 7),(R (R Z5622 u96 96) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u102 Z1963 102),Z7082,(R u102 Z1963 102),(R u102 Z1963 102)⟩,Z3384,(R (R (R Z4768 u76 76) u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4950 u78 78) u90 90) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1020 84),Z6733,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z2425 u48 48),(R Z7305 u52 52),(R Z2425 u48 48),(R Z2425 u48 48)⟩,Z3665⟩,⟨⟨(R u7 Z315 7),(R (R (R Z5238 u86 86) u96 96) u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6828,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u84 Z2705 84),(R Z7524 u28 28),(R u84 Z2705 84),(R u84 Z2705 84)⟩,(R (R Z3974 u76 76) u78 78)⟩,⟨⟨Z496,(R (R Z5396 u90 90) u127 127),Z496,Z496⟩,⟨Z1712,(R Z6936 u28 28),Z1712,Z1712⟩,⟨(R u121 Z2963 121),Z7809,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4490 u100 100)⟩,⟨⟨Z775,(R (R Z5648 u96 96) u124 124),Z775,Z775⟩,⟨(R u7 Z1997 7),(R Z7132 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3439,(R (R Z4794 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4996 u78 78) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1102 u30 30) u54 54),Z6753,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2538 121),Z7380,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3756⟩,⟨⟨(R u71 Z333 71),(R (R (R Z5283 u86 86) u107 107) u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1385,Z6860,Z1385,Z1385⟩,⟨Z2825,(R Z7591 u28 28),Z2825,Z2825⟩,(R (R Z4071 u78 78) u96 96)⟩,⟨⟨Z551,(R (R Z5434 u96 96) u107 107),Z551,Z551⟩,⟨Z1771,(R Z6980 u52 52),Z1771,Z1771⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z4614 u107 107) u124 124)⟩,⟨⟨(R u65 Z854 65),(R Z5698 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z2054 u38 38) u48 48),Z7176,(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,Z3500,(R (R Z4832 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5042 u78 78),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1167 71),Z6782,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z7432 u52 52),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3823⟩,⟨⟨(R u71 Z365 71),(R (R Z5314 u90 90) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u93 Z1490 93),Z6887,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2855,(R (R Z7650 u28 28) u52 52),Z2855,Z2855⟩,(R Z4231 u86 86)⟩,⟨⟨(R u46 Z656 46),Z5494,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1831,Z7048,Z1831,Z1831⟩,Z3337,(R Z4707 u127 127)⟩,⟨⟨Z932,(R (R Z5815 u107 107) u127 127),Z932,Z932⟩,⟨(R u121 Z2128 121),Z7204,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3547,(R (R Z4882 u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4934 u78 78) u86 86),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1008 84),Z6713,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2336,Z7271,Z2336,Z2336⟩,Z3633⟩,⟨⟨Z268,(R (R (R Z5207 u86 86) u90 90) u127 127),Z268,Z268⟩,⟨Z1235,Z6807,Z1235,Z1235⟩,⟨Z2649,(R Z7472 u52 52),Z2649,Z2649⟩,Z3866⟩,⟨⟨(R u65 Z427 65),(R (R Z5360 u90 90) u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u1 Z1674 1),Z6910,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2930 u118 118) u128 128),(R (R Z7746 u28 28) u52 52),(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩,(R (R Z4423 u96 96) u100 100)⟩,⟨⟨(R u71 Z739 71),(R Z5627 u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z7090,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,Z3390,(R (R Z4776 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4958 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1044 u29 29),(R Z6738 u28 28),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u112 (R u108 Z2485 108) 112),Z7324,(R u112 (R u108 Z2485 108) 112),(R u112 (R u108 Z2485 108) 112)⟩,Z3690⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5245 u86 86) u96 96) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1361,Z6834,Z1361,Z1361⟩,⟨(R (R Z2740 u54 54) u61 61),Z7541,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z4002 u76 76) u100 100)⟩,⟨⟨Z503,(R (R Z5407 u90 90) u127 127),Z503,Z503⟩,⟨(R Z1735 u38 38),Z6947,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u57 Z3021 57),Z7824,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4498 u100 100)⟩,⟨⟨(R (R (R Z805 u76 76) u78 78) u96 96),(R (R Z5675 u100 100) u107 107),(R (R (R Z805 u76 76) u78 78) u96 96),(R (R (R Z805 u76 76) u78 78) u96 96)⟩,⟨(R u71 Z2013 71),Z7145,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3446,(R (R (R Z4798 u76 76) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5001 u78 78) u100 100) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1137 7),Z6759,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2547 121),Z7396,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3778⟩,⟨⟨(R u7 Z337 7),(R Z5300 u86 86),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1390,Z6866,Z1390,Z1390⟩,⟨Z2830,(R Z7596 u28 28),Z2830,Z2830⟩,(R Z4099 u78 78)⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z5440 u96 96),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1787,(R (R Z6999 u28 28) u52 52),Z1787,Z1787⟩,(R (R Z3233 u61 61) u64 64),Z4639⟩,⟨⟨Z871,(R Z5702 u100 100),Z871,Z871⟩,⟨(R u112 (R u102 Z2070 102) 112),Z7187,(R u112 (R u102 Z2070 102) 112),(R u112 (R u102 Z2070 102) 112)⟩,Z3506,(R (R Z4844 u76 76) u100 100)⟩⟩,⟨⟨⟨Z159,(R (R Z5046 u78 78) u127 127),Z159,Z159⟩,⟨(R u71 Z1174 71),Z6786,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2612 u118 118) u122 122),Z7441,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3827⟩,⟨⟨(R u71 Z369 71),(R Z5321 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1559,(R Z6891 u28 28),Z1559,Z1559⟩,⟨Z2874,Z7673,Z2874,Z2874⟩,(R (R Z4247 u86 86) u124 124)⟩,⟨⟨(R u46 Z667 46),Z5499,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R Z1894 u38 38),Z7062,(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z3352,(R Z4719 u127 127)⟩,⟨⟨(R Z942 u20 20),(R Z5830 u124 124),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z7219,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3566,(R (R Z4892 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4939 u78 78) u90 90) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1012 84),Z6717,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7285 u52 52),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3645⟩,⟨⟨(R u102 Z286 102),(R Z5214 u86 86),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z6813,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2661,(R Z7488 u52 52),Z2661,Z2661⟩,Z3881⟩,⟨⟨Z440,(R (R Z5385 u90 90) u107 107),Z440,Z440⟩,⟨(R u65 Z1694 65),Z6918,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2946 57),(R (R Z7752 u28 28) u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4449 u96 96)⟩,⟨⟨(R u71 Z746 71),(R (R Z5631 u96 96) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u7 Z1984 7),Z7102,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3424,(R (R (R Z4782 u76 76) u86 86) u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4963 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1072 u86 86),Z6743,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2507,(R Z7333 u28 28),Z2507,Z2507⟩,Z3716⟩,⟨⟨(R u71 Z325 71),(R (R Z5252 u86 86) u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1372,(R Z6840 u28 28),Z1372,Z1372⟩,⟨Z2757,Z7558,Z2757,Z2757⟩,(R Z4019 u76 76)⟩,⟨⟨Z519,(R (R Z5411 u90 90) u127 127),Z519,Z519⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z6961 u28 28),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,(R u57 Z3031 57),(R (R Z4506 u100 100) u124 124)⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5679 u100 100) u107 107) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2021 71),Z7155,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3469,(R Z4805 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5025 u78 78) u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1145 7),Z6766,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2556,(R Z7409 u52 52),Z2556,Z2556⟩,Z3786⟩,⟨⟨(R u7 Z341 7),(R Z5304 u86 86),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124),Z6873,(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124),(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124)⟩,⟨Z2840,Z7611,Z2840,Z2840⟩,(R (R Z4115 u78 78) u124 124)⟩,⟨⟨Z621,(R Z5449 u100 100),Z621,Z621⟩,⟨(R (R Z1813 u100 100) u107 107),Z7021,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,Z3319,Z4683⟩,⟨⟨Z884,(R (R Z5706 u100 100) u127 127),Z884,Z884⟩,⟨Z2083,(R Z7192 u28 28),Z2083,Z2083⟩,Z3522,(R (R (R Z4848 u76 76) u100 100) u127 127)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z5053 u78 78) u127 127),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1184,(R Z6791 u52 52),Z1184,Z1184⟩,⟨Z2632,(R Z7447 u28 28),Z2632,Z2632⟩,Z3832⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5340 u90 90) u96 96) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1574 u29 29),Z6895,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2878,(R Z7696 u28 28),Z2878,Z2878⟩,(R (R Z4278 u90 90) u107 107)⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5589 u96 96) u100 100) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u102 Z1902 102),Z7069,(R u102 Z1902 102),(R u102 Z1902 102)⟩,Z3359,(R (R Z4732 u124 124) u127 127)⟩,⟨⟨(R u84 Z952 84),(R Z5855 u124 124),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2207,Z7227,Z2207,Z2207⟩,Z3575,(R (R Z4899 u76 76) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4924 u78 78) u86 86) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1000 84),(R (R Z5862 u124 124) u127 127),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z2214 u44 44),(R Z7250 u28 28),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3612⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5199 u86 86) u90 90) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1202,(R Z6796 u28 28),Z1202,Z1202⟩,⟨Z2640,(R Z7459 u52 52),Z2640,Z2640⟩,Z3858⟩,⟨⟨(R u1 Z401 1),(R (R Z5348 u90 90) u96 96),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1614,Z6902,Z1614,Z1614⟩,⟨Z2910,Z7713,Z2910,Z2910⟩,(R Z4304 u90 90)⟩,⟨⟨(R u7 Z719 7),(R (R Z5619 u96 96) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u102 Z1951 102),Z7077,(R u102 Z1951 102),(R u102 Z1951 102)⟩,Z3378,(R (R Z4746 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4947 u78 78) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1017 84),Z6724,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2418,(R Z7297 u28 28),Z2418,Z2418⟩,Z3658⟩,⟨⟨(R u7 Z308 7),(R (R Z5220 u86 86) u124 124),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1296,Z6822,Z1296,Z1296⟩,⟨Z2693,Z7506,Z2693,Z2693⟩,(R Z3895 u76 76)⟩,⟨⟨(R Z462 u42 42),(R Z5392 u90 90),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u65 Z1703 65),Z6926,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2957 121),(R (R Z7768 u28 28) u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4478 u100 100) u107 107)⟩,⟨⟨Z761,(R (R Z5642 u96 96) u127 127),Z761,Z761⟩,⟨(R u7 Z1993 7),Z7122,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3432,(R (R (R Z4790 u76 76) u90 90) u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4987 u78 78) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1098 u30 30) u54 54),Z6750,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u57 Z2518 57),(R Z7353 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3743⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5257 u86 86) u100 100) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1377,(R Z6847 u28 28),Z1377,Z1377⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7588 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R (R Z4046 u76 76) u127 127)⟩,⟨⟨(R Z545 u107 107),(R (R Z5416 u90 90) u127 127),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1767,Z6975,Z1767,Z1767⟩,(R (R (R Z3069 u107 107) u124 124) u127 127),(R Z4599 u107 107)⟩,⟨⟨(R u65 Z845 65),(R Z5695 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2049,(R Z7165 u52 52),Z2049,Z2049⟩,Z3489,(R (R Z4811 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5033 u78 78),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1161 71),Z6778,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7420,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3805⟩,⟨⟨(R u71 Z362 71),(R (R Z5310 u86 86) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u93 Z1484 93),Z6884,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2851,Z7624,Z2851,Z2851⟩,(R (R Z4206 u86 86) u100 100)⟩,⟨⟨(R Z647 u78 78),(R Z5475 u107 107),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1819,(R Z7043 u28 28),Z1819,Z1819⟩,Z3328,Z4695⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z5808 u107 107),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7199,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3534,(R Z4878 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4931 u78 78) u86 86),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z1005 84),(R Z5869 u124 124),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2310,(R Z7263 u52 52),Z2310,Z2310⟩,Z3617⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5204 u86 86) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1215 84),(R Z6804 u52 52),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2645,(R Z7466 u52 52),Z2645,Z2645⟩,Z3862⟩,⟨⟨(R u65 Z421 65),(R (R Z5355 u90 90) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u1 Z1663 1),Z6906,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2925 u118 118) u128 128),(R Z7735 u28 28),(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩,(R Z4335 u107 107)⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5623 u96 96) u107 107) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),Z7083,(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,Z3385,(R (R Z4769 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4951 u78 78) u90 90) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1021 84),Z6734,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u112 Z2429 112),Z7314,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3666⟩,⟨⟨(R u7 Z317 7),(R (R Z5239 u86 86) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1341,(R Z6829 u28 28),Z1341,Z1341⟩,⟨(R (R Z2713 u100 100) u124 124),(R Z7526 u28 28),(R (R Z2713 u100 100) u124 124),(R (R Z2713 u100 100) u124 124)⟩,(R (R Z3982 u76 76) u86 86)⟩,⟨⟨Z497,(R Z5403 u90 90),Z497,Z497⟩,⟨Z1715,Z6939,Z1715,Z1715⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7810 u52 52),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R Z4491 u100 100)⟩,⟨⟨(R Z780 u48 48),(R (R Z5650 u96 96) u124 124),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u71 Z2007 71),(R (R Z7135 u28 28) u52 52),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3441,(R (R Z4795 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4998 u78 78) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1129,(R Z6754 u28 28),Z1129,Z1129⟩,⟨(R u121 Z2541 121),Z7382,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3763⟩,⟨⟨Z334,(R (R Z5290 u86 86) u124 124),Z334,Z334⟩,⟨Z1386,(R Z6861 u52 52),Z1386,Z1386⟩,⟨Z2826,(R Z7592 u28 28),Z2826,Z2826⟩,(R (R Z4074 u78 78) u100 100)⟩,⟨⟨Z557,(R Z5437 u96 96),Z557,Z557⟩,⟨Z1773,Z6984,Z1773,Z1773⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R Z4618 u107 107) u127 127)⟩,⟨⟨(R u65 Z856 65),(R Z5699 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z2055 u48 48),Z7181,(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3501,(R (R (R Z4836 u76 76) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5043 u78 78),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1169 71),(R Z6783 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2608 u118 118) u122 122),Z7436,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3824⟩,⟨⟨(R u71 Z366 71),(R (R Z5315 u90 90) u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6888,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2858,Z7662,Z2858,Z2858⟩,(R Z4235 u86 86)⟩,⟨⟨Z657,Z5495,Z657,Z657⟩,⟨(R (R Z1844 u44 44) u52 52),Z7050,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,Z3339,Z4711⟩,⟨⟨Z935,(R (R (R Z5816 u107 107) u124 124) u127 127),Z935,Z935⟩,⟨(R u108 (R u106 Z2164 106) 108),Z7210,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,Z3548,(R Z4889 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4935 u78 78) u86 86) u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1009 84),Z6714,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7273,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3635⟩,⟨⟨(R Z269 u38 38),(R (R Z5209 u86 86) u96 96),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u57 Z1239 57),(R Z6808 u28 28),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2651,Z7473,Z2651,Z2651⟩,Z3868⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5361 u90 90) u100 100) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u1 Z1675 1),Z6911,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2939 57),(R Z7747 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4435 u96 96) u107 107)⟩,⟨⟨(R u71 Z740 71),(R Z5628 u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),Z7096,(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,Z3413,(R (R Z4778 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4960 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1046,Z6740,Z1046,Z1046⟩,⟨(R u112 (R u108 Z2487 108) 112),Z7327,(R u112 (R u108 Z2487 108) 112),(R u112 (R u108 Z2487 108) 112)⟩,Z3691⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5246 u86 86) u96 96) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1363 u28 28),(R Z6837 u52 52),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7545,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4003 u76 76) u100 100)⟩,⟨⟨Z514,(R Z5408 u90 90),Z514,Z514⟩,⟨(R u106 (R u102 Z1743 102) 106),Z6950,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨(R u57 Z3022 57),(R Z7825 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4501 u100 100)⟩,⟨⟨Z811,(R (R Z5676 u100 100) u107 107),Z811,Z811⟩,⟨(R u71 Z2016 71),Z7149,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3447,(R (R Z4800 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5021 u78 78) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1139 7),Z6761,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2548 121),Z7399,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3780⟩,⟨⟨(R u7 Z338 7),(R (R Z5301 u86 86) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1391,(R Z6867 u52 52),Z1391,Z1391⟩,⟨Z2832,Z7605,Z2832,Z2832⟩,(R Z4103 u78 78)⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z5445 u100 100) u107 107),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1788,(R Z7000 u28 28),Z1788,Z1788⟩,(R (R Z3234 u61 61) u64 64),(R Z4643 u124 124)⟩,⟨⟨Z873,(R (R Z5703 u100 100) u124 124),Z873,Z873⟩,⟨(R u112 (R u102 Z2071 102) 112),Z7188,(R u112 (R u102 Z2071 102) 112),(R u112 (R u102 Z2071 102) 112)⟩,Z3517,(R (R Z4845 u76 76) u100 100)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5047 u78 78),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u71 Z1175 71),Z6787,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2613,(R Z7442 u52 52),Z2613,Z2613⟩,Z3828⟩,⟨⟨(R u71 Z370 71),(R Z5322 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1560,Z6892,Z1560,Z1560⟩,⟨(R Z2875 u127 127),(R Z7689 u28 28),(R Z2875 u127 127),(R Z2875 u127 127)⟩,(R (R Z4263 u90 90) u96 96)⟩,⟨⟨(R u46 Z670 46),Z5500,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1897,Z7065,Z1897,Z1897⟩,Z3353,(R Z4723 u124 124)⟩,⟨⟨Z943,(R Z5835 u124 124),Z943,Z943⟩,⟨Z2200,Z7220,Z2200,Z2200⟩,Z3568,(R (R Z4893 u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4940 u78 78) u90 90) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1013 84),Z6718,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z7292 u52 52),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3647⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z5216 u86 86),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u121 Z1276 121),(R Z6816 u52 52),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2662,(R Z7491 u28 28),Z2662,Z2662⟩,Z3882⟩,⟨⟨Z441,(R (R Z5386 u90 90) u107 107),Z441,Z441⟩,⟨(R u65 Z1695 65),Z6919,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2947 57),(R Z7753 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4451 u96 96)⟩,⟨⟨(R u71 Z748 71),(R Z5638 u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u7 Z1986 7),(R Z7105 u52 52),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3425,(R (R (R Z4783 u76 76) u86 86) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4979 u78 78) u96 96) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1077,Z6745,Z1077,Z1077⟩,⟨(R u57 Z2509 57),Z7337,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3718⟩,⟨⟨(R u71 Z326 71),(R (R Z5253 u86 86) u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1373,(R Z6841 u28 28),Z1373,Z1373⟩,⟨Z2758,(R Z7568 u28 28),Z2758,Z2758⟩,(R Z4026 u76 76)⟩,⟨⟨(R Z540 u76 76),(R Z5412 u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z6964,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,(R u57 Z3032 57),(R (R Z4507 u100 100) u124 124)⟩,⟨⟨(R u1 Z825 1),(R Z5681 u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u71 Z2022 71),(R Z7156 u52 52),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3470,(R Z4807 u76 76)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5027 u78 78) u107 107) u124 124),Z88,Z88⟩,⟨(R u7 Z1146 7),Z6767,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2560,(R Z7413 u28 28),Z2560,Z2560⟩,Z3787⟩,⟨⟨(R u7 Z342 7),(R (R Z5305 u86 86) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u94 (R u93 Z1475 93) 94),Z6875,(R u94 (R u93 Z1475 93) 94),(R u94 (R u93 Z1475 93) 94)⟩,⟨Z2842,Z7613,Z2842,Z2842⟩,(R (R Z4191 u86 86) u90 90)⟩,⟨⟨(R Z625 u29 29),(R Z5450 u100 100),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R Z1814 u100 100),Z7038,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z3321,(R Z4686 u124 124)⟩,⟨⟨(R Z885 u20 20),(R (R (R Z5707 u100 100) u124 124) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u57 Z2095 57),Z7193,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3527,(R (R Z4870 u76 76) u107 107)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z5054 u78 78) u124 124),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1186,Z6792,Z1186,Z1186⟩,⟨Z2633,(R Z7448 u28 28),Z2633,Z2633⟩,Z3833⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5343 u90 90) u96 96) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1579 u29 29),Z6896,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2888,Z7705,Z2888,Z2888⟩,(R Z4283 u90 90)⟩,⟨⟨(R u7 Z710 7),(R (R Z5592 u96 96) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u102 Z1903 102),Z7071,(R u102 Z1903 102),(R u102 Z1903 102)⟩,Z3372,(R (R (R Z4735 u76 76) u78 78) u90 90)⟩,⟨⟨Z958,Z5857,Z958,Z958⟩,⟨Z2209,Z7232,Z2209,Z2209⟩,Z3579,(R (R Z4901 u76 76) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22374 ok22374)
