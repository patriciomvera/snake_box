import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s27370 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 918820090991247388) (lf 90117) (lf 90117)) (node (lf 57727649128457) (lf 116560715481146) (lf 57727649128457) (lf 57727649128457)) (node (lf 1728595) (lf 1130517865075179532) (lf 1728595) (lf 1728595)) (lf 1007709)) (node (node (lf 7526974222789667537028) (lf 112155286732840) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1450033) (lf 1008916274136957000) (lf 1450033) (lf 1450033)) (node (lf 6510321741) (lf 1130531060959739942) (lf 6510321741) (lf 6510321741)) (lf 3522845)) (node (node (lf 1252017190627065862) (lf 7822320301741961707564) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 69823216705567) (lf 14227816532) (lf 69823216705567) (lf 69823216705567)) (node (lf 16577798375) (lf 1071957875511640072) (lf 16577798375) (lf 16577798375)) (lf 3408225)) (node (node (lf 12819095703) (lf 1008916274136809524) (lf 12819095703) (lf 12819095703)) (node (lf 50032947060803) (lf 126458870415456) (lf 50032947060803) (lf 50032947060803)) (node (lf 1007735) (lf 855785095410728998) (lf 1007735) (lf 1007735)) (lf 1138740))) (node (node (node (lf 1335443) (lf 7527172387765978988572) (lf 1335443) (lf 1335443)) (node (lf 837765199746654346) (lf 1116994970223198266) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14295916693) (lf 1130494776001740822) (lf 14295916693) (lf 14295916693)) (lf 9445858999802391134396)) (node (node (lf 1302667) (lf 1008916274136809512) (lf 1302667) (lf 1302667)) (node (lf 3959857203) (lf 954875276960628812) (lf 3959857203) (lf 3959857203)) (node (lf 69825364451407) (lf 1130525564072607792) (lf 69825364451407) (lf 69825364451407)) (lf 3211569)) (node (node (lf 12416360585) (lf 918828890439909420) (lf 12416360585) (lf 12416360585)) (node (lf 12953575601) (lf 1117009263874359380) (lf 12953575601) (lf 12953575601)) (node (lf 66527500738633) (lf 7453160222693544607756) (lf 66527500738633) (lf 66527500738633)) (lf 3457387)) (node (node (lf 1008911880251736208) (lf 1008922871206674484) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 59928820162573) (lf 1117019159881777254) (lf 59928820162573) (lf 59928820162573)) (node (lf 2056439) (lf 1071957878195994672) (lf 2056439) (lf 2056439)) (lf 13422911560))) (node (node (node (lf 11074183301) (lf 954848888949997596) (lf 11074183301) (lf 11074183301)) (node (lf 95119232770189) (lf 1008911876090413120) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526426882121) (lf 1130514567479771162) (lf 66526426882121) (lf 66526426882121)) (lf 3285391)) (node (node (lf 11879456909) (lf 125351037157416) (lf 11879456909) (lf 11879456909)) (node (lf 12819161239) (lf 1026932871938129996) (lf 12819161239) (lf 12819161239)) (node (lf 15101321425) (lf 1130525565012131902) (lf 15101321425) (lf 15101321425)) (lf 3408193)) (node (node (lf 711654513434574986) (lf 94566456410156) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 15369576581) (lf 123153758814294) (lf 15369576581) (lf 15369576581)) (node (lf 61030076801067) (lf 8191120057635816423436) (lf 61030076801067) (lf 61030076801067)) (lf 3219847)) (node (node (lf 1351717) (lf 7114276916) (lf 1351717) (lf 1351717)) (node (lf 6375989323) (lf 1103472077786349576) (lf 6375989323) (lf 6375989323)) (node (lf 2007269) (lf 8781695136252470034526) (lf 2007269) (lf 2007269)) (lf 8456421387))) (node (node (node (lf 221195) (lf 123155772080156) (lf 221195) (lf 221195)) (node (lf 4228243499) (lf 918844280918343752) (lf 4228243499) (lf 4228243499)) (node (lf 52233044189211) (lf 1130514568150859812) (lf 52233044189211) (lf 52233044189211)) (lf 3162383)) (node (node (lf 10403111059) (lf 8456585256) (lf 10403111059) (lf 10403111059)) (node (lf 11585104751532957843482) (lf 13691076684) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 13134604257418382426148) (lf 1130534362850115672) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3490133)) (node (node (lf 14832345229) (lf 1035922480751755308) (lf 14832345229) (lf 14832345229)) (node (lf 1646665) (lf 15033172058) (lf 1646665) (lf 1646665)) (node (lf 1957999) (lf 7969930269934786052116) (lf 1957999) (lf 1957999)) (lf 10469212171)) (node (node (lf 88859811084653856798556166) (lf 16643981364) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 53331750395921) (lf 1130531058946473992) (lf 53331750395921) (lf 53331750395921)) (lf 141303956299993) (lf 16643981323)))) (node (node (node (node (lf 155655) (lf 1008892084880834588) (lf 155655) (lf 155655)) (node (lf 58827831894059) (lf 12482953274) (lf 58827831894059) (lf 58827831894059)) (node (lf 5839151171) (lf 1044912087619141644) (lf 5839151171) (lf 5839151171)) (lf 2056429)) (node (node (lf 253969) (lf 426024) (lf 253969) (lf 253969)) (node (lf 11215841098488869093392) (lf 8412724213885960978504) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6241755165) (lf 1130507971483648042) (lf 6241755165) (lf 6241755165)) (lf 3227943)) (node (node (lf 1302679) (lf 900814490588217388) (lf 1302679) (lf 1302679)) (node (lf 12953575583) (lf 8486511196778003169364) (lf 12953575583) (lf 12953575583)) (node (lf 15504007335) (lf 6051198665889813790732) (lf 15504007335) (lf 15504007335)) (lf 3539297)) (node (node (lf 1581215) (lf 109959619084340) (lf 1581215) (lf 1581215)) (node (lf 99739700883462732043010058) (lf 136354475212896) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1007715) (lf 999900283486847014) (lf 1007715) (lf 1007715)) (lf 102263910252602))) (node (node (node (lf 1409359877) (lf 109961632350236) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131685) (lf 900825484362317888) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232775720983) (lf 1130507970141470742) (lf 52232775720983) (lf 52232775720983)) (lf 14093884496544902529118)) (node (node (lf 1695903) (lf 1008918473160097832) (lf 1695903) (lf 1695903)) (node (lf 12550824099) (lf 954875278302806092) (lf 12550824099) (lf 12550824099)) (node (lf 15034212558) (lf 138001461477438) (lf 15034212558) (lf 15034212558)) (lf 3424565)) (node (node (lf 972878684649324680) (lf 8486457131592242069548) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12953559217) (lf 1117009264277127252) (lf 12953559217) (lf 12953559217)) (node (lf 13282128667113555558440) (lf 7453178237092054122508) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3482023)) (node (node (lf 2886000675) (lf 1117009263874179124) (lf 2886000675) (lf 2886000675)) (node (lf 114912724082829) (lf 16644030584) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056419) (lf 999913478834339920) (lf 2056419) (lf 2056419)) (lf 1008918476045942860))) (node (node (node (lf 188423) (lf 116558702215196) (lf 188423) (lf 188423)) (node (lf 6936768500368374268044) (lf 105561572687936) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 66526963769417) (lf 1130531060154433562) (lf 66526963769417) (lf 66526963769417)) (lf 3514795)) (node (node (lf 14026940553) (lf 123151745499176) (lf 14026940553) (lf 14026940553)) (node (lf 1107986675349635222) (lf 1117004865827717196) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 9445746397716005191888) (lf 1130522267282505802) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3547567)) (node (node (lf 1286173) (lf 1116987273641672748) (lf 1286173) (lf 1286173)) (node (lf 15369674885) (lf 1117018059967332438) (lf 15369674885) (lf 15369674885)) (node (lf 109412288176133265261412394) (lf 7969786150348663422988) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3441021)) (node (node (lf 55528894308389) (lf 123152416636980) (lf 55528894308389) (lf 55528894308389)) (node (lf 1712335) (lf 1130496974085505032) (lf 1712335) (lf 1712335)) (lf 8121147479) (lf 1138778))) (node (node (node (lf 1269899) (lf 85770363551772) (lf 1269899) (lf 1269899)) (node (lf 7449600047) (lf 112163608428616) (lf 7449600047) (lf 7449600047)) (node (lf 50033349713947) (lf 1130534359360454692) (lf 50033349713947) (lf 50033349713947)) (lf 3293455)) (node (node (lf 7748434236364146507923) (lf 900814488306352172) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227824150620029082) (lf 13691240524) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15906676901) (lf 5460866824533992112136) (lf 15906676901) (lf 15906676901)) (lf 3424599)) (node (node (lf 4228112411) (lf 136350985551916) (lf 4228112411) (lf 4228112411)) (node (lf 57730333745161) (lf 15301640282) (lf 57730333745161) (lf 57730333745161)) (node (lf 69826438324271) (lf 828753601907441700) (lf 69826438324271) (lf 69826438324271)) (lf 94567328481320)) (node (node (lf 127005338427555) (lf 9150449853951027707962) (lf 127005338427555) (lf 127005338427555)) (node (lf 12396644407632502292496) (lf 666609718919331852) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 9445854497302812360920) (lf 918820090991149084)))) (node (node (node (node (lf 548883) (lf 7527109337371195686940) (lf 548883) (lf 548883)) (node (lf 90068884532267570048622602) (lf 102261695660090) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1744981) (lf 1130496974890811412) (lf 1744981) (lf 1744981)) (lf 2105581)) (node (node (lf 385055) (lf 1008908577555300392) (lf 385055) (lf 385055)) (node (lf 106114751766673) (lf 1008916276150272072) (lf 106114751766673) (lf 106114751766673)) (node (lf 14832804045) (lf 1130525563669954602) (lf 14832804045) (lf 14832804045)) (lf 3457321)) (node (node (lf 1237129) (lf 7822338316140471222316) (lf 1237129) (lf 1237129)) (node (lf 1581121) (lf 1026937270387376212) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266394278) (lf 828743704692031500) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3457381)) (node (node (lf 1843357) (lf 1008918473160097844) (lf 1843357) (lf 1843357)) (node (lf 113263389532298) (lf 15301689444) (lf 113263389532298) (lf 113263389532298)) (node (lf 811059) (lf 7453277332776530870314) (lf 811059) (lf 811059)) (lf 102263910547514))) (node (node (node (lf 2483200005) (lf 8265060165114212745244) (lf 2483200005) (lf 2483200005)) (node (lf 26941055082509) (lf 918839882871832640) (lf 26941055082509) (lf 26941055082509)) (node (lf 103367511432038939215151126) (lf 1130534358420930582) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17249018081)) (node (node (lf 1140957193) (lf 112158642372648) (lf 1140957193) (lf 1140957193)) (node (lf 11363716796102272647188) (lf 112156226535500) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 123160269275294) (lf 138003206307928) (lf 123160269275294) (lf 123160269275294)) (lf 3359035)) (node (node (lf 50031738740763) (lf 954857687458938924) (lf 50031738740763) (lf 50031738740763)) (node (lf 9445602264933595545776) (lf 737366) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 136904835899593) (lf 7969732107153134878732) (lf 136904835899593) (lf 136904835899593)) (lf 3375481)) (node (node (lf 11476967587) (lf 125351037157428) (lf 11476967587) (lf 11476967587)) (node (lf 14027432077) (lf 138001460928574) (lf 14027432077) (lf 14027432077)) (node (lf 1859763) (lf 1071975470918910040) (lf 1859763) (lf 1859763)) (lf 116554004594699))) (node (node (node (lf 9740061023700435124228) (lf 1008892084881113116) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8707709974640019669132) (lf 125357211287616) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 136903762026697) (lf 1130496975964553252) (lf 136903762026697) (lf 136903762026697)) (lf 3227913)) (node (node (lf 1204243) (lf 123152416636968) (lf 1204243) (lf 1204243)) (node (lf 16711688377) (lf 123158993305676) (lf 16711688377) (lf 16711688377)) (node (lf 7181492323) (lf 1071967769841221706) (lf 7181492323) (lf 7181492323)) (lf 3178833)) (node (node (lf 1279072873654468620) (lf 9150593961442522431532) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 125358554284164) (lf 868438) (lf 125358554284164) (lf 125358554284164)) (node (lf 7315742797) (lf 7453340366678639755276) (lf 7315742797) (lf 7315742797)) (lf 3359103)) (node (node (lf 125905692565637) (lf 125351439925300) (lf 125905692565637) (lf 125905692565637)) (node (lf 14966972619) (lf 138001058430984) (lf 14966972619) (lf 14966972619)) (lf 16712130791) (lf 123153758814219))) (node (node (node (lf 42334217805837) (lf 94563771711528) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040468655) (lf 116561655005256) (lf 16040468655) (lf 16040468655)) (node (lf 104576584816600607743361050) (lf 134702523793446) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3211543)) (node (node (lf 10182981046450943836164) (lf 94565113954348) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953559227) (lf 1035944469373567060) (lf 12953559227) (lf 12953559227)) (node (lf 61029808365607) (lf 7969741112153366380552) (lf 61029808365607) (lf 61029808365607)) (lf 3391835)) (node (node (lf 6375858207) (lf 12482723892) (lf 6375858207) (lf 6375858207)) (node (lf 1646729) (lf 136347495776346) (lf 1646729) (lf 1646729)) (node (lf 13503584176538181550126) (lf 8560054952304818077732) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 1138728)) (node (node (lf 26940786663461) (lf 109963645616186) (lf 26940786663461) (lf 26940786663461)) (node (lf 123709085573321) (lf 1130493675819008012) (lf 123709085573321) (lf 123709085573321)) (lf 9445854496202495295672) (lf 1008892084880736284)))) (node (node (node (node (lf 1204357) (lf 7822284264148849655836) (lf 1204357) (lf 1204357)) (node (lf 102815948431523) (lf 123157785346106) (lf 102815948431523) (lf 102815948431523)) (node (lf 12544308438262509879316) (lf 1130517865612050452) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 2007261)) (node (node (lf 1187979) (lf 102263037575208) (lf 1187979) (lf 1187979)) (node (lf 864788446912544912) (lf 13422641224) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 69825498701915) (lf 138001058758704) (lf 69825498701915) (lf 69825498701915)) (lf 3309867)) (node (node (lf 14564139159) (lf 8412634126500250615852) (lf 14564139159) (lf 14564139159)) (node (lf 106115691421873) (lf 1035944469642133588) (lf 106115691421873) (lf 106115691421873)) (node (lf 57731273498665) (lf 7969660049559096819724) (lf 57731273498665) (lf 57731273498665)) (lf 3457383)) (node (node (lf 1581201) (lf 1117004865827602484) (lf 1581201) (lf 1581201)) (node (lf 1679437) (lf 15301853284) (lf 1679437) (lf 1679437)) (node (lf 2056437) (lf 8560289142783976652842) (lf 2056437) (lf 2056437)) (lf 918844284475113544))) (node (node (node (lf 1122437) (lf 112160655638556) (lf 1122437) (lf 1122437)) (node (lf 11068532857727317475340) (lf 918839885556187200) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 48934106603593) (lf 1130500273828397082) (lf 48934106603593) (lf 48934106603593)) (lf 3187075)) (node (node (lf 5435957257) (lf 14227767336) (lf 5435957257) (lf 5435957257)) (node (lf 12819308695) (lf 13690912844) (lf 12819308695) (lf 12819308695)) (node (lf 12986944728738600517712) (lf 138004682702958) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3277119)) (node (node (lf 85232590957989897410068490) (lf 1035922479141011500) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15369609417) (lf 1035951066443415638) (lf 15369609417) (lf 15369609417)) (node (lf 136355080077512) (lf 828755799320117260) (lf 136355080077512) (lf 136355080077512)) (lf 3473785)) (node (node (lf 15235080355) (lf 136347495612468) (lf 15235080355) (lf 15235080355)) (node (lf 1695823) (lf 1130480481410842632) (lf 1695823) (lf 1695823)) (node (lf 958565) (lf 8191327257303536304202) (lf 958565) (lf 958565)) (lf 116556688949259))) (node (node (node (lf 9740205152083120300038) (lf 10469687324) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 3288719399) (lf 136352327729216) (lf 3288719399) (lf 3288719399)) (node (lf 15101272265) (lf 134702523777060) (lf 15101272265) (lf 15101272265)) (lf 3178765)) (node (node (lf 5570224147) (lf 1117018059967332392) (lf 5570224147) (lf 5570224147)) (node (lf 34638576050203) (lf 125358016593996) (lf 34638576050203) (lf 34638576050203)) (node (lf 1876069) (lf 1130534362313244752) (lf 1876069) (lf 1876069)) (lf 3375445)) (node (node (lf 86322065875085) (lf 9150611975841031946284) (lf 86322065875085) (lf 86322065875085)) (node (lf 15436726472) (lf 1032278) (lf 15436726472) (lf 15436726472)) (node (lf 7315497005) (lf 828753600833699860) (lf 7315497005) (lf 7315497005)) (lf 3506559)) (node (node (lf 125355399856260) (lf 15435874356) (lf 125355399856260) (lf 125355399856260)) (node (lf 16040845519) (lf 1103500665089097736) (lf 16040845519) (lf 16040845519)) (lf 13872496543863466164312) (lf 15436177510))) (node (node (node (lf 95118293082253) (lf 94565113888808) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819226791) (lf 109958277021768) (lf 12819226791) (lf 12819226791)) (node (lf 6241869909) (lf 1130517866820010022) (lf 6241869909) (lf 6241869909)) (lf 3195163)) (node (node (lf 14295474325) (lf 837764095804915756) (lf 14295474325) (lf 14295474325)) (node (lf 12953559197) (lf 116556688965716) (lf 12953559197) (lf 12953559197)) (node (lf 15638257891) (lf 909828288926007304) (lf 15638257891) (lf 15638257891)) (lf 3539291)) (node (node (lf 1826975) (lf 918844280247222324) (lf 1826975) (lf 1826975)) (node (lf 15638012041) (lf 1026943867457142880) (lf 15638012041) (lf 15638012041)) (node (lf 131407076245678) (lf 999900283352629284) (lf 131407076245678) (lf 131407076245678)) (lf 11543863340)) (node (node (lf 57727112241161) (lf 112162668904506) (lf 57727112241161) (lf 57727112241161)) (node (lf 941365585509941392) (lf 134702523580428) (lf 941365585509941392) (lf 941365585509941392)) (lf 1007707) (lf 7527046286976412385308))))) (node (node (node (node (node (lf 155653) (lf 954848888547082268) (lf 155653) (lf 155653)) (node (lf 10920940892388331913224) (lf 102260621885498) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 5839167571) (lf 1103500665357533196) (lf 5839167571) (lf 5839167571)) (lf 893021)) (node (node (lf 7527046280383705464964) (lf 116553870114856) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941189365801) (lf 109958277054536) (lf 26941189365801) (lf 26941189365801)) (node (lf 6510321693) (lf 1130534359494672422) (lf 6510321693) (lf 6510321693)) (lf 3227941)) (node (node (lf 10256777031044682629126) (lf 900814489246040108) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11732696719620923834398) (lf 1117009263874228308) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 135805324288167) (lf 8191327221019652587528) (lf 135805324288167) (lf 135805324288167)) (lf 3440993)) (node (node (lf 14966579351) (lf 109958276907060) (lf 14966579351) (lf 14966579351)) (node (lf 58829979623499) (lf 15033253984) (lf 58829979623499) (lf 58829979623499)) (node (lf 974947) (lf 909828290939273254) (lf 974947) (lf 974947)) (lf 900822189384204346))) (node (node (node (lf 89070240874628) (lf 900805693421453340) (lf 89070240874628) (lf 89070240874628)) (node (lf 837764100167843978) (lf 102263037968442) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14564368533) (lf 1130496975025029142) (lf 14564368533) (lf 14564368533)) (lf 69826975227999)) (node (node (lf 1433739) (lf 13422362664) (lf 1433739) (lf 1433739)) (node (lf 1532083) (lf 954875277229064268) (lf 1532083) (lf 1532083)) (node (lf 69825364451359) (lf 1103509463866605616) (lf 69825364451359) (lf 69825364451359)) (lf 3309873)) (node (node (lf 1515657) (lf 954857684774584364) (lf 1515657) (lf 1515657)) (node (lf 141300197744817) (lf 116556689129556) (lf 141300197744817) (lf 141300197744817)) (node (lf 66527500738601) (lf 6272586616372495335436) (lf 66527500738601) (lf 66527500738601)) (lf 3285391)) (node (node (lf 1335331) (lf 1035944469373550644) (lf 1335331) (lf 1335331)) (node (lf 12249124504285802504266) (lf 16643981418) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 2023651) (lf 8781623053369664536624) (lf 2023651) (lf 2023651)) (lf 954875280517398604))) (node (node (node (lf 1220741) (lf 8265096193911231774748) (lf 1220741) (lf 1220741)) (node (lf 97318390243469) (lf 105560230510656) (lf 97318390243469) (lf 97318390243469)) (node (lf 53332287332425) (lf 1130517866014703642) (lf 53332287332425) (lf 53332287332425)) (lf 3318163)) (node (node (lf 14026940557) (lf 7114244136) (lf 14026940557) (lf 14026940557)) (node (lf 855785096216887446) (lf 1035940071327088716) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 17248821471) (lf 1130531062570352702) (lf 17248821471) (lf 17248821471)) (lf 3440961)) (node (node (lf 837756402579759242) (lf 1008900880974168108) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 15369674957) (lf 1035953265466703958) (lf 15369674957) (lf 15369674957)) (node (lf 61030076604459) (lf 8560054939110678544396) (lf 61030076604459) (lf 61030076604459)) (lf 3375485)) (node (node (lf 55528894275619) (lf 737332) (lf 55528894275619) (lf 55528894275619)) (node (lf 7449731147) (lf 1130493675550572552) (lf 7449731147) (lf 7449731147)) (lf 2007253) (lf 123154631229530))) (node (node (node (lf 352267) (lf 125354795368476) (lf 352267) (lf 352267)) (node (lf 7449468971) (lf 918844281186779208) (lf 7449468971) (lf 7449468971)) (node (lf 51133398212635) (lf 1130517866685792292) (lf 51133398212635) (lf 51133398212635)) (lf 3211535)) (node (node (lf 14161207443) (lf 16643981352) (lf 14161207443) (lf 14161207443)) (node (lf 11585104749883086422042) (lf 1117004865827848268) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 13134604257418583777316) (lf 1130534363252768862) (lf 13134604257418583777316) (lf 13134604257418583777316)) (lf 3539285)) (node (node (lf 8117414155484147122316) (lf 11543593004) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57730333810761) (lf 1117015860944044122) (lf 57730333810761) (lf 57730333810761)) (node (lf 69826438324327) (lf 828753600967917590) (lf 69826438324327) (lf 69826438324327)) (lf 10470121500)) (node (node (lf 10847144907794660253702) (lf 1032244) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 53331750363153) (lf 1130534357481406472) (lf 53331750363153) (lf 53331750363153)) (lf 141303956185305) (lf 16644137080)))) (node (node (node (node (lf 155659) (lf 10469408796) (lf 155659) (lf 155659)) (node (lf 58827831861283) (lf 1116994970223034426) (lf 58827831861283) (lf 58827831861283)) (node (lf 5839151123) (lf 1130534357749841932) (lf 5839151123) (lf 5839151123)) (lf 2056413)) (node (node (lf 647185) (lf 136347495333928) (lf 647185) (lf 647185)) (node (lf 11215908654132681342992) (lf 1008916274808094792) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15101305045) (lf 1130514568553513002) (lf 15101305045) (lf 15101305045)) (lf 3260711)) (node (node (lf 1237141) (lf 109962706092076) (lf 1237141) (lf 1237141)) (node (lf 12819325103) (lf 123159530176596) (lf 12819325103) (lf 12819325103)) (node (lf 16577847527) (lf 6124985642184786214924) (lf 16577847527) (lf 16577847527)) (lf 3375461)) (node (node (lf 1843359) (lf 954875276826345524) (lf 1843359) (lf 1843359)) (node (lf 99740291179273090748661770) (lf 15033417824) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1007699) (lf 1044936279760633894) (lf 1007699) (lf 1007699)) (lf 102263910383674))) (node (node (node (lf 2483101701) (lf 7822338307344378200092) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131661) (lf 8265042170506912530496) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232641470487) (lf 1130514567211335702) (lf 52232641470487) (lf 52232641470487)) (lf 14093884496544902529086)) (node (node (lf 1695919) (lf 112157300195368) (lf 1695919) (lf 1695919)) (node (lf 12550824083) (lf 116561923440716) (lf 12550824083) (lf 12550824083)) (node (lf 123160269275294) (lf 138002266783818) (lf 123160269275294) (lf 123160269275294)) (lf 3473717)) (node (node (lf 1269787) (lf 954857686116761644) (lf 1269787) (lf 1269787)) (node (lf 12953526449) (lf 123151745499222) (lf 12953526449) (lf 12953526449)) (node (lf 136904835916005) (lf 8191048000041778364428) (lf 136904835916005) (lf 136904835916005)) (lf 3359091)) (node (node (lf 3422904355) (lf 116556688949300) (lf 3422904355) (lf 3422904355)) (node (lf 13758980237) (lf 137999850315814) (lf 13758980237) (lf 13758980237)) (node (lf 2056403) (lf 1044949475108126800) (lf 2056403) (lf 2056403)) (lf 13690830859))) (node (node (node (lf 319495) (lf 9150539909450900865052) (lf 319495) (lf 319495)) (node (lf 8707709976289488486564) (lf 12885639232) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12691792317210438565960) (lf 1130534358689366042) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3383707)) (node (node (lf 1450129) (lf 7114276904) (lf 1450129) (lf 1450129)) (node (lf 1107989974287171734) (lf 112158642487372) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1859683) (lf 1130525565817438282) (lf 1859683) (lf 1859683)) (lf 3195211)) (node (node (lf 15944730714125) (lf 94566456442924) (lf 15944730714125) (lf 15944730714125)) (node (lf 125358554317000) (lf 125352782102614) (lf 125358554317000) (lf 125358554317000)) (node (lf 109412288167125515646877738) (lf 8560081960708442816524) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3473789)) (node (node (lf 55528894341157) (lf 15033172020) (lf 55528894341157) (lf 55528894341157)) (node (lf 14966989007) (lf 1103478674856214536) (lf 14966989007) (lf 14966989007)) (lf 8523800679) (lf 8456454155))) (node (node (node (lf 1400971) (lf 136349911810076) (lf 1400971) (lf 1400971)) (node (lf 11879702699) (lf 918844283602698312) (lf 11879702699) (lf 11879702699)) (node (lf 104576584825608357357961290) (lf 1130496976098770982) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3195157)) (node (node (lf 1220629) (lf 918828887084269612) (lf 1220629) (lf 1220629)) (node (lf 9224227824150619963546) (lf 116554273046612) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9003074085041039229092) (lf 828752500516749320) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3178841)) (node (node (lf 6375596059) (lf 11543756844) (lf 6375596059) (lf 6375596059)) (node (lf 1712329) (lf 125352782102618) (lf 1712329) (lf 1712329)) (node (lf 69826438291535) (lf 7969741127546529169444) (lf 69826438291535) (lf 69826438291535)) (lf 126453166161960)) (node (node (lf 15503515811) (lf 7822320309438543102010) (lf 15503515811) (lf 15503515811)) (node (lf 12396644407632502259728) (lf 1130484879725854732) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 9445854497302812360888) (lf 954848888546983964)))) (node (node (node (node (lf 548899) (lf 8264979100320919928860) (lf 548899) (lf 548899)) (node (lf 90068884532267569981440010) (lf 12482986042) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 51132995624981) (lf 134702523645972) (lf 51132995624981) (lf 51132995624981)) (lf 2105565)) (node (node (lf 647199) (lf 102261695397928) (lf 647199) (lf 647199)) (node (lf 864788446912544912) (lf 1026930673317609544) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14832803997) (lf 1103509463463952426) (lf 14832803997) (lf 14832803997)) (lf 3195179)) (node (node (lf 1515671) (lf 918828887755554860) (lf 1515671) (lf 1515671)) (node (lf 175926223028272) (lf 125358553464916) (lf 175926223028272) (lf 175926223028272)) (node (lf 1908841) (lf 7010429357724455305228) (lf 1908841) (lf 1908841)) (lf 3506533)) (node (node (lf 12953297041) (lf 1026932871938015284) (lf 12953297041) (lf 12953297041)) (node (lf 113263389532298) (lf 1117018059967381604) (lf 113263389532298) (lf 113263389532298)) (node (lf 679987) (lf 7969786166841337839658) (lf 679987) (lf 679987)) (lf 105558888153099))) (node (node (node (lf 9463472261) (lf 8412634117704157593628) (lf 9463472261) (lf 9463472261)) (node (lf 59926672416781) (lf 918839884214009920) (lf 59926672416781) (lf 59926672416781)) (node (lf 12618104422856315822102) (lf 1130493676758532122) (lf 12618104422856315822102) (lf 12618104422856315822102)) (lf 17249018049)) (node (node (lf 3288473613) (lf 116554004594728) (lf 3288473613) (lf 3288473613)) (node (lf 1387172460461588500) (lf 1008918473160179788) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14966964382) (lf 138003608961118) (lf 14966964382) (lf 14966964382)) (lf 3391803)) (node (node (lf 85231410240267290920763402) (lf 94564040491052) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5570650179) (lf 136347495645270) (lf 5570650179) (lf 5570650179)) (node (lf 136355080093924) (lf 8560027917512914272268) (lf 136355080093924) (lf 136355080093924)) (lf 3408249)) (node (node (lf 12013838499) (lf 126450683002932) (lf 12013838499) (lf 12013838499)) (node (lf 14832738445) (lf 138002266234954) (lf 14832738445) (lf 14832738445)) (node (lf 1728691) (lf 1044957171689521246) (lf 1728691) (lf 1728691)) (lf 116554273030155))) (node (node (node (lf 9740205138888510980100) (lf 1026906483659030556) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8707709976289488437388) (lf 126456722931776) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14564368585) (lf 1103478676735262756) (lf 14564368585) (lf 14564368585)) (lf 3260681)) (node (node (lf 1543675923) (lf 15033172008) (lf 1543675923) (lf 1543675923)) (node (lf 2039993) (lf 9150593979034708475980) (lf 2039993) (lf 2039993)) (node (lf 15504023779) (lf 1130534361910591562) (lf 15504023779) (lf 15504023779)) (lf 3211601)) (node (node (lf 1279072873654419468) (lf 1008900882987483180) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 125358554316932) (lf 136347495776342) (lf 125358554316932) (lf 125358554316932)) (node (lf 7315742765) (lf 8191264172823892541452) (lf 7315742765) (lf 7315742765)) (lf 3383707)) (node (node (lf 94569074278532) (lf 15301640244) (lf 94569074278532) (lf 94569074278532)) (node (lf 16040714443) (lf 1130507969201946632) (lf 16040714443) (lf 16040714443)) (lf 2040055) (lf 15301640203))) (node (node (node (lf 80999653353768227677749252) (lf 94564040146984) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11745452199) (lf 9150539933640156676168) (lf 11745452199) (lf 11745452199)) (node (lf 104576584825607806998102042) (lf 138001058676774) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3227927)) (node (node (lf 10537312403) (lf 11543150636) (lf 10537312403) (lf 10537312403)) (node (lf 12685107373) (lf 116555346788436) (lf 12685107373) (lf 12685107373)) (node (lf 65428391780391) (lf 828755799051681800) (lf 65428391780391) (lf 65428391780391)) (lf 3440987)) (node (node (lf 1302683) (lf 105560230330420) (lf 1302683) (lf 1302683)) (node (lf 14564335817) (lf 8456585306) (lf 14564335817) (lf 14564335817)) (node (lf 16040902862) (lf 828759099465662500) (lf 16040902862) (lf 16040902862)) (lf 900814492802809900)) (node (node (lf 22542605918217) (lf 918836584605384762) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724066449) (lf 1130494775330652172) (lf 114912724066449) (lf 114912724066449)) (lf 2056315) (lf 85769020833820)))) (node (node (node (node (lf 1335429) (lf 864776896402423836) (lf 1335429) (lf 1335429)) (node (lf 102816082649251) (lf 125356808634426) (lf 102816082649251) (lf 102816082649251)) (node (lf 12544308438262711230484) (lf 1130534358286712852) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 2007229)) (node (node (lf 1302673) (lf 12885426216) (lf 1302673) (lf 1302673)) (node (lf 105564995960976) (lf 109959619362888) (lf 105564995960976) (lf 105564995960976)) (node (lf 69825498701911) (lf 1130507971886301232) (lf 69825498701911) (lf 69825498701911)) (lf 3457325)) (node (node (lf 1220745) (lf 918828889097732140) (lf 1220745) (lf 1220745)) (node (lf 12953575613) (lf 126458065109076) (lf 12953575613) (lf 12953575613)) (node (lf 66527500755017) (lf 8191020978444014092300) (lf 66527500755017) (lf 66527500755017)) (lf 3309929)) (node (node (lf 1843345) (lf 112158642372660) (lf 1843345) (lf 1843345)) (node (lf 51132727140427) (lf 15435907174) (lf 51132727140427) (lf 51132727140427)) (node (lf 2007267) (lf 909828291610361904) (lf 2007267) (lf 2007267)) (lf 109957203165195))) (node (node (node (lf 10000375941) (lf 9150503880653881835548) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292645) (lf 954868680159297600) (lf 97318390292645) (lf 97318390292645)) (node (lf 66526426882133) (lf 134702523695130) (lf 66526426882133) (lf 66526426882133)) (lf 3195139)) (node (node (lf 5436219409) (lf 1117009263874179112) (lf 5436219409) (lf 5436219409)) (node (lf 12416508055) (lf 1117004865827684428) (lf 12416508055) (lf 12416508055)) (node (lf 1585320401457348696) (lf 1130514569895690302) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3309887)) (node (node (lf 102815008792731) (lf 94565114232876) (lf 102815008792731) (lf 102815008792731)) (node (lf 13758963845) (lf 123152416637014) (lf 13758963845) (lf 13758963845)) (node (lf 61030211084363) (lf 7010528436916257636364) (lf 61030211084363) (lf 61030211084363)) (lf 3506553)) (node (node (lf 12013887651) (lf 8456421428) (lf 12013887651) (lf 12013887651)) (node (lf 5436465227) (lf 1130484879457419272) (lf 5436465227) (lf 5436465227)) (node (lf 958549) (lf 8560262138778398425162) (lf 958549) (lf 958549)) (lf 6040502283))) (node (node (node (lf 109960827576452) (lf 85769021243420) (lf 109960827576452) (lf 109960827576452)) (node (lf 4228259887) (lf 12885934144) (lf 4228259887) (lf 4228259887)) (node (lf 16711950553) (lf 101166076616740) (lf 16711950553) (lf 16711950553)) (lf 3195149)) (node (node (lf 10403094675) (lf 15435874344) (lf 10403094675) (lf 10403094675)) (node (lf 32439015923739) (lf 1026932873683042380) (lf 32439015923739) (lf 32439015923739)) (node (lf 13134604257418583777378) (lf 1130525566756962392) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3391829)) (node (node (lf 10537312397) (lf 1026915281496997932) (lf 10537312397) (lf 10537312397)) (node (lf 1884360) (lf 136347898544214) (lf 1884360) (lf 1884360)) (node (lf 15906676941) (lf 8191120062033862934548) (lf 15906676941) (lf 15906676941)) (lf 3539327)) (node (node (lf 125355869642884) (lf 868404) (lf 125355869642884) (lf 125355869642884)) (node (lf 1712209) (lf 1130522262853320712) (lf 1712209) (lf 1712209)) (lf 1693419988264583272) (lf 868363))) (node (node (node (lf 95118293049477) (lf 11543085096) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452263) (lf 13422477384) (lf 16040452263) (lf 16040452263)) (node (lf 6241869901) (lf 1130522264866586662) (lf 6241869901) (lf 6241869901)) (lf 3375389)) (node (node (lf 14295408773) (lf 102266124582956) (lf 14295408773) (lf 14295408773)) (node (lf 12684992669) (lf 1008922871206723668) (lf 12684992669) (lf 12684992669)) (node (lf 128108608643239) (lf 972878683709308936) (lf 128108608643239) (lf 128108608643239)) (lf 3277151)) (node (node (lf 10671579287) (lf 954873077803057204) (lf 10671579287) (lf 10671579287)) (node (lf 14027399305) (lf 125359358771296) (lf 14027399305) (lf 14027399305)) (node (lf 974965) (lf 828755801064947750) (lf 974965) (lf 974965)) (lf 1116987274916986924)) (node (node (lf 26940786647049) (lf 9150503897146556252218) (lf 26940786647049) (lf 26940786647049)) (node (lf 1008921229322190992) (lf 138001058463756) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 1007675) (lf 7822194192156302082076))))) (node (node (node (node (node (lf 286725) (lf 85767678754844) (lf 286725) (lf 286725)) (node (lf 1400875) (lf 1008908577555529786) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 1130525561656688652) (lf 6107603027) (lf 6107603027)) (lf 1711434936395595868)) (node (node (lf 7527046286980976582794) (lf 5771788328) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 35737416605737) (lf 13422510152) (lf 35737416605737) (lf 35737416605737)) (node (lf 6241820749) (lf 1130500274902138922) (lf 6241820749) (lf 6241820749)) (lf 3162407)) (node (node (lf 10256777031044682629126) (lf 8265042159511796252716) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11732696719070832476190) (lf 116556688998484) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15638257831) (lf 5534689831825006821388) (lf 15638257831) (lf 15638257831)) (lf 3490145)) (node (node (lf 14966841503) (lf 13422362676) (lf 14966841503) (lf 14966841503)) (node (lf 58829979639883) (lf 1117015860944126048) (lf 58829979639883) (lf 58829979639883)) (node (lf 974931) (lf 936849888703545382) (lf 974931) (lf 974931)) (lf 102260353220619))) (node (node (node (lf 1089541) (lf 8265042150715703230492) (lf 1089541) (lf 1089541)) (node (lf 837765199679471754) (lf 136351925076026) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14832803989) (lf 1130500273559961622) (lf 14832803989) (lf 14832803989)) (lf 69826975227967)) (node (node (lf 1695883) (lf 954875276826345512) (lf 1695883) (lf 1695883)) (node (lf 1466531) (lf 8265096220299510841420) (lf 1466531) (lf 1466531)) (node (lf 105785658228184424664121374) (lf 1130531061630828592) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3375413)) (node (node (lf 1777801) (lf 954857685043019820) (lf 1777801) (lf 1777801)) (node (lf 17248559295) (lf 136353669906516) (lf 17248559295) (lf 17248559295)) (node (lf 57731139051561) (lf 828747003226963980) (lf 57731139051561) (lf 57731139051561)) (lf 3309935)) (node (node (lf 2617548835) (lf 116555346772020) (lf 2617548835) (lf 2617548835)) (node (lf 12249124504285601153036) (lf 1032298) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 2023635) (lf 972881985465417790) (lf 2023635) (lf 2023635)) (lf 112156226453515))) (node (node (node (lf 1351813) (lf 8486457122796149047324) (lf 1351813) (lf 1351813)) (node (lf 103915460010125) (lf 12885606464) (lf 103915460010125) (lf 103915460010125)) (node (lf 66526963769429) (lf 1130522264061280282) (lf 66526963769429) (lf 66526963769429)) (lf 3416479)) (node (node (lf 1187977) (lf 704552) (lf 1187977) (lf 1187977)) (node (lf 1107989974287270054) (lf 112157300310092) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 15101272273) (lf 1130534361105285182) (lf 15101272273) (lf 15101272273)) (lf 3506497)) (node (node (lf 837755303000948874) (lf 94565114265644) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 14295867525) (lf 125351439925334) (lf 14295867525) (lf 14295867525)) (node (lf 109412288176133265261609034) (lf 8781415867995595816972) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3391869)) (node (node (lf 29140078370853) (lf 136347495645236) (lf 29140078370853) (lf 29140078370853)) (node (lf 7449862223) (lf 1103473177297993736) (lf 7449862223) (lf 7449862223)) (lf 8523817079) (lf 9329000538))) (node (node (node (lf 614411) (lf 126454307012636) (lf 614411) (lf 614411)) (node (lf 4228243495) (lf 8265060189303468556360) (lf 4228243495) (lf 4228243495)) (node (lf 52232909905947) (lf 1130525563267301412) (lf 52232909905947) (lf 52232909905947)) (lf 3244303)) (node (node (lf 12013756563) (lf 1032232) (lf 12013756563) (lf 12013756563)) (node (lf 105015911211163) (lf 112158642618444) (lf 105015911211163) (lf 105015911211163)) (node (lf 15369789605) (lf 1103512766159634536) (lf 15369789605) (lf 15369789605)) (lf 3359063)) (node (node (lf 1302559) (lf 1116987273641803820) (lf 1302559) (lf 1302559)) (node (lf 48933703852041) (lf 123153758814298) (lf 48933703852041) (lf 48933703852041)) (node (lf 61030076833871) (lf 828753601236353050) (lf 61030076833871) (lf 61030076833871)) (lf 94560953106439)) (node (node (lf 10847144907794593103878) (lf 136347898544180) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 101553310987325458780586000) (lf 666609718516678668) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 141303956185273) (lf 1032203)))) (node (node (node (node (lf 286731) (lf 85770363109404) (lf 286731) (lf 286731)) (node (lf 90067113590792198824411146) (lf 102263037804602) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14295916691) (lf 1130488178797658132) (lf 14295916691) (lf 14295916691)) (lf 2056381)) (node (node (lf 253963) (lf 864793387331960872) (lf 253963) (lf 253963)) (node (lf 11215908654132681310224) (lf 123158724870216) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 15101305037) (lf 1130517867088445482) (lf 15101305037) (lf 15101305037)) (lf 3309863)) (node (node (lf 10134659209) (lf 9150485875051465343020) (lf 10134659209) (lf 10134659209)) (node (lf 12819325087) (lf 9150593983432754987092) (lf 12819325087) (lf 12819325087)) (node (lf 16040911015) (lf 6272559594774731063308) (lf 16040911015) (lf 16040911015)) (lf 3391845)) (node (node (lf 1286289) (lf 112155958018100) (lf 1286289) (lf 1286289)) (node (lf 99740291233317385855918090) (lf 1117015861346893920) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1007667) (lf 1071957877524906022) (lf 1007667) (lf 1007667)) (lf 12482723851))) (node (node (node (lf 1409392645) (lf 918820091662532636) (lf 1409392645) (lf 1409392645)) (node (lf 24741897609229) (lf 109964048269376) (lf 24741897609229) (lf 24741897609229)) (node (lf 65427317907479) (lf 1130517865746268182) (lf 65427317907479) (lf 65427317907479)) (lf 14093884496544902398014)) (node (node (lf 927837191354318986) (lf 13690830888) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1387172460461703204) (lf 9150539935839179931724) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15034212510) (lf 138002669437008) (lf 15034212510) (lf 15034212510)) (lf 3506485)) (node (node (lf 50029725442067) (lf 116559775957036) (lf 50029725442067) (lf 50029725442067)) (node (lf 141300197695665) (lf 125351037190230) (lf 141300197695665) (lf 141300197695665)) (node (lf 128108608659657) (lf 8781343810401557757964) (lf 128108608659657) (lf 128108608659657)) (lf 3391859)) (node (node (lf 6644129827) (lf 6040502324) (lf 6644129827) (lf 6644129827)) (node (lf 14832771277) (lf 138000118751274) (lf 14832771277) (lf 14832771277)) (node (lf 2056371) (lf 999917876880851032) (lf 2056371) (lf 2056371)) (lf 13691347020))) (node (node (node (lf 1122313) (lf 954848891365916700) (lf 1122313) (lf 1122313)) (node (lf 8707655931444491223180) (lf 105561572720704) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 136904298930389) (lf 1103473179177041956) (lf 136904298930389) (lf 136904298930389)) (lf 3178761)) (node (node (lf 1712273) (lf 737320) (lf 1712273) (lf 1712273)) (node (lf 1107989973884518550) (lf 8412724216084984234060) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 6913040483) (lf 1103509465611436106) (lf 6913040483) (lf 6913040483)) (lf 3457357)) (node (node (lf 1279038238836817932) (lf 1008900881645305900) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 116561924391044) (lf 15435874390) (lf 116561924391044) (lf 116561924391044)) (node (lf 1941613) (lf 999900281742016524) (lf 1941613) (lf 1941613)) (lf 3506557)) (node (node (lf 88255274378863047984037892) (lf 1117015860944044084) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16040730831) (lf 1130500272620437512) (lf 16040730831) (lf 16040730831)) (lf 8523800663) (lf 9329164378))) (node (node (node (lf 1663115) (lf 10470015004) (lf 1663115) (lf 1663115)) (node (lf 11879702695) (lf 954873077937373256) (lf 11879702695) (lf 11879702695)) (node (lf 104576584825608357357961242) (lf 1103478676869480486) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3227925)) (node (node (lf 46732801187861) (lf 94563771777068) (lf 46732801187861) (lf 46732801187861)) (node (lf 9224218816401005428890) (lf 1008922871206690900) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1892455) (lf 7969732104954111623176) (lf 1892455) (lf 1892455)) (lf 3277145)) (node (node (lf 4228112407) (lf 1116987274044571692) (lf 4228112407) (lf 4228112407)) (node (lf 1777865) (lf 15435874394) (lf 1777865) (lf 1777865)) (node (lf 13503516619794991923246) (lf 828755800930730020) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 9329000488)) (node (node (lf 15503581351) (lf 900822186095870010) (lf 15503581351) (lf 15503581351)) (node (lf 114912858317001) (lf 1130485979237498892) (lf 114912858317001) (lf 114912858317001)) (lf 9445854497302812229816) (lf 85767678656540)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837755299711893532) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 96218878664867) (lf 102263037837370) (lf 96218878664867) (lf 96218878664867)) (node (lf 12544308438262711230546) (lf 138001058529300) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 2105533)) (node (node (lf 647215) (lf 12482723880) (lf 647215) (lf 647215)) (node (lf 105564995961004) (lf 125357748158536) (lf 105564995961004) (lf 105564995961004)) (node (lf 14832738461) (lf 1130531061228175402) (lf 14832738461) (lf 14832738461)) (lf 3244331)) (node (node (lf 1777815) (lf 918828888023990316) (lf 1777815) (lf 1777815)) (node (lf 21475369022) (lf 9150611997831264501844) (lf 21475369022) (lf 21475369022)) (node (lf 66527500755045) (lf 7453151215494289850380) (lf 66527500755045) (lf 66527500755045)) (lf 3539301)) (node (node (lf 15100780689) (lf 112157300195380) (lf 15100780689) (lf 15100780689)) (node (lf 13691871370) (lf 125352782151780) (lf 13691871370) (lf 13691871370)) (node (lf 111830139851395718072385586) (lf 8560081977201117233194) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 12885426187))) (node (node (node (lf 10000343173) (lf 8486421093999130017820) (lf 10000343173) (lf 10000343173)) (node (lf 59926403915789) (lf 112163071557696) (lf 59926403915789) (lf 59926403915789)) (node (lf 1777753) (lf 1130494776270176282) (lf 1777753) (lf 1777753)) (lf 17248821441)) (node (node (lf 5435957261) (lf 116554273030184) (lf 5435957261) (lf 5435957261)) (node (lf 12416606375) (lf 1026932871938097228) (lf 12416606375) (lf 12416606375)) (node (lf 1843297) (lf 134705745166440) (lf 1843297) (lf 1843297)) (lf 3506491)) (node (node (lf 85232590831888008332066826) (lf 1008900880974135340) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 6644392003) (lf 8456454230) (lf 6644392003) (lf 6644392003)) (node (lf 128108541542600) (lf 828753600296828940) (lf 128108541542600) (lf 128108541542600)) (lf 3424633)) (node (node (lf 11476983971) (lf 7114244148) (lf 11476983971) (lf 11476983971)) (node (lf 15906480269) (lf 138003608412254) (lf 15906480269) (lf 15906480269)) (node (lf 9224480056518695862450) (lf 1071984267011932264) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 116557561413716))) (node (node (node (lf 79791760605864921497911300) (lf 1035913683047989276) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1433647) (lf 12885770304) (lf 1433647) (lf 1433647)) (node (lf 16711885013) (lf 792723702625468452) (lf 16711885013) (lf 16711885013)) (lf 3293449)) (node (node (lf 1812111379) (lf 1117015860944044072) (lf 1812111379) (lf 1812111379)) (node (lf 16711688377) (lf 1008918475173527628) (lf 16711688377) (lf 16711688377)) (node (lf 15369789603) (lf 1130525566220091472) (lf 15369789603) (lf 15369789603)) (lf 3244369)) (node (node (lf 10537361557) (lf 1026915280154820652) (lf 10537361557) (lf 10537361557)) (node (lf 15503843529) (lf 8456585302) (lf 15503843529) (lf 15503843529)) (node (lf 7315693645) (lf 8781559983183671934988) (lf 7315693645) (lf 7315693645)) (lf 3408255)) (node (node (lf 125355869642914) (lf 1117018059967332404) (lf 125355869642914) (lf 125355869642914)) (node (lf 1827023) (lf 1130514566271811592) (lf 1827023) (lf 1827023)) (lf 2023655) (lf 15301959780))) (node (node (node (lf 81000833945388945089052676) (lf 1008900880973791272) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819226795) (lf 109957203279944) (lf 12819226795) (lf 12819226795)) (node (lf 1810525) (lf 1130507971215212582) (lf 1810525) (lf 1810525)) (lf 3277079)) (node (node (lf 14295408787) (lf 1116987273641361452) (lf 14295408787) (lf 14295408787)) (node (lf 12685107357) (lf 14227783764) (lf 12685107357) (lf 12685107357)) (node (lf 13208400242012188368994) (lf 828759097586614280) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3473755)) (node (node (lf 1302679) (lf 12885426228) (lf 1302679) (lf 1302679)) (node (lf 15638077641) (lf 16643981402) (lf 15638077641) (lf 15638077641)) (node (lf 16040902830) (lf 7969786163542802956324) (lf 16040902830) (lf 16040902830)) (lf 94567328989228)) (node (node (lf 26940786663433) (lf 8265060181606887161914) (lf 26940786663433) (lf 26940786663433)) (node (lf 123709085556881) (lf 1130496974353940492) (lf 123709085556881) (lf 123709085556881)) (lf 1040507) (lf 10469310492)))) (node (node (node (node (lf 1204363) (lf 105563585773596) (lf 1204363) (lf 1204363)) (node (lf 6862972516324592599178) (lf 126456320278586) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14564368595) (lf 1130488178931875862) (lf 14564368595) (lf 14564368595)) (lf 1941725)) (node (node (lf 1433745) (lf 954873077803057192) (lf 1433745) (lf 1433745)) (node (lf 105564995944592) (lf 136352864600136) (lf 105564995944592) (lf 105564995944592)) (node (lf 69825498701855) (lf 1130514568956166192) (lf 69825498701855) (lf 69825498701855)) (lf 3522861)) (node (node (lf 1515669) (lf 112161729380396) (lf 1515669) (lf 1515669)) (node (lf 106115691389105) (lf 1035944470984310868) (lf 106115691389105) (lf 106115691389105)) (node (lf 66527500754985) (lf 8559955859918876213260) (lf 66527500754985) (lf 66527500754985)) (lf 3359083)) (node (node (lf 1843393) (lf 116554004594740) (lf 1843393) (lf 1843393)) (node (lf 59928820162635) (lf 136354877866086) (lf 59928820162635) (lf 59928820162635)) (node (lf 2007251) (lf 972878686393663536) (lf 2007251) (lf 2007251)) (lf 109960491647048))) (node (node (node (lf 11074117765) (lf 918820094346887196) (lf 11074117765) (lf 11074117765)) (node (lf 103915728511147) (lf 116561118134336) (lf 103915728511147) (lf 103915728511147)) (node (lf 53332287348809) (lf 138001058578458) (lf 53332287348809) (lf 53332287348809)) (lf 3219847)) (node (node (lf 9731940489) (lf 116556688949288) (lf 9731940489) (lf 9731940489)) (node (lf 12819259559) (lf 112158642454604) (lf 12819259559) (lf 12819259559)) (node (lf 1585320401457348688) (lf 1130517868430622782) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3350935)) (node (node (lf 102814874558611) (lf 11543429164) (lf 102814874558611) (lf 102814874558611)) (node (lf 15369674953) (lf 15033172054) (lf 15369674953) (lf 15369674953)) (node (lf 61030211084331) (lf 7453250294686092181516) (lf 61030211084331) (lf 61030211084331)) (lf 3539321)) (node (node (lf 15235113123) (lf 123151745499188) (lf 15235113123) (lf 15235113123)) (node (lf 6376005711) (lf 1130485978969063432) (lf 6376005711) (lf 6376005711)) (node (lf 958517) (lf 8560289160376162697290) (lf 958517) (lf 958517)) (lf 123154631229526))) (node (node (node (lf 1138699) (lf 10469720092) (lf 1138699) (lf 1138699)) (node (lf 7449485359) (lf 1116998269160849472) (lf 7449485359) (lf 7449485359)) (node (lf 16711885001) (lf 138001058660388) (lf 16711885001) (lf 16711885001)) (lf 3244301)) (node (node (lf 12013707411) (lf 868392) (lf 12013707411) (lf 12013707411)) (node (lf 11585104751532957909034) (lf 126457528238156) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 107598678076773038304280612) (lf 1103509466550960216) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3424597)) (node (node (lf 14832345237) (lf 126455380754476) (lf 14832345237) (lf 14832345237)) (node (lf 15436726472) (lf 1026943867054456922) (lf 15436726472) (lf 15436726472)) (node (lf 15906676909) (lf 936849887495585812) (lf 15906676909) (lf 15906676909)) (lf 900805696709787676)) (node (node (lf 1368103) (lf 136347495776308) (lf 1368103) (lf 1368103)) (node (lf 53331750412361) (lf 1130525561388253192) (lf 53331750412361) (lf 53331750412361)) (lf 1693419988264583256) (lf 1138794))) (node (node (node (lf 112711552966797) (lf 1116987273641295912) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040583343) (lf 1117002666804428872) (lf 16040583343) (lf 16040583343)) (node (lf 6241869853) (lf 1130525563401519142) (lf 6241869853) (lf 6241869853)) (lf 3440925)) (node (node (lf 954848892909928580) (lf 864785693569187884) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564735) (lf 1035944469373599828) (lf 1564735) (lf 1564735)) (node (lf 16040927463) (lf 999900281473581064) (lf 16040927463) (lf 16040927463)) (lf 3318163)) (node (node (lf 12819095707) (lf 109956934729780) (lf 12819095707) (lf 12819095707)) (node (lf 15638012041) (lf 9150612004428334268512) (lf 15638012041) (lf 15638012041)) (node (lf 958563) (lf 828759099599880230) (lf 958563) (lf 958563)) (lf 6040223755)) (node (node (lf 57727649128485) (lf 954865381355978810) (lf 57727649128485) (lf 57727649128485)) (node (lf 1008921229322158224) (lf 1130507969470382092) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 2056379) (lf 774704903854850076))))) (node (node (node (node (node (lf 548869) (lf 85767947190300) (lf 548869) (lf 548869)) (node (lf 58827831877675) (lf 102261695627322) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107619411) (lf 1103509461450686476) (lf 6107619411) (lf 6107619411)) (lf 2105595)) (node (node (lf 7527046286980775231620) (lf 123151745187880) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 91880723694654925561987088) (lf 109959619231816) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6241820701) (lf 138001058709546) (lf 6241820701) (lf 6241820701)) (lf 3211559)) (node (node (lf 1237139) (lf 8412616112101741101100) (lf 1237139) (lf 1237139)) (node (lf 12953575611) (lf 8412724220483030745172) (lf 12953575611) (lf 12953575611)) (node (lf 16040911075) (lf 5682263784414951669772) (lf 16040911075) (lf 16040911075)) (lf 3514795)) (node (node (lf 1302685) (lf 1117002666804314164) (lf 1302685) (lf 1302685)) (node (lf 58829979607107) (lf 123153758896224) (lf 58829979607107) (lf 58829979607107)) (node (lf 974899) (lf 972878685722574886) (lf 974899) (lf 974899)) (lf 102260621656075))) (node (node (node (lf 872488965) (lf 900805694495195164) (lf 872488965) (lf 872488965)) (node (lf 1417261) (lf 12483280954) (lf 1417261) (lf 1417261)) (node (lf 9003002018649834406036) (lf 138001058545686) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 69826438225983)) (node (node (lf 1433759) (lf 112156226453544) (lf 1433759) (lf 1433759)) (node (lf 1466515) (lf 8486457149184428113996) (lf 1466515) (lf 1466515)) (node (lf 105785658223678075989245982) (lf 1130534360165761072) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3391797)) (node (node (lf 1777849) (lf 8265096202707324796972) (lf 1777849) (lf 1777849)) (node (lf 106115557171377) (lf 14228111444) (lf 106115557171377) (lf 106115557171377)) (node (lf 66527500509225) (lf 7010456379322219577356) (lf 66527500509225) (lf 66527500509225)) (lf 3342703)) (node (node (lf 2885984291) (lf 14227767348) (lf 2885984291) (lf 2885984291)) (node (lf 14027432139) (lf 136347898544234) (lf 14027432139) (lf 14027432139)) (node (lf 2023603) (lf 1044946176573243466) (lf 2023603) (lf 2023603)) (lf 112159514902604))) (node (node (node (lf 73735) (lf 954848890023739420) (lf 73735) (lf 73735)) (node (lf 130303739076749) (lf 1116998268757917760) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526426865737) (lf 1130525562596212762) (lf 66526426865737) (lf 66526426865737)) (lf 3449251)) (node (node (lf 11879456905) (lf 8456421416) (lf 11879456905) (lf 11879456905)) (node (lf 1107989974287270038) (lf 13690945612) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 17248821465) (lf 1130517869235929162) (lf 17248821465) (lf 17248821465)) (lf 3522881)) (node (node (lf 837756402512576650) (lf 11543461932) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 15369609349) (lf 15301640278) (lf 15369609349) (lf 15369609349)) (node (lf 109412288176133265261609002) (lf 828759097855049740) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3416479)) (node (node (lf 55528357437477) (lf 8456454196) (lf 55528357437477) (lf 55528357437477)) (node (lf 14027448523) (lf 1130494775062216712) (lf 14027448523) (lf 14027448523)) (lf 8121147495) (lf 737291))) (node (node (node (lf 1155211) (lf 10469851164) (lf 1155211) (lf 1155211)) (node (lf 7449468967) (lf 918844282260521032) (lf 7449468967) (lf 7449468967)) (node (lf 52232909840411) (lf 1103509463061299236) (lf 52232909840411) (lf 52232909840411)) (lf 3260687)) (node (node (lf 14161240211) (lf 136347898544168) (lf 14161240211) (lf 14161240211)) (node (lf 9224227824150620029098) (lf 136353133035596) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15638241445) (lf 1130534363923857512) (lf 15638241445) (lf 15638241445)) (lf 3408215)) (node (node (lf 2080595991) (lf 94566456573996) (lf 2080595991) (lf 2080595991)) (node (lf 57729796874249) (lf 125351439925338) (lf 57729796874249) (lf 57729796874249)) (node (lf 69826438324303) (lf 999900282681540634) (lf 69826438324303) (lf 69826438324303)) (lf 94560953106443)) (node (node (lf 11745419427) (lf 105565599039546) (lf 11745419427) (lf 11745419427)) (node (lf 12396576851988690042896) (lf 1103463281961631756) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 136904835801273) (lf 837755296490520604)))) (node (node (node (node (lf 286739) (lf 7084387479601361141788) (lf 286739) (lf 286739)) (node (lf 90068884478223274941366282) (lf 1008908577555562554) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14228807826) (lf 1130494775867523092) (lf 14228807826) (lf 14228807826)) (lf 2105589)) (node (node (lf 385035) (lf 102260621656104) (lf 385035) (lf 385035)) (node (lf 106114751783085) (lf 9150593976835685220424) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101304989) (lf 1130522265135022122) (lf 15101304989) (lf 15101304989)) (lf 3326247)) (node (node (lf 14563860629) (lf 900814491930394668) (lf 14563860629) (lf 14563860629)) (node (lf 864796144299262110) (lf 1008922873220038740) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 16577781927) (lf 6493920523659648335884) (lf 16577781927) (lf 16577781927)) (lf 3424613)) (node (node (lf 1581213) (lf 112156226453556) (lf 1581213) (lf 1581213)) (node (lf 99740291233317385788735498) (lf 126459138850916) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 811091) (lf 828759099868315690) (lf 811091) (lf 811091)) (lf 12483387450))) (node (node (node (lf 2483134469) (lf 918820091930968092) (lf 2483134469) (lf 2483134469)) (node (lf 59926403964965) (lf 9150485886046581620800) (lf 59926403964965) (lf 59926403964965)) (node (lf 12618104422856315822162) (lf 1130525562327777302) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 14093884496544365527102)) (node (node (lf 1187857) (lf 1117004865827602472) (lf 1187857) (lf 1187857)) (node (lf 1387172460461703188) (lf 954875279644983372) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 123160269275294) (lf 134704671424600) (lf 123160269275294) (lf 123160269275294)) (lf 3522869)) (node (node (lf 50031738724379) (lf 9150539918246993887276) (lf 50031738724379) (lf 50031738724379)) (node (lf 17248559281) (lf 7114276950) (lf 17248559281) (lf 17248559281)) (node (lf 136904835915977) (lf 828752500785184780) (lf 136904835915977) (lf 136904835915977)) (lf 3252619)) (node (node (lf 11208532131) (lf 123151745466420) (lf 11208532131) (lf 11208532131)) (node (lf 15906513101) (lf 138000521404464) (lf 15906513101) (lf 15906513101)) (node (lf 1859795) (lf 1044953873154637912) (lf 1859795) (lf 1859795)) (lf 1117004867103031372))) (node (node (node (lf 40134926016521) (lf 85767947468828) (lf 40134926016521) (lf 40134926016521)) (node (lf 8707709976289488486540) (lf 9150593972437638709312) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15101272277) (lf 1130494776941264932) (lf 15101272277) (lf 15101272277)) (lf 3211529)) (node (node (lf 14027202705) (lf 8456454184) (lf 14027202705) (lf 14027202705)) (node (lf 1581241) (lf 1008918473831350348) (lf 1581241) (lf 1581241)) (node (lf 7181475939) (lf 1130531063375659082) (lf 7181475939) (lf 7181475939)) (lf 3490125)) (node (node (lf 1279072873654468628) (lf 123156845821996) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 125358017413252) (lf 126452293746774) (lf 125358017413252) (lf 125358017413252)) (node (lf 7315742821) (lf 1044936278015803404) (lf 7315742821) (lf 7315742821)) (lf 3539325)) (node (node (lf 125905692565667) (lf 123153758814260) (lf 125905692565667) (lf 125905692565667)) (node (lf 1695947) (lf 134702523547656) (lf 1695947) (lf 1695947)) (lf 7986798679) (lf 15033171979))) (node (node (node (lf 1155085) (lf 837764092583575592) (lf 1155085) (lf 1155085)) (node (lf 12819243183) (lf 8265096218100487585864) (lf 12819243183) (lf 12819243183)) (node (lf 104576584825608357357895706) (lf 1130500274633703462) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3162391)) (node (node (lf 10182836931262867980292) (lf 1008900880973856812) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9224227823600260169882) (lf 1026937269984608340) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 61029942616103) (lf 828753600028393480) (lf 61029942616103) (lf 61029942616103)) (lf 3359067)) (node (node (lf 6375596055) (lf 102261695397940) (lf 6375596055) (lf 6375596055)) (node (lf 1908937) (lf 868442) (lf 1908937) (lf 1908937)) (node (lf 13503584176538449985582) (lf 7969759141945038684196) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 327691)) (node (node (lf 126455515504802) (lf 8265042167208377647162) (lf 126455515504802) (lf 126455515504802)) (node (lf 123709085573325) (lf 1130488178260787212) (lf 123709085573325) (lf 123709085573325)) (lf 9187586568371679461560) (lf 85767947091996)))) (node (node (node (node (lf 1138821) (lf 102265050841116) (lf 1138821) (lf 1138821)) (node (lf 102816082665643) (lf 1008908578226700346) (lf 102816082665643) (lf 102816082665643)) (node (lf 102762974726248130400632852) (lf 1130507970007253012) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2007277)) (node (node (lf 81605370723245044590002182) (lf 1116994970222805032) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318457409680) (lf 126457259802696) (lf 97318457409680) (lf 97318457409680)) (node (lf 53332690034775) (lf 1130534359763107882) (lf 53332690034775) (lf 53332690034775)) (lf 3260715)) (node (node (lf 14563860617) (lf 8265060173910305767468) (lf 14563860617) (lf 14563860617)) (node (lf 21475369008) (lf 1026937271729553492) (lf 21475369008) (lf 21475369008)) (node (lf 57731273498697) (lf 7674512144379207122956) (lf 57731273498697) (lf 57731273498697)) (lf 3359079)) (node (node (lf 15101075613) (lf 13690830900) (lf 15101075613) (lf 15101075613)) (node (lf 13826089098) (lf 136354743648356) (lf 13826089098) (lf 13826089098)) (node (lf 2023669) (lf 1044936280029069354) (lf 2023669) (lf 2023669)) (lf 1116998268757737479))) (node (node (node (lf 11074084997) (lf 918820093004709916) (lf 11074084997) (lf 11074084997)) (node (lf 11068532859376786292772) (lf 9150503900445091135552) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 53332287348821) (lf 1130496975293464602) (lf 53332287348821) (lf 53332287348821)) (lf 141303889002688)) (node (node (lf 3288473609) (lf 1008922871206674472) (lf 3288473609) (lf 3288473609)) (node (lf 12819308711) (lf 112157300277324) (lf 12819308711) (lf 12819308711)) (node (lf 53332690018385) (lf 138004280049768) (lf 53332690018385) (lf 53332690018385)) (lf 3522875)) (node (node (lf 85232590957989897477251082) (lf 1026915279752052780) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 14295867593) (lf 1026943867054456918) (lf 14295867593) (lf 14295867593)) (node (lf 136355080093896) (lf 7453232280287582666764) (lf 136355080093896) (lf 136355080093896)) (lf 3449251)) (node (node (lf 12013854883) (lf 704564) (lf 12013854883) (lf 12013854883)) (node (lf 8707854109071898132620) (lf 138004682154094) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 991349) (lf 8191291228506517274698) (lf 991349) (lf 991349)) (lf 14228217940))) (node (node (node (lf 9740205152082650513412) (lf 85769021210652) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3288719403) (lf 105561572851776) (lf 3288719403) (lf 3288719403)) (node (lf 136904298930377) (lf 1130500274499485732) (lf 136904298930377) (lf 136904298930377)) (lf 3326217)) (node (node (lf 1812127763) (lf 15301640232) (lf 1812127763) (lf 1812127763)) (node (lf 34638576115739) (lf 1026932872340865100) (lf 34638576115739) (lf 34638576115739)) (node (lf 15504007331) (lf 1103509466014089296) (lf 15504007331) (lf 15504007331)) (lf 3342673)) (node (node (lf 10537361549) (lf 125355869110316) (lf 10537361549) (lf 10537361549)) (node (lf 1687752) (lf 16643981398) (lf 1687752) (lf 1687752)) (node (lf 7315693613) (lf 8191327223218675843084) (lf 7315693613) (lf 7315693613)) (lf 3441023)) (node (node (lf 1026915284114751620) (lf 125352782102580) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1958095) (lf 1130517864806744072) (lf 1958095) (lf 1958095)) (lf 2039929) (lf 15435874315))) (node (node (node (lf 81000834017446539126980612) (lf 1035922479140667432) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040452267) (lf 1008916274136924232) (lf 16040452267) (lf 16040452267)) (node (lf 6510321755) (lf 1130514568285077542) (lf 6510321755) (lf 6510321755)) (lf 3293463)) (node (node (lf 117108525670547) (lf 94566456131628) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953559213) (lf 1117009263874195540) (lf 12953559213) (lf 12953559213)) (node (lf 13208400238713586335782) (lf 7969786148149640167432) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3490139)) (node (node (lf 1564831) (lf 1116998268757737524) (lf 1564831) (lf 1564831)) (node (lf 14027399305) (lf 1032282) (lf 14027399305) (lf 14027399305)) (node (lf 16040706222) (lf 8560081973902582349860) (lf 16040706222) (lf 16040706222)) (lf 11543085067)) (node (node (lf 57727649128487) (lf 918836585679126586) (lf 57727649128487) (lf 57727649128487)) (node (lf 1008921229322191048) (lf 1130500272888872972) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 1007723) (lf 85770363011100)))) (node (node (node (node (lf 1335435) (lf 864776898818342940) (lf 1335435) (lf 1335435)) (node (lf 783720904639398026) (lf 12483117114) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14832804051) (lf 1130493676490096662) (lf 14832804051) (lf 14832804051)) (lf 1941693)) (node (node (lf 1695889) (lf 109956934729768) (lf 1695889) (lf 1695889)) (node (lf 1466419) (lf 13422805064) (lf 1466419) (lf 1466419)) (node (lf 69825364451415) (lf 1130517867491098672) (lf 69825364451415) (lf 69825364451415)) (lf 3178801)) (node (node (lf 1777813) (lf 9150503889449974857772) (lf 1777813) (lf 1777813)) (node (lf 12953575609) (lf 14227947604) (lf 12953575609) (lf 12953575609)) (node (lf 57731273269289) (lf 8781316788803793485836) (lf 57731273269289) (lf 57731273269289)) (lf 3391851)) (node (node (lf 15101075601) (lf 116554273030196) (lf 15101075601) (lf 15101075601)) (node (lf 44535388921869) (lf 15436071014) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007219) (lf 1044936280431722544) (lf 2007219) (lf 2007219)) (lf 109960491778120))) (node (node (node (lf 1155205) (lf 954848888681562140) (lf 1155205) (lf 1155205)) (node (lf 97318390292621) (lf 954868682575216704) (lf 97318390292621) (lf 97318390292621)) (node (lf 66526963769431) (lf 1130507970409906202) (lf 66526963769431) (lf 66526963769431)) (lf 3252619)) (node (node (lf 1187981) (lf 123151745466408) (lf 1187981) (lf 1187981)) (node (lf 12013854871) (lf 1008918473160212556) (lf 12013854871) (lf 12013854871)) (node (lf 1585320401323098192) (lf 1130522266477199422) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3375425)) (node (node (lf 6862900449933387776138) (lf 1116987273641639980) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 14295834757) (lf 1117015860944044118) (lf 14295834757) (lf 14295834757)) (node (lf 61030076801099) (lf 7969759128750899150860) (lf 61030076801099) (lf 61030076801099)) (lf 3187075)) (node (node (lf 8338730055520019054755) (lf 125351037190196) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449747535) (lf 1130488177992351752) (lf 7449747535) (lf 7449747535)) (node (lf 2040053) (lf 8191327260602071187536) (lf 2040053) (lf 2040053)) (lf 704523))) (node (node (node (lf 106507) (lf 8412724189696705167388) (lf 106507) (lf 106507)) (node (lf 3154468903) (lf 7822338331533634011208) (lf 3154468903) (lf 3154468903)) (node (lf 1117015867454554312) (lf 1130507971080994852) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3326221)) (node (node (lf 14161191059) (lf 136347495776296) (lf 14161191059) (lf 14161191059)) (node (lf 11585104751532957909018) (lf 9150621000632472748108) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 13134604255219359170596) (lf 1044953869060997208) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3473749)) (node (node (lf 12684861581) (lf 9150620983040286703660) (lf 12684861581) (lf 12684861581)) (node (lf 1884366) (lf 123152416637018) (lf 1884366) (lf 1884366)) (node (lf 15906480301) (lf 999900282278887444) (lf 15906480301) (lf 15906480301)) (lf 85767946993675)) (node (node (lf 10846892702916925472774) (lf 8456585268) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 53331750395977) (lf 1103509461182251016) (lf 53331750395977) (lf 53331750395977)) (lf 1693419988130267224) (lf 136348770959466))) (node (node (node (lf 6346382602072256233604) (lf 94566456066088) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8781505959783715651750) (lf 109959619199048) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6510321749) (lf 1103509463195516966) (lf 6510321749) (lf 6510321749)) (lf 3490077)) (node (node (lf 1237015) (lf 105564659515436) (lf 1237015) (lf 1237015)) (node (lf 69823350956091) (lf 116555346821204) (lf 69823350956091) (lf 69823350956091)) (node (lf 131407277777063) (lf 1044936277747367944) (lf 131407277777063) (lf 131407277777063)) (lf 3375457)) (node (node (lf 14966579355) (lf 109957203165236) (lf 14966579355) (lf 14966579355)) (node (lf 1663051) (lf 1026943868799320160) (lf 1663051) (lf 1663051)) (node (lf 958547) (lf 7969786164642314584102) (lf 958547) (lf 958547)) (lf 425995)) (node (node (lf 57727112224777) (lf 8265096210403906191418) (lf 57727112224777) (lf 57727112224777)) (node (lf 1008921229187940496) (lf 1130514566540247052) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 1007725) (lf 94568469331996))))))
set_option maxRecDepth 524288 in
private def p27370 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x92c2fe830f017e063c03f4e7f98ba39e664c81fb17a121de43c887f0ac621da73bc5fd036a0892739c3111c2d32e604b86650c8318fc3448e56824304847328ca68417190433a81008243082c090860d0c120a0412582751ca632e2724c2590cd7012c04b86650c7e1a240ef420b82ee082a31cc66b0d09082e73981210486329c73b8be3041607d47248c82841739cc73d8c4b1cee2f8c02381210486329c1208c9704ae39e431c866f0d0a395c64182c11862082c73ec167020139e673981210486329c73b8be3016e011c1208c9704ae089c2fe85ad0b42193434f80511cf20a1c014831118360c3c08e8279059139ee0ab8e629cf3011c08580510052306a73bc1231971385e1438e1703bd39d639f86849ce70484738ce651cd939be3a086789cdb183430485fd049e094c03582751cd139ae1298e6983620892733c7410cc539960bb85fd04de0c841874121824232e2731c5fd1cc301a40a141218242394a72fc6390c9a0142729c5fd02ee0c7e18f830e83b705f45db41218ed2325c0ed826f194e08a4634822b181609e464181a904aa029c15c8c31007a074c0108bb71896059c06b8e531cbe04845f14e5f809607d408081df1cbb19d4391868a9ca7312c06b81670096306c0918be3005207d405b8e5182020144727c66f0cd71cfc326437b8e8219aa0edce4f19720c7465381db06f6075463481f1056e320a727c1770bfa0c3c0ed837b04f209bc6418ca703e207546344e4787320e223b4c5fd075301ac728439587520e4a105c0d101ae393a104c6430d19076e43f887303b606141ca8ce283b7391c43c85fd10de1da47298c970412082c1bd89570a9e133c3b2876710e621fc0ed85ad0b420bf472e830f04f209bc64182c9194e077c344863f0cca397c04b80b702462f8a72fc5f30ef60e1431785450eaa1c7e3a3871e9cbb0c7c65c4e5b8d1a025c32186689c9717f47254e538bfa394613a82208c7b379c67141db8c7a312c0b38e5283ab075400d81da8c7b0594046808906f6255c2fe80690286051c0aa814902ae006401080d11836302c01680730cb6197431e863f0d4219b472881d718d207240774e5182ca024404485fd1ca20c3c1888321050e329a72cc0691c95395e0d481de9ca3059405180ab1ca239562598ce29ca7391c6184e518bfa05bc0b58c311896392e070814692bf0a1c487c0970d3e21c639f86608ef70f042ccce1b19a50e5624f887086f70e5430385a10b320dec16985ea86f70e541bd85e719710e561ca896905fa17cc1bd84350a2625ac2e2862b1b9a17621cac77b121e242c3bc8963128e0ce41ca891c921f339c293887a8ef716a467385a10ef6243443e851f12be3924288437b8c12181c2d485a10b3233844878e4b1ca213ac2f48ce7008a24341b1836919b20dec5f14e519ca2243c725852b06b5394648789689c9f2edc6254e4b9c9614c44b44e4d8b9618ac325c7510c961d0e3a186049c97181c2d085990bd21dee19c896512921dec48f8395872a0e0c669490f9c8e243a5dbc5fd127301a40a3490f9c9233842d485a105fa30c44878ce70a2224e42148ce3030a25861ea84b2927324e428e8870921f2edc2f985131b9e259c725890f0a5a258426885c70bb61c5e398864b0e2e13d2725cce1088225026e7c5c51b9d392615b8cb89c8f0ae465c4e4581520c3a718ce310d6106e60db81b90b6911462df84510a5e17a2324c6490e75390e097814e9c83171471a4e2b9c561ac271fc7330d4f1d1c3534e378c0a12f471b87449c7b174c2df863305a217b271dc64b0d7d38e625c86db1c6f1d1c3804e358bea18b2719c7511c631d4c3524e09855e1aa63028e090d5117762db85dc8dbb1cdc36e46ef8dde1d4c33d4e2f8db238b63a986ee9c571d4c3984e298db21b963a986e49c4f19f4712c7370d51388e139821e87ff1cd439b870287ef0fdc04f83fe9c4316ec21c84030829387e00c834c836706cc0d88e149c3b0ba470a806b036209d410f4e1b80da0f3c1cb45f18c6217c270cc2891c2f1a1439f869e85db17f417982ec9c2b17f41764e1387aa060c2554e1185ee1882280c7230ce913e627c85010b69383e05280229c1b16e42718e0b8c0a1c3c704c7370e91381e1e783569c0b01b45ee83d1072d380e2f485d106bd38064b482f3144937fe1ec80ac9bfb05e42554dfb8c6617c26fcc5d10bdd37de1dd83e89beb0a6c6f9c0a7034137c61be805a9bdf032c6f6c32b05350e4603683cf072137ae1e583fd013612ba6f4cbd508ce2f72503c5fd140d191e0368646895b0f241b58358895312b405484a886f703241bd805a9bcf05e4523c4c1079612ba323c3a7078e0e421bbc3c906ee0d5a322c7490c8e1aa43a286450e66291a2cec55f0b5616746f2c49505f618826f1c4950c41378623d85f9070615442358ddf8c0a1bbc6eec7530e8515262fc8551070615226edc5b70bb613746ecc7330e1b1d1c3864dd78bf211ec2ac82370c0a1a6c394874a9bab16ac2ce855f091a18826e9c5f908f60e0c2384dd188ee11b26e7c5db0c5637363988dcb8ea61d426e4c0e70281371e6e38b0b08762cf26e3c43f088a2bd26e2c40d0045370e2db8a478bba161c1564a418aa62372515c4770bf2125c203846a945328a421f8441145528a65148449148128be5238a4f087a28ba2ecc5b70bb1) (q (ReplayFast.packedGroup 6 0x23743518e790be623c447c8697059e23f2316c8dd03f6070433786a300d201342f985fd02e62edc73d80211cf218b40e286b312ce23e44b2869705a223f2359c60d0c1217f4129825104d60892316c5f30bfa277c4ee896f1dd60b444b9831705fe1b0436387470d921acc3ad82df0b0e18b273cc5ad0b420b1c7328e788d2f0bfc34b4e3b8bfa3bf234bc2a10d2e0b7c0fd8e3a9df71d5476dc7470d65303604d829a8cdf19bc606811d18793146065829a8cbf1b5c35e865e98930f241ab4c4586ea0d72337c8dd01d630f416781130246049c60e8bbf188a01240148efb187e3b6c0b68c510cde1cfc3268c491872032c782c26d0535312610080b71892014c1b28c431e0714142564efb856e399477d4ea180ce03041218ea09e03399461c4eff9dd21b0a77ec1b504e6089277dcc3503ea30e277cc5db1def181439987470e891a4639486909deb15dc61846498c921b82779c3ff09753bc62e285da9ddf05dc73281db1cf6008400c8e6d03a518fe31f8c6e9ddb1d54378c7470de13bae4e0849f13693ba639b87349dcf19a404b4ee5987e1a8c6144ee3984e3b863518c3c8db71d1c36d4edf8b7a0a841574edd8bfa23e44b382ff11f93b6e2d685a105993b6618e8c3c9c770c4c358ce3b0d611a5610986950e5e1a2474b8ed789da15ca76ac5cd093618b2769c2a105593b4665d83c319893b3e03485fd0446088401080a7176d3b360d182229d8308141958e7b17e22fdc1168c568c8b191430246a382f61a8a756c0690bfa3ab2759c0690bfa009c0148bfd182e3ab606d8159028938c613e8de9879a15da3a8c7530ea2390218fc31f10f51d9661b854318810c7e1408765033e0c7c63981f103ea07dc62e8bd1196e031401b8df08ecb0c7c2d685a11d5a0b243b28c7303ea04445e8495f9bd22efa3b2c76902ee16842d6827d0bfa0c7c75682c90d463a2c718830f062221fc43788730eca15dc1dc83d3079a0f64251895f0176335466384671885128e09884a3188d3ab613e850d0ae9041606b81049d130f340564e3184ae0964635487987823b0243bc1fb189d15ae13e8576863f0a042b5831f0c7d1a5e2de86968ad715ac18fc27d0bfa0c7c13e80a90aed1a861dc85768ad7048c2b54697854238c22b5c56b02ca17f434b894510f223e40fa81f71d5a04c45f08bbf176e008400c84e703ad1a5e2b5808d011204843b482b91ca6028c05586971d0e2f240fa86a08d2f09640ee804b0a861a5c0fa887709da1d9e70d8e188d2f0e5c5ea456b824209640258769057225ac3b381f5024604745de8bc91776018c0d480d3020219d439186970ad6083c7448eb298a3040406b80d3181915ae02586670d16025c2b581e48ecf25ac0908259009621e43b385671c36243c0918eb297e331445f88bf49d97386c6454cb98096097465c4e4980d609d42fe822503463922764c72f0d113afe0808c229d7302dc0598bb89d6702dc759854317a93ab60f881f517853146118822b18a1194639786509d2b012c0fa8eac8c7f0ae40cf8e951d7e0484610863f02ca059c61a8e5300d239ec05582751cda2fcc6358397045631dc2a189629d2b17f402e806100c630d4635817d1d2918fe0cf8c2100920484761825d012e199431f86731d723b1e02481009d8b150c63b4ec387863b0670d8c76820b012404b8e7702093afe05b8123178d3ae606880d71d713af605d80969c630ab471882de9d771d4c3584e89816e02cc744839517713ae60ed8c349d6f16f41568eb59c7e176a759c769016e048c5e446a18ed205f45db80db1822398c0a4825d1cf62fd401680730d42196a758c6930d431a841444eaf88522cba5f8c22917e13ab601480509d5716b42d08e53059137763a0865a921f243c144472b8b2a18146ee872a9d53192c3164ea78b6e192c7204ea592c23352751c0c31d4300f403f418180ca3a84025818112c232440b58e9f9d3e025a750c0b702222f2274fc6650c7e1a240f14e9d8e821a4a74dc04b1d2d386663b8bd51d2e02dc70c43c78cc21cfc32c4395878e0e5274cc665012d3a5e0d481e0872b019c1ca4e95976e09d4748c0210449392e13a822497f70f0c3bace1b19391a8e0348e4a833f1a8c7368769056e067c64344af9c3631020cfce9102421a8c15b8e6d04f217f40bb830f0582067c5fd428b80a2000c080419f984e3a540b38049016608ac188826300c61dd40cf80ad07720a2a0cfc09f033e12bc659896b128e12644a7477580da1dd42a18caa9d2b30f4749c18f1cc51a863a086a09d230adc64c4e8f80da0f1c05646a3856e05dc3514e858416025a73fc72f0ce539de339872f0cc9082e10586668d4709e405f8e7f035e00f40338e77024217f418780ad06220b0473d8e85044e3a2c0f78e8f19320ee41e4835500b6309c024825d1d120a2e04b86690516190e32186a29d1f309c0b38c3c9d1b3a34623816f18393a360b3816b185d3a2e0308063186d3a2605d80b717ad3a160d7803d03a539fe13c80671cee048430686090bfa092c0bb830f06220adc16080bf015a39ec73f8e85190e309c64c8c3d04c6059c03083b900ce01244af80bb016e32b45e880330762020a743cc3702ce308a742cc9918ba08a46434e818e7e19ba73fc2b71d0200cc73f4e83839223ca438c051012e21c43264e818c1a182413c80671cee) (ReplayFast.packedGroup 6 0x3b5c7954cc9985a09dc2338eca997f399464e4a218c1a18242fe806b0442089405681b1144130b61eb8576976b000c0294a178262285c616827d176a3302616cbb51982394c6594a17940e285a614c229063d285e50b8467197609f47298caa97db39946504bb580c217f416c8c9100d638ec13b8625044a31f466581a30362099463281f3176a37a466a4bb5808e02e41dd8f2b09da0f5c2bc4a1788ce04c403085fd05b23d0c0358e3b04ee08940d181b10c4a37a450b4a218186094a312c06b0c49285e0238cc718ee31841eb80b9077a09940f9857909da3caa506c2770aed281e036862587a60e5a253c09703e600ac108c6650ca201520c1c0a7015205cc10880b10172060c5f78c43072a15dc79c41838152029c2fe817702f2386c2538577030618946608ccb19c60b6460e46258306129c70d81770bfa18945088a15140e189c7a04a07894e17f43128a15014e02a410880b90aee05d46188cd9140610a424d8ce1098a283a312c183014e02a42bb84a71c3605dc0ba82d91852331465d85430c4a3abc65f462582ee02a410880b903060b643128cbc8307029c0548183042202e42bb84a702f205dc0ba8eeb1912308c6488c97191a189c59a8429191e0dcc1ab44a7842202c405c80a91c3605e40bb817503063bac05385fd1e8a3d0c25382d90aee3d2c5038ccb0c4e285c66484291419285e05482110172386c5038625198d281e0bc80a70152060c2bb8f4b1dd63d0c0bb8f4505b205d42d685a10bfa119c2a18bb519b6281c0c58a17087e0b1c1698a20976b084405c817919aa02a4312c09b1e41129e7a68bed072a30b2108c1830152029c1088e1b1e2a3ce2108c17303063bac74581650152029c023821102ea05dc0bc82611e2e025c33186670e821c8c33c86930d961bec78a84a7026a2ed479f44a79c3617cc7a78f1b0c4a035c09c82d905b62ec46608cbb0a860e3c1c68b7300260ccc19a84890c46129c1074f1b98623c6c6624f4f8be62eb46448ecb1846324464b862708562dca78dc0d705b204e25dac135026e035c16c8c289447001c0294625985230ac1c3838e860b189c756421182e6060c7758e8b02ca02a4053804702ea05dc0bc8f4504c23d0c78b82d9012e198c33387410e4619e434986cb0d723c6c70d8f4b1e9a084406b813284230b640d58305199506ae23e82d90be617f42a1846708d20e1c511821104260e2c5da862503553d36617846718553d2e67184670b3109867a5826104c63c546624f4b9dd6322478a8f129e930d841ab4f479d960f0c64b4f3d9e263cf278bc0a9014e15dc3bd8f171de93d166608e1b08ce32ea7a1cecb08ce32427a0c54319753cfe06b8c229e7b32241318cc49e77026c05382969e73060c77581731e6f050c3b28c4a871f150c1c74f1384c23c4a29fc3a7072506b615b8cb2835706b40d584a78ab21caa1c3c26105b200440098139070e084a182c627060910b604b86670e461ae4182442b8c4e035c233853f0a7604e409a84a5094e0b5c241842d08561caa79ac661012d3cce78c825b19113cc61e084ae9e5f13f46524f2787823c7e70d8cba9e233c44133826918e93c46641826519893bd670d8cca9cd319343964c1f8c4e0b641824c1d8a8628420c1c17503063c7c0b98165014e028402385fd183a308461780611e4e39a477a8c23044a06c460f81f31e3630c41338f2f1e5602dc0588f1118493cbe0548f2d89da0d7a795ce5b03c13bd678f80a9014e3bd478f8183185e05cc60e80a71e5230ac233854316e6189c7558c289e5302a40508396830716b42d0818503060b32793c0a7014217f40d181a9044a308a792c54319111cb61ac836100a916563a3872d0b293c8e17e82cc9e4313141b983fc9e3f03fc05385ad0b423aac1664f1d808e07cc01580509e3702a4053857698d3325c76e8c689e33098412b8c9a9e2f02a405383c319c63c5628685789d5b150c6654c0f804e00a45f98ead181d3c4e1348c968607059404d80a70c4e0c0c188829a89ff02a405384ff0af13946023828b0dfa1a340ef800f000a3942145c0470caa19dc145477b878a1dea788cf0917d939a61e08e1b1855399e00a80971cce18ea34cc6fd0d31315e2fe8c57190a01ac7344f0d9e1a312a76ec1b11db93c3e36883ea9e1b0b6464b4f0b84d631aa784c0670bfa08fc1104f0784e215da782c3c7012d3bf601e82411de306c40e94eeb80d638ea76ec5fd00d608ec1114ec1808e02c403980531ce3194432e4c5d81ae0402606c477080e125c236466f819619ba5dbc5fd0e6b05f4359c26f061d19be35185ad0b42399478282cc8c5b029c60641438cde050c35180690c1a16b42d0860902e639ec7388735058d076e2db8ef0828719bc351862d03b63b3c03488dd0b5a16842fe8173028639ec62e818f031a2edc1668c5f1dba2fc43598c56976f399415b8c5703ea313a0edc66f176e074c35185ad0b4200840d781db059939e61428316976f01a42fe801902e6051a39ac2cd1c76093c065832b1e091ace13682928c5b19bc03488dd038218b40b98bb71cf6008435989df038a259a34bc2ff062518b646e81ff0c5a16dc77887350e6e1b0c0fd81c10cde1a8c034804d02e639e45db8e7b00421acc7678697038a0c5c4b98ec10656321234bc66f00d207040b98e7b176e008435985fd009a))) (q (q (ReplayFast.packedGroup 6 0x198c39f87410c9a19e43658c5f1e922eaa602c3bd07763bd25dac4a71e0e3c440308169008e025c7a486630e8219e4330873f0c9a05a400a8061008e31a460282d9176a04e2602ce1b0cc61d04365801500c206b46558c0498f7011c04b86610e7e193402a80051e55129e00a8061008e17cc05280ab0772129c6608bb102d6386c1eb8cbb1e2213cc04b86610cc61cfc3a086590cf21a4c3658c5f000e00440098333066a04e463d8c8905b6150c5b9820f071a188c2ac839b0e5531ee2fe812d04422ff4113839f00ed317e1c7838919120e7c0968bfc9757386c00a8061008e182c30480070022015409a81f903e605246618c5f06de139c0228ea1076e0d3a253c3b9002a018402385fd02d20f5c78880970cc6199c3a087230d961bec70d84a718422eac63d82d9071e28543138cca98f70f6c3058609180a189c25283df07122b2c765812d076d30166658c91071204b41cf8c049757011c00a83d7077201840b48f11012e198c3a086790cce1c8c37d8e1b1756129c1b086650e5e1a24009835b09da0792610c6630e821a4c33c816900c216640d6838718f52eae0b483b900c217cc5d58c7d18ee320c3138b73094a12dc2158c20894f386c33187410d9600546348c7b094e32ae3138b76894f05a41dc80ab014a005403084a698f7198c3a086cb0cf205a41dc809f014a00540308599035a0e2416c8399073e04dc6058149007e0202253c4a719960e3c6484c698cc21cfc3268a2298cb31ac0968bf29447011c5114c4597fa04b46444c219842045463d4c1f8ad613ca5ffcde719792fb612e826718dd2ece13680ac942f379c64f4a079bce224e600812d19191ae664b812d18151a5616c8543143d0e5e03683968d0b09b42bb463b808e13b479581f503f23cba251c09f01560a5a1c2c3d9070309ec2bb42d787960f6466c4287830612ca00ac0150427060c4b041ad8cc21cfc3268c9700d638ec6418f1d18d106ae12d826518dd04ce0c183d90965005670d838505ae338c6658015016e02c46508c051cca33040968c910a860b642fe8a1e825b09ac7844015870a0b5c6718ccb07860054660812d1922150c09981ad18f904ce1c282d719c604b46488061025617f40998ca103ea238465c84a3112504ce0c185fd04de3324187412d8306011c2fe806b1c7609d43b48c7d044a0c3c1138267034606c41888c6503e6077c342873f0d3e0a1c5f64015870a0b5c67183c300c2011c0b48269012e198c3a086790d261b2c00a8eeb1922150c16c81ab0426003c0994015870a0b5c67183c300c205a40238269012e198c3a0869318fa0054648854305b206a4109401585ae31f41c28ce3078601840b4804704d2025c00a8ca103ea01ac13480970cca1cbc34485fd121e089c11181a303bd005603586630e8218ec330873f0cb20b5c03080470bfa09ac7848221044a301411381a3004e10b40398381025a005231fc63f18e513ce0908cc488c301b4055839685af386c16b442d804e01da16bc467070a1dec0b5806119a6118416b8c8b085a32ec13c826f0f2213ca216c46705ae322c2308255070a334c3bd816b00c2011c16c86270d2a09b464e80b708591a5617e853f8b5a1684250c2cd02260b1216bc3850ef601840b5846104aa011c233826b193a02dc0518e3b18ee334c13a8cbb0c4e02ac16b84a109da13bc6228cce8943025c33486fd0e4a15c2230c2d7070a119c669877b02d601840c1804708c2322c13184a10d2a32ec3c880970cca199c39787230ce61a2435c853f142d1e4605b8cbe8d2b322c2fe82d90c4e1e442b7c0cd015912861e482d688cb027c14d4461870a119c669877b02d6018423084a118c1118605b80b1193a3c245ff42d7870a119c669846108ca1dec0b58061198e02e434a82d71916281c65d827904de13ce63b8c9d09e307d465c42d78ef601840b58cc70172011c12a80970cd21bf439280a319a62ecc2f985fd04ea38ec1358cbb18ee327431381f50ade289c2b8890f05ae13cc27885530e551a562338cc701720e14669877b02d601840238cab18c2322c13180970cca199c39787230ce61a2435c8a170d2a14fc65d4a1784c6060c2fe8c77183e32ec50b830e983f098c0b58c1e98c3011c2fe806b1c76089463b81a30362099c630809703e600ac3308f2b0e7e13b47344cab88ce331c05c838519a61dec0b580610306011c2fe84a11916098c04b86650e5e1a245038f45061e285c63b82b71955285e0238e5703ea32ac18e8c9c940f119c34accd305b2189c2fe8a26894302941c2846719a61dec0b58061008e17f471d822518ee06c41338c61012e07cc0158e5f0cc10e1650384a1142e01840238ccb19c20f34729825504e209ec13e8277194231f46608c91016e06a40fa816919b60e1434a4cdb879a011c66d4e539bd233862508ccb00c2011c66a80b9077630b4055825504e209ec13e8277194231f46608c9103ea06a40b48cda99930c74659453f858231747a644a7808e17f471d822518fa06c413284a718c912866648c2d0156028c233816b142e018429f84a097ef02dc0588bf6894309dc13d827104aa02ac0238c8b193a31dc05b81f5035217f42b984ed1e5612845134cc9985a09ec13882550156028c233816b00c233241cb8ce08423084404b4ce1808e331c64e8c7701720ef40d481f519b7) (ReplayFast.packedGroup 6 0x17f416c8789027204dc0078149041a089c115822918be301260ec39d02d201840d68baf1e320f5c6308c78975f0f5c5d78a0d19112ebe5d7839d02d20f5c215825b141a3b2c6358c2706c2018402380970cc61d0436583d7035a00542bb8573013a18ec523c3f90026391a0b4c16917fe291a602cbf31d46313a5d7c42b073a17f463c8c8d197a09940358277044a05a42ccc1a319a510ae1ce81ad002a060c2fe8c9f175e10ac2cc8ca7033e31bc3ba83c917da32142a18a1116e6232c16d81f903e6326416989c116e20ab42e28eb497db09d4510459988560bf41ce81ad193e15841e68c1e88570e740d68c9f18d20f2464d8ca7002a32e21cec39d077e0eec60281330b310e760d6801518ba0e740cf842b119a18fe0fa863e885706b462e839d033e048413080610306011c637842b012e05ac37dc961194110ae02385fd0cca1cbc344842b190a01ac13a822518ae068c0f981de8857386c64e801518390e7662e8015030610ac1ce8eeb0df62fb4252ccab09492fb662e839d1dd6005437d812b17d90e762158183073a31747888cbf002a018402385fd199e13cc63a86fb0f8a07d403584ed121e3cac1138ecc999f31747888061008e025c330873f0d3e32fc00a85fd199e32ac5bb8a1305fe0a340fa821318f9333e62e8f1100c2011c04b86610e7e193465f842b190607d46108f4900a930860028cd28857317400a8ccf1dd63cf437d816908551bee2798c891c363082215c061008e025c33387230df6198c3a086791dd6317400a812b07aa0ccc2158bec999f0f54523801518ba32fc70d8f110156029403080470bfa333c2798c75197607d45b7890f0a86089c1108c88999f005462e83d5015602942fe8ccf044a068c6698c8319b732ac63e4cd380c2011c04b86650e5e1a240fa81de999f317400a812b066632ac5f6cf0d17d932fe0d68c5d002a326c6538cbf19730a1c65c4cc9812e19a437e8725198b189c2b84cbf835a00541ea8cb99956328262ecc5d191f0f5c2b54c5d98ba321e1eb838098bb060c1eb839d18d20f5c0d6806118ba31d4506825918c2322262ecc6904b6317463483d70ae615dc13b8c2709fa0d9c64a4c69835a018464d816907ae28341c08c8518de06ac630c1a918bf18ec2b94c5d85b22fb2613c06118d607d476b8c7a984332ec60ec54316dd2fb600a8bb18bfa284a3e2cb7716de158c5b645f399362eb465342619e222fb409041ad802a060c0d68eeb04da09841dc85f30aee2ec427983c30d0a033c05687cd0ace1f125d8c77b002a060c4b083328d0b0e5c66345f387720efc1dd83810b3109867328261035a09b477580150306280c2bb86230be61a145114623997a13cc06786470c4602b2342c5fd0d09288e64b8c89191a189c06787cd0159280e1ea83d71406288c1828333175b17f416c86271429288e1eb83c919b1280e1e48c8c8d0b0b6450a87890c4e02b40678cd8866b0f641e68cd484c3060c19a82611cca0e762598a4684c309840d6826d05820adc17e83351dd60e745114261866a06b40c18261070217cc4b08cc08c470fec65d45f39dd600540c184a589660cce2fe8c9119c6386c16c8c1d199509860308047066a06b41368261012e198c3a086cb1dd600542f985fd094a188c5d88c8909e6386c1998cba8c470cd40d6826d1dd6005409581830bfa032c05687890f9a189c78644a5866a1a140d643359cca0cd21cec061008e321c13180970cca1cbc3398c5d184d0e6e2fe8a15141e126c5014335866a0f545234335835a3bac1eb8f3d002a018402385f30bfa025c33187410d9612945d88c8909e6386c1ea8cbb19820cce2a18c5f14222dcc1c68333066a0b6c311839b073a1caa252c1ad1dd60f5c79e8061008e025c33387230df6198c3a08679002a17f4610842b094a0b6450944a587aa3242215ceeb00c217cc2fe8627142a2dcc25282d9096e3b2c5d6842b191e04546114a4782d205ac6604a238aee13ca0d6ce6503590e1e12f8e56835b06b41c383b91e0e129e70d8ed0870f129c0d68cbd03060e1c5238cc0870f129c0d68cbd019e2ec463a801500c2060c02385f30bfa05ac1c38f071e2213cc04b86630e8219e434986cb1c3632ec1fd80ad04d632240d48543071e28445b9820f071a0044199833505b6188c2ac813509121caa1fdc06b1e4a1f121c3c4a7035a0c161e48cbc835b060c0d683b909660c143bd8ce307863bd2182c3b91e0d06b610984a7002a060c2fe8c691e0e06b463e8c791906189c0678a150f9a02b416c8f0a835b05a40308047094e31a47838f11012e199c39186fb0cc61d0436586610e7e193400a85fd1c3606b41c382d914220c1450a43879c3605a4030818307120e1c765826b18c10e2666a8c91019e2ed21c3c169002a060c31387cd094a12d406580ad04d632341c3836107f90e1e25a801500c2288c1c4839907f506b60b48061008e025c33187410d961a4c33c80150bfa33640d68599019e0b640d4838707121e2409b820d073201c40a48227010a302a634c169094e005403080470bfa0f5c78880970cc21cfc32683c919aa31e466c8627142a0b646468edd1e3a318a5d5c7410d95129e2538183175612ca5dac06b04d602b21c9c06d07252eae1ea84a787b600540308047094e30145da8cc118ea05ac70d8cbb1e0e3c4427980970cc2)) (q (ReplayFast.packedGroup 6 0x2ac05280110286060c2fe83cb05ae0f446218cc7028e150c010822519190cd635182cc825b02ac05281370022060c2fe83d500260cd47758f13025a051c01080db03de13b47758f130022004c05c83b90286011c28283550712018c04b86610cd21cfc37e864d0e4a0e342a18cc51de90e3605c80471836339c014836700a50e2664b8c91192a189c1b38a9e866b00441ea8013026e3c4405c80ab014a060c2fe812d0d46051c01080d1044a386c182c3b90022050c023830500c6025c332872f0ce60ccc2a1810118550cce023810118610c161dc80ab014a011c0278065012e39dc75f412d81720ee405580a50022050c02385fd1896386c3b28c411dba04b4110806518662fbc113809700560e7c1e3807684ff05b46188c2b0a86308a130ce7b181506b60348169819602b209bc271185904ce0088183016202e46008e7b1885025600881830bfa30fc644801580d20052027c011030617f46208c8b002b3a440a3401382da05c461786a3188d00460c18015002202bc05b80b9002602545fb8c9f00ce0e543c881370242067c63783c917da32142a188cb009e07e40998a82826f09f474440959cca004e00880b9016e00540098137012a285c2f98ca0812b00540088013012a02e40c1816904da0c1431140958306005400880b7016202e4009809502d2191c09b80af0bfa0b64508878917660f2c0d68bad1d5906b60c18015002202dc05880b90026025405781690bfa1e245d983cb19c6223c00880150bfa013c4f683f1073505a609b8015002202dc05880b9002602540b48bfd09e631d41ca8cbb0a86232c09b801309e6005400880b7016202e404a8bfd072a32ec2a1804f03f22a0c1ba8cc282d304dc1028015002202dc05880b9002602540b48bad1bce0cca0b4c5fd002a04dc16c80131906223c00a8011016e02c405c8013012a17f402781f913da0dd4673413982260b3209bc015002202dc05880b90026025409b8bf7142e326c6538c8500ce328471d862718de233c00880b7002a013c0fc8133150d04de0c18015002202c405c8013140e311409b8eeb04da32445018a22826f00440588c650172281c00986b90306005405b8095015e04dc1c486270f9a02b413588cf0022005402781f9150e0dd464a4137802a004405b80b10172004c1e480958bfa327c65e8cd911260b645d68a1119aa150c66383d10d09004e00880b9016e02bc00a81830bfa02541e68f0700262fdc64d806705b202b413d8c6f111e004405b80150bfa013c0fc89ed02670dd46524095802202e405880b7015e00540c185fd193e32f4600889304e20b6403380ad07b20cd44478011002a182c30385fd009e27b41cd84590991004600a8183035a00441dc809502660984090819f026e05a47618bed1e8e07d409c4261826600441dc856a830332741e08ca08267004400a85fd026606043bd816904c20b645088a150ace18f2130c011094e06060088181042709ec350418180220ee40c181811e4e08362598cc0830308346f382130bfa005409982d9030231f40fa888e842700440c0887903ea04cc16c85fd002a223a106c011073a060c70d8cc707823a920c0c1ad0022060c3ba83c10df504ce008818302661dec0b4863d0786258477a416980220e7466c83c31c36331a09bcbfb194d04ce00881371d960f040998c90826f0ee45064013993e321413b8a20802306b400a842b002204dc090819f04c2004c31f8139808e01342fe888f119e232c2b182070a861d9a009c1ad002204dc0cf8261024210ac1ce801500c204ac0c18047002604e45f68c6b03ea233c46585631d9606047438e9e827300441ce842b0792004e6468275002504de008827d073a04dc6f48c8718f104de215813704ae004413e839d00c2011c0fa8e570d1a1bf4334809702d60cd42bb413788560e74008827d1c62004e0c185fd061e0c440238c8d00d638ec3b4822518f2089c0d181f504b2385a008c42b073a06b400a8061008e05a41098eeb1e66025c33187410cf21a4c36581370272083465e84f31c3632ec1fd8543071e0e340088013073204d41078149044e08ac5fe80c30109083616c8bb0827304dc1ce82131dd600540c18c971912280c2524137873a05a40308047085606b41098eeb1e66025c33187410d2619e4256813704fe32f209bc27b073a005403085fd05b21e2409c8137001e03540a4820d044e08ac1148de91832300463183810082027c03f44ad9dd6323413fc3cd0701084e1ce8169085601840238baf1e22025c33086630cca1cfc3a0872f0c9a19e4344821304fe32f463a81f51d2e13b4256427f802a17f416c8a111c3609fc7628c8284ff0e740b48061002a0b6409c8003008e07d40284213873a05a40308047175e3c4421581ad002a060c1098cbd060a31d46448e1b144207d465d809d095a025c33187410d9616a42d084ed0a223cac1ba8a4684272ebc00a827f1906084c66d427f873a05a40308047175e3c44215801503ea1f1413f85991d3e02ac276842b03ea018402380970cc21cfc3268c210e5915be1b0835c84ff2ebc1ce81ad002a060c13f8c971406084c19986270f9a15ba3e2ccd91d3e13b43e2459980d610ac2fe859904492ebe1ce8169035a01841eb8baf1e3230746028c6118e930160308047012e198c3a086930cf20f5c21581ad002a) (ReplayFast.packedGroup 6 0x18820d6c7290d35067e2af824a825b1bf435d41019cca025e09680970b5a168435182c6812f067c096801102462f545e9806502e6398c0aa81491cf61a8c0088bcd177a3ae45dc8bbb04b601240b6802d035a01cc32d87410cc6040404b8bd70782379c5ee41ad8022089c1158ecf1791067e09686a30b5a1684163832b0cdd064e12880c10535051e0088bd0828707246ed412d828e04b46548143025b16b42d081930a7e3bac643801117aa04b45f141938222048c163418382ea02b20c0c1af03b1051e61e801102462efa0a1c01102462f4a09bc2770af100de01b805a826711a4231872a825b00442fe869517910486035860d0c1217f4735822082030eec75e4095819e0f240564091880e3782027c3cb0159004e78280768023004c732804f00220404009404f802600440c18eeb0122083473d8e6d009e0c7c7778bf0809f0044009820d033e060c048806904f2398c2fe830f032602b41ec82c1009e30940b78ca08123004c00882c11dd6013c74683850265004670d8013030617f40488069028e008472585fd012201a40c181470032008404a80130022050c09082d71cf639b418f81d317e1048600986a304fa3aaa048c095009e022404880130022060c02385fd186a30e40fa812100d61da413a8225044e0c3c0d18e728243004c6478132820306040cf404f9c36004c027812d1cca06b2027c0130242060c2fe8279061e3bac0278e930026004461b82571e01013e0098121030617f413c830f008e04dc0348e63028e03440c980ad0772040404b806300ca013a080c0470cca1cbc339810100260adc0088ee2841b399400941378026048415b80111879048600985ad0b42048409686a3035a2edc18e82c8825b02dc00980111e010486009812104aa04b43518eaa825b17f4009818304aa0c3c0088c3504b23b6461c41218026060c2fe812d00d2051c0108e4b026e025400980110286011c02685fd041a048416b83c31d8615942b38ecb03ea22641038e18841b04dc1dc856b002504de0968013041a09d409b806300ca322a09bc01102860254009812d041a09d413e82d70242011c04b86610e7e193409b854309e231da106c6a31d56004a096c09500260bf40088c39188230d409683b90786307a096c1f5002231040328013008e025c72486650c8230da04ac0130022060c2d685a10bfa09bc187831d1dc20b22009c0131e3e00440098ee5187e17f40348183028e034404a81ad028601941068c751dd63224096854309e6084c105816f070a3302105c0470416025a106c0650022004c7728c3f0bfa01a40c1814701b6305c7318149012a06b47598c9b1d2a193c3a0865b041a05bc6608bff1cf62ff41cf8074841b02540098c9b002230fc2fe80690306051c06d8c17035a3a54326873f0cc209640328047012e0ee41e0820c83030f4c1c040139c3600440a1818100263bac09986a304fe06040098eeb026617f40348183028e034404a81ad0d463c4c02382231856322c031820b012e0ee43bd84b31995082e023820a844706040098eeb026617f40348183028e036c0688095035a1a8c008814305ae3c4c02380650446025c1dc83c107863952111c01102863bac02386650e5e19cc11185431d7d088e330873f0c9a011c60d802900a2014c100836119ce06ae282835a802700440c18013012a06047888223035a1a8c0d583350ee906ae0c08f11012a088c03486a3035a17f40c18147004203440d58261050e0f041e183bb0c7a3362143cecf044e01942fe80690306051c0688e63029206b43518047012e1984332873f0e5e19643268673050e0a2c607807317e601441208876851701941454287808e0404612426186660a1c13042238022060c62581331872310461a80650786088c009c9610025088e05b8047012e198439f864d0d3e07d405b806b0bfa0c140108223044e0a22182c06b0022011c78e8051186600940d8802285af32746428543194d0a2e11381f5008e243a0d5c5fd01560894182418187ae0e041eb82d707ae060c259809507ae0e240d6857704ee06ac023818118de31ac6078c7d00c60d7c43c84fd012e320433082011cbd060604a83d707121a8c0d6857704ee06ac0c081f5071a0d7c1458e5118550a2e0d48063008e13b431d8e9707821a3461786fd0515060604a8c9d00ca06041af438d9ca2308a0c0cc85030206a431d4389835600440c18c41186a12cc0088a0d186e06a40328c39016e004c6238f3118bd0cd663b8c2b03ea394216bc011030612cc00941ad830639ec5fb41378bfa01a40c1814701b632146088e9518d504b678c8f33190902560088143026e04b427980950a863c7a04ac12d012a09ac644412d826e060c09682d71dd609b40d6839702650b5e70d81370b5a168419a82d6866717f40348183028e034435180110286011c03283c30a86308c08086750e46199c04b80b11cf62fd2130c011002617f40348183028e03443518047192e338c19980630ef619d4391866704c2025a16bc0110306312c61a81331dba25846198c4703e6189c472426181620982099c0111e6d04b60968133026e3bac16b86a30b5a168416380ab1bdd0b5e00881431886312c32387648267004409682d7002602ac0528137030617f478883890d46051c01080d1044a386c18283c902650e261e48c4285af)))) (q (q (q (ReplayFast.packedGroup 6 0xe3a31cc63900a9312e22d838e988f08c469c415d82ba0ca2622c1c709c5310e5dd84ba9883182c20a4c3f890a1cda61ec383145530e624a83b6986f03e40b14c358bd61aaa619c0eb02c51f563b885230fa91aa635484a498631ccc617c6a7094930b626784dc98570e0c2354c27890212b2612c3830a95308e20b8c21855e307e32086e2983b1c6c1284c1b89d617ac26d4c19849e028c04c829a982f1d242a34c118bf613c2607c7dd0aa61de25fbc64117ed30361fe83b698170a847044c05893211b2600c02700a639c42164bff8c92105a5fec0a301320a5a3bac77509592fee465841497ef1cf42ed4bf584e606d40f74bf384da2f825f8c03f01052fbe2c1858f085d08d62de86a709e208d41594bed8bea154c2b18e4c837706ec0de85b497c71bc438084ba97c306bc0f74bdd84ca05c474c4bdb8b9618aa5ebc17701592f56065817901592f4e135829697a30f241fc4bcd84d608ec2cac1b104390b6e2fd82db0b291b0e18a86c10d861a9c7748dc28ea31d443984bc99bb2176a5e3c4cf09c12f0e776846c977f033405f8d16977b150c0d34075804e0e7c03a4bbb8c7613ca5dcc06b04ea02b25dbc6471a292ec606980d71a0d2ebe01f83b5010615741a94bad808a139c0ec4a47808a008a517c5d50b6928a604f809d0aed288e2a382fd040a0b9a14ec5830c510a5614e809d0529288671286c2942f0c1c15182e694232784444852313a5281e6e586289407100c21b841692bf100c4af49ed8936118c4b0c4bb0c761d624afc43708c6105c36e8756919f18cc31048cb8c1613ca449c499111f11dc25d4473893e11ca43cc49b087e12ea43bc4eb0be2152a3e6c5af0d9a0f2a3bdc43b0ef6105a3e2c2fd05d11e4636d849b0f131c0425c446f893211ba3bdc60b0e7617723bac6dd082d1d9e2e285dc8ecb09d4187475389aa008a397c4830e5d1d3e17986208e4b11e4392474d81f20e723a5c43b0e6d1d262f884ea8e8f19f431e8ee90e8b14fc2c085dc8e833bdc2ec42e385420b8a39fc1b1043d1c9e03280630e4d1cde77b85dc8e5f018402f81508e5b11a437987299dd21772393c4cf0a951c9620284708e47019c05f80ac8e4300640e9471d86da0d5a255c03f010106561ea8173071a0654255471b8b82076209fc17b01c204fa38cc0c7007237c2388c16d1d8d1c3e14b80ab07f1142e06782968a0f141c28585b48e0f124c31046398c720782197ce5d1d8d0ca619783290c410a4e13780cb06420a4a35bc1a50d6e3c72382c0cf05351b5e06586d68dfb0dbc1ac4327864e188237dce7100e91bde2cc83ea8ddb0c3c17a86ce8cd7097c0d480630cd51ba623b84ac8dc3098c74c46d786420a6a367c2a31c290c7618e826f05351b2e0c286ca8d9b01141a6456d84b213bc2b646cb84fa37fa364c3d506ad1b1e15082dc8d7b12441ce424789fa0d7a122c247048a1882146c64305191aee32880548d7302dc1b286948d6f193473a81de8d5f09f4126c3d701590926126861f04911a8e1b783508d433a04253407380e6197432880508d3f14fc34ec66106291a6e0b586628d2b0efc1f341a784ae08a40d38eb1041d169e23d84f0859713cc31d84b885870b0c2d382ca8027017c009469380963caa346c5f51d511a262fa8ea68d0b017c76046838bea373a340c5bf1c0519fe2fe8e1c8cf3032c6fa4675945228ba216c05f085919ce008895e80ab011c02a4051808e014202bc04700ad014e023805280b3011c02c454b8bee152a2a3c5f70a8d15162fb854488e717e4239446f8bf211ba235c5f908d5137e2dc84de89c316e427041df8096077a03bc05f00ed083e031820e826b018409a407380be01ca1c5c0650715079602581e483c3012c0f041e38096078a081c049020501d602f8074856316f415842af8b7a0aba159c5bd0565106e2dd841a883316ec20c44178b76105a156c5bd0559176e2db85da8c5317d431442dd8bf60b72238c5f908e111b62fc846c8cdf17e46e842e38bf60b8a170c5fb05c10b7e2fd82de8bbf16dc2ef44158b761052315c5f50c5518be2fa862e89c716e427144db8b72136a26ec5b909b919b639b86e88cd31cdc38744f18e8e13c2333c72f0d051996397866c8cc71cfc79a46618d921b1a32dc6c90d6d190636486ae8c7f1b2434e463d8d921a0231dc7070e09188e38386f68c171c1c37046058e0e1b3a2f9c7070cfd17c639487208bdf1ca438c45ed8e521b322f5c7290e2117a63a9871c8b431af439345998d7a1b5a2bcc6fd0e35159639186ec8a7f1d3c30244f38e9a1812278c7450c0913ae3a58604895b1d24302438780960e1a253c0d7009239f2252c5bd1da511a62fc8c0c88c717d476a44518ba21142215c06b1c45109e2df85f087f716fc6fc43f18b7e37ea043c067010d020e033808287971704275422580d6089210ec06b0439087e035821e844301ac11042e98bfa0ba21e3c5bf0bd10e762e184268103019c040407f80ce01fa042c06701090e6e2df85ea872b16fc2f7438f8b7e17b2177c5fd05dd0bae2fe82ea85cf17f4173438d80d237220a0c069028104fe034813e828b01a40a2438986fe04021c0c01117c50cd60088bda866700445eb430580222f5216bc01117990a2e0088bc8850f00445e3427f80222f0a130c0111771088e0088bbe842700445f0420d8ab6) (ReplayFast.packedGroup 6 0x2be25e4c54f179231d279aca2b133938be23c8e2e9e6731d4620cc410e253cc67058c748c8b3cc42dd8b7313be259c5d38b870bf2155c0e584450c893c763208f1c9e6311e423f8b5e9e5f110c20a4c858bfa3212795c479090a2b2a793c55309e518a63ac85cb8ac6172c3144f25880a2fea790c49f166d3c7e0e38dda9e3b161c1564f1b88f2121423f8abe9e3311e423f8b649e2f10ec5a04f1382560baa788c1cb1d793c3605f807e9843308420d4f0b8546285c18385d305a210ac1624f09839221fa783c49b0c511c5e28d84410e2d3a362018e8c8e2f1c5c2ee44f58bde13d2782c4d10ac613d2780c3cb068e1d4a577caef160d3bde2fa85c51d953bd629188bc9ddf182c6524eed8baa0b225fdc5bb17f53bae4e689b908c62792772c2fd0d193b8e3868bc69dc310ac6e849298bee244449485511dc1335666a853e9dc313ac2f8854495af10ec2228b369233153c48c454589a2158c2a248eb8aa61544475495585e20a8c18382e8923725542ab8555123525564aa855915ad24662a9855112313b762228ed981da3a42421ced91dba20ac24088429dbb120c2448aa49db3121423f848710613b5e425848915593b562228e9198463a42769c5510a9e2b32768c45f1b0d3b3e03782529d9b1ab4320860b0a7e162c20c4e1781da385c20c4ecb8b7a1cda762c49b1952280a761c49b18851b3e0a086ce861b0c341734ec18b9a1a3275fc2e702fa050275ec5f7099e153c75cce0b09b91d3e2fe874e9d6b2d7c759c43f165d3ac624f846a9d5f173424f868c87ff12ec1ff85d89d5b126c59647298b8a1ca2467c2f7119d3aae2db85b913a92cee2248441167537d62e48df49d5309ac11244618042118411242e382560b8a1f9c3f301593a9e2df86310c413a96140831695df10fc5774e3f830e02b2715c0eb0256058a605c5fb0eef16f460546f585fe076c71586c68aff3b7c71f81da8afb1ddc2be857f0a961bd423847778e8621dc71687769d4706f40d883ca9c9b39343ab4e9f88762cea74dc43b088e29ea74bc44715193a560bd8e9381c20502748c5dd1c331ccc35386db1c313a3660f84169d1703341fe4e478bea391a663c4f1095a1ccc7128cc70bb53a262c788769d0f28ac5ac4e7d81da2192465c8cb083139ee18682c69cef158c5c04e738ac62c6a738c49909362baa735c56313b129b621f844914d939a62028c689c5f10143928e2f08293996076885a9cc701140ec4e6194420c5a0a1c5230285397e71686fe8ef7100c3bd48cf8b7e233a72ec49b0975395e288852f06ad395607f84308ef717243bd4e5393be118c4da4e4d9dd2076a725c86b01da2c92724c5b70b7626a2723c4f10e66076a721c43716a521de2fb88769c7709ac14d4e319c4e0aca714c0ed0836307c1594e23836a09cc1124a7d8886111421b8a7c9c3b153c5bd4e19882e385e2c982ae9c2317d4702c5c50e6d380e77b85de92df17ec2fb896e9bff111421b89b89bf7110c22289869bf317d42fb89de9beb10fc39b4df193a6153c4ed46bb81721aea3a3c5b70e8d307630b8c1c97bb012c5ee432d805e0cb26f3c54f18e92f460678bd088e7101c239446f88ee11ba342c0270d091a0e2db868299cf0114673417f82fe05025e3c54f178d313e16a8c4e940711fc501442d816210b26f1c0111c0912be0308065095d02f62fe8e6101520e5c0be8096806700cc05e477f88ee12043d247778b1e11c23b7c06100c60b8a393c7db0efe16f439385f70a9a1ddc275805f00c606b411c81c50edd1f4e1ea871c8e4f17dc2a6855d0fa61d243934dd9839608e26e8c2a30589373e010801903b137262d982c898fb06a463e4041808203f26dac4791b91365e6d38db50a86365a6e6cdcd172215545704dcd8aa2153c56c4dc9890e12144174dc389160e725d0c5cf0b9217345d04091893e0242039c02700e533de0d2826503bd339e11d84e703af06c40eb4013816a0efc0094ce388fa390a644c5b509ae008a2bac4fd191110ae0da842a80e702c403945738ae602ac2ba46678aaa136a0e6c65d0cce07320abc1570101338623c840508292eee3148dcd0bb912fe5dd84be99b71b6c20a4cd9881e16d20afc15f0c410cb61188076864f0cb41934cd58c820aca669c5c90bb9333e2ed8e3f055d332e61a84e29853097c74d46b783e61ada1c4cc2905150c161c48304998f161c1574cc589a60f2a661c2651ca1330635382b2997f17143144cbd85fe3902082c167020932ee35382ac99731c34655c1cb0aae138a654c6db0e0211fc25d4c458aae311262bc5d305a2315a653c55d0c4132962018414994307c40f98cf6993f30d41564a07940e1bfa64ec6610eb5326e2188e29082932660fa81f31ae5307630d8c1c992f09643494c958b5e16cc0df4c91844a087c647c2a3191b0bcc1744c8b834a099c0f046bb87ca1aec36a43599c1e0d62644c3d706b1321617a8de29907059c06b8102990301240b78ee698fb097c0f240bd817a016a37ac5f10de9285e1788a168ddf07bc00f80ac82a31bbc0a84c798bfa0bc43104c778c6a384263ac4cf09b5308e2c28587184531be2e285d898d7163c270495f88fe257a634c477093211aa632c2fb0abe01f41274c638682008a043c03f010d31862de86a898bf35ec6c185431b1931762e88c578c660e6a627c63308aa)) (q (ReplayFast.packedGroup 6 0x2cae7ef854515f616f43a58b2a81073f5478d808310ef15143c48f87088a3c923a5c5c90e95020e15185450f1217e42de8fdd09e6188c74f840505ea2fb41c18dd30256385410288770b06164417a8f5f003616f42568ee90bb6382428980eb010619fa5f6cad51dee10ec5594a2397da158c2688a229d3f2e1c2a287891fba3a7c77b4f1b9e362a942a2892b0bf216f43c482f51fa60e0c79b85bd05ea152a7e9c2a30bf216f459185c5093213cc346862305fa0ba4095846915e53c6e2a28aaa954b151458547899e362a921d1c40507be0e8c67083830db63f4c3c446df88860e8e1ef8415074617b436f4e8987060e8c1d284b7045a3a242354fe588863c92495cfe50ab215444954fe59552154c48849959bbe3f9230ec8eb1e49020e30e808291d723ac4ca88f09fcb1014337408382c602fc0414fe3880a374a7f0c01b06993f7e2fc85f716bd2a96552848108ee2a8a552caa508f62bea537c58517f519fe547867f079528be2e084d3145d297e52f848114dd30ce2fb8c328e8b1d1432082ad0b1a161c39b4c05880a30127eecfdd0aa2154c48b4fdd959e15644a64fbb89aa3eea7edc2f5151e156c1e581b31f753f6658f8553125937ee2fc85f715fd303623c8b60951f16c426a8f5e94fb0bd417482eb05523eea4c3c285062525ee4bd8987139a110c4d4497b94fa37ec224897a94fb260422389a094e7019c0368099014a3032175c06905d529b65478a7d14da29ca565c021081e2b2a7ebc2ab05cd3a5e0df821b01592a3e7eb8e97151d3f562ad8fd506720d1c17a82a3142e2bdc2158f3d0baa3eec29b8ea29faf2bb4586844114dd3f5631b8c6895ef01a400f8f5e951f2a3c21c8b3e94e72bdc21e8a729b6f126c24c8b308a8b0d0c19e83f70a8a12a46db89ca9fa7277c24c89c09fa3124c07c8fcf831a2fc40b14fcd8b6e13c27e5cfcb089210f44dc4fcb930e25f621f897c9f93125c4dc4db79f8e386c4cb89c313b626141c18db69f8f3f144e3849713753f1624d849913593f0e7c389971386276c59a89e29f8326dc23189e29f7f222429389849c0716dc70149958ab226527dec48108ee263a175c2e905d601ac1554fbb85ea0aac011813d1ebd3ee64a48469127d0aae15482ab00453ede034806702c53ed626a81be9c1316f47044fb38bf21d0c716846908e228c41c18a429f5f17e42fb8b709f57125c6f047458e7a1d127d4c0c307f93e0e135821e96e71d0c7168dd2966b0e0c2a54acb8b8217f415484d50b6915167d4854514d72e942a9896a8a8b3ea42a285bd06860cf45b28a6b16e62b2c54385f707be2cd421e84be94d716f47c18faf0bf20cf41a184eb0bda3eac24b8407087a37845354faf867a2a6c21e8b549f0716f42fc833d09d613cc2f6863b1f063ec47d5cfaf06862af27c1c33d06862b947d58f829f6317e424b8c429f5f0e0c1d183df153d3eb621f844914fd3e0e7c184b89f530d0c7d48f879f0e15442a9891c9f5315142de8fa91f5a0cf47d78b31087a2a127d7cfaf090217d4279863b067a3ec425c849b16613ec61ef8a849f5f0d0c5634fad8b7a11dc2fa82f5095a152c33683831f5a0cf41a18a69087a0d0c55c4fad89320d0c55c85cd080e10ba7d4c3430a8a3dd45b7833d0bea16f424c8fa91c6e3eae1ef8a989f530d0c5704fa789a2158c5118bda9f4b2dbc2a9894695c72e8c2a98968923f2b8c2a88553123d2b8e4b2855915c53e8e2f884629e2708147894fa18a560e527cfcf870aa22b1a7cec43f156136de1ef8db69f370a7c15645458a8a2d8279ec3071e7915162a28b829f33071415645458686253c568838308f615127cbc553129d3e562888f9387ae0d5a7a9c47b156531a62e0855b190917c617e8f6c8a9711dc2fb87431c5a13ac2f8849908de31a4095858f0b0a152c34682051ea53a1e7438b769d63101c75845458bee16f42a987431c5a13ac2f885c116c22e2c2a28b8109a617f415185d50b6a2cf42008eb09edb174c15182f51ed93e4624f8b3c986717d42fc8b72835b16f425684eb1c4a06b4158823900de30ca7c7c45d07f53c962fc8f249f1b1b0418b4ec5886e3b127b6c2e708563db27c5c47f08ee2bfa706c1cb1c193b8650b83071dc13e2611882b29f0f2b842ac89629f0b12647c1c49716a93e065c8855712c53dfe2e48eca9efb076c7bdcddb0e66164465d4f798b0e327a03fc03b00fd3dde311855509e53dd6240847715893dce2c884e09ee316f433e863d1c4a14fc2c682ae9edf120c0a74a79887e112453c4ead89323ab2560c48108ee2b027b6c2d31ba12d8e5b1847b08ee2b4a5b1cb6309022b227b5c4990b953da62ea84d70b693d9e0e581c910f93d9624f8499167d3d8e4c8847b13793d8621582e69ebf38541748275043d2d965b2847709022b2a7aec5b70e6d2d9656a847b16c93d6e1ef84b89eb32b3423d8b5c9eaf17147ab4f518a9e133c7a84f578b922cd27aac20510ed1d062db87409ea70bf41754f518b8a3d3e0a188c89e9b19a42704f4b88822cda42fc2a306160b9a419c85f0902120c4194f4789121fc242fcacd0912217a644c5d519113d162a88ab490133d144c8848910113d16240848310011f16720812b0f893d0e57e847b154d3d06582847b155d3cfe2df85fd0546174c2da4f3d859e374279cca2b15ed3cde27986231456) (ReplayFast.packedGroup 6 0x38d24bccb4b16d611a423b862309e616f44eb470b847204ac24a8c330b721c2c6db893308ee377c23b8469180a19bc57a8401144524ce4a389c316de2cc40e584cf1eda0bf423187550e1a1382494ca0709751e467728f6c8e1708e42dc812b132a30cc3a18e2d16ee11a45ac4239810608e44bc808304722e644e985bd1d5a3db417e8989130508e6041892905ea12542df89c112fe0a8c2e982d31eda38543c882fd040a03e422a8163072a01bc289823912c616e463a87150e1611dc6e58463126506b60e581ac92ff16e417a85bf0546174c1698f6d0f220bf422a897f072a144c63a870b1b963f024e0c9c113c5288e07c84550739270617a84950b7e0a8c2e982d31c2a1e4410280f908aa058c1ca806f0a2608e44b5499588ee2dda4c4c47716d1260e7608b4692ff30cc4e08e5308ee192a4bccf810aa6255a4bac2d3071d24a62a78f808e2b17dc7984239839632ac11c863f0e29246e23f8b849233327c61643f38bf217dc5b343ed87da0fca488c4071f5523a648c891a8f2317f47af8e150042103c0dd472d8b723af236ec5f70b7618767058bc68a8b17dc79344b98b921cb21d1c5b71c21020e04184b91395020e0418339097215144d382f50b763f0a041c0830972151436e861d0a5612e42a283a318d2178c4e589a713c6276c14a85731cd626142218da311e625d414288888c3b12e44e584b90a8a269c1d18c330972270c23f84050c3a110c20a86d91c5a1e44602812b16191e465358f248c3b11fc2dd84b911d226244c18b0d0aa61264095899487470e8c25c861d13211b7e716846c8c3b15141d184b913160e8c25c898f0a8a1e241d184b90dbe110c30e46df897225e21d1c4b90a8a0bd41d145cb88861e4471043a393960e64475878918661b7c1cc8789134e0e6447583a30b96260a36fc99f12fe16ec22184f31dde26b236ec63318d2272c4cb88eb0f121b744c289a70747110c1d146dd8f12271c4cf897f07be110c4d68fc51c7238822e5c3830b7610142a586df131112e604185cb0972315a1f8c45d05aa0fc225cc0830b9629bc2a2863318d21e24298852b05ea3e1c2de8c3309e21d5436e89110b7a24a425c8a85166a2a7a25cc443097124a65938b35160112e61ef85bd0a7e19042788701097224a47928bfb128e23342c98f98925339c45934911963e2a647f28b6e8dbb2b845748ac71ed62b7233fc443086e29ea2e5c9110b9517961c18e868b971b7453785bd010617946198f870a8a1e243a185e909e6188c278875505ea0a8c552812b0b9618a65bb8fa716d9172e494854b093230141c185cb154d17962ad86dd0bca29bc041854505ea0a8c33f812b0c520bd41518af7068e30cc2a28a2314fa2c1423f8afc94fb11dc5938f250ba629f2511c2f50ab60a8c33f812b15ee0d1c61985bd0a8a2a3c59587430bd2288c57ecfbb0ba63cfc2008a7d17f5288e4928a2315f92cae2a28abd88fe2c02547c2f505462bdc23b849909e6188c7dd846d08023cfa494c469157a3f8c57c46dd8bca29bc36e80829223020c269854505ea3cfc552813d081d0e6e169839a8de70adc17346dd8a8a3e2c61985bd05ea1b747c38aa509e604ac48846dd85ea0a8c2ad867f0256174c2a28f8b12523f645358fa5180a1bcc36e8ce114fb10d44aec2d3072924a67c58c3309e624463118b1f16de30145d245e58a8a17943c48a7d010614ac53785bd05ea0a8c72185f71f0e13cc311891112522ba47f18b76925339a449849118bee13cc31189111e6a3cda488ce69125224441c189248bcb020c63485e50bc629f4295853114de151417a82a312ba04ac5478c0c92bb2cac314c6031fb229ac7d28553180a12644ae86230c512cae2fb85bd1e3611fc2798623165625ac79bc47f180a251a595c5bd052a3cd452d88e516562a7a79ac5f708fe1d0c2f484f30c46288c6028b6c9e3716f45c2892d1cd32c9c2fb87430bd2288c58d4b8588ee2c0253ecb851f0e29bc2de8545163e29f4721c12b05ea2a3c041854518192e165378545010631a42f28b1f0bc614c45c24c0d85ea0a8c7af8f3f17db00842074b85852a258c52a88dd15322cae14284431b3929f6619847f09e6188c5d2847f180a2dba537cb8b14de2e0c2a28a7d16152a9615185d315963d7a53ec5bd16c22b442028f911bc129be5c582f50ab62a9453782a30cfd29be1a38083154a16f45378b830bee3e5c27887550a5639dc53e82fd17b62e02586c4950ab60ce41a38a731fb52a965378aa5170616f47ef8f9709e6188c0958b61171610147c8846c94df303455249a5890211fc4c5487787a20e4a041cfd50a8a1e240418e4911d621dc4e28545133e37e43a589ac90ef1514041887713523f544cc89cd1c9210144ee8fc91bc121de7ea80830a8a39245378df90a8a1e244d2887711d6262c1c184f30c463cd24d2c54510ee2692537c5450f1226844758df90e9626ba041cfd501062dd42a2878914de2c3459584050b7a2e1421b8faf123e13cc3118abb070639a45ad4b8595a62e347b28de09657390c5c248df92ca0a8c17482fd1c6a161c46f82ac961b29bc2a28789123e3c9246fc1c511bd29be2a287891f5e16f448f84f30c462c345908aad07063ce2041cfd5010615143c48f9f16562fb42228f9f0b7a15143c48b6f0bee29bc39b4e9f83623e0a5f6c5451601))) (q (q (ReplayFast.packedGroup 6 0x17140a188750a9e1514267829d0a9617140a181331ea222fc2e2829d0396153c7be8521099e050c09981bd0b72101c24f8de111520cdc546454b82662e2a2a2c133122106f614e81330a8a25340e58557037a2e1c2e28f7d0a4623422a2c4cf0a9e06f414e81330a8a17140a1854b0c3a11e443a854f0bee1ca230ec54f099e3d3a2a5c143116d15162a785f70b72254c499861c88631b946e58407093e10c471a80ff1e450a7609989c9026623bc14e85450b8a152c443463f893e18122a2c133139d0a760998237139904ce17a81330c7e11dc2a2866f087e0a743e28499127617142fc85b90aae1d5a3e2c29d026619bc21f8b54853b04cc33785450c7e11dc17a829d09321f142a78449087e16e417a864512060cdc59a89128f8b17142a785f90b721d5e0e5868d095a13cc17e8e250c460ba4156812b0e6f164c236429d8a9e04cc3378449087e10d42a2863f08ee17e42dc829d0e6e124c2fc82f5120603e419b8fd1073a244c095840116e51cde2a787298b7218760e5861c8cdf19bc2a2863f0266020c39445e98aae17a2394c4770bf21ca449d85f11efd1ca62dc855712e519be2a2863f026619bc2a784771ded19be2a2863f0266153c23b85f90e52153c33747299efe2502337c5b912e519a620286058e661cc43788dcb0f8a11b22a5c4cf0a9e152a2a2c1330e5210fc47689b502661ca431f82370cde133c2a7843f08ee17e42dc8fcb066e1514256898d0c0a188c3348e8909c119be0998729046e19ba394c63f026616e439488f10aae11dc2fc8e0513bd1ca631f81330a9e16e4394854f08ee16e47d889ba8e5311dc70846dd88c61ca43ab466f887e37fc4ce463f8266270c5bb85c50cde25142a784cf0c7d19be33781330dba120439b8791887e11247ce833714e91cde4e181cb16ee04cc2e285dd0e661cc435386e5055a164c59885c5093610ba36ec9c30396155c5bb85f5026616e425686691dee2f1c75a466f82662ddc2e285f513861b743378945124a153c23f8eca8cdf1b7455e866e8dbb10fc2228aea8cdf155c39b4645887e1114491463f828621ca317cc9f178d17a62dc81cb095a06b63348e251ee60ab2099c5e908ee17e40de8493046e26542dc82f5026612b43a18e2d0c7e12643178205035a04ac7dc866f0396163c7a641ad8b7217e4278875505ea0ba417e8eaf1c6a24fc2c381ac8c7f08dc2f482f5026611dc2fc81bd132a18fc095823705ea04cc23b85f9132a16e425687430cd238b42348fb911fa2d4a31fc4930b720bd470a896d040a14fc31f8dd900de30da099c4770bf226542dc89dd11ea26e426785450c4628ac09989e4897310fc25c45e9846e2dd22a5c5231e3d0a760de85b7046e30cc3c8829d0c8a153c27585eb12f2252c47e89c6853b1e442db8931164626ac77a8f10837b08dc0418b97046e2e2411b89950b723ebc17a81bd12da25944a484cf0a9604cc49f41bd854608dc4ca85b91f5e264c23f87431c5a14fc32084f10eaa0bd40de8ba713ba2dc424c8c050256237a0dec5b9046e3ebc4ca899308fe1d0c2f48e2d09e21d5417a8ba91f4e1b744cd8ac913322b7c14e8c050c5e3c442ea8561025610ac2898511037a3d7a4cdc237132626545d485b91f5e11fc3a184eb0bd638b44cd812b180a23f44e2499b846e264c5d489951f5e266a36ec47f0b722cd436e81cb1389266e2dc847f05ea385410284f10eaa0ba417e8463092a2ccc24c868d0b0e06b477549958aae153c4b24993846e2c924c1c08316f525fe11b8b9692f3111423f8f2492e7072c3a2490f817609744874911846e2e2239bc5b90e6d08de11b808316f608dc4888b8292c30a8c7b08dd092673c6458749218b9a101c24f8bc31c69244611b8f6d05fa2d845c589cb129e072c59e85cd093e38d4771875491ef2d8423c8b0a919322a423d88c8918739dc5c54239839608e211bcf0b046d151e24985468f2311fc23b8b048e17125c5ac45e592c238d22a3cc4f0b4a288a11ccf0911ed08de0418239046e2b044748c330bca1c2c75685470f2216f44e9479185ea13c459a87551f462d122a3c8e9156a264c2e685468e172b6c5ca8b4b13ae101c24b85bd1bc117965b58b2d1d5a17344df85478b7a1e4211bc08304721c2c23b85b911d230cc17a85471222179459a853f0e8618fc7168921136a0a8c3178205118624ec0e58236924311dc2dc84f10eaa3e8a2f2c4770b7230cc3a18e2d0bca259c61e89408bcb11dc2dc8c330e8638b429f863f0bca277c5aa81cb08d204ac1518e1511c2081411bc285046d24464748477124216e461988e909e21d54499413388ee1d0c71684f10eaa17342318469122204ca499cfa31571248623b85b9186613ac2f5899b15ca248447ec1cb178d151e2dc8c3305ea151c4998973166a23f24b9c4770b720bd459a84f10a7e1d0c4b98a430eaa190471681cb08c611a417e812b1f360ba2499c49908ee16e45198a31099e1734203868d1f661cac488c2fd02560a7c174470b810608e45bb88e9126518be24c847705ce385417e812b0d1a1614337454794722924526891114ad08e604185f104710a7624c85bb09e2151c3aa829c8a8f126423b84f10e861d5471685e90c5e30142a382fd1e2517c67c085530a9e255a11cc239025630cc041870b12f23ab45b48b470b9a11a431187590be2) (ReplayFast.packedGroup 6 0x54a3c5c7791ade1e2c3d647b5840e1e2e036806700d601a40388d3d1a460e0c097878a8f53149c3b847a78f6a1ea423b87a68f6b11ec24087c28f4729243da847b0f451a0600e840e87e31f8c052835f014a0d5c28983f10d0217446f280a10132019c00e851308ba0f1c1ca86130c2a04744b681a08d03144c6d180a50c2a11743404de5814a1f8c1ab845706bd377e0768d149bb3157c6f24db189061a7a6d2c55b067229ca6d1c2a313d53676035806905460bb26c9c06700d61574179824e9adf1de43ee82070f1d35b614d82489a93156c7804d3f8bee154424484f098df180c5afc52318dd204e2408489102506f67ba81bd16bd34c612880c10101090e2e0824299ff17042e186a299f704541634cbb8e1a164665d859109bd2c565d9851091772c540e488ba8def014c37b865699eb01141a8424384860752675c59105592c1e2e085c3160e22dc0e489a0853b155c14e4ce3876212aa665c36f17bd32fe06582528e2b153c38a4cab80720d4264fc5c10b860d4264ec5d5059932662e182fb0e0d0a760e5829c991308641764c7580360d3a637c1c9053929f62ae83ca87b30f6453e4c4b925e3222623c5c102be0ed42ae8bf0987f007c00d82f51fad30de24c8cbe98571b94217494d880e30aa445c5a5129914662dd848709e1145628a851911c521f646c888b039621f24eac1c5038e275228acc3711ae145446d4c378a3a148c5c74519972e14645ce45258a4a2e5a0e6c02f046207340594bff80562ffa616c20100b130360158052826b035c09a421d837608725ffc1fb00a1088e05e822297a30dac6244bc7804e014a5e1c06300c2348a5ddc4d30a560f2a5d3c3cf06bd0a765d3858305392e9e7bd85da974303b42438e90911f125c44746498c92334a5c9c3bb07cd2e1e0f581d28dbb10fc36e4b85808a275a576c43b15da1d9a192c4671ac9084646e81618aa222b20afc16102bd061602382108207141437e40c982de10a4081404f81920614027417f81c205fa18dc32506361882586cb0d0d812dce76f8b71983e280a5b5c0b700a92d9e23f8ca496a711fc76a4b4f993a270259ac403085e264c3734b33890213c2595c2f505d11d36249874c961b3b6c57e4b05825e11a257ec2a105bd2bee24085550a95199e70586668837121c20d4af797fe1762576c73313271b6c652432d8a1a264a059c0b306592b961ba8bd0944715745114a078bea281a56fc5bd1d552b6e2e9863105a6312a181c26906052b3e0248e84820b0184082423384662b3a11ace611dbd08ce2ff8233046a3e32567c4f1095a1b047128f89062d2b26148828f01592b0623d84ac957b03b476f4aa5890a388254dc04306992a3e6718e271dbd2a262278dc294fb09c45ea4a6f890612ea52fcba30aa22b9a3a8c75118dd295e1298251051e08922e5c47f0b951bb608382c885d70bd4034806b0142028c37682ea949b3ef47b14a4988f212143d34a438b62168c1634405880a106251cca5f08fe121453240e9855603a2519c4810a9528c624980f91f6d03a66e280e90045288e26a81cf07952856751822492072e8448142cb89360b2a145c2d705160982507c2a1071126d60e289b4940f17e42fd8a1493e727cc507847b13e927ce23b848113e527be2c38e3493d701a40358e1493bf0bfc4c349dd9b1e311c6b6498393062c3c2428ad493af01b401147698ed2364c6a4822d1ae91da63b48229046234fa3b4cd31045635ba1c4c2ff05bd0c7e16b8097071209fa145c769063e08ac145472180421c824cac99513de111c4ff4995888a2652081c0d30205274613a822487130ea41c4420f8a86083a4e4ccfb1b3a07d46c349c78b7a392208cc2c502320b324e2c27903dd270617f8314937f38cc25249b5930e288425240f79b4a36b43138db081d325cc07b813d022a03a24cdc5d5125e16d24a2c94519d632646b44995889227aa4bfc1c50949254e16480e30b69254604e809b061d24064828445120124be1528994921b24344a88443125d252e4a9894b092e25024a2c97f128926561538022932709ec0f749898b8a2eea4a4ce7112910b8617f8e351df60b824c1c47f09022aba4bfc1fb03e233ba4bcccff1b3e07d46c549738926371401180f7073925b60b181871271259603e8c38929b16cc16242dd85fe0b724a4caed093e2bea4a2cd7d193233d2247c48f1d4d24fe06e80df0b6924ee0c68e3e926705dc18748fd91fa35f40fc8cf492470b4c16249139862076a488c47b1d5d240e2e38b4e91fb07dc1008cee91e316dc21d8c3e91df393465f48ed9e563d0246fc9b708822612468cb5908822a7a443c5c5179121d654d844116a921ce66582ac8f8b17142e48b588eaf08c403944318b9a10c2290c5210a46228a394c19701051b7e2ea85108cdf148c44d461d92d2072c4f045458dbe1d0a22bc5d10c62115c29783c687eb0fd423c847b15590fd6581848515910fbe0c88082846f0fd41f780ac82672cdc2208236810704cc0418982846f0cdc5444083826608dc0418545172619bc30e847716cd19be21f8b448c3b020c0998545168a020c11b81330a8a2e4c2e489d107e617c47654545810617c42a285f7026626245a3854b8b6e37d22a2c08312fe04ce1518132837b11ec5674133826606f45c1429d9ef213720dec545053a04cc2a784cf0a96)) (q (ReplayFast.packedGroup 6 0x194402c43cd9a0a05b44bc40899a3a0f34123405787f212341fe404d82ba092468782651a2e026c0268095000733a46ef8d050492343c1368d0b03f209c468f84ef04d634346148e750c9a1a2c28082651a2e0224763800300ae0d846244359803a007c00b815d1a3a13f41ba8358865b396c63e420f87a237f20efc00510e106561e48d1682cb039407384a6809f027c1ab404985ca343200ec01d07aa346c6ef8d05077205bc1e48d1704ca034419683cf1a2a0194567401d86ae0d8402485010ca60dc4674804f1a1600746878249185a022e0818d1c803b008404d801d04da083a027c37119d2012428086530cee08241b0832d02ca013c687808b0039013e1b0832d009e07e40b4c36f1a39013e027805482cb07d40b2804f800a077a024c3611bbe341404d8beb17ce012468981690112024c0b78167003a346c6838d0f117603940738ce9032a342c0fa835f0962141c68b8bbf1a3e0dd40278d1c89630cb404d835f09da078c347859907d612d4258419584f206520b4cddf1a0a034476340499bbe34140688710803b377c6828049065a034400e827104da09bc1358d1f1a16344c686816d00c6142474c82651a2e0d5c1ba8d1d09de31f410486770e21007600e809b02d1065600e809b015a377c682802117d62f9c0b781671a36341c0ca80e5094e07ba107c20f1a3e14340f745099d923cb463e44ff813607dc0fc8d0f1bca33a2253c5090a1e16d2196c32d094e325c68f44a787ae0cb412a8f14893b323421582ee865b095400e809b1a16099c68f832d145202b2196cd0b04ce0f5c68f42b982e20ae4689426382de377c68240d786be2e9c2b9835b07aa345468f8065065a342c1b781b51a1a098c0d78d091a36099468e837119d207fc01580d702de05c447e432d83460dbc68e88f1060713bc13381f903c21a3c2cc85a10939083e1df83c31a2e34540368094835705b40248265041e06ac32686511d023b1c00581b7190e347a0d5c26500a60d841b381ab1a39083e0b6804904ca0004001802b1d8e342473f8bf30a1a347c0dbc3bf04d23a620bbcd1302da044c682416583ea2daa05bc263041d026e05b8d1701360ef45d6409b816e345c132809b1a1605940ba817302ee06dc6824265817223c20dbcd131a0e2ec4132856c816f303c05b81771a2502de70281b70136342c0538677041202dc0fa8d0f1bde344205bc09b1a1605940538cc319ee0e1c05b8d091a1a343c11d850a81af0d9c06b4249816e23c2117c0b717fd06de0ba817318f6341204dcd231176026a096c50503dd026e682809b19d1035e1de8184813705dc68981791a3605cc683809b065a347c25383c504d219dc06b812d016e0c0a04dc1771a2605cc683809b0152029c0508be517d206dc0d781b51a12343417782d9031624ec0c488910fce223424181530c7a17cc29f86c5045e21bc7528248813722ec0b280a719d2026c5f08bf51a1213fc68681fb1b26347c03182631a1e34146f687051a2e37d405c817317622b3a702c1751a09026e04d85051a3937b66748d1103f60cac6874c9784d2381204dcce90136029c1008d111bda343a5d6c1791a3513fe68481ff09fe34721b9c3bf0786345c68a83731c0d0c0e1818d0e8adb01845674289835e2eb2105c23b052d035e06b806102ca082a027c15d015a2ee412a827904de34346858d0f00c606a414481e1016e325c347804f0b420d9c2b68d170ae3150c5db449d84ce07e41dc83d507920f3c2b88d1b1a2e34541b380b916fa12741f54e05993e344a357c0cb03050a260ae84ef0d5e347a12bc25704520a226fac3bb174e34526f2c0c70159377e0898d109b2707cc68882bb1a15364605c80549adf05b46828d238576344264fc2b71a2131ee2538d06960f0dc401c404f811213bc0fb8c290d1e168402785431c363452027c4ef03ee057412c856d077e0f1468b8d1b18f606a46868275009e33a458381e298f713bc0fb825903c22c1c607c37719d130066e388e28c730004006863896fb01941dd8c7a960f39d43268c2c954f381c68a4a4980b233a24bcce511a0923f668982c11a0923c667488bb824634423eec36f0ae91de61798778830317040c047d98162300207ec03b01f91f5602180fc8f5b02e41b286f68f5316fc2e187ad0f5210dc21f89a88f531eb42df87a9160d1eb62e085bf0f5a2c1c21d8b7d039223523d6c5c10b7e170c21b843f11751ea621d89cc8f472fd45f982508f1700fc64f477985da05f4173476391fa25e21cdc5d307351aa616982c28967031c01cc03900b50fc600d83508533121c2448aa682bb0fc43ea87c901460264036806700d623c40ae84b307321f743bc83830f461e2c6b787631a7a1e0435482311b22063c14c46a982ba23c425987c90fba0e0c3d1878f08f6303c2fc83f10b6e1aa23d1c7790f6e01b4033801d002e0fbc3c080fd0ec601c46ef44b38f5a0ce43d4415d87e205743d488f10f9217e42db80a30132019c035829b0492364c19c81c10f461eb43ee8551095a38943c084a50f1d05763d488f10f92144c3ec836d0b821574033806b05ee093c16780a5014201b400e801700d20dc42078a49096619cc0ae82bf145d29262ea84d3014a028c2bb851082bb04a40ae80fc8fb30fc43b8851d0fb123c619e87a98f421ea41f847e38b9223c23e1c07101da) (ReplayFast.packedGroup 6 0x3e13e8bd6800b0eac1c84003800636541168d76800708c41158d7080030004060823f17a500060128d0f0002096c68982590009000600080931bbe341400180af013e027404c88bb19d2003c6858057077e347c72884ff048e3472007c003177e0ef41df8d1b070a347a000c00f0002001664f8d0a8003007400180af004a343c015831100020a3432a4001803a000c05788bb19d2014402a8001000900ae00e800f1bbe3414001809d013600ac00281671a0e01543268e75061e0e1c02440558006377c6828bbf02de346c05788bb19d201641b287d31a31001600e8003015e027c45d8ce9008e198c74c88710c9a3b24002805903c20d84276835c8057377c6828003015e22ec674808d1ca1007600188bb19d207d402a400f9bbe3414689816d000602bc45d8ce9003a003c685802b00c601940058d0d1a2a06d45c28d090116345c0678088811700740318d0d036a019468a8003170a34240058ddf1a0a05b405788bb19d20654044cd0f1d8e393c5ff402b8056015e5df80028057377c682816d117633a400180af013e026400e81951a1e0134684802b03f606141b3808a801f377c6828d1302da000c057809f117633a40238cc30d6e07e40fa8d091a3a343c02b8e99159e3b2400781e509da1bf202bc06319ce343202ac0cb1a1d0096065800380aa000c1ea82631a35000e00180251a16096445d8ce903ea015c3268e751e5a078a02bc8bb19d2000c0128d0b03ea09247a4805880ab0254686806b00ae000c0128d0b04b222ec67481f50492011c04d80551d32019468a83cf015a09dc68f808909da18e405bc3611c0d02260328d15079e009468586fd0fae13bc68e405581120d5c04483cf1a2a01941ad84ed00a9025602b8003004a342c45d8ce903ea09243354089917633a400180251a160d841e8405580ae000c0128d0b04b222ec67481f50492011c02a405780ae022468b405780ae346c00180251a16096412488bb19d207d46ef83cd1a260efc1dd8d1f1a2a01b436540898112347c1e18bb68113015c68d8003004a342c12c8249117633a40fa8ddf079a344c1ac86ca80af000c0128d0b04b2092445d8ce903ea377c1e68d1301360ef41e283c11a2e347c68a827d1d1d01560ef8692804b015c0558103004a000c05b8d17117633a468e820106ce228a012c05704f6347c00180b71a2e09cc686806304f2344c12a80a3049222ec674836100aa342404a8361077e092445d8ce9011206bc00e80250045025645d8ce90006080404a8d1c81af13041074055805607ec02a86550c86095a05bc05704e6343413d8d1f0006092445d8ce91e06347410080b71a1215c40d340b7835e015c051801d148d025645d8ce903f60a2468440899ade061202bc0571a2e026c1e480ad02ba3c0c68e405780060a0404d80571a3a0574056835f117633a468e8367000608041aa88a280af141406b4003917633a468780031a3a015c68b80891a1609b4282812c8113015c68b8d0f013602dc04483bf0776347c68a827100da02b2044c1690112343412f8063117633a402b8d1704ca343c04a8047065905a66888d0f063a05da05bc0891a1a06a412f88bb19d2344402b8d1704ca343c02380ab07720f541e783d71a36345468f80b7057205bc68240b780c63b9c34c83f8811322ec674808903e612c2044c0571a2e099468780950136344405b8bb501120ee41ea83cf07ae342468d8d151a3e06940328c8b04ce08240d58692816f344402b8d1704ca343c04a80031a3a22ec674804701363434031825f18523b241048169016e02b41dc83d51dce346c0d5c2b91902341205bcd0d00da1dac05b8d1482d334340318265117633a4023827104de347c6898177036d02de27e8d1f0a861db2044c20b1a1d015e687809b000634741e481691a16015c5da8d0d03520dd40448d1f012a0a541138c7d0d0e3a7405b8aa682d309b428286ee80af000c68e83c906ea015c57283af02d1065645d81ab19d105a65f58be7064e344204ac4ed06b605a4001c8bb19d2057400184ed012a342c15d826d117633a40968194812b000c0ae809b09de093468f400382ba22ec674801d000607e40ff8d0b1a1201360d78a468007140468f815d117633a404d80951a1601345da80ad1a1a000c13780631852344c7648e750c9a016445d8ce906d234643e9837317ba346a04ac3030a02347c0ae809b17660ee400e83d5079e0d5468d8d15012a00940f58e0e812b019445d8ce904da057404d80951a2e0d9c132804717d62f9c6c886550cae19442bc85990a520fac1f384d9096e0e641a58d19083a129c08a8d0502de06dc15e8d128607057445d8ce901360c0c685826d012a04b468b41b9837207ba181c5011a3e057445d809b009a2ed40568d0d000630a473a864d0ade22ec524404d84ce057445d8ce9013602ac026809507aa0f3c68b8d1b1a2a0d9c5be830302d605c40d48d071a2634341728bcd034a3422026c8bb009a33a2280c15d01360936138824c8963343c684820b84d6082a1fcc297044e02da1afcd0f04920f5c1e78d1f1a2a07bc0d781b51a1234340fe8bbc825b0d7c68d83bd04ca2fcc684802b01ae34741b381ff00aa195c2cc83eb096e34641b6835a81af035c096435f87aa0d7a15dc09b1766033c68b81ab9a220aec15b8d050356344a1e8c1f50492))))) (q (q (q (q (ReplayFast.packedGroup 6 0x181429188c50b6e06443fa88cd080e11f4472849f03c62254151875b0d961bb42a2475b85fa3abc376c54f11b918162eb8521049a148c46988c5049a10fc2e485dd0e661b6c291860511720cdc46688ad0bf22bea302c43f16cd09362eb8515049a06742eb85210c0a218c5cc8a51168e1bb45b4849f03c6286c15184070eb60bf43658b850a8b17d42db8545025612723adc49f1c821a7634e875a8ddb218c2eb8b130876121c31c46dd88fa254a365c2a30baa04e46e842578baa09bc1388256854f0a9c3764697894a288434b46058322093225cc49f080e10ec23c860519a50e163658258849b2dec4e988d7070a2d1c25c824d14361ccc15086a7055a3e640e089570dba063c52846dd849a1cf43308a1b0bf62bdc56c8dcd146512e615184b916562e6417e86dc897304ac25c8b68870b2dec4318483168e10fc4398384970b0cdc6e64b7f8baa14441aa857696fb041c0114a63893610fc4c4482194c620844114b6b94ce12244134a7787a2126424f8a7688e33a54166415182a211c2553c985153a2a545538b5f1145298e23e848914c5208623d8820961b02746f9496d89260e74206896c95ef3a943334ae585f601f44b64a7585f629d20c9c19304952b562e48262810b03040424ac184be228a553c54f15312a1e0768b7286270c4c102828118c929fe5fd85851eb9233e2af88ce9213155c2a7890894eb157c03e825094b714dc1e54a578bf22a122a2c47d0a8929260658e3a8dbf07ac36f4a3f8b02162c57b4a2983e22f124fac49b1b5927be2ae8c98939f17e4560466785f601f42af8252891f0bec2ae848e8c9310ec3248487139d13362aa84cd0ccd132624584c8939f10ec65248cb83f633c209fcf3d027d137e26f82af0b1a164c46543af8ba60eba49ac0c50071135626a81af0795191632289350876249a01ac03500b526f62a18d9a8faf3f1c3eb89bc8a4b127c2b745218a4a148454a852711ad149654e852511c525e61148d2e85630d441a6855b19890a2614480ed05610fa64a48a3e80ef01dc1f4496b86e200da4b2c05f00ca34a24a9c12f1241253621d8b26925325ac1428a5a92330bcc173490f97222d1c5b4856f15b1241614289688cbf0eec1cf83e500ef197c03b483b909236d4415c4891555143e415883b105a36d428749038876111445f48fd90ce154441c466f94a219bc52c48f1877e0faa461c0df145e0762382c70501561d1201ec03d03b122ee2408f469123371c5c48b57086e2c92446cb7b168e21ce24d8b9890e32e2c5d489e307ce2c9a437c5bd090e03b466a481191862e0a407c6771072120c568469b80c21a6a3f3c42919051f5e4e7849f135d1dde7908b7e8eeb126424b8a7e8edb0bc4173476b888e1114482474b9dae121c242883a8e8b033c1fe427b84f62ea235bc12b0d6d1cde19c85368e2b16e438a47178b6e331a0f1c2ff03c500de06280368e23005c1a747078a5a3312377cb1f0aa22aaa365c1fd0d2d1ade58683148d470c5477f81da8d3315444cb4693943e15444fc468f9446318a105c1c90415078e097847d03c50f0e044827907851a2e02284e70d450e2617f89ef07111a1e4fa8483102119de240848910c109ce2d8827289fb0a840e484fc8cd7121c07687768cc72b5441e83e7155d19565008643902e03b44b8463f9742203a158cc1f056118e643189d316263b645cb45a19b7236fc6ab8d030afb0e7c3ec40fb880e127c21740f581ea03ec0114439820e312a1acc43906b105de15381768af311fc79745718b9a3c1a2b7c47b129905b6169816c851739b4145456d81622f1a235c5d708d505ce0aa81728a53017c5e1417b82f63962061c0c319c5143e2dd874a8a170aa474b45098bf215f2280c2a712a513fe17b8a5689fb153c48c44f78b7a1d12277c3bf121d137e2dd8ecc89bb153c79944b18b921c5a253c5d11cad0c7e2fe831e85d7005c175446b8b8a240a20dc47918090fe61528f6887cf121c76e43d194ea2a1c24d8a80879f381c62483b6879b02fc2554157817e055a191c26d17a905f60be8bb886330c64191862084ef09dc39f43c38b4a37221e0c17119910e1e1c38082875f11544ba43878abe32121c2cef319a50dd62008e5501110dce2978c5c86bf0b4c15c435988fe3bba196cbf505cd0c760f581be860716dc72342df8b82329a15dc48515d90ae62978f8e851b14ac62b428981da106a0a7c0ed090e053a13dcb9d0ac62e8a139c2c7059209e40dc42658b761dd2131c5b71df1097e0e4825b8b7a13ac29f85eb0c8233ac26e425998621d9a12bc0250a21093621f8cd284930bfc23142478b82170c1a5420f89023d6a105c2a110e508262e78bef09ed078e72087551db61bc439b82de83c301bc11589dc83bf00847f08d4906a106de2438e28835718d463c40a1813202840d041a9895a162426d41a781b605020b9c0db02e60502040c03b0101069624c8928832b12ec72f846a830b11dc24c8be308d9040e0e48103056505de4aa8a17060e03845fa82cc82db11742e9839482d304241518e7a825b16246ed4103986a137a04dc42b1939000e0018d4b1a6608a46a140958c22187c1984093958e15545b4408b96c236dc5bb40898b4a16cc1634057880e18fa02ac55f0105012617a85fd0b861c1a015c55f12c900962d885a3058900761de81710cc5) (ReplayFast.packedGroup 6 0x692285c01f0a1504b62ff812c83c30a040f041df8036077a41ac0bf188d20c62fd8c608ed71dac486482b88fa263a3b5c9010ed6112449348158ab60f2a406c00f1c0628fc6fd47f7907e11f457547f38bee37ec21d8b548fd31fa442d847b106d1fa623e8489158901c62fd85f7070a302440a807113ed1f8e10282ec8faf184430a824a8a1f36d4415850e8c9711dc41842998c960a6441a46018c02211c24288368c03121c2448aa88a1f18046da88410a1d16162fa85848f871224431477791a610fc462475b887e26da3a3cb1308762d1a291c9cb088a269a24ec49d1571114e22985228ddb3ab43bb46c3901a111478b46999da62de2331cad715dd192e14c88448c931fa42a887f28c1326944d08485132117762ee884d090a20f22eec48709122aba1e2c8bb1152120c3f443c1878a0f022d0c5531729167624380ed1841149e2eb8a6c8a3b10fc53d451b9212241c2a98a928a0f141c41c847b10b9141e244847d158d0f0e1e18a7e89d32a642a9890a84cb121c13244b999c2270a1e1c58b08290a261508288870b17ec2fb88f885770bec16f42a797ea146a126c6550565078e6da883a83a71a644ed418b9736154456e41658902192c2b8411385463e9a07bc55d18ed003e0f1800f01ee0cf40b240f783c6003c07b815d0a260cf41a48357129202466e288b2801f03dc089851d001e2c6c5cf851d13b22d3421d8cd317421cf44328661032e294c1c28a1d05460bd425c8b6c801f078c048855b022613a40f184d30a4e03dc0ae81d306820a9c0c5892f001d074e5388a7b153e0aec534409183c6044c2938091130a269c4f189b706720aec4cb409183c61f1407b85b703a60ce422c824d07862bd45938aab163e024458043c383c6144c66280f70672070421d8ab916b217d41e1849d8aa22d421e1c86f03222162126c15d03c6144c2698cc5008a0dc419c85c10b6e177419a8ee9133610041268aab0dde09f64e78b00849b177439986db19c210542428ac683a7044c29380f714e229ec21d8ba1032220a2089c11302ca078c19c88dd02c216741e1411382ba09340f1849d008a24bc26980f703a6062c007c19b0baa05742898355015a07b4288819b0226003c16641d381ee11640ae81e3008a24bc28981d31446198c34741d382ba011449784d30a2609f40e9424d81ee09340c88fbf11722e843fa449d83c6144c662855b0a9a134c53e80f70322141c24e859d917210ec46245079bf2220444187e31109127624e8507114a12243f54507974212143f4449d87461d1c45888bd10fe1f0c3fb43c3893a2222126c24d088e22e2153c513198a187c30484d314fa17542e0815d0682266c497827d18c6041c15380e7078602242158e15033a24ca13ec5d503d61b7c5bf827d0589127645688e51172121477b40f781ee078c0b2833d01ee12742ce81e301ee059419c8869093a23742fb81610a0d167628e8b9f16362bb45a645858bee23822b5c09d0955146e0f7826d0495141e1d18584893b127428e8b1b08fe2e0224ec8d308fe22e212cca4110f505960b288a30a3a2a5a0b2c5270a36236a07bc1e301ee0cf407b8dc706e205920dbc9030eb505960f180f70682057449781650b82144c2ea84d30a220d542b5850682cb05740f180f7068224bc461833906c2134c2ea85c10a2607ac0f68023020e12a43c48649066a266c49f816506aa0e44200812912760b3c15b83cd0cf230cc24e8c910dda07040e98259044e16842ce87d70c4e1b0c0db46ed879629f42a689308c930db407b459d8f1230cc2ce84f717f6269a2cecba50aa22ba226ac7c51eb903de0f184d30baa057428980f7144629f426a83431f2a26244b583910dd913562eb845f14da078c28984d301ee29f40e88a230baa17040ae8023069a25ac3248335059e266c31b859d057f06841ab40f781ee078c27484d481ef3e4c0ae81e309aa182428985d509a63e540f589890bae0d5c04f8039057e28bc200855b17e202ac14b83d501ed2626269834912a503de0ae85d703c60afc215855b0c3e1534536845f15361da448e80f7056e0b9c50389311472120429388d281ef175c22f8a6d03c610ac2ad861f0a9a04a416082e7140e03dc4c18930857f0ad415f892f0692010c22f812892630e8c3b48bfb1261252626983d70dbd13560f18513198a134c02285d509aa074a461c36b07923a2a459c0f51511135626a8f948b0b3d742c285c717f62c72434c8c310d210fc45948c3888a10ec59c851d117d22de57f855115450cb630a832c91672c2428e88b690d32bc428e88b286130b3c18481090585207e4fe843f13fd2036587843f15f1198e083896b0252051c4614649820e25ac19a863f927e04a21f4cfdd088a24aa12cc78904b20fa44d5880d0c9226ea1f4c66309ee15445918ba110d109663b389890e66336c4a44037806e04a20d0c09f015206820dbc3e90fae06dc31f8259103d20d6242883484cb03b413241b9811206e23bbc77716b9264e53c8a8a908311ec420409b85460c1c4aa8a171d2a026a145c3050515254e2e18dc5133521ce4c987548a0f175408c83350baa0b342838107081d1d6e459843f116d1bb604b82b7028d1b2e24885230c0b0d146e2454589ae16bc291c0f5073900f6125803d049d093644f843b1139078e2eb85150c0a06742eb824d0cde)) (q (ReplayFast.packedGroup 6 0xc661818924859b1bbc21d849c8523281c3a081778dde074c0bb81bb81da23f204dc6ef03a61924076817680e3281c5204003831e000c03885d70632157417b8291095600e40ce8a6d03760b343d18537060e026a18cc0710632021c442800f063d0c6618c80030c6a01c421a8bfd0e16128c264832306420cac161888b0216370a001c18f135e01c418c819d0bae107c001860d0ad50c7e33b8302810f3eb41938a90800701c418c819d0bae107c2d882fd0752000c27f8935063d000e2eb8885001e15cc29b8087000612a4344839112ce252c2a145b180e20c640ce85d7083e0b3c19886070ad70d241ad84d304420c744a984ff8f7a1d7220fc189059e17f4151895514420e3451743198bae01c40ce8a6c859b15741488039051e09440dd85371429089618e898880e3063c03841778dde27dc0e9409b94fa0b3c01240718ad601c404d8291095600e40bb81bb8aba0bdc128806b09a617542e0834912de24bc27f8e2307220c140dd841f063105de04d855d05ee01c42b582910956094414785d51fc2387c1128955059e05a40a0413f927e1f5204dc09b00e315ac2eb8071027e157417b8291051e14dc255834914fa288c12885a3044a01ac0bb8752827f15ac0ce800f1f0e203c5198a1712aa3e0c215802106120502042ce95058501c62b585d700e2157417b828f147214dc12887a314fa28542d885a3060e255409f82cc80e33e1c2b58a3f010a003c2eb853700e229060f18e02947f15ac50b8fe11f050c7e2698391063e2624110831c8ad7063c2b589af8aba0bdc129804f095525be2fe821912a515ae2b5809b801e026c503819d1f0e26ba18ec2a506390886110879f81560d5a2b5c18f0bae1e7c2ae82f7049625bc2b5479f833a11ac2eb8f87059e003c5108a070f3d28ee2e083cb0b52188251cc03f069925be4b785a30a6e29f2519ca0708d61d02510c2f1060e258404a85a314b515ae29b8a230ad525be50b82190aba0bc418382a3054e11c233bc67712f91a26407808b0d110c9e2208b4086330c6419382c48c1318240e289129287020c4b788eb13962ccc4cb4917914e08441314915922e120423b891489731ccc36d84b8923b23ac4e189cf132d0e1604183851f0e16dc4a78c271239245e4a189cf122d28765bb8ce1164d28162a88ba493ff04ac7e744b98972269a4fec0ed13ef308c70c85d893d703b438b49af901e380a28ec4490a3922662fd889892fb20ac22088209047208c220884e92573ba439985b7139e34fc5418441165d0f0e1e1844912f92216442855913d501de05a80768027099c00943c3935e11044c0427d8b6e0f0c495827d15550f0e67083c293d7253c224890a87872b1c1e1894683cf2fd40f3819288e311c4646456b89fe15ac11249bd832218da409c1eb063a3bb444581090ec91bce5fa86f2888f111c670468790261a1a4d0c9a111f5232646488e293571e7446e4905920a16d2051c06b00ce02640518d6c934b124419b8a731b8924160df8dc49193241452c48a7914e23224d0c55913f1264646b8555115925966e38f5c916b21ec2ac88ac914f11dc24088a68fd71fac23e8487116925365d1854f172d25261408ece92772dec2aa8ad08f7b110422487bc91073a6c4414925929a2d6248dc5c90b8e2d0a481cf4308f2121456148478b06240a40fc847090e11e442e47fb8ff6121c23e89248ffb207c21d844514091fee3fd84790ff923de48d88f6861b029c10f830c910322044b4493188f2121c4274927964e39cc58f490d92122e5a2f5c4eb17f617ac63549098aaa2b9a40dcd310495206640d8818920f11541ce8613071d240e2dc8eb89197022c6d948818aae2e5a3dac88118bd1d1625187448f3f203c3a0479d8a9e235a245c48b18ed0f4625483d11b591e663cc8ca119da07d46ba47999afe232c6b5478380860d423b9c3ad06991d763cf87990f061dcc3ae87b50f392406273835091f335a469a822d1af5220647c81f5110123e66c789bd1b411dd6652893c8e1f08ec74f43d194ee0f443ba8a908e17033c38745439b8236642a18dbc81171c2c04548f18a563172470c3df15cd022e59e8b8b093e022a385cdb70e16022a2c7c5bb09d617ac26d858f17f5211e580847d109120ae558847d1059192e33b8603110a192c423847d157d2006400848910551fe63fc848908f61ff23fcc7f908fa2452403c5c91eae11f423d882c90072384403847910052386243847d133d1fae3f784790fd5206640c847d1475230e2e48f531ead22f62e4843f0e8106a62ed87331dd21c340d448bb80d6019c60c48b38b1e1062458c06b00ce094240dc487103522a658b843b1695143e301850e914b12742208a68910b2214224844115652216530843f14c9220e57a844114e1220667c8d010a8633ca38cc0330e32094a400c80108f6201a405c5371445069e405847d138503d607c82f313d6069c07a481b88f2206a43fc3830749069e15482191c2a1de40d3486f8936083a434c667149229d242dc2511d52094a426c9d70055211e2418e02908b154c47f4841901213c21e1c559090a0f0a41ecdc5105f086464a464b8c9620ba12bc26d04ad02ee05d88f081f7173407d412d8b0204b20efc01f03bd1b7e26b86de907701844b242338b7a08ca41cc5f7182d06a62dc81a8832b11dc0ca41a588ee) (ReplayFast.packedGroup 6 0x72c44445798bea22622abc55710f506e62e985bf03720b0a2b5c5f51d8513362dc8485099914de35e834e8a4f0a8c1838cfa84cb100c13242cb8bea0b2a26dc8730ae10ea61d484da89c317ac2c4858b188213821d4c58b07521c4a287c3df0b9513fe4e68dff1351138e435848915cd132622a8e3c88d72e244708a9c883f272c4b889b70bf622f21e2c5571c190f0673589da823317544978119058e07ac5be43a98c1615e21cec93502510c8e10c8c3e863b2f643428c02863331bc3f542eb85d611dc23e886085d72d84241885c85330e0c46e4221825a028a09cc003044204e456c427d9236098a09cc22100061f0c14c800f02722b5413e42998442000c1f9427d801e04e4181822100062d2a139c73d04d319844e042258bae1d1c31c42218442003c0018dcd0352201c112847d179220da11ec5c9136d08960078f5717921fa2110c555044a2d7c110848908f61fba112c8010443155400781a98b6e06a42c18581183504b609689d2841f1c5c2c0858d199d081e26b831c83c711e43344177892a2b920a8c47d02a1050e13483c0825b15544cb409b853a21ea038c00f013601c4096814316be23920a1c55515d1026e0388003173101c6038812d000637340bb85c50bea026c2678143122d026e0ed87330e1a026c46e417783b61ccc37886ed121d01c60c8819d000605dc6e6830300e20f120bbc5c50bea000c41982630273000c6e6412d93c6000c2eb8a11025a221c4ed412d8006274a051c12d108e098a04dc1c909c50256399870d188901c61818b5f1011013e224820e8007175c001809b012a134c2ae870700e229f4027849301f20bec38c81910c6e27bc2d58147024e0e72027c0030136025403885c109a60d240518c330aba1c1c0bb800f0272192c027808709920c0a027c00301360254051807102ee003c2ef873b0c761704269834918661574383864b1c06107c0f1860d1312266c18e81eb083a08f402780390f32058445541e390360f3442d8253042a013c14d4139814624bc2ea8091063a07ac10a8c51079a04844cd8813126604e20bbc4d3069217f44b7822480e305dc04d80950aba1c1c00781e305f6220c03841e39fc228e442d40718bbe1ccc36d80710c061bbc652829882ef026c04a855d0e0e387c2fe82a30baa134c091c5c119b1025604a833d0006175c00785b71f0e048c27f81770442078c0438385078619d44f981db0dea3ba41038914844308840f1c19103c50886041867683c725f440383a90bb505de2db84ad04c60c0c71285870b92231c4a08f991375048e00780030136134c04a8f8703c6281c70185df0e661a9c7748295069205dc22782211962048c19a4221889e088418e895300ce1da40c887f883c7003c7c38c331c060fbc283409584e63e1c0f1800f0322020c13e89830b8a025213ec3030d8509ce007827c83c73e1c1398f87001e078c18c4273801e175c28783228137026c19e82730ad630cc3c4800f0b6109ce2b58dc682ef16dc70189f3149a24544bf88a68137175c00181770ad6026c31b82730926157417d8537147509ce2eb856b0006003c04d817708d6176c39985b705d6281c7c3827309e10bae1758082813715ac00787890a4e177c39986db1866026a13ec5df0e663ba436d827c85d70bac1a4880b01d1079e0f382a68b63177c39986db0137026c7014585816a197a2b5c19102ed150e4fc847b142513fe2fa85f710e913562fc85f71d663f7a1d4c5b71dd224ac4e7882282ef05dc19e83a887d3141c13143a982ee0ea427f800f08d60fa426a85f712fa098a1f4c46b0bb61ce42f787330b6e150c69f83e911a1150e43a830316d61224220885689ff0cf4264c4c91149135655b844114cd13262a8849d08822a6220fc551140a127454c886f17050ea60bb833d07522ba420f85070745107e1d4818b15c213442b1849d096229a21d4c00f0bbe1ccc2db83a9174a34fc43643a988d6003c2ef87310dca1ce42f783a9074612241f4c8671e0a21921d4c551093a03ec5b743859676264a193c5f50bee2d5218fcaa10aa22bca14cc3a90aa226344fe882c82ef003c23585db0e661ce42f78177064e1bbc18f860105323c142ee432782ee11ac00785db0e6610ec166831f090a121c4164177870a003c6fd817703c60c9a1c2c00f08d6176c39981e30db60e121d4c9db13fa215a1c2cce1194a26b44fe884e82ef180c0bb432784c617242e389b310aa27ac5784323901a380c2fc85f71bf239946fd431f8b6e13c418187f2852302ac72242739dd21a9c04185b7114e0e144a1897f13e5026e3778ca50939000e0c78002812b281c7c386c30ffa19140db860912c9000e0ce800304e60cf442187070a9a02541838a0709a614b453e84d5001e026a139c003067a0254235819d10860c1c007831f10860a420ccc5af0b5209ca04ac003067a06746e380948137210c36183e906050256001836d012902164aa8bf5010902560ce88430006003c04a852d0e0e337c2a68e02812b06740018843001e16dc04a809b140e11ac2ec873302ee13c204dc2cf05e2368c50b8bf50586041c04d821918c5026e13584a30d5d02560ce82cf1086003c2db80950332026c503846b0bb21ccc19182f70956094a191cf8709e1026e167819d1086003c50b8bf508d60b0c08887990b0a026c3a0431f859a))) (q (q (ReplayFast.packedGroup 6 0x34d406280cb19de35f401380af1b060e7c00e858505061aea057c0c519de009c0658d7d017603346c283bd041a02bc12783e50d761b4c4a28ddd085a089c11581f0849f027c1cc8392833f042c6b140bb9b1a02ec0658d7c817703346c2820d01761b5432880c5033d08fe05f8d34846b0e641cf83911b0508c638e8d86803b33bc01380471afa017c0668d85077a0834057809d073e16141f286bb044e08ac36889451af61a6c00e85951aca0b946c04223844e08c41158d690e7e35ea106c09f1e91075e0eb8d7a81671f640598227045635a40f8c2771af5067e2b68cee830f1c84207416b80961cf2098c5c1041904860b1820505c504063338281046903962e9892281c3288c2988fe0817b14441eb8a0c8097198473c402f9c962782009c5a9068e00dc05e85fd0aba004c53e834303820ce40178005076200cc199821301fe0d8c19a87d30ce62c04509885d0512270a017c60d005e016c259809d0242093a017ce1b0516025a009c4e70bfa03847118037017a12bc30683990aba089c19c8719044609fc143804b01ca094c1308305005e0e9c3128de306660e040b5801281cb17f471182870096089c1d8823f06660b5c0f880e50aea0e02072c4ef119a04c444a40e18c1a15742738251033e00140804037831e01f424a82fb0aba00dc61c84d701c2058c4348689027a0e5c23080ab0b5503862ae8037092a135c07986a2806f063c357819101c2288c01b864481c312546d240378d66061c0c7807d092a0bec2ae85c101e6058c070813d01ce039442d864b0c8e025c19c84e5041a16d435b85e1006d1ace35b83770d651ade0c884951b4a063c03e82fb0aba04740b188690d12139c09e83391d161c140558a1518c91ace3598191092a369403e82fb0c8a0d0c079816301c204a419c845e8d67063c357c4e710d11a8e0c7868910d11a76330863d062e25240a9463184320fba03cc61105f601e465f43138c6203ac76f86a50d4e3aec36083130d8d18c624a807d05f61adc0b144df85fe01f44e086c10d4e3b6c76f8e2b15f90fb62dd84de86770fb419d884c80570fb4015461f8c1622ca2d2c49708ee310a2d0c0630dc113a61cf8d4e88a30754633832d90fa0cb44ea8f6711e90cb646c89d512b10a162d0895a846f17447d040ff88a22a7c07f8a2d065a063c41440ff81fe2a7419688290f420a142d2861f05fa0bfc4f882a305ea0b9c5958a85027a04ec3188003046e0d0c53884e908f20c0a11bc21704320d1c11b884c8c630bfc4f8832d10520bf41518b2b027a1e8434482fd065a20a417f89f105ea0a8c17381b10f3e087a30fc0ff0d462a722b0c5610cd10a1607f8a9d03b61cf43308a8d0e6616944c288a30b8203fc18886370e62372c353832d10522a74142890b0aba0bec5428499197a27c4151804903c629c2142c0ff062218dc54e832d105216dc0e28285130e277c7cc82fd13e20a7c17a838705ce29a454282051bad169607f8aa6865b0cb44c243d1839e0744048432d88a203fc54e8149065a04e40e088210b6e295c1e885278a7e3c7413143d1865a29a42a88a98865b03fc54e832d07a1114607f800f15390cb6196834315290f4600780ff153a29c4243888313f90cb607f8a9d153e003c2e28bc9153103fe4c28adb151a0cb407f8a95153e228c0e483d1078e29ec4f889bf08c50f465168a9f15b62a34228832d85fa0cb44f882a30ba603fc54a87a114ae0b4c56d8dd1058e2a3408a838f072a185428982e7036a0f4453886cb130a29a42aa848115810f465468a7b086e0f421e3c5d305a2149c71e432d953e0bfc516898515b62a340c784c9078e29ea07fc2d30ba62b6c5468a7b01fe28b40c78e3d09922614414852714e203b45b989f081ff2b6c5468a9f14f6126c2e685a505fa174c16982ff13e20a8c6e882c701fe0cb421a845514e2100c23f8c9a865b0e3c7d0832c8b4b2a7c56d8a8d14f6118c3aa86db0b4a28b471e84c9086a2d9c53845a5953e2b6c546845194f61a7423143c794e22a1c4144249969e0922186c6db0d4e121c70b42c1838201c215fc1c1185d0ae62fe8989069906fe2ea84d306860d1c7ca8b870561042640a800281430d7c0508adb08aa0ebc30a896d057d028656d8455078e028420685b30b4a0b4c1d782b90c2a24d4084812903aa258404182c1034206fc186444d928e0a1446643c7814211542d285af067a14ac7ca840d078e18440268bba81430294050833d06ad02862d280a10c6211344ba40a1802e007c0508a310c3e185422889a50e211a260e881cf00450bbe15582ee8d0717f41fc81eb105d135e033806d076d028e00780a2894f003c2e28262837f135c0df8a0d094d11960558464861b0c340a08f5e8cef2fdc1594669801e1a0a32fc06b1b2e1f7a325c7650d66093a324c4871669081e10c82068c8b288c01181d11a9118e61a48dc48c130d0c00146078b9226c2300c5c90b8e2ce22f5c53102d917764228a54841b125410645d99c7a045435445cb8b7616f44d345b1852a148429c8d768b170cdc5b1454583921cb21cec4370886227a084c3af0c2611542e983950a6a151430a8611189e241c2d9840d073a04242c5801b03d631d4162879f061e25bc36785ab831a0a6c632458b881a3714523803f09c3094c5248250839716e427041c7838e3a0c43d41c7838e) (ReplayFast.packedGroup 6 0x14fa014cb9712d2278452c88e319721b0473c40278b1623da00ecf97170500265b78f851705001e04e82711629001600380051b11001e004836b00b600d4013400580860e64004836b1b0a00146c1839f1a6a0f34639803f00b633bc1b080071ab200a405c80530c9e0dec0a481571aca0354078841106a620d432b859906de362c0ae83bb006a361c00e817907aa130c05683eb1c26095421b80be8087016c677800906c2001c6ac802906d6361405c80530cae16640028b931b0500d61b68009800e356402d8cef00522f441ab8d8507720f546c48009018a361a004c3571f260d6c004811507aa362402d8cef17a2361405c8d8d077200146c180651ac605bc01a8d7d04ba2b3a01acd8d07aa362402d8cef017213b402380051b06019401a81431b0100d605586d6805b0b944e84009800e35640698098800b00ec00480051a6900261bf805b005a36246778007006a359406b8009029205fc0944035800e35640a580b700b100b66c38d83000e356467780290c8e04146c2402799de361c6c280071ab200a40824009806a01140288cef001235f4013876300e6089c0364027801235f40288cef006a01140038d59004e03546b280d31ac6139c0168685044e08ac0eb402d99de01140348d8518e231cc1b083650d16361c1ad841d087100260288043044e00241b084a306ad00260288043044e33bc01a8045000e356401380d51aca01a40698d63001203446c280b5005a007406e856d07320e7c3288d8313ae21dc0d88d891af60ef405d82931b1a36040b885a080a3009c00380511ab100d60038d59006a009c028c0d300a100d601a804399de001c6ac802701a6358c6c2868506ca04546c34027800e35640168027016e016c0218cee80db08ac7788d7a806b089c037801d006a2f4c47c40518222358a013c027000e35640168d851b0e360c1cf805119de016e00e8b0680a30d9406e40279b0a02d40038d59005a0494677803b1b060e7c03a80dd0cba0d841b386510cca1f4c6c5805101e203bc6c48411004e1a2c1ad845f1ad214ac0e4888c80b3001c6ac802d008703741cc839080770db4703403599de35a46be89450ead009e00e8b07096a36140038d5919de00a405c802706ae0ee401a8d8b06ce1bda01acd85004e381c6c1803506ae0f546c480651f2636341dc80ab06b613b467780b9000e35640148047096a00746388c730d16050c6fb8d810daa19440288945008600ec69a404380ee089c149403b807e2ebc1a6848d06520a6a01ac399073e0d3401f8d34804f361467780b9000e356401484b5003a0d841b7836d00a6362c213864d0cae05747408599004e0fac1dc83bf015a363400782710ec6238a013cd87000e35640bc8d89019205d46b140078076361c0038cef06e204346b18223004e36141068a7a804f001c1bb8cee800f001c5e88d84800f001c69a82350076361c1b2856d0cae16643278ddd016200d425a83e5077e0eec6c68d8300da02cc0138d7c800f00ec6c380df003a01fc04080c307560e646c28d830776010c67780b906ca027c36a86d30ca22eac606805300b235a40038ea104820e2c3b187dd0f69010e021801d06e2016a04fc0df0186361400e80810076361c01a84b501720d94057403b806a00ec079804308460d4454d848d0ab60f3a01dc4230216037c01d836d0faa0d6c04f82b0821700d400e80df0102123403f8c7118e6131c12240f388b200d206fc0df02b634d2057c399075602bc1f240df8236052401a81551aca067c0b380df098213146c48d870fce19c4737813508ce191c6c140df8d42361467780b10cb2193403a856d016e360a06ec56d01621bea053c52309fd00d6053836b0069029e05384a91b11029e6c2811f1b0e00d40858d6301be029c1b080dc81bf3a043f3817281bb02e41de84b71e1d029e08d8cee806b010c01a8c7118e60d4405387d506b6134c49f85d114da3b4204fc0df01ba31c4639809e814f00d4021834d06a212546d280f3006a010c1a8834d029a359400e80230ea6047c02d803702b2077c3ee8d8d1b0e068c26c818303be35a46c3801d052e029c055826b04de142c37e8d7b1b0208dc16c876b12f626540e28896830733bc6b483991afa251411781cd0cae34d42cc83b10d7236120accd87003a1a2c6c5803919de0da40ac8763113a0e7445041598f3e0a5a0a6c03501b61f5401a804306a20d342ad849502b20f3a01ac0eb08222f446c284231b0e060c0f88d63041a00d467780b9046203e44c088250446112c37585651d02194c641856d181a38c40a642238852088a118cbd11b0a108c6c38183096e088e3648d88806b060c00e8034841b00741b2803519dd07c62118d8717a236140f88365021a33ba0f8c4231b0e2f446c281830d92362425b80f91c0e360c6c48a811d2a0c920b9c1731ac9060e1b780f91b160d845e88d85003a0cdc210842509560dc469a8cef016a15b432b859903062e9c2b98d831b1a0e7c34a418382ba114c6388c7307f104161de80c5896e1eb205fc1051ac502ee13883d30305027e27c835a813304546b14027877e0ef46c683d91b11007611f80270132027c00e809d17aa35f40628cef041a088c3ec40af8776360a013c399003a03346c2839f10ee360a00ec01d013e03346c28d89096e08c200ec0cd1b0a36241de820d017e)) (q (ReplayFast.packedGroup 6 0x33443a440e9871a14da06dc2d1028d034e07680c983920acc081861f0d5903160e4805a80f31554240825e80ef1c340e4859080e3251402dc05b111201cc3fa80d311a6120c03880eb00ee3b7c15982af112a07042c683c711c6237447284a716a61e7430488b880ef01c407580d311a61ab43058077021a22e203bc07101d601cc3fa80d311a6120c35685f302a618ec03b88ad00f20e8425e88cd0932239203cc8ad1c4a22242de89cf119901de02d888900e61fd406988d3090601c407588e50bea03241a189aa80b701cc3fa80d311a601c4075889b00ee01e412c80c51ede04ac06d86a70d82016c18a40db80e6222403b87f500e203ac06988d3090603140a9806f00f20964179854d0566070433c8252818b01e403b825905e623740b089ab0a9a01cc444889b00e203ac33e85f31c4a1b141598317062a070414082fd0686094c64780db01f901e603988890fea01c40758895151e233203bc0d311a6222403987f5090601c407580771816225203bc89b01a6234c03987f500e203ac44484831ee23dbc09581530b7a23742fb8db104660bf4647887a80e7034c469888900e203ac03980f9117222545b988c480e701c407580d300e622e403b88e311ca0a8c03c85d311a60b4c462849b12be0bf425482c7021e36b203cc0d311a610dc4624077911201c407580d311a62d4c07c88b880e703e4038c1130ee201cc08580f1023604844c888c5115a0a8c17a88890b7a01c402281d903620b9c47282fd12222332038c113021601dc03880c480ef044c3b88073021603c408d81211322235c46280d3114e234c03b88dd0bee1c542a585130736238a03bc2f500f201dc094803f01d104a630884e080ef086403b829b0fad048617a84930bfa0aec1a480e90432073c03b87d7142e01e414d411b918a034c469810b01e2044c45a88a705ea01cc44485bd119a124c2fc87431c5a27fc2344113821603c417a8073092622242de80d311a623342fc8337118a03fc4728407087a169408985570686235a089c07d02c604ac0c240f18236238c00780d30fea01cc46988cd02420cdc08980ff0bbe231439d84970c7603c2090c8cd0bf2034c44487f511a6120c09c8211038202ea08dc7f5021601cc06983c70ba60a8c1d782d302d21854483838d1c2a0ba413a84a90116357c6b3814b03421c8c6a6410b919a034c46980730236238c46284970242042c4568455025203fc1fb83df095236fa090c435024203fc094c10b00e60cf44c888d7119a034c45388ad112a17ec44485bd106213ac0e385ed02521fd417d896d00de0a641d24129821601cc19e899101a6229c44a85fb111216f446987431c5a2c14462412181a6234c21e88c48237042c44a811301a6229c444800f0bf6380c2ef89910e660afc001410b912a01cc44480d311a6042c471800f0226177c399873b0d4e3b6c31d84a503820d0c46b81c700a223943fa84831cba2312089c0d30eed042e03984c9118a225406988d311360924472407380e6238c06988b9036e003c2ef87330db633844664073821601cc061c45d1c7901ce06988e51172222446980730fea03b40614073821601cc1af88da80e7042c03985eb11ad01ce44488e50bea034c08588f71172046c0398557038e044c12d411b915a1334089c51302d901ce17d84d91112226c3b8849500fa21a426f81631b9e225409d807318ca217c628410d94062312085c8cd01a6234c47b80ff118a22e424b84431952388206ec5a301b904162e1848a81ef11e420240f3809e2782078c44914dd03be1be871881bf17d40b240dd8b36066206bc2b50de50356022890081a723940c887f5119a11f40ce889b01a6225409782ff12422312069c1910fea233423e82a315b6238c00780b70606231402b82f304b103461678dae819316f42788e090e660a8405b8895018b0f1c47140c39d8a231205fc69d0dc502ee2db8526817312940e08608816f003c0ed40b58aa23092059c92911c902c62ae8250815f35742f38d60813f2ea417f8a5881370bcc089409981da0fb204ac04507950206151847080ff12242ac84ac80ef086c42f4075890e27f2039c631042e0cea034c4370bea16ec76140598672000a029c5c101ed013e4db804f134e10ec25c8cd2809f01644cb80691396120403981390382003c027822113a5013e03a89c300d2272c02c8997001e11242ef873b0c76014c0274073801e01cc0348059132e272c24088eb0606278a039c18f00e6274c03485d70aba01dc31b804880ef01644cb8069139612040e9841e80eb0cf407f406980d2274c039c7c513b601b60078bc880d301a419e88de80d3270c02c89970bf211ec4f185c500d204b47ae406993c61d9c7748059000616dc3c083d1123901664e1834313b6003c2fb8df100b2272c3ad84771c0501660c883431be201644f1405b85fa323a02cc059034e0e8a02cc33711bd014e24b89b680a3125417d807d024229d2025c48d1d4d011e29e804385fe19a201ac00f15a900a60148027006a294446b8957168e17240b585da806b00a401381c7006a23cc0218cbb0e65010e2ed85c9127900d60138029006a010c04a823d0bb5010e0138029053900d604d88888053003c013c969052a23240ea832d0b6200a462a888115be19bc01a8027032221ac2718487066e2c9201ac8e30096) (ReplayFast.packedGroup 6 0x46e1b6852d0236047c19c83911b4e0dac6d58cb70baa134c2e0850d0a020fec094868f00ce13a43d741298a5a0dc408f850d02360cf41aa8daf07f604a46cf876311920674600412984ae15da08fc11b0a5a175436f833907220db41b884d30a5a32dc2e083fb0682197c4cd8c63023b038c31f411b8a5a00d41b68dae8167175415182c505fa003c2698ee1052a046c2968d9f0a221584059411b89a617547ca85d51dc20a54273893500e102de3f587fb130e2062058c533018614d2054cadb11ed023e2c485ff075102362268a4a80cb003c031c9c3128e0a745b4405180a21ac457b406193ba07841168d7280bf1cdc299405d9d1a042a02acb71056500b62e9895c80570bdc058400d81d60142000c00100c201943f280b70e661bc400687c6802b003c01a85de8017071402d40018002002a006c4730f7d0006000806100ca017c00687cb02a2101c3e0400d80c20194397867b1c5a11bc3e3400180021d82005c7e115b61f3a000c7e100022b6c005808300c2018c00687e50f2a1e3417085cd0f7d00363e787e509361efa005c015025a015441d805f00ca018c69e802b001635444a8817c8017019402a805f025a002c6aa802b095200b46a9400b825a017c0328055005620ec00a817b1a42002c02f806500c604dc69e400b80be0194006800b011a023c276850d1a6e0cbc0f24015805604b402a883b00ca017c0318d3d015602a400a405580560e5c05580a907a60c3c02a812d0a5200ac02e873518ca0e4202ec05f025a018c6a284a91a8200ac0168d3a80ab047c254802b025a018402f8d2b1a5a349c016c62702661f4424b87ca805704b40a182fb092a00ac0b1806100be0474692402b825a00ac172813480570c8c09e812d02860bec2df838700562134022812880570e9c02a805d00ca017c0318c391a7a20ec10c8217027600b46f4802b1aa235546f5811a828712a41c8806500be04b40458d52826b017c03182d31a71046e08d8d5282671e4c3e082ff0f0904b63e7807d0f561dfc030806500c61f6c3e385510a11047e79484611271046e31387e4800300043f0811388b638f2000c7cf0fc238f422a88f70e4e044c3be8e3d08aa1ecc22e879b0f760b5431985bf00be018c3e584a90a1e126c1ac87a50d6a1d643b784630f0e0bf41788c850662047c3af80ed0002356a089ce3d08aa044c3788701086a046c44987b8823738f421a806100ca38ba089c06100ca1c9451587b08217044c4e5402380460aac64441038206272a07cc94d14be00dc571408798263054310406f85ee0cc411d876c80db145c07f403580de01b40078035064e021c30481c10686127418180bb1375021e0438b510a9e2d1a043c06d001e0c0c5aa8715169500d60368087186600d2043c44100de03fc19b833d1b9901be043843b163e01bc043843b1bf601b42a7803480df021c21d8dfb00de01b458880f90069021e037806d001e2d44043830301f3153c3a340878e2a22a2037c88300da30cc037843b06721bbc01a406f8bae03cc441806f00da003c57a885901da083c19c82cc80df06446e3800f00de03ac07c808702362d4408581c1066e04e208dc06d001e1c5408d85f700de03ac036800f025a2d1c21f8e1c825b098c107860682370cf4043410b887e172433b89ca810f01bc075806d001e0e141e1820f0a9e04b430481c10566190439e85db0b9229ec2248b3c80df01b4007814300de021c0e081350215021e037814313961354036800f017624ec19b83850e5a046a037c143139601bc15185fd09aa01b40078609038204cc05d8fdd1b3a073c179833d13120e1430085510bb6021c5598057157d050e224843f14f60cf421f844914f60cdc26a806d001e04d40e08148826b0cdc037843509aa170c036800f0272020c6ce833f12e6050c34181a904f901be26a806d001e01bc09a8449087e29ec19b813903820cf40a4c14d017605243968f44829b276c39689b0826b01bc26a806d001e272c50c81330272070405d84a50c821cf42ed85c9093904ce036800f066e0d0c085c3850e2a046a037c4d500da003c09a806f021623a419b83850a361c5422481328217003c01a81a9021626c446081c5126d01be09a84350e9a103426a806d001e16dc0bb82fb12da01bc0a184eb006a06a42f68b45165a21fc55a414380da003c0a1843f1275050e0a18149968a155455b41438e2a3d1209ac4350e9a124c26a806d001e182419e834303820f0c05d888505f63edc0a1413380da04cc09a8b36828710343448608826b1a6401a412d81fe112408d410d856603ca085c0bb0c0e098a036c06d0322042a036c10d00da0c64401406d821a04b42e48441026a01b43f48337104d04d6220847d026a1fa419b8a82826b1724036412d825a11f4598412d821a201463787ec821b0434090812d109e214c23d8343105504b6090848908fa2ac41a18b2c824324c43fb410d8876043423e8b0108fa141c1a18b68821b2124283834310c5042e086810a82373d2c07f410d91ee043447b8337067a06f4461806d1eb1044e76f8a18821b120423b879082170bac04588f7086a0e14043874d0802103428e85c500da23dc00785b702161e9c086860903821a244e5808312262862086cb5d1bc22b32085c3430265040e2528a1881fb10f416540f18aa217dc23d83830a92)))) (q (q (q (ReplayFast.packedGroup 6 0x89c0a280870d0a052c61d4099833a0c8419585970b3e026467d8cae813317042df85c3014e30043d481c90cc62d22013c0450301001e0038035001e03bc65a4007800e17042df83550279001e01380cb000e0a3c0c480ac800f17042cd85970b7e3cec2518297027e001c28a402786c217042df84650282031c06780c10336050c1c883990e3a009c04c822717be1f6460340998b8623dc2df85c1004e25345088b25044e0264448831c828718642e085bf0c2e0edc48685c30b7e170401382270286284459285bf0b82170c47b805b172e22440e481ca82872f7c66b8ccd0afa301a0a0c4650c5a17042cd85970b7e02b4003813d8a2a04f209fc5c10b7e114209ec5bf0ae609ec67241339722158c5cc412985fe1a7a093c45500590146075805082470bec26f405989e217fc2fb805913b5046e00a873311ee3f32078c97f00b503be0938cdc81c7003c01a8074817b074c252869280c3277403089791a8d02de2eb800300be29f200ec01d088a3f6205ac55310cd02ce35385fb094a210203dc55d01dd0166007812880a717e4374401980321ccc00a875505460bcc2fe855d191e0bb417e820500a6016403d847511ee3a9c3a54059991e0a8c17680190e6600542fe855d00b228ba029c01900a617f41518a2f05da323c39980150aba016602c852b1649016626985d500b1014e15182ed040a323c17e80190e6600543aa85fd00a623dc03dc6ef124e2c9c3158bdb0af6160c41c8b1880a7123c4938b9d17b62ca200cc2f305461574029801903a202cc3bc82ed04a201ec0a040b3840a014c0e88003072202cc2fe80e30ae6249c05a848f155a2c840788b02816b1bbc6fd811a80a702f46ce80b70ea6132c1518dfb0e3e17f4071813d05da0814029848f11ee02d42de86ef09e102d64c589db016a267a071cdfb05e617f42ae81230dde046c753847501c5048e5568b21138e34fc425411b91ee038e2e584f0817b02cc15182f3017902de05982a305e602dc05ec0150e62372c2db8dfb017a038c05e8603063e22dc2a88057155d038e38f84f112063e9c47640bd95522c8c5798aff08f6015a05bc0b70ba62ab459089c71bf615441fa84f0816f02cc38f86f1054602dc2de80e3155a2c842fb80bd1605038e17985fd0aba37ec37784f108ea3a9c47b40bd8aa2169a05bc5c10bfa16d4200898b1346276c268899f1ba602d409587e281671bc415185fd0aba28bc00880b31352262c29587cd133a115c58089db187a2c2a059c2f30aba02cc0e8803f04a2094c10b8c50816717f41518a2f09a6175438f86a70aba17041a68cd90e0e039c0e08ceb054600442fe8a2f09a617542ae8c8f05da0814029852b00b31f3408d82b70179014e5568b21016a2c0a005c5d50b82134c00585fd054616d40298227024604cc2ea800b00a6089c0908059037e048c01a85fd0b82134c15185b501660d1c071822708020a8c00a873d0cc21ccc36d87310d02103c0738e1505de0bd417e82b7016e10545938b0108622bd2071c00b00a6089c09185d5159617f42e084d3054616d420780e3054610ac10f830b1939048e1a1800b0c1207040298227009e003c1f781230a0e04a2091c2271f0d014e00585fd0b82134c2ea82a30b6a014c0918d9d026f04b431c412380a618240e0804f001e04dc09181911f0e1fe40944123826e002c02780530c12070400781230106203a09bc34300a7014c0c8804f002200d40078137002224b209bc0750ffd04ce0c3800282473e1c09440538baa002c00880350546005439985fd0b82134c2da840100a502ce28280b282430b3c770405391ee1b6c20a892c80231754269800b006a013c0088037054617f42e085b50802005439986db001e048c0738c8f05fa014c50e8751093e2c0403a885c80a7048420a8053107d04b60e7820680a701d457a4011826601641a6400b806a013c00a87330d4e04b4252800b00a604dc008813f006e050c23c892c8287014c09b8037128d04fe09b804f002a1ccc353812d094a014c01b80110db6002c3ba892c825b04dc029803711f604b4005804e825b014c008812d0022280400a87330d4e013c36d82ad0b26105209dc8fb0aa6287a09bc04f002a1ccc35381370006070425289f8826f013c00a87330d4e000c0e084a50022016436d8a0114122a9407f40538022013c00a87330d4e014c00181c1012d014e0088059110600540278011026e1cf4330813b027e280445c81c5125a004c51e89c1164d004e246801300a504fe09d80111616005439d863b15ea223c580413b801e013c03a80150e661b6c670885c826f004402780150e661a9c04bc4a5049900ce00780ba8023016409b8609039e013c00a87330d4e070425287390d22003c3c78989002200cc140820300b500ce0198e6d1c0e025a019c03309ce084a09bc343006a013c00a87330d4e18240e084a51342150c27b4059809e0cf409b88f70c06005439986a700b20704156858d006a003c19e83390322290209bc04f00b20cf400a87330d4e070415685930b1a0ce436d85b709e200d420a86ee826b0054399800f0b6e13c418185f916ed04ce0e883470005023e221808f0b1d04b60c888f6825302ec2c0858d1d6d047e2e0813e80030004733411d80022b3a08dc5d506e2051c08d815d068224bc517833d09a617041b6811d19b1) (ReplayFast.packedGroup 6 0xcdc29d8539059e034401d8da68047003c03b802300f2076c39986f1032e036c07489550256005c5bd841b008103a606d802300f2003c03b804f1436076c3998edb0d4e244c00682c081b7016c0118079032e003c0ed87330d4e01dc04180d713a625fc4ab407980ee2e62011c5d70052008c2af80150e663b6c35380770bae274c00680d7137a01e2011cdcd002a3ba400b80770b6e008a06bc0771435011e02382dc819701dc5bd409588ee005a02fc05f021101de03b804e80af16f43a1404181ae00645898b47008203fc0258b7b087a274c2de8b99111a005c5bd840708ee15ac0ca8b7b0b9a14ec0d2404b968e0bcc15185fd012a157c0258b971732005400b805708fa06444314095802e2b64020838307222b6c2278b97001e00d429c8dba80832d1c19b8ad900820d7c5cb80150e661bc45cc8525002d010619b8ad91b9a2d1c5c7804113a62e6409985bd01be2b6c5bd4041971e37345cb80150e661cc438f8dcb01362e6200cc0d70196010400c8b1b09a217ac592800f002a171c39c892709e900666ce82a30bfa28bc096801106722c94631828d01ce0062020c0d7019603fc02080951636134456d8b25124e036a04ac55d1b3a0bcc2fe8011164a012c04a4041819603fc2ae82a30bfa23dc58580e906b628bc2958b270f9a2bd401b808b008210f42e682fd0bc903a65858b25002a00443988b27124e372c61b801681b712c457a40cf8aba0bcc15180ce81af2e440658b1e819f073c10c8fb5142e079a065c0c1018f0cf41ad40c19b3a0a8c2fe8137145d02fe0e080be80ef0054399800f00ee016a056c4210f05029e27d850300cd028e4ab88f3041623ea04cc8f301da24b204ac55d09a614ac5118095057100362528edf03820032003c0071209024e00383868123001c0d5408f800e0872046c0071bb1021e003815e8103001c18d407f800e0fe203cc007190901ce003874e80d7001c3104067800e16d2032c3cf07923ea2028cfd909e1008e4e78ad8802f008c00b80510a8e005c011805100ce0be4319806b0262065c5638b6100ca03fc5bb8b010a1e2cc2035c06b09da008c032805100df14d462b406b8046014462b8513078e01ac5b78b691386284c27e805a80d7008c2958b6c80cf38f409280da80a30144525406580a2008c0618a4a80a3270c0118adb00a22ddc2fa8b6100ca05b4289805b00f22b1c19b88f70a8a2dba032c02315b60b4c02880ff00ca001c011806716c22ddc2fa84d9002e12a4598808b196610f46d684550bc623dc58083c5011e251c6ec809280cf12a4465406580462b6c5bb8513024e00b447b8b011662022c21a85cd1669018e4da805a80a3008c56d8b69004601442f580fe80a3005c0288947006e2b1c031855116dd018e00b8051128e00dc5b08ac707be12045bb85bd01fa2cc2028c05116ee089c1888017011a016c0e286970106284a028cadb004500f604189f280472dbc5bb803d16ea005c01180370006070417d80150e62372c399871f0d4e270c56384a50aa20ab4509829f1f4e002c5b6403d96ea0054399870d001e2dbc6f38b688047270c4a3801700460714039402396ea2dbc7d280150e62372c399871f0d4e005c15684a5053e284c17a862916ea003c0058062803f01440804017803e2dd456d8016803f270c00a801f10ba00f4399401f80ce00540078733003e04e40e08cbb1002263c2aa80a2803f005c00f844f0f921b2a00fc06b00ce0a9400f84d9002e113c011806480d7284c03380150e66270c35380c50949019e4e1885d16d20d0c0338017027207440e787c90121019e1a18139038200543998ee90d4e0ab42c685b7128e01fc56340238d96008400d80f50432008c3bc833701d100f61868b00802f00f45b08a13002e292c5bb82491661010615189190432323474a855d1b3a0bcc2fe85d301020b1c06b8bbb145e039c523403d8082251c00b8a4b16c20bac01e8b7501162cc403380ff087a12ec3848661089a0c5a033c2eb13862ddc2fa85e90bd62da2020cb61007a2dd42e98b770546010417e8c8d1d2a0b4c1634041802e292c18a86bf1b96118c598403d96ee21745b080150e7618ec24188791661005e0ce8b61096a022c00b8b75001e2ddc25a85c516620bac21f83fe802f270c1e38adb16c2005c5988a1316e603b442e40279baa2a2200bc4c91601001e00b8371000d005e00385c10b8632aa003c05b002e17042df8027000e00f45e2806717be332c29c403d840207d463f85c30d15001e0208617000e186c2e08017004e075401e801b18da019c67f8ca2808301040d880450e35010600b805b004f009c0208bc103ea3132020c1fb1451009e0038bcb18a607cc6364017800e170430d85bf0c2e005c299851517ea2f7c65180270082319c12581fb10f5010600385c10c36185c0d78040804f170411381d5000e328c63382291925005e03580170a0a2f7c02d81fb004e319a035c017000e14146514017804e001c00b8bcb18a607fc02d4017802e016c0fe80271781019e00381f903ee2f2a020c03d03a9005e100805a800f001c30c8617002e1e2c1e74017848e001e003801700d6007c0338c1d17f9001e0038c5104de09b42cb859f0941001e195800706f22f3c0c7832106560d8430c85c10b3e186c30785c30c2e026462c824303aa373c037804117f2)) (q (ReplayFast.packedGroup 6 0x35c00a804b01360bf420185cd08321b646e580091c69010606580408043008415481b303623afa020c049002313642088041009601d401a85bd0bee008c1348343002214fa012c01900e60094077883081fb11ec02940f981960fba07ac00b0197064400b80f50006012426780fd0196014407c85b900a60e0c1518f5505d903e601e80f5000603fc07c80350bea11dc2dc8f7681f303fc23b812b006a03e402440ff80a603f6049818f0c6d03e61c1846f1d62022a07ac01701e616f402485f7006e003c029838308f613cc31180351d62026a077c003039203ca05cc0b9004e125c019405188ee11ec02840eb893602cc53740e987c603fa06fc3dd01fd033e28f80fe816710f407f4091892a048a041c12d019d01e621b807880d311fc034407988fe136a02cc46d0df2188c32d87590711011e24080468097005c23e804e803f14144a2401d866e03fc024854f0bee007450c8091087a169400b401d803e00744e582490105007e150801f038218ba018c6a71db60032000c4cf0a9e17dc059803b00b2012c03b80790b9a120424d80df18160a84418868d0ad2159c018872b03860c0471b840b08120f84000400380062e5a04fc003013d038e0018b62805f000c01740db8006187206bc0031c950346001846a8197000c48440c18006247a05ec003121902ee0018fae8173000c7b240b78006253205ac0031c0102ce00187968137000c5ab40918006282a045c003167d020e00189b880f3000c4f440778006293a03ac00314b101ce001899880bf000c55d4059800628da029c00315cd01460018ad2809f000c435404b800625da024c0031745011e00188d48087000c473403d80062e2201dc00314b900d60018ba88067000c5ad402780062e32012c00313f5008e0018a24803b000c4f24019800622ba00ac0031649004e001801100262532008c00314bd003e00180f88017000c4b44009893e005a001c0230016005c01180090c12070400c80030686005439986a702063ba42db80bd00a50026011800b001e000e0048003142e2fd4183802300b60b3c01282c3006a0044387811502222722008c5d700be04e2007c011006a003a008c0150e66006447b8a070b6e014401184f10dde0d1c02786a714021edc25281c10016000c00e8022801f016c0118019000600543998009009e003c03a8a070d4e23dc008855b102e12944bf81c10ffe0bdc1a388b10016007605b8753059e041c06e40118b6e23f42784009831e000e2eb8019004618dc00e80090022000c02581348007157400181c1002a1ccc2db80b300b211d40398686802315742eb8637002a1ccc3538ee90b6e00dc00b800303820044024805302050046619811a8013007400a87330d4e175c00c802301e6009c52a80090aa2279c51a80b9006e004451e4027803a005439986a70032008c0048027006e000c0e080bc804f008c2eb80f3002a1cf433087330d4e004401389c101722c9a013c0230032007400480788023008c00c801d0012175c07984110076011c3218b53143100262eb80f30c6e00543988dcb00ee004402082a3082200240198027007721c44364027802a1cc46e5800f004e204404588ee804f0f9c013886480671544049818b15d22b44013cf6b002d00261798ba5002e00240f1401d8bae006402d8033007603cc2ee8027003a3f645d0803d0276020c05a87fe807b005439e8661001e277c02186f50a7a258a013c03b004e3e1a01dc5d701e6008c007803300320c0c01d80030382244c01e880e8077006401388f68067006400a87330d4e008c02d85b714d600ec01984f100970d0c47b403b94d6005439985b7000607045b280588033008c00c83390046002c1ad40338b1a17dc4b38f991bf100660118003038200642eb8ae901e6005c5028c3308f600ca00cc00f0bea17140c8801900763e1c1f4403b80460ce401180170032064400781db0e661b6c07f8343088e003c7ec881f060500660c8800f03b61ccc35380230aba006400980030382012c2fe8091020a11d404d803b0605026e00786ef0605012e01180190026000c0e08191001e076c39986a70bea02f400181c1009e141c05d401983220064027804b0c06026c02386430ef62822023c00f03b61ccc76d86a7157a0a8443380471039026e011804f001e076c39e86610e661a9c04d802300f30304349404b8046013c0c88019001e076c39e86610e661a9c2e285f504c6012c03c8489013627e4060c3431401026e05c89c1147901e640b80b91091012e2e285f5001e098c0ed87331db616dc28c8867103a205c2bf8a0f00861bd4209854105b500660118191001e076c3988dcb0e661c7c2fa807700220064025851910ce026c432404b804601dc00c804f0322180c0718aed10b100ee2eb810d037603ca008c0c10021009e1a1802380ee008c4318027002e0054774807707e616dc23e803b050a12b201dc00f0be20c0a013c07900ee2e44011803b004e01dc025804100ee218c2438224804f01dc50d80230076034403b800f03b61ccc35385d70b6e218c07980cb1a7e2af476f863515b22c4c075802681a3003c0ed82f701ae032e03b827314a100ee01180cb00ee175c431803b07ce03ca01dc0cb004601dc4318483001e076c39e86610e66175c2db80411626286c4e08c11006a2d1c5288dcd14c6) (ReplayFast.packedGroup 6 0x41e38009022623dc0c78e3d086a0054585805d10a1005600083c7031e2164004818f0016205c5b98848800b00140008009022623dc0c78e3d086a005400c88611092173424d8b34800b002c076800102260024585800f003a157462b82f70186005c001818f001618cc00a801916361edc24d83c70042025c0e0807b028e0b7c0028bf5054e00ac1d980e0800b07041848005128a07cc56483d519f90086000849b1c7a10d435586a50bde372c372820908c6077417e85d8803b007400080090226063c0058e3d086a0f1c01080ed002a006443080970b9a100c24d8c2b0d4900860008009022623dc0c7800b0caa3f64418401d801600240e28099031e1ffa00bc003031e002c00480cf1cfa2c6a007c0030162003a001c001031e002c00488f118ba144c02d8003022623dc585886101a62dea001c001003a317428988f1002e002425a88f700b6002c00180c9168d000e000800b16e601541e38002802f0004004801d00b623c40058e3d086a2bd45938b130392330437380fb002d00760008c5d0a2623c41b98009033a063c005805b002a006424d801d162607242548cf51af1007600080150012067447b800b1c7a10d4076840310c613744334019831e002c0048b2701da21b200ac009001621640768af48027000471e81250026063c00580150af2002426288f707b616f421a8259097e2c2c45f82650fe100560008e3d002a0494009c147000238f4262801307ed00560008e3d098a0334004801511e20ff43a28125015600645f080d50ec500660008e3d098a04940a383f70ab603341fe80ab022a23c4004894503de06e400d8773010100560008009007e01bc0004013875a233a008c6ad0c16105c2018b3c801f315c000400b8016003c4e9828d0001003e00489a70002003c08989ca801f278c4db83c100f1002e00080c300020b540058113001223dc71e8435136e269c20184dd13b5003624d864880170004289806d18ba2762004c4c90001000e02d81c91435000600180f3001a00040058049001200dc008400981e616f400480168007005c000800b00060d0c0604009813600d402984070011000e00180fd01e6000c04d800f093e00d2007c5f900ae38b4024856f00a5002624f804a8007003c000c00d0016002407980130032008c000833700621c0400a8003148a00ec03b86751cb9000e00480f90026008c000800b000616e400e4015801203cc00980190046000400a8091012a009a00ac00d012a01da000c023003203cc05e800101de00ba000c023000600242dc802501f200340248001017a0064021801500410096001805f0aaa00340118019000616e4522803300be022c2408020804706440044019801203e401140098026002400c8035009e005c36e809a80330024006809e802700a4006c19d001a175400980410241005602380188027004c00a8adf017a0b3c026803d0802005c05c805100960092026c017017212a4659403d859e0054006807f002e02e42548e63007a35e2025cde1009100f6077805a805f038c41840158026002c19e83f701a2005c16780b9095236a2009c00b0686002c19b85210a720b3c00b80b9095236ca006c00b018e0032007c343001500360c7804b0a2a03cc001805b0a8a0122005c035001603e4009803d11ee00542dd800f0bea13cc305809b005e280a005c0f300460054005804f0bf6003c335400b804617ec00988f7001600542dd800f0a7e190432d804d001a03ca026c013009a000c01188f7001e03cc06d8830809b003c00a85bb0016008c00988f7006e17ec079853f0c820132009c19d0025002e02d800b0026005402984850b76003c01a85f50a7e190402c8197007a01a404d405981e60054009804f157a0104011400b81e6005402984850b76003c01a85f50a7e1904009800b038a25fc15980230e5200ba009c0f30026035c00a804b001e0fb2010c5f50251004e01a80f300ea17d400a85bb001e03e4011809f0026014c24284f30c160644010401380460c4c031800a8013008c0208008801f004c02485530c06153400a809b0016003c01e804f00b2008c05a806500ea03cc0178a03017e0152032c0490aa601040054059801e004c01e809b002a019407940138092154c04d800b001e004c02780090046005c03a80150806180c0978035093e0162032c0d716e50136078800a8043005404d88911949001e24888cf0abe01ac45d85e3000e01fc36540078abe124446788bb068a17442d785b3081a18140268021000e20f410a893301c900862af88bb0c0a14bc29580ad0f3e16cc07280a1126601f4010404d917601340da81e9032500fe039834b07622b6c169851306ee03543a2805b128a07b40f5821f0be201840328adb11ee24b44ab803f129d01962fa8df918b608e41f9403f8cfe163a016c2d3028e0e6c309861105a600b40938c5715b6174c70380650e3a0d6c05283d70dbe02141db803f06a224bc70781190562134c03380e705223bf41768720810b1b345dd834a80e70e6c309861115b6019603283f6808301cc2ea830712aa089c1e380f505460b3c0b4804080e70b3c1e38307142e089c07a808480833a4c1634009801202dc05d80030b72032c02584ad01e603140d6400981e6010400a80cb009e035c0048c8f0256005c07b86e30c7a053a004c0350196))) (q (q (ReplayFast.packedGroup 4 0x2016c02d0001000e0018290807b000c232403b846e000201bc1b9000100d60018b0c8067000c49940318d520002017c00312a100ae79f800080530fec000402788ba0002012c45b0001008e2e9800080431744000401d80060a6a00cc52b0001005e0018294802b0e540004013871e0002008c00311fd003e2f18000801b0b4c0004005800a2122005c3b5010d002622a8000800b016c000800515b62c2a002c00900020b4c57a80b3000a002c593800300020b4c0598a3d0ba617340758249093627b438186ff14020bf43368dcb0bfa0a8c6e883750ae20b1c08b802d014e249a005c003096a2c9c0d08dfd13e9002600080050bd605b44d38b130a26151458f400581520002001c00105aa016c00080050186002c71e843500120f1c62b8513002a004400780e901be004c0018edf055e280451385870019000e00080031c7a10d400486ab0d4a1ab42f78dcb0dca182c5018b1b164e28042e7849b0ae2118c21782090866099c18080d90239004e0008005002a002408988f71c7a10d400c86ad0c162bd400b8416801f000406183c70026315c2e98005001e000c0c78e3d086a00240578cad021e037408f40198002001400583c71dbe282200bc001001638f421a85930b39004600083c70012044c47b8e3d086a2c2c008810a802b) (ReplayFast.packedGroup 3 0x7c0a3800506ba02ac00180368023008c16482c704f200ca002c0dd0002009c00f802d001e005400488f7004610d4151802b05920b1c2008bf5138a0bf41f88fe1003631a40418005002e10543718f0d0cc2018418a8010803f00040048023022e037400f82a300560b241638bed1389007e0008117004e008c00f82c70b5a00dc04e8038803f0004013802f007100564b580150002009c273802c800f008c0008115000d0056000802712d614d40164013804a0006000802306de0052000c03d126a0d6c02d802100261854014803b028e007c022834f03aa000467a403d807a0d5a003c2c905860a8c0194001800e)) (q (ReplayFast.packedGroup 2 0x1a004c0030002009c002802d0032003c2898009028e008c08a818d002200c40448a4303da00ac00e834b19ea0234005808f00c217c4051805a8023000c0008027000a00b400c80090696000408a8003004e00140168019001e051c046809303aa005c00882bd00e1001609280008007000408a8001004e) (ReplayFast.packedGroup 0 0xd0026000c0008027000a00b400480350a0a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27370 : (runProg 6 (evenMask 217) (s27370,get4 s27370 0) p27370).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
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
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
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
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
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
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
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
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [36, 54] [57] 0 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h56 h64 h76 h80 h84 h90 h91 h98 h99 h107 h109 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u27 := (R u91 Z1341 91)
  have u97 := (R u99 (R u98 (R u65 Z1689 65) 98) 99)
  have u34 := (R u98 Z1712 98)
  have u35 := (R u99 Z1765 99)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s27370 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4941 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z989,(R (R Z5548 u56 56) u120 120),Z989,Z989⟩,⟨Z2083,Z6084,Z2083,Z2083⟩,(R u62 Z3182 62)⟩,⟨⟨Z295,(R (R Z5077 u84 84) u90 90),Z295,Z295⟩,⟨Z1182,(R Z5680 u109 109),Z1182,Z1182⟩,⟨(R u62 Z2362 62),Z6444,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3458⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z5248,(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨Z1569,(R (R (R Z5765 u56 56) u109 109) u120 120),Z1569,Z1569⟩,⟨(R u99 Z2647 99),(R Z6847 u28 28),(R u99 Z2647 99),(R u99 Z2647 99)⟩,Z3759⟩,⟨⟨(R u71 Z748 71),(R Z5356 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1876,(R (R Z5844 u56 56) u120 120),Z1876,Z1876⟩,⟨(R u57 Z2938 57),(R Z7588 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R (R Z4304 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4991,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1073 u117 117),(R Z5582 u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u98 Z2171 98),Z6184,(R u98 Z2171 98),(R u98 Z2171 98)⟩,(R u126 Z3210 126)⟩,⟨⟨(R u71 Z324 71),(R Z5131 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1242 57),(R Z5708 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2415,Z6524,Z2415,Z2415⟩,Z3546⟩,⟨⟨(R u76 Z586 76),(R Z5267 u127 127),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u80 Z1640 80),(R Z5784 u117 117),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2680,Z6911,Z2680,Z2680⟩,Z3806⟩,⟨⟨(R u80 Z808 80),(R Z5375 u90 90),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1940,(R Z5868 u127 127),Z1940,Z1940⟩,⟨(R u121 Z2954 121),(R Z7696 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4504 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5013 u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1108,(R Z5618 u107 107),Z1108,Z1108⟩,⟨Z2250,Z6272,Z2250,Z2250⟩,Z3324⟩,⟨⟨(R u71 Z363 71),(R (R Z5159 u84 84) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1384 91),(R Z5726 u109 109),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u80 Z2489 80),Z6592,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3615⟩,⟨⟨(R Z647 u109 109),(R (R Z5284 u107 107) u127 127),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u98 Z1754 98),(R (R Z5801 u107 107) u127 127),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2732,Z6979,Z2732,Z2732⟩,Z3868⟩,⟨⟨Z864,(R (R (R Z5393 u90 90) u109 109) u117 117),Z864,Z864⟩,⟨(R u7 Z1992 7),Z5974,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7852,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4619 u107 107) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5039 u56 56) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5654 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2299,Z6380,Z2299,Z2299⟩,Z3382⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1471 u30 30),(R (R (R Z5747 u56 56) u117 117) u120 120),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2585 u34 34),Z6700,(R Z2585 u34 34),(R Z2585 u34 34)⟩,Z3713⟩,⟨⟨(R u80 Z693 80),(R Z5306 u127 127),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1818,(R (R (R Z5820 u56 56) u109 109) u120 120),Z1818,Z1818⟩,⟨Z2825,Z7163,Z2825,Z2825⟩,(R (R Z4111 u56 56) u120 120)⟩,⟨⟨Z940,(R (R (R Z5415 u56 56) u90 90) u120 120),Z940,Z940⟩,⟨Z2045,Z6024,Z2045,Z2045⟩,Z3103,(R (R Z4723 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4945 u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1038,(R (R (R Z5556 u56 56) u107 107) u120 120),Z1038,Z1038⟩,⟨(R u57 Z2097 57),Z6095,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u7 Z304 7),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1205 u56 56),Z5687,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u62 Z2368 62),Z6460,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3501⟩,⟨⟨(R u91 (R u76 Z525 76) 91),(R Z5254 u117 117),(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨(R u91 Z1585 91),Z5769,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u99 Z2655 99),Z6887,(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3764⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R (R Z5362 u90 90) u127 127),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1893,(R (R Z5850 u56 56) u120 120),Z1893,Z1893⟩,⟨(R u57 Z2942 57),(R Z7594 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4392 u109 109)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4999 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1077,(R Z5589 u107 107),Z1077,Z1077⟩,⟨Z2196,Z6200,Z2196,Z2196⟩,(R Z3232 u64 64)⟩,⟨⟨(R u71 Z331 71),(R Z5141 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1279 121),(R Z5713 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),(R Z6536 u28 28),(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,Z3566⟩,⟨⟨(R u76 Z596 76),Z5272,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u80 Z1646 80),(R Z5788 u127 127),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R Z2689 u56 56),Z6926,(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3830⟩,⟨⟨(R u1 Z823 1),(R Z5380 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1954,(R (R (R Z5872 u56 56) u120 120) u127 127),Z1954,Z1954⟩,⟨(R u121 Z2958 121),(R Z7760 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4528⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5018 u56 56) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1123,(R (R Z5624 u107 107) u127 127),Z1123,Z1123⟩,⟨Z2259,Z6288,Z2259,Z2259⟩,Z3337⟩,⟨⟨(R u71 Z367 71),(R (R Z5165 u84 84) u109 109),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u91 Z1391 91),(R Z5730 u109 109),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2501,Z6660,Z2501,Z2501⟩,Z3620⟩,⟨⟨Z652,(R Z5290 u109 109),Z652,Z652⟩,⟨(R u98 Z1758 98),(R Z5805 u107 107),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2743,Z6988,Z2743,Z2743⟩,Z3876⟩,⟨⟨Z879,(R (R Z5399 u90 90) u117 117),Z879,Z879⟩,⟨(R u99 (R u71 Z2010 71) 99),Z5984,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,(R u57 Z3021 57),(R (R (R Z4640 u56 56) u109 109) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5053 u117 117) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z5660 u56 56) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2313,Z6400,Z2313,Z2313⟩,Z3388⟩,⟨⟨Z436,(R Z5196 u90 90),Z436,Z436⟩,⟨Z1496,(R (R (R Z5751 u56 56) u120 120) u127 127),Z1496,Z1496⟩,⟨(R u98 Z2605 98),Z6713,(R u98 Z2605 98),(R u98 Z2605 98)⟩,Z3719⟩,⟨⟨(R u7 Z719 7),(R (R Z5310 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1838,(R (R (R Z5825 u56 56) u109 109) u120 120),Z1838,Z1838⟩,⟨Z2840,(R Z7491 u28 28),Z2840,Z2840⟩,(R Z4124 u84 84)⟩,⟨⟨Z956,Z5519,Z956,Z956⟩,⟨(R Z2054 u56 56),Z6031,(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3118,(R Z4910 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4968,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1047,(R (R Z5562 u109 109) u117 117),Z1047,Z1047⟩,⟨Z2136,Z6124,Z2136,Z2136⟩,(R u126 Z3201 126)⟩,⟨⟨(R u7 Z314 7),(R Z5108 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1222,(R Z5692 u127 127),Z1222,Z1222⟩,⟨(R u126 Z2391 126),Z6484,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3512⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z5258,(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨Z1606,(R Z5775 u117 117),Z1606,Z1606⟩,⟨Z2661,(R Z6891 u28 28),Z2661,Z2661⟩,Z3780⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R Z5366 u90 90),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R (R Z1919 u97 97) u109 109),(R (R (R Z5857 u56 56) u117 117) u120 120),(R (R Z1919 u97 97) u109 109),(R (R Z1919 u97 97) u109 109)⟩,⟨(R u57 Z2946 57),Z7637,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4420 u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5005,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1088,(R Z5599 u107 107),Z1088,Z1088⟩,⟨Z2212,Z6232,Z2212,Z2212⟩,(R u126 Z3302 126)⟩,⟨⟨(R u7 Z335 7),(R (R Z5147 u84 84) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1312 u28 28),(R (R Z5717 u107 107) u109 109),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6556 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3589⟩,⟨⟨Z615,(R Z5276 u127 127),Z615,Z615⟩,⟨Z1654,(R (R (R (R Z5793 u56 56) u107 107) u109 109) u120 120),Z1654,Z1654⟩,⟨Z2706,Z6955,Z2706,Z2706⟩,Z3858⟩,⟨⟨(R u65 Z843 65),(R (R Z5384 u90 90) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u98 Z1963 98),Z5918,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u121 Z2962 121),(R Z7765 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4555 u107 107)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5022 u107 107),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1127,(R (R Z5640 u56 56) u120 120),Z1127,Z1127⟩,⟨Z2282,Z6356,Z2282,Z2282⟩,Z3353⟩,⟨⟨Z387,(R (R Z5174 u84 84) u117 117),Z387,Z387⟩,⟨(R u91 Z1427 91),(R (R Z5735 u56 56) u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u57 Z2518 57),Z6669,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3689⟩,⟨⟨(R (R Z676 u16 16) u30 30),Z5296,(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨(R u98 (R Z1762 u97 97) 98),(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u62 Z2780 62),Z7003,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3880⟩,⟨⟨Z909,(R (R Z5404 u90 90) u117 117),Z909,Z909⟩,⟨(R u71 Z2018 71),(R Z5992 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z3046 121),(R Z4671 u127 127)⟩⟩,⟨⟨⟨Z267,(R (R Z5064 u84 84) u107 107),Z267,Z267⟩,⟨(R u71 Z1165 71),(R (R Z5669 u56 56) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2320,(R Z6410 u28 28),Z2320,Z2320⟩,Z3424⟩,⟨⟨(R Z462 u12 12),(R (R Z5204 u90 90) u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u126 Z1530 126),(R Z5756 u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2626,Z6814,Z2626,Z2626⟩,Z3735⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5337 u56 56) u90 90) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u99 (R u98 Z1848 98) 99),(R (R Z5833 u109 109) u117 117),(R u99 (R u98 Z1848 98) 99),(R u99 (R u98 Z1848 98) 99)⟩,⟨(R Z2850 u56 56),Z7510,(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R (R (R Z4180 u56 56) u84 84) u120 120)⟩,⟨⟨Z971,(R (R Z5529 u56 56) u120 120),Z971,Z971⟩,⟨Z2061,Z6048,Z2061,Z2061⟩,Z3123,(R Z4914 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4981,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1054,(R (R Z5569 u56 56) u120 120),Z1054,Z1054⟩,⟨(R Z2161 u34 34),Z6152,(R Z2161 u34 34),(R Z2161 u34 34)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u71 Z318 71),(R (R Z5114 u84 84) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1232 u120 120),(R (R (R Z5702 u56 56) u117 117) u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2404,(R Z6496 u28 28),Z2404,Z2404⟩,Z3524⟩,⟨⟨(R u76 Z582 76),Z5262,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1634,(R Z5779 u117 117),Z1634,Z1634⟩,⟨Z2670,Z6897,Z2670,Z2670⟩,Z3789⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R Z5371 u90 90),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨Z1924,(R (R (R Z5861 u56 56) u120 120) u127 127),Z1924,Z1924⟩,⟨(R u121 Z2950 121),Z7685,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4472⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z5009 u56 56) u120 120),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z1101 u30 30),(R Z5607 u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2244,Z6252,Z2244,Z2244⟩,Z3318⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u91 Z1373 91),(R (R (R Z5722 u56 56) u107 107) u120 120),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2475 u64 64),(R Z6568 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3610⟩,⟨⟨Z625,(R Z5280 u107 107),Z625,Z625⟩,⟨(R u98 Z1750 98),(R Z5797 u107 107),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6972 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3862⟩,⟨⟨(R u65 Z853 65),(R (R Z5388 u90 90) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1977,Z5956,Z1977,Z1977⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7837,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4587 u127 127)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R (R Z5026 u56 56) u107 107) u120 120),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u7 Z1135 7),(R (R Z5650 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u76 Z2286 76),(R Z6362 u28 28),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3372⟩,⟨⟨(R u1 Z402 1),(R Z5181 u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1461,(R (R Z5740 u56 56) u120 120),Z1461,Z1461⟩,⟨Z2560,Z6688,Z2560,Z2560⟩,Z3707⟩,⟨⟨Z683,Z5301,Z683,Z683⟩,⟨(R u99 (R (R Z1814 u67 67) u97 97) 99),(R (R (R (R Z5815 u56 56) u107 107) u120 120) u127 127),(R u99 (R (R Z1814 u67 67) u97 97) 99),(R u99 (R (R Z1814 u67 67) u97 97) 99)⟩,⟨(R u62 Z2792 62),(R Z7097 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3885⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5409 u56 56) u90 90) u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2023 71),Z6014,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R Z3092 u64 64),(R (R Z4700 u56 56) u120 120)⟩⟩,⟨⟨⟨Z287,(R (R Z5069 u84 84) u117 117),Z287,Z287⟩,⟨(R u71 Z1172 71),(R (R Z5676 u107 107) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u62 Z2354 62),Z6432,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3443⟩,⟨⟨(R u76 Z479 76),(R Z5231 u117 117),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u126 Z1542 126),(R (R Z5760 u107 107) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u99 Z2642 99),(R Z6842 u28 28),(R u99 Z2642 99),(R u99 Z2642 99)⟩,Z3741⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5352 u90 90),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u99 Z1854 99),(R Z5839 u117 117),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7528 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R (R Z4244 u56 56) u120 120)⟩,⟨⟨Z980,(R (R Z5539 u56 56) u120 120),Z980,Z980⟩,⟨(R Z2079 u120 120),(R Z6062 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u62 (R u57 Z3130 57) 62),Z4926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4942 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z996 u28 28),(R (R Z5551 u107 107) u109 109),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u57 Z2086 57),Z6086,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u62 Z3191 62)⟩,⟨⟨Z296,(R (R Z5078 u84 84) u90 90),Z296,Z296⟩,⟨Z1183,(R (R Z5683 u109 109) u117 117),Z1183,Z1183⟩,⟨(R u62 Z2364 62),Z6448,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3491⟩,⟨⟨(R Z515 u12 12),(R Z5249 u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1578 u27 27),(R Z5766 u109 109),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2648,Z6878,Z2648,Z2648⟩,Z3760⟩,⟨⟨(R u71 Z749 71),(R (R Z5359 u90 90) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1879,(R (R (R Z5847 u56 56) u117 117) u120 120),Z1879,Z1879⟩,⟨(R u57 Z2939 57),(R Z7591 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4376⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u97 97),(R Z4994 u109 109),(R (R (R u65 Z34 65) u67 67) u97 97),(R (R (R u65 Z34 65) u67 67) u97 97)⟩,⟨(R Z1074 u117 117),(R (R Z5583 u117 117) u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u98 Z2177 98),Z6188,(R u98 Z2177 98),(R u98 Z2177 98)⟩,Z3228⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5709 u109 109),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2417,Z6526,Z2417,Z2417⟩,Z3550⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R Z5268 u107 107),(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨Z1641,(R (R Z5785 u117 117) u127 127),Z1641,Z1641⟩,⟨Z2681,Z6920,Z2681,Z2681⟩,Z3823⟩,⟨⟨Z811,(R Z5377 u90 90),Z811,Z811⟩,⟨(R Z1945 u34 34),(R (R (R Z5869 u56 56) u117 117) u120 120),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u121 Z2955 121),Z7729,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4516⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z5014,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1114,(R (R Z5621 u107 107) u117 117),Z1114,Z1114⟩,⟨Z2253,Z6276,Z2253,Z2253⟩,Z3326⟩,⟨⟨(R u71 Z364 71),(R (R (R Z5161 u84 84) u107 107) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u91 Z1388 91),(R Z5727 u109 109),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u80 Z2490 80),Z6596,(R u80 Z2490 80),(R u80 Z2490 80)⟩,Z3616⟩,⟨⟨(R Z649 u109 109),(R Z5285 u109 109),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u98 Z1755 98),(R Z5802 u107 107),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2735,Z6980,Z2735,Z2735⟩,Z3873⟩,⟨⟨Z873,(R (R (R (R Z5394 u56 56) u90 90) u109 109) u120 120),Z873,Z873⟩,⟨(R u7 Z1993 7),Z5976,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4624 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5044 u56 56) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5655 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2304,Z6384,Z2304,Z2304⟩,Z3384⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1472 u30 30),(R Z5748 u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2586 u34 34),Z6708,(R Z2586 u34 34),(R Z2586 u34 34)⟩,Z3715⟩,⟨⟨Z703,(R (R (R Z5307 u56 56) u117 117) u120 120),Z703,Z703⟩,⟨Z1835,(R Z5821 u109 109),Z1835,Z1835⟩,⟨Z2836,(R Z7217 u28 28),Z2836,Z2836⟩,(R (R Z4112 u56 56) u120 120)⟩,⟨⟨(R Z942 u27 27),(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z2048,Z6028,Z2048,Z2048⟩,Z3114,(R (R Z4724 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4949 u56 56) u90 90) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1041,(R Z5557 u107 107),Z1041,Z1041⟩,⟨(R u57 Z2099 57),Z6100,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u7 Z306 7),(R (R Z5086 u84 84) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1206 u56 56),(R Z5689 u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u126 Z2386 126),Z6472,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3503⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R (R Z5255 u56 56) u120 120),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R u91 Z1590 91),(R (R Z5771 u56 56) u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u99 Z2656 99),Z6888,(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3775⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R Z5363 u90 90),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨Z1894,(R (R (R Z5851 u56 56) u120 120) u127 127),Z1894,Z1894⟩,⟨(R u57 Z2943 57),(R Z7595 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4408 u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5002,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1079,Z5591,Z1079,Z1079⟩,⟨Z2202,Z6212,Z2202,Z2202⟩,(R Z3233 u64 64)⟩,⟨⟨(R u71 Z332 71),(R (R Z5144 u84 84) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1280 121),(R (R Z5714 u56 56) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2449 u107 107) u109 109),(R Z6548 u28 28),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,Z3568⟩,⟨⟨Z599,(R Z5273 u117 117),Z599,Z599⟩,⟨(R u80 Z1649 80),(R (R Z5789 u107 107) u109 109),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2694,Z6929,Z2694,Z2694⟩,Z3833⟩,⟨⟨(R u1 Z828 1),(R (R Z5381 u90 90) u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u98 Z1957 98),Z5902,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u121 Z2959 121),(R Z7761 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4543 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5019,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1124,(R (R (R Z5629 u56 56) u109 109) u120 120),Z1124,Z1124⟩,⟨(R Z2264 u12 12),Z6292,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3341⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u91 Z1392 91),(R (R Z5731 u109 109) u127 127),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2507,Z6664,Z2507,Z2507⟩,Z3663⟩,⟨⟨Z657,(R (R Z5291 u109 109) u127 127),Z657,Z657⟩,⟨(R u98 (R Z1759 u97 97) 98),(R (R Z5806 u107 107) u127 127),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨Z2744,Z6990,Z2744,Z2744⟩,Z3877⟩,⟨⟨Z882,(R (R (R Z5400 u56 56) u90 90) u120 120),Z882,Z882⟩,⟨(R u71 Z2012 71),Z5986,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z3029 57),(R (R Z4647 u109 109) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5054 u56 56) u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5662 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2316,Z6404,Z2316,Z2316⟩,Z3413⟩,⟨⟨Z440,(R Z5197 u90 90),Z440,Z440⟩,⟨Z1497,(R (R Z5753 u107 107) u109 109),Z1497,Z1497⟩,⟨Z2608,(R Z6796 u28 28),Z2608,Z2608⟩,Z3725⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u99 (R u98 Z1845 98) 99),(R (R Z5827 u109 109) u127 127),(R u99 (R u98 Z1845 98) 99),(R u99 (R u98 Z1845 98) 99)⟩,⟨Z2842,Z7497,Z2842,Z2842⟩,(R Z4172 u84 84)⟩,⟨⟨(R u91 Z958 91),Z5522,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z2055 u56 56),Z6032,(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3119,(R Z4911 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4972,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1049,(R (R (R Z5563 u56 56) u109 109) u120 120),Z1049,Z1049⟩,⟨Z2143,(R Z6130 u28 28),Z2143,Z2143⟩,(R u126 Z3202 126)⟩,⟨⟨(R u7 Z315 7),(R (R Z5111 u84 84) u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1229 u84 84),(R Z5694 u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u126 Z2393 126),Z6486,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3519⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R Z5259 u107 107),(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5776 u56 56) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2666,Z6892,Z2666,Z2666⟩,Z3782⟩,⟨⟨(R u80 Z798 80),(R Z5367 u90 90),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5858 u117 117),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u57 Z2947 57),Z7639,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4435 u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5006,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1092,(R Z5604 u117 117),Z1092,Z1092⟩,⟨(R Z2214 u35 35),Z6240,(R Z2214 u35 35),(R Z2214 u35 35)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u7 Z337 7),(R (R Z5148 u84 84) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5718 u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),(R Z6560 u28 28),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,Z3591⟩,⟨⟨Z620,(R (R Z5277 u107 107) u109 109),Z620,Z620⟩,⟨(R u1 Z1677 1),(R (R Z5794 u107 107) u109 109),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6957,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3859⟩,⟨⟨(R u65 Z845 65),(R (R Z5385 u90 90) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u98 Z1968 98),Z5930,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u121 Z2963 121),(R Z7766 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4559 u109 109)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5023 u107 107),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1128,(R (R Z5644 u56 56) u120 120),Z1128,Z1128⟩,⟨(R u76 Z2283 76),Z6358,(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3355⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 (R u76 Z1430 76) 91),Z5736,(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨(R u121 Z2535 121),Z6672,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3690⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R Z5297 u127 127),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨(R u98 (R Z1763 u97 97) 98),(R (R Z5812 u107 107) u117 117),(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u62 Z2781 62),Z7024,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3881⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5405 u56 56) u90 90) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2019 71),Z5996,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 (R u91 Z3048 91) 121),(R (R Z4683 u56 56) u120 120)⟩⟩,⟨⟨⟨Z268,(R (R Z5065 u84 84) u109 109),Z268,Z268⟩,⟨(R u71 Z1167 71),Z5670,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2321,(R Z6412 u28 28),Z2321,Z2321⟩,Z3425⟩,⟨⟨(R u76 Z467 76),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u126 Z1535 126),(R (R Z5757 u107 107) u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2631,(R Z6819 u28 28),Z2631,Z2631⟩,Z3737⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5348 u90 90) u117 117),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u99 Z1849 99),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z7512 u28 28),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,Z4208⟩,⟨⟨Z973,(R Z5534 u109 109),Z973,Z973⟩,⟨Z2069,Z6052,Z2069,Z2069⟩,Z3124,(R (R Z4917 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4983 u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1060,(R (R Z5574 u56 56) u120 120),Z1060,Z1060⟩,⟨(R Z2162 u34 34),Z6168,(R Z2162 u34 34),(R Z2162 u34 34)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5704 u117 117) u127 127),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2407,Z6500,Z2407,Z2407⟩,Z3531⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R Z5264 u117 117),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R u80 Z1635 80),(R (R Z5780 u56 56) u120 120),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2674,Z6898,Z2674,Z2674⟩,Z3799⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R (R Z5372 u90 90) u127 127),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨Z1926,(R (R (R Z5863 u56 56) u117 117) u120 120),Z1926,Z1926⟩,⟨(R u121 Z2951 121),(R Z7691 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4483 u109 109)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5010,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1103,(R Z5609 u109 109),Z1103,Z1103⟩,⟨Z2245,(R Z6254 u28 28),Z2245,Z2245⟩,Z3319⟩,⟨⟨(R u7 Z344 7),(R Z5155 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u91 Z1375 91),(R Z5723 u107 107),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R Z2477 u16 16) u64 64),Z6580,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3611⟩,⟨⟨Z628,(R (R Z5281 u107 107) u117 117),Z628,Z628⟩,⟨(R u98 Z1751 98),(R (R Z5798 u107 107) u117 117),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2722,Z6973,Z2722,Z2722⟩,Z3863⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5389 u90 90) u107 107) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1981 7),Z5960,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7838,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4591 u107 107) u109 109)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z5032 u109 109) u117 117),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u7 Z1137 7),(R (R (R Z5651 u56 56) u120 120) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u76 Z2287 76),(R Z6363 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3373⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1464,(R Z5742 u127 127),Z1464,Z1464⟩,⟨(R Z2581 u34 34),Z6692,(R Z2581 u34 34),(R Z2581 u34 34)⟩,Z3708⟩,⟨⟨(R u80 Z689 80),(R Z5302 u127 127),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u107 107),(R (R Z5816 u107 107) u127 127),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u107 107),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u107 107)⟩,⟨(R u126 Z2815 126),Z7115,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3886⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2030,Z6016,Z2030,Z2030⟩,(R (R Z3093 u28 28) u64 64),(R (R (R Z4711 u56 56) u117 117) u120 120)⟩⟩,⟨⟨⟨Z290,(R (R (R Z5070 u56 56) u84 84) u120 120),Z290,Z290⟩,⟨(R u71 Z1174 71),(R (R (R Z5677 u56 56) u107 107) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u62 Z2356 62),Z6436,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3451⟩,⟨⟨(R u76 Z481 76),(R (R Z5232 u56 56) u120 120),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u126 Z1546 126),(R Z5761 u109 109),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2643,(R Z6844 u28 28),Z2643,Z2643⟩,Z3754⟩,⟨⟨(R u71 Z742 71),(R Z5353 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u98 Z1857 98),(R (R Z5840 u56 56) u120 120),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u57 Z2933 57),(R Z7568 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z4248⟩,⟨⟨Z982,Z5540,Z982,Z982⟩,⟨(R Z2080 u120 120),(R Z6064 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u62 (R u57 Z3131 57) 62),Z4927⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4943 u90 90) u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1023,(R Z5552 u107 107),Z1023,Z1023⟩,⟨(R u57 Z2089 57),Z6092,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨Z297,(R (R (R Z5079 u84 84) u90 90) u107 107),Z297,Z297⟩,⟨Z1193,(R (R (R Z5684 u56 56) u109 109) u120 120),Z1193,Z1193⟩,⟨(R u62 Z2365 62),Z6452,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3498⟩,⟨⟨(R Z519 u27 27),Z5251,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R Z1579 u27 27),(R (R Z5767 u109 109) u127 127),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u99 Z2649 99),Z6884,(R u99 Z2649 99),(R u99 Z2649 99)⟩,Z3762⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5360 u56 56) u90 90) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1885,(R Z5848 u117 117),Z1885,Z1885⟩,⟨(R u57 Z2940 57),(R Z7592 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4387 u107 107)⟩⟩,⟨⟨⟨Z35,Z4995,Z35,Z35⟩,⟨(R Z1075 u117 117),(R (R Z5584 u56 56) u120 120),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u98 Z2180 98),Z6192,(R u98 Z2180 98),(R u98 Z2180 98)⟩,Z3229⟩,⟨⟨(R u71 Z326 71),(R Z5138 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5710,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2425,Z6528,Z2425,Z2425⟩,Z3563⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R Z5269 u109 109),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R u80 Z1642 80),(R (R Z5786 u56 56) u120 120),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2682,(R Z6922 u28 28),Z2682,Z2682⟩,Z3824⟩,⟨⟨(R u1 Z814 1),(R (R Z5378 u90 90) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1949 u34 34),(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R u121 Z2956 121),(R Z7737 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4523 u109 109)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z5016,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1119,(R (R (R Z5622 u56 56) u107 107) u120 120),Z1119,Z1119⟩,⟨Z2254,Z6280,Z2254,Z2254⟩,Z3331⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u91 Z1389 91),(R (R Z5728 u109 109) u117 117),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u80 Z2498 80),Z6600,(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3618⟩,⟨⟨(R Z650 u109 109),(R (R Z5288 u109 109) u117 117),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u98 Z1756 98),(R (R Z5803 u107 107) u117 117),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2740,Z6981,Z2740,Z2740⟩,Z3874⟩,⟨⟨Z875,(R (R Z5395 u90 90) u109 109),Z875,Z875⟩,⟨(R u7 Z1997 7),Z5978,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3019 57),(R (R Z4636 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5048 u56 56) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1146 7),Z5656,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2308,Z6392,Z2308,Z2308⟩,Z3385⟩,⟨⟨(R u65 Z430 65),(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1487,(R (R Z5749 u117 117) u127 127),Z1487,Z1487⟩,⟨(R u98 Z2596 98),Z6710,(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z3716⟩,⟨⟨Z705,(R Z5308 u117 117),Z705,Z705⟩,⟨Z1836,(R (R Z5822 u109 109) u127 127),Z1836,Z1836⟩,⟨Z2837,(R Z7322 u28 28),Z2837,Z2837⟩,(R Z4121 u84 84)⟩,⟨⟨(R Z943 u27 27),(R (R Z5417 u90 90) u127 127),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z2052,Z6029,Z2052,Z2052⟩,Z3115,(R (R (R Z4727 u56 56) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4951 u90 90) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1044,(R (R Z5558 u107 107) u127 127),Z1044,Z1044⟩,⟨(R u121 Z2119 121),Z6108,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3199 126)⟩,⟨⟨(R u7 Z308 7),(R Z5102 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1207 u56 56),(R (R Z5690 u56 56) u120 120),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u126 Z2388 126),Z6476,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3505⟩,⟨⟨(R u76 Z574 76),Z5256,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u91 Z1591 91),Z5772,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u99 Z2658 99),Z6889,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3776⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R (R Z5364 u90 90) u107 107),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨Z1895,(R Z5852 u127 127),Z1895,Z1895⟩,⟨(R u57 Z2944 57),(R Z7596 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z4411 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5003 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1082,(R (R Z5595 u56 56) u120 120),Z1082,Z1082⟩,⟨Z2208,Z6216,Z2208,Z2208⟩,(R Z3234 u64 64)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5715,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),(R Z6552 u28 28),(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,Z3569⟩,⟨⟨Z606,(R (R Z5274 u56 56) u120 120),Z606,Z606⟩,⟨Z1650,(R (R Z5790 u107 107) u109 109),Z1650,Z1650⟩,⟨Z2695,Z6931,Z2695,Z2695⟩,Z3835⟩,⟨⟨(R u1 Z830 1),(R (R (R Z5382 u90 90) u107 107) u109 109),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u98 Z1961 98),Z5906,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R u121 Z2960 121),(R Z7763 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4544 u56 56) u120 120)⟩⟩,⟨⟨⟨Z141,(R Z5020 u127 127),Z141,Z141⟩,⟨Z1125,(R (R Z5631 u109 109) u127 127),Z1125,Z1125⟩,⟨Z2280,Z6350,Z2280,Z2280⟩,Z3351⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u91 Z1393 91),Z5732,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u57 Z2509 57),Z6666,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3675⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R Z5294 u117 117),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨(R u98 (R Z1760 u97 97) 98),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨Z2772,(R Z6998 u28 28),Z2772,Z2772⟩,Z3878⟩,⟨⟨Z887,(R Z5401 u90 90),Z887,Z887⟩,⟨(R u71 Z2013 71),Z5988,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z3030 57),(R (R Z4648 u109 109) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5055 u56 56) u120 120) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5663 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2318,Z6406,Z2318,Z2318⟩,Z3415⟩,⟨⟨Z459,(R (R Z5199 u90 90) u107 107),Z459,Z459⟩,⟨Z1498,(R Z5754 u107 107),Z1498,Z1498⟩,⟨Z2613,Z6802,Z2613,Z2613⟩,Z3729⟩,⟨⟨(R u7 Z722 7),(R Z5312 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u99 (R u98 Z1846 98) 99),(R (R (R Z5829 u56 56) u109 109) u120 120),(R u99 (R u98 Z1846 98) 99),(R u99 (R u98 Z1846 98) 99)⟩,⟨(R Z2848 u56 56),(R Z7502 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R (R Z4176 u84 84) u117 117)⟩,⟨⟨(R u91 Z961 91),(R Z5524 u109 109),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z2057,Z6036,Z2057,Z2057⟩,Z3120,(R (R Z4912 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4975 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1050,(R (R Z5565 u109 109) u127 127),Z1050,Z1050⟩,⟨(R Z2157 u34 34),(R Z6132 u28 28),(R Z2157 u34 34),(R Z2157 u34 34)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u7 Z316 7),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5695 u56 56) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u126 Z2394 126),Z6488,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3521⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R Z5260 u109 109),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5777,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2668,Z6895,Z2668,Z2668⟩,Z3783⟩,⟨⟨(R u80 Z799 80),(R (R Z5369 u90 90) u117 117),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R (R (R Z1922 u97 97) u109 109) u117 117),(R (R Z5859 u117 117) u127 127),(R (R (R Z1922 u97 97) u109 109) u117 117),(R (R (R Z1922 u97 97) u109 109) u117 117)⟩,⟨(R u57 Z2948 57),Z7641,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4459 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5007,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1095,(R (R Z5605 u56 56) u120 120),Z1095,Z1095⟩,⟨Z2242,Z6244,Z2242,Z2242⟩,(R u126 Z3306 126)⟩,⟨⟨(R u7 Z338 7),(R (R Z5149 u84 84) u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u91 Z1369 91),(R Z5719 u107 107),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2454,(R Z6562 u28 28),Z2454,Z2454⟩,Z3595⟩,⟨⟨Z621,(R Z5278 u107 107),Z621,Z621⟩,⟨(R u1 Z1678 1),(R (R (R Z5795 u107 107) u109 109) u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6961 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3860⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u98 Z1969 98),Z5942,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u121 Z2964 121),(R Z7768 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4560 u109 109)⟩⟩,⟨⟨⟨Z164,(R Z5024 u107 107),Z164,Z164⟩,⟨Z1129,(R (R (R Z5647 u56 56) u117 117) u120 120),Z1129,Z1129⟩,⟨(R u76 Z2284 76),Z6359,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3357⟩,⟨⟨(R u1 Z392 1),(R Z5176 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u76 Z1439 76),(R Z5737 u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u121 Z2542 121),Z6680,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3691⟩,⟨⟨(R u80 Z679 80),(R Z5299 u117 117),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u99 Z1797 99),(R (R (R Z5813 u107 107) u117 117) u127 127),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u62 Z2789 62),Z7026,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3882⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5406 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6008,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,(R u121 (R u91 Z3059 91) 121),(R (R Z4684 u56 56) u120 120)⟩⟩,⟨⟨⟨Z269,(R Z5066 u84 84),Z269,Z269⟩,⟨(R u71 Z1169 71),(R (R Z5672 u107 107) u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2348,Z6416,Z2348,Z2348⟩,Z3427⟩,⟨⟨(R u76 Z470 76),(R Z5206 u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u126 Z1536 126),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2634 u35 35),(R Z6829 u28 28),(R Z2634 u35 35),(R Z2634 u35 35)⟩,Z3738⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u99 Z1850 99),(R (R (R Z5835 u56 56) u109 109) u120 120),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z7518,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R Z4240 u117 117)⟩,⟨⟨Z976,Z5535,Z976,Z976⟩,⟨Z2071,Z6056,Z2071,Z2071⟩,(R u62 (R u57 Z3125 57) 62),(R (R (R Z4918 u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4988 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1070,(R (R Z5578 u56 56) u120 120),Z1070,Z1070⟩,⟨(R u98 Z2164 98),Z6172,(R u98 Z2164 98),(R u98 Z2164 98)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z321 71),(R Z5128 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5705 u56 56) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2411,Z6512,Z2411,Z2411⟩,Z3534⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R (R Z5265 u56 56) u120 120),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨Z1637,(R Z5782 u127 127),Z1637,Z1637⟩,⟨Z2675,Z6899,Z2675,Z2675⟩,Z3801⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R (R Z5373 u90 90) u107 107),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨Z1927,(R (R Z5866 u56 56) u120 120),Z1927,Z1927⟩,⟨(R u121 Z2952 121),(R Z7693 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4484 u109 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5011 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1104,(R (R Z5614 u56 56) u120 120),Z1104,Z1104⟩,⟨Z2247,(R Z6256 u28 28),Z2247,Z2247⟩,Z3320⟩,⟨⟨(R u71 Z361 71),(R (R Z5156 u84 84) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u91 Z1378 91),(R (R Z5724 u107 107) u127 127),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2478 u16 16) u64 64),Z6584,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3613⟩,⟨⟨Z631,(R (R (R Z5282 u56 56) u107 107) u120 120),Z631,Z631⟩,⟨(R u98 Z1752 98),(R (R (R Z5799 u56 56) u107 107) u120 120),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2723,Z6976,Z2723,Z2723⟩,Z3864⟩,⟨⟨(R u65 Z856 65),(R (R Z5390 u90 90) u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1986 7),Z5964,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7840,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4596 u107 107)⟩⟩,⟨⟨⟨Z194,(R (R (R Z5033 u56 56) u109 109) u120 120),Z194,Z194⟩,⟨(R u7 Z1139 7),(R Z5652 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u76 Z2288 76),(R Z6364 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3375⟩,⟨⟨(R u65 Z421 65),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1469 u30 30),(R (R Z5744 u56 56) u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2582,Z6694,Z2582,Z2582⟩,Z3710⟩,⟨⟨(R u80 Z691 80),(R (R Z5304 u56 56) u120 120),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u107 107),(R Z5817 u109 109),(R (R u99 (R Z1816 u67 67) 99) u107 107),(R (R u99 (R Z1816 u67 67) 99) u107 107)⟩,⟨(R u126 Z2816 126),(R Z7132 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4076⟩,⟨⟨Z917,(R (R Z5413 u90 90) u117 117),Z917,Z917⟩,⟨Z2035,Z6020,Z2035,Z2035⟩,(R (R Z3094 u28 28) u64 64),(R (R (R Z4712 u56 56) u117 117) u120 120)⟩⟩,⟨⟨⟨Z293,(R Z5071 u84 84),Z293,Z293⟩,⟨(R u71 Z1175 71),(R Z5678 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u62 Z2358 62),Z6440,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3454⟩,⟨⟨(R Z491 u90 90),(R Z5243 u117 117),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1553,(R Z5763 u109 109),Z1553,Z1553⟩,⟨(R u99 Z2645 99),(R Z6845 u28 28),(R u99 Z2645 99),(R u99 Z2645 99)⟩,Z3756⟩,⟨⟨(R u71 Z745 71),(R (R Z5354 u90 90) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u98 Z1860 98),Z5841,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u57 Z2935 57),(R Z7578 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R (R Z4283 u90 90) u109 109)⟩,⟨⟨Z983,(R Z5542 u107 107),Z983,Z983⟩,⟨(R Z2081 u120 120),Z6068,(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u126 (R u121 Z3157 121) 126),(R Z4929 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4944 u90 90) u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1032,(R (R Z5555 u107 107) u117 117),Z1032,Z1032⟩,⟨(R u57 Z2095 57),Z6094,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 Z3195 126)⟩,⟨⟨Z298,(R (R Z5081 u84 84) u90 90),Z298,Z298⟩,⟨Z1203,(R (R Z5686 u109 109) u127 127),Z1203,Z1203⟩,⟨(R u62 Z2367 62),(R Z6456 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3500⟩,⟨⟨(R u91 (R u76 Z522 76) 91),Z5252,(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨(R u91 Z1580 91),Z5768,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u99 Z2651 99),Z6885,(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3763⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z5361 u90 90),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨Z1888,(R (R Z5849 u117 117) u127 127),Z1888,Z1888⟩,⟨(R u57 Z2941 57),(R Z7593 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4391 u109 109)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4998 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1076,(R (R (R Z5585 u56 56) u120 120) u127 127),Z1076,Z1076⟩,⟨Z2185,(R Z6196 u28 28),Z2185,Z2185⟩,Z3231⟩,⟨⟨(R u71 Z330 71),(R (R Z5140 u84 84) u109 109),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5712,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2427,Z6532,Z2427,Z2427⟩,Z3564⟩,⟨⟨(R u80 (R u76 Z591 76) 80),Z5270,(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨Z1643,(R (R (R Z5787 u56 56) u120 120) u127 127),Z1643,Z1643⟩,⟨Z2686,Z6923,Z2686,Z2686⟩,Z3825⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u98 Z1951 98),(R (R Z5871 u117 117) u127 127),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u121 Z2957 121),(R Z7757 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4524 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5017 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1121,(R Z5623 u107 107),Z1121,Z1121⟩,⟨Z2256,Z6284,Z2256,Z2256⟩,Z3333⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5164 u84 84) u107 107) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u91 Z1390 91),(R (R (R Z5729 u56 56) u109 109) u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u80 Z2499 80),Z6656,(R u80 Z2499 80),(R u80 Z2499 80)⟩,Z3619⟩,⟨⟨(R Z651 u109 109),(R (R (R Z5289 u56 56) u109 109) u120 120),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u98 Z1757 98),(R (R (R Z5804 u56 56) u107 107) u120 120),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2741,(R Z6982 u28 28),Z2741,Z2741⟩,Z3875⟩,⟨⟨Z877,(R (R (R Z5396 u90 90) u109 109) u127 127),Z877,Z877⟩,⟨(R u71 Z2007 71),Z5980,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z3020 57),(R (R (R Z4639 u56 56) u109 109) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5051 u56 56) u117 117) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5659 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2310,Z6394,Z2310,Z2310⟩,Z3386⟩,⟨⟨(R u65 Z431 65),(R (R Z5192 u84 84) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1495,(R (R Z5750 u56 56) u120 120),Z1495,Z1495⟩,⟨(R u98 Z2602 98),Z6712,(R u98 Z2602 98),(R u98 Z2602 98)⟩,Z3718⟩,⟨⟨(R u7 Z716 7),(R (R Z5309 u117 117) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1837,(R (R Z5824 u109 109) u117 117),Z1837,Z1837⟩,⟨Z2839,(R Z7359 u28 28),Z2839,Z2839⟩,(R Z4123 u84 84)⟩,⟨⟨(R u91 Z954 91),(R (R Z5518 u56 56) u120 120),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z2053 u56 56),Z6030,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3117,(R Z4907 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4966,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1046,(R Z5559 u109 109),Z1046,Z1046⟩,⟨(R (R (R Z2131 u97 97) u107 107) u109 109),Z6120,(R (R (R Z2131 u97 97) u107 107) u109 109),(R (R (R Z2131 u97 97) u107 107) u109 109)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u7 Z309 7),(R (R Z5107 u84 84) u109 109),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1210,Z5691,Z1210,Z1210⟩,⟨(R u126 Z2390 126),Z6480,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3506⟩,⟨⟨(R u76 Z576 76),(R Z5257 u127 127),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1603 u127 127),(R Z5773 u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u99 Z2659 99),Z6890,(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3778⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R (R Z5365 u90 90) u109 109),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨Z1897,(R (R Z5854 u56 56) u120 120),Z1897,Z1897⟩,⟨(R u57 Z2945 57),(R Z7633 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4412 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5004 u109 109),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1083,Z5596,Z1083,Z1083⟩,⟨(R Z2210 u35 35),Z6224,(R Z2210 u35 35),(R Z2210 u35 35)⟩,(R Z3235 u64 64)⟩,⟨⟨Z334,(R Z5146 u84 84),Z334,Z334⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5716 u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6554 u28 28),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3570⟩,⟨⟨Z609,Z5275,Z609,Z609⟩,⟨(R u80 Z1652 80),(R (R (R Z5792 u107 107) u109 109) u117 117),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2700,(R Z6949 u28 28),Z2700,Z2700⟩,Z3854⟩,⟨⟨(R u65 Z840 65),(R (R Z5383 u90 90) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u98 Z1962 98),Z5910,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u121 Z2961 121),(R Z7764 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4548⟩⟩,⟨⟨⟨Z160,(R (R Z5021 u107 107) u109 109),Z160,Z160⟩,⟨Z1126,Z5636,Z1126,Z1126⟩,⟨(R u76 Z2281 76),Z6352,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3352⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5171 u84 84) u109 109) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u91 (R u76 Z1426 76) 91),(R Z5734 u117 117),(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨(R u57 Z2512 57),Z6668,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3677⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R (R Z5295 u56 56) u120 120),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨(R u98 (R Z1761 u97 97) 98),(R (R Z5810 u107 107) u127 127),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u62 Z2777 62),(R Z6999 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3879⟩,⟨⟨Z897,(R (R Z5402 u90 90) u127 127),Z897,Z897⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5990 u28 28),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,(R u57 Z3032 57),(R (R Z4663 u56 56) u120 120)⟩⟩,⟨⟨⟨Z247,(R Z5059 u84 84),Z247,Z247⟩,⟨(R u71 Z1163 71),Z5665,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2319,Z6408,Z2319,Z2319⟩,Z3422⟩,⟨⟨(R Z461 u12 12),(R Z5201 u90 90),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1499,(R Z5755 u107 107),Z1499,Z1499⟩,⟨Z2620,(R Z6808 u28 28),Z2620,Z2620⟩,Z3733⟩,⟨⟨(R u7 Z723 7),(R (R Z5336 u90 90) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u99 (R u98 Z1847 98) 99),(R (R (R (R Z5832 u56 56) u109 109) u117 117) u120 120),(R u99 (R u98 Z1847 98) 99),(R u99 (R u98 Z1847 98) 99)⟩,⟨(R Z2849 u56 56),Z7508,(R Z2849 u56 56),(R Z2849 u56 56)⟩,(R (R (R Z4179 u56 56) u84 84) u120 120)⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5525,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z2058,Z6040,Z2058,Z2058⟩,Z3121,(R (R Z4913 u84 84) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4976 u56 56) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1051,(R Z5568 u117 117),Z1051,Z1051⟩,⟨Z2159,Z6136,Z2159,Z2159⟩,(R u126 Z3204 126)⟩,⟨⟨(R u7 Z317 7),(R Z5113 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5699 u56 56) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2402,Z6492,Z2402,Z2402⟩,Z3522⟩,⟨⟨(R u76 Z581 76),Z5261,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5778 u127 127),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2669,Z6896,Z2669,Z2669⟩,Z3784⟩,⟨⟨(R u80 Z800 80),(R (R (R Z5370 u56 56) u90 90) u120 120),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R (R (R Z1923 u97 97) u109 109) u117 117),(R (R Z5860 u56 56) u120 120),(R (R (R Z1923 u97 97) u109 109) u117 117),(R (R (R Z1923 u97 97) u109 109) u117 117)⟩,⟨(R u121 Z2949 121),(R Z7650 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4461⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5008 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1098 u30 30),Z5606,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2243,Z6248,Z2243,Z2243⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u7 Z340 7),(R Z5150 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u91 Z1372 91),(R (R Z5721 u107 107) u117 117),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2459,(R Z6564 u28 28),Z2459,Z2459⟩,Z3596⟩,⟨⟨Z623,(R Z5279 u107 107),Z623,Z623⟩,⟨(R u98 Z1749 98),(R Z5796 u107 107),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6965,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3861⟩,⟨⟨(R u65 Z851 65),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1974,Z5950,Z1974,Z1974⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7834,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4580 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z5025 u107 107) u117 117),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u7 Z1132 7),(R (R Z5649 u117 117) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2285,Z6360,Z2285,Z2285⟩,Z3359⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1459,(R Z5739 u117 117),Z1459,Z1459⟩,⟨(R u121 Z2548 121),Z6682,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3696⟩,⟨⟨(R u80 Z680 80),(R (R Z5300 u56 56) u120 120),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R (R u99 (R (R Z1813 u67 67) u97 97) 99) u107 107),(R (R (R Z5814 u56 56) u107 107) u120 120),(R (R u99 (R (R Z1813 u67 67) u97 97) 99) u107 107),(R (R u99 (R (R Z1813 u67 67) u97 97) 99) u107 107)⟩,⟨(R u62 Z2790 62),Z7031,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3883⟩,⟨⟨(R Z913 u84 84),(R (R Z5407 u90 90) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6012,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,Z3071,(R (R Z4699 u56 56) u120 120)⟩⟩,⟨⟨⟨Z270,(R Z5068 u84 84),Z270,Z270⟩,⟨(R u71 Z1171 71),(R Z5673 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u62 Z2351 62),Z6428,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3428⟩,⟨⟨Z473,(R (R Z5207 u90 90) u127 127),Z473,Z473⟩,⟨(R u126 Z1541 126),(R Z5759 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2637 u35 35),Z6835,(R Z2637 u35 35),(R Z2637 u35 35)⟩,Z3739⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5350 u90 90),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u99 Z1851 99),(R (R (R (R Z5836 u56 56) u109 109) u120 120) u127 127),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z7520,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,(R (R Z4243 u56 56) u120 120)⟩,⟨⟨Z977,(R Z5538 u117 117),Z977,Z977⟩,⟨(R Z2077 u120 120),Z6060,(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u62 (R u57 Z3129 57) 62),(R (R Z4920 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4990 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1072 u117 117),(R (R (R Z5581 u56 56) u117 117) u120 120),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u98 Z2167 98),Z6180,(R u98 Z2167 98),(R u98 Z2167 98)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u71 Z322 71),(R (R Z5129 u84 84) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1235,(R (R (R Z5706 u56 56) u120 120) u127 127),Z1235,Z1235⟩,⟨Z2413,Z6516,Z2413,Z2413⟩,Z3545⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z5266,(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R u80 Z1638 80),(R (R (R Z5783 u56 56) u117 117) u120 120),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2676,Z6900,Z2676,Z2676⟩,Z3803⟩,⟨⟨(R u80 Z804 80),(R (R Z5374 u90 90) u109 109),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1928,(R (R (R Z5867 u56 56) u120 120) u127 127),Z1928,Z1928⟩,⟨(R u121 Z2953 121),(R Z7695 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4500 u117 117)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z5012 u107 107),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1105,(R Z5616 u127 127),Z1105,Z1105⟩,⟨Z2248,Z6260,Z2248,Z2248⟩,Z3322⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z5158 u84 84) u107 107),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u91 Z1381 91),(R Z5725 u109 109),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2480 u16 16) u64 64),Z6588,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3614⟩,⟨⟨Z646,(R Z5283 u107 107),Z646,Z646⟩,⟨(R u98 Z1753 98),(R Z5800 u107 107),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2731,Z6978,Z2731,Z2731⟩,Z3866⟩,⟨⟨Z859,(R (R Z5391 u90 90) u109 109),Z859,Z859⟩,⟨(R u7 Z1987 7),Z5968,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7843,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R (R Z4611 u56 56) u107 107) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5036,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),Z5653,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2289 u107 107),Z6368,(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3380⟩,⟨⟨(R u65 Z422 65),(R (R Z5188 u84 84) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1470 u30 30),Z5745,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2584 u34 34),Z6695,(R Z2584 u34 34),(R Z2584 u34 34)⟩,Z3712⟩,⟨⟨(R u80 Z692 80),Z5305,(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u107 107),(R (R Z5819 u109 109) u117 117),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u107 107),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u107 107)⟩,⟨(R u126 Z2818 126),(R Z7134 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4091 u109 109)⟩,⟨⟨(R Z938 u27 27),(R (R (R Z5414 u90 90) u117 117) u127 127),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z2041,Z6022,Z2041,Z2041⟩,(R (R Z3097 u28 28) u64 64),(R Z4716 u117 117)⟩⟩,⟨⟨⟨Z294,(R (R Z5072 u84 84) u127 127),Z294,Z294⟩,⟨Z1177,(R (R Z5679 u107 107) u127 127),Z1177,Z1177⟩,⟨(R u62 Z2360 62),Z6442,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3456⟩,⟨⟨Z493,(R (R Z5244 u56 56) u120 120),Z493,Z493⟩,⟨Z1557,(R (R Z5764 u109 109) u117 117),Z1557,Z1557⟩,⟨Z2646,(R Z6846 u28 28),Z2646,Z2646⟩,Z3758⟩,⟨⟨(R u71 Z746 71),(R (R Z5355 u90 90) u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1871,(R Z5842 u127 127),Z1871,Z1871⟩,⟨(R u57 Z2936 57),Z7584,(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R (R (R Z4303 u56 56) u90 90) u120 120)⟩,⟨⟨Z986,Z5544,Z986,Z986⟩,⟨(R Z2082 u120 120),Z6080,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u62 Z3181 62),(R (R Z4934 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27370 ok27370)
