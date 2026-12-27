import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s38564 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506485) (lf 7305793435686459179020) (lf 57349)) (node (lf 1335331) (lf 1008926169741606923) (lf 1335331) (lf 1335331)) (node (lf 97926681115941660810297348) (lf 123156845821996) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15504007363) (lf 9371900862525073948744) (lf 15504007363) (lf 15504007363))) (node (node (lf 702640716170477700) (lf 3211615) (lf 855766399552307222) (lf 702640716170477700)) (node (lf 11745468587) (lf 10469457948) (lf 11745468587) (lf 11745468587)) (node (lf 6376005711) (lf 1035937872303685684) (lf 6376005711) (lf 6376005711)) (node (lf 7315693613) (lf 9371972926716181774420) (lf 7315693613) (lf 7315693613))) (node (node (lf 10537312403) (lf 10469212171) (lf 6272640672762163413028) (lf 10537312403)) (node (lf 12953460911) (lf 1116987273641295912) (lf 12953460911) (lf 12953460911)) (node (lf 48934106488855) (lf 119858981978166) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986667575) (lf 134702523662358) (lf 7986667575) (lf 7986667575))) (node (node (lf 103914386186381) (lf 139646432870411) (lf 936853188446388286) (lf 103914386186381)) (node (lf 35738356244527) (lf 123151745466408) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101305045) (lf 126450683002938) (lf 15101305045) (lf 15101305045)) (node (lf 3244303) (lf 134705073422430) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335435) (lf 3375425) (lf 7305604288900155785236) (lf 1335435)) (node (lf 1351717) (lf 774704900767809564) (lf 1351717) (lf 1351717)) (node (lf 56630687899719) (lf 8412697176895033917484) (lf 56630687899719) (lf 56630687899719)) (node (lf 107598678076773038304034852) (lf 9150620998433449492552) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 1302667) (lf 3408231) (lf 7010501423015074758682) (lf 1302667)) (node (lf 11068532859376786292748) (lf 109961632350236) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 16040714439) (lf 1117009263874179124) (lf 16040714439) (lf 16040714439)) (node (lf 16040911055) (lf 1144040757645852758) (lf 16040911055) (lf 16040911055))) (node (node (lf 12282159251) (lf 100064886702120) (lf 7231979450987862016036) (lf 12282159251)) (node (lf 12282388627) (lf 100061329932328) (lf 12282388627) (lf 12282388627)) (node (lf 66526426865737) (lf 1144014369366655030) (lf 66526426865737) (lf 66526426865737)) (node (lf 1121531563521802424) (lf 1103473179177041956) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 2214846491) (lf 109955995090955) (lf 122058139566174) (lf 2214846491)) (node (lf 140200551833775) (lf 1144039658134208552) (lf 140200551833775) (lf 140200551833775)) (node (lf 140202833862875) (lf 900825484362317888) (lf 140202833862875) (lf 140202833862875)) (node (lf 3195163) (lf 8191020978444014092300) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1613957) (lf 3293511) (lf 936849887495585812) (lf 1613957)) (node (lf 125355399856260) (lf 774704901707366428) (lf 125355399856260) (lf 125355399856260)) (node (lf 48933166964805) (lf 100061329932340) (lf 48933166964805) (lf 48933166964805)) (node (lf 108203214755541699262988326) (lf 123159932829786) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 11879456909) (lf 3252619) (lf 972878684917268506) (lf 11879456909)) (node (lf 846773498580074636) (lf 8265096193911231774748) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1008921229322158224) (lf 1035953265466703924) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 811091) (lf 9372063005305799114848) (lf 811091) (lf 811091))) (node (node (lf 14564139169) (lf 136347495235595) (lf 101166210678822) (lf 14564139169)) (node (lf 105015777091735) (lf 900825483422728232) (lf 105015777091735) (lf 105015777091735)) (node (lf 1117015867454554312) (lf 12885426234) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 69826438225983) (lf 1103503965637296166) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14966579355) (lf 981890277923356683) (lf 7674737355146901635140) (lf 14966579355)) (node (lf 106115691389105) (lf 819749694074175532) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332690018337) (lf 8412670166292385923136) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227941) (lf 8191048000041778364428) (lf 3227941) (lf 3227941)))) (node (node (node (lf 221195) (lf 3424597) (lf 828753600967917590) (lf 221195)) (node (lf 126456052433063) (lf 1026906483658752028) (lf 126456052433063) (lf 126456052433063)) (node (lf 14027399367) (lf 136347495383092) (lf 14027399367) (lf 14027399367)) (node (lf 66527500754985) (lf 1008922871206690900) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14161191059) (lf 3539325) (lf 7010510433512864399392) (lf 14161191059)) (node (lf 11745452199) (lf 8486529180390187106332) (lf 11745452199) (lf 11745452199)) (node (lf 48933972254741) (lf 105565330604086) (lf 48933972254741) (lf 48933972254741)) (node (lf 958565) (lf 1103466581033435156) (lf 958565) (lf 958565))) (node (node (lf 1286173) (lf 1144008871808172043) (lf 855785095679164458) (lf 1286173)) (node (lf 136902151184567) (lf 14227767336) (lf 136902151184567) (lf 136902151184567)) (node (lf 120410684874907) (lf 704570) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293443) (lf 1103500668712976446) (lf 3293443) (lf 3293443))) (node (node (lf 106113677910173) (lf 15435874315) (lf 999917871512141912) (lf 106113677910173)) (node (lf 13356277955) (lf 1144008871808286764) (lf 13356277955) (lf 13356277955)) (node (lf 1013431976714764496) (lf 9371972915721065496640) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3375405) (lf 747674510937079820) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 155659) (lf 3424567) (lf 7969885229540465754124) (lf 155659)) (node (lf 3422904355) (lf 1144034161448697946) (lf 3422904355) (lf 3422904355)) (node (lf 125908377182403) (lf 139649520484396) (lf 125908377182403) (lf 125908377182403)) (node (lf 1876069) (lf 1035937872303800392) (lf 1876069) (lf 1876069))) (node (node (lf 385041) (lf 3408225) (lf 972859989864153110) (lf 385041)) (node (lf 26941055131685) (lf 1008892084880883740) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731147) (lf 704564) (lf 7449731147) (lf 7449731147)) (node (lf 1648378493358686254) (lf 1026940568519524438) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 14295474325) (lf 85767678558219) (lf 828755800930730020) (lf 14295474325)) (node (lf 12953460881) (lf 109955995041832) (lf 12953460881) (lf 12953460881)) (node (lf 52232641372183) (lf 136351656640566) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114783975) (lf 1103500666028621846) (lf 17114783975) (lf 17114783975))) (node (node (lf 121506840682645) (lf 12214951990) (lf 891820490707484740) (lf 121506840682645)) (node (lf 69823350956079) (lf 139646433148968) (lf 69823350956079) (lf 69823350956079)) (node (lf 1826911) (lf 1026940568519524410) (lf 1826911) (lf 1826911)) (node (lf 3178773) (lf 5903624713299868942348) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597603) (lf 3506497) (lf 6272613642368306118676) (lf 1597603)) (node (lf 29140078370853) (lf 864776894657396764) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217785703672605851654) (lf 9150593961442522431532) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1099004218327990436) (lf 119860995244116) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1695903) (lf 3309929) (lf 828753601236353050) (lf 1695903)) (node (lf 103915728511147) (lf 8412616103305648078876) (lf 103915728511147) (lf 103915728511147)) (node (lf 12396644407632502259728) (lf 125351037157428) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1949904) (lf 9150593986731289870426) (lf 1949904) (lf 1949904))) (node (node (lf 1237141) (lf 327691) (lf 882795693897973796) (lf 1237141)) (node (lf 1387172460461703188) (lf 1035927976698888232) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 12691900407449987498056) (lf 9150566945342316298294) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1007707) (lf 1103490771363348516) (lf 1007707) (lf 1007707))) (node (node (lf 2080595991) (lf 116553870163979) (lf 882809987549134910) (lf 2080595991)) (node (lf 1144019871287656606) (lf 819749693805723692) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 140202699612367) (lf 9371846814931498893376) (lf 140202699612367) (lf 140202699612367)) (node (lf 3375389) (lf 5903651734897633214476) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074183301) (lf 3162443) (lf 855765300040679444) (lf 11074183301)) (node (lf 56627600613411) (lf 8486276978811053899804) (lf 56627600613411) (lf 56627600613411)) (node (lf 57730333745223) (lf 1035927976698888244) (lf 57730333745223) (lf 57730333745223)) (node (lf 135805726941351) (lf 139652607492186) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1712273) (lf 3449251) (lf 855768598575562778) (lf 1712273)) (node (lf 4228259887) (lf 9371900838335818137628) (lf 4228259887) (lf 4228259887)) (node (lf 6107619411) (lf 1144050653250650164) (lf 6107619411) (lf 6107619411)) (node (lf 2023669) (lf 1103464381473275916) (lf 2023669) (lf 2023669))) (node (node (lf 50031738724379) (lf 819749693805658123) (lf 855775195645329446) (lf 50031738724379)) (node (lf 105015642841255) (lf 1008911876090232872) (lf 105015642841255) (lf 105015642841255)) (node (lf 104576584825608357357961290) (lf 1008911876090232890) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 14093884496544365527102) (lf 1103500667370799146) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 8191210140627843104918) (lf 13422911560) (lf 7969930296323065118788) (lf 8191210140627843104918)) (node (lf 106115557105825) (lf 7822239236948668891180) (lf 106115557105825) (lf 106115557105825)) (node (lf 53332287299617) (lf 1008911876090413120) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260711) (lf 7010483400919983849484) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1269899) (lf 3359063) (lf 8191102048734865047574) (lf 1269899)) (node (lf 57727649128487) (lf 819740897981153308) (lf 57727649128487) (lf 57727649128487)) (node (lf 14564270277) (lf 954868679756480564) (lf 14564270277) (lf 14564270277)) (node (lf 57731139051561) (lf 1144030862041071700) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 12013756563) (lf 3441023) (lf 7674701306558673305632) (lf 12013756563)) (node (lf 16040452263) (lf 9372062967922403770396) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726246480931749908) (lf 8265006136212335362102) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2007269) (lf 1103478675661520916) (lf 2007269) (lf 2007269))) (node (node (lf 18143888187405) (lf 109955995041803) (lf 936849889374634032) (lf 18143888187405)) (node (lf 34638576050203) (lf 15301640232) (lf 34638576050203) (lf 34638576050203)) (node (lf 990912328639266970) (lf 15435874362) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3449251) (lf 134703328591940) (lf 3449251) (lf 3449251))) (node (node (lf 123708011454623) (lf 17046683655) (lf 123708011454623) (lf 123708011454623)) (node (lf 13624729795) (lf 8486367059599694495788) (lf 13624729795) (lf 13624729795)) (node (lf 1013430876934635680) (lf 13422477384) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3506477) (lf 7453250294686092181516) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 548883) (lf 3391803) (lf 972854492306014220) (lf 548883)) (node (lf 12013838499) (lf 1144037459110920203) (lf 12013838499) (lf 12013838499)) (node (lf 125908377182341) (lf 8412670155297269645356) (lf 125908377182341) (lf 125908377182341)) (node (lf 59930430971973) (lf 8486484168583169130568) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 647179) (lf 3539297) (lf 828750302701420570) (lf 647179)) (node (lf 59926403964965) (lf 1144000075715264540) (lf 59926403964965) (lf 59926403964965)) (node (lf 14027448523) (lf 15435874356) (lf 14027448523) (lf 14027448523)) (node (lf 2089199) (lf 1026943867054456918) (lf 2089199) (lf 2089199))) (node (node (lf 1237015) (lf 1026906483658555399) (lf 7010555471708161441828) (lf 1237015)) (node (lf 3959857203) (lf 123151745187880) (lf 3959857203) (lf 3959857203)) (node (lf 53332287348821) (lf 8265096208204882935862) (lf 53332287348821) (lf 53332287348821)) (node (lf 2039929) (lf 134702523695130) (lf 2039929) (lf 2039929))) (node (node (lf 121506572181645) (lf 981884780365135883) (lf 972886383511928902) (lf 121506572181645)) (node (lf 69823216672815) (lf 1117012562409111592) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332690001999) (lf 1035951066443415610) (lf 53332690001999) (lf 53332690001999)) (node (lf 3326229) (lf 6493920523659648335884) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2483134469) (lf 3195205) (lf 7305631310497920057364) (lf 2483134469)) (node (lf 55528894341157) (lf 85767678656540) (lf 55528894341157) (lf 55528894341157)) (node (lf 127007486189767) (lf 9371972904725949218860) (lf 127007486189767) (lf 127007486189767)) (node (lf 57731273482279) (lf 136353669906516) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 2214731789) (lf 3285391) (lf 7305676349792728727578) (lf 2214731789)) (node (lf 103915728511141) (lf 10469687324) (lf 103915728511141) (lf 103915728511141)) (node (lf 1513262256791027728) (lf 1008926169741606964) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 1704112) (lf 9371972930014716657754) (lf 1704112) (lf 1704112))) (node (node (lf 1515671) (lf 9328836648) (lf 828759099599880230) (lf 1515671)) (node (lf 34638307581975) (lf 475176) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101272277) (lf 9150593966940080570422) (lf 15101272277) (lf 15101272277)) (node (lf 958573) (lf 134701181108260) (lf 958573) (lf 958573))) (node (node (lf 6375596055) (lf 125351036928007) (lf 8781541996272953114686) (lf 6375596055)) (node (lf 1581121) (lf 11543150636) (lf 1581121) (lf 1581121)) (node (lf 1144037465621479582) (lf 123158187999296) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3490077) (lf 6493947545257412608012) (lf 3490077) (lf 3490077)))) (node (node (node (lf 319495) (lf 3178833) (lf 1071938082557460500) (lf 319495)) (node (lf 88858040197222780681601030) (lf 85765799706652) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57730333810761) (lf 109955995090996) (lf 57730333810761) (lf 57730333810761)) (node (lf 1071983720075411622) (lf 139653010145376) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1204243) (lf 3187075) (lf 6272631663363885400096) (lf 1204243)) (node (lf 7449468971) (lf 1116978477548617756) (lf 7449468971) (lf 7449468971)) (node (lf 14698586323) (lf 954863182198292534) (lf 14698586323) (lf 14698586323)) (node (lf 2023651) (lf 1103473177566429196) (lf 2023651) (lf 2023651))) (node (node (lf 87421711769747) (lf 11543863340) (lf 7969885243834116915238) (lf 87421711769747)) (node (lf 135801968320663) (lf 1144019866924613672) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584825607806998102042) (lf 1144019866924613690) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 140204243140798) (lf 134703329247300) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 35736342732817) (lf 704523) (lf 7969930297422576746566) (lf 35736342732817)) (node (lf 869299194305052832) (lf 864785690750566444) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 12986944727638820388896) (lf 8412697187890150195264) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3457321) (lf 6272631652368769122316) (lf 3457321) (lf 3457321)))) (node (node (node (lf 15944059559941) (lf 3227993) (lf 855785094336987158) (lf 15944059559941)) (node (lf 1333122667527872550) (lf 819740899860201500) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 1486230763019452426) (lf 1035933474257109044) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 16040878283) (lf 9150566961834990714964) (lf 16040878283) (lf 16040878283))) (node (node (lf 29139004465171) (lf 85771235426332) (lf 7305793446681575456800) (lf 29139004465171)) (node (lf 35737416605737) (lf 900814488306286632) (lf 35737416605737) (lf 35737416605737)) (node (lf 9003002018649834406036) (lf 9371810780636921724982) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8121147495) (lf 1103496267847827476) (lf 8121147495) (lf 8121147495))) (node (node (lf 10478164982626875817996) (lf 116553870114827) (lf 8781505959779352690736) (lf 10478164982626875817996)) (node (lf 11585104749883086422042) (lf 116554004594728) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6241869909) (lf 981901273039798330) (lf 6241869909) (lf 6241869909)) (node (lf 3178765) (lf 108859503738950) (lf 3178765) (lf 3178765))) (node (node (lf 106113677893777) (lf 981901273039798283) (lf 106113677893777) (lf 106113677893777)) (node (lf 15235375299) (lf 7822320301741961707564) (lf 15235375299) (lf 15235375299)) (node (lf 6778806307) (lf 126457259802696) (lf 6778806307) (lf 6778806307)) (node (lf 3244337) (lf 828759097855049740) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204357) (lf 3522875) (lf 6272586620770541846548) (lf 1204357)) (node (lf 15235080355) (lf 1117018061242564708) (lf 15235080355) (lf 15235080355)) (node (lf 8412670170696942895236) (lf 1008900880974135340) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 107598678076773038304280644) (lf 9371954905720602493000) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1187979) (lf 3457381) (lf 7969714100451206758426) (lf 1187979)) (node (lf 59926672416781) (lf 864776896133988380) (lf 59926672416781) (lf 59926672416781)) (node (lf 13893198023) (lf 981901273039798324) (lf 13893198023) (lf 13893198023)) (node (lf 16040911055) (lf 1035953265466703958) (lf 16040911055) (lf 16040911055))) (node (node (lf 10256777031044682629126) (lf 1144000076588236828) (lf 891813892295540772) (lf 10256777031044682629126)) (node (lf 3691405331) (lf 100059450884136) (lf 3691405331) (lf 3691405331)) (node (lf 66526963769431) (lf 9371900852629469298742) (lf 66526963769431) (lf 66526963769431)) (node (lf 1693419988130267224) (lf 1103496268653133856) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 8117414157133615939724) (lf 1026920777309929483) (lf 111063023288394) (lf 8117414157133615939724)) (node (lf 106115691372703) (lf 1117015860944044072) (lf 106115691372703) (lf 106115691372703)) (node (lf 105784551419033653416149022) (lf 1144039658134208570) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277079) (lf 7305577262904345001996) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630814725) (lf 3162439) (lf 738671709728833556) (lf 4630814725)) (node (lf 125905692565637) (lf 1035913683047612444) (lf 125905692565637) (lf 125905692565637)) (node (lf 126457663258823) (lf 864791188308672564) (lf 126457663258823) (lf 126457663258823)) (node (lf 61029808365607) (lf 15301640278) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 5436088337) (lf 3359091) (lf 8191120065332397817882) (lf 5436088337)) (node (lf 846773498580123812) (lf 126454307012636) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 15101206729) (lf 1144034160575987764) (lf 15101206729) (lf 15101206729)) (node (lf 974899) (lf 9150612004428334268512) (lf 974899) (lf 974899))) (node (node (lf 1777813) (lf 125351036780555) (lf 909828290939273254) (lf 1777813)) (node (lf 11437512780695877238806) (lf 125351036928040) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136904298930377) (lf 9150620988537844842550) (lf 136904298930377) (lf 136904298930377)) (node (lf 2007229) (lf 101166210834470) (lf 2007229) (lf 2007229))) (node (node (lf 12819112095) (lf 12885426183) (lf 8191327250706466537534) (lf 12819112095)) (node (lf 1441187619047604256) (lf 1026915279751774252) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1843297) (lf 139650862661696) (lf 1843297) (lf 1843297)) (node (lf 3244321) (lf 7305604284502109274124) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1646737) (lf 3293521) (lf 720658410730946582) (lf 1646737)) (node (lf 127005875298467) (lf 954848888547082268) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912455614661) (lf 119852807700532) (lf 114912455614661) (lf 114912455614661)) (node (lf 66527500755045) (lf 136354877866086) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1812127763) (lf 3416479) (lf 7305649331493499338784) (lf 1812127763)) (node (lf 11879702699) (lf 9150566931048665137180) (lf 11879702699) (lf 11879702699)) (node (lf 14698569875) (lf 1026920777309962294) (lf 14698569875) (lf 14698569875)) (node (lf 1859763) (lf 1103500665357533196) (lf 1859763) (lf 1859763))) (node (node (lf 8043492070650799079562) (lf 981879282806915083) (lf 972868785957175334) (lf 8043492070650799079562)) (node (lf 9076626847213796245654) (lf 1026930672914726952) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 121510733373595) (lf 1008916274136809530) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195139) (lf 134704671424600) (lf 3195139) (lf 3195139))) (node (node (lf 10625756950164884652048) (lf 14630871130) (lf 8781650087062056714310) (lf 10625756950164884652048)) (node (lf 4765294659) (lf 981879282807029804) (lf 4765294659) (lf 4765294659)) (node (lf 123710025179297) (lf 8486511185782886891584) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244331) (lf 738667311682322444) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9887652997285959254020) (lf 3391835) (lf 101165136936982) (lf 9887652997285959254020)) (node (lf 90067113590792198824411146) (lf 8486322014807327686684) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 981897982089117834) (lf 109956934729780) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15973761226) (lf 9150593983432754987092) (lf 15973761226) (lf 15973761226))) (node (node (lf 46732801122309) (lf 819740897712504843) (lf 891800694129475616) (lf 46732801122309)) (node (lf 11215908654132681342992) (lf 981879282806915112) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48934106587207) (lf 8265042165009354391606) (lf 48934106587207) (lf 48934106587207)) (node (lf 8523800663) (lf 1103512760522489876) (lf 8523800663) (lf 8523800663))) (node (node (lf 88521223397517) (lf 125351036878855) (lf 891809490222497840) (lf 88521223397517)) (node (lf 12684992669) (lf 1035944469373550632) (lf 12684992669) (lf 12684992669)) (node (lf 6241820701) (lf 1117009263874179130) (lf 6241820701) (lf 6241820701)) (node (lf 3293453) (lf 1103503968455868496) (lf 3293453) (lf 3293453))) (node (node (lf 15100813457) (lf 119856096297046) (lf 15100813457) (lf 15100813457)) (node (lf 55531042054213) (lf 8486403088396713525292) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876195) (lf 8265096218100487585864) (lf 1876195) (lf 1876195)) (node (lf 3375413) (lf 936849886958714892) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 155653) (lf 3522869) (lf 7969876222341210996748) (lf 155653)) (node (lf 2617548835) (lf 1008926172627337306) (lf 2617548835) (lf 2617548835)) (node (lf 11953940565910847266820) (lf 125355869110316) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 15504007331) (lf 981894675970048072) (lf 15504007331) (lf 15504007331))) (node (node (lf 774698310208405636) (lf 3277151) (lf 882787997316579350) (lf 774698310208405636)) (node (lf 11611234467) (lf 954848888547131420) (lf 11611234467) (lf 11611234467)) (node (lf 7449747535) (lf 1117002666804314164) (lf 7449747535) (lf 7449747535)) (node (lf 1957999) (lf 9371981933915436531796) (lf 1957999) (lf 1957999))) (node (node (lf 14295408787) (lf 10470121500) (lf 828753601907441700) (lf 14295408787)) (node (lf 106114751766673) (lf 1144008871808172072) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232641470535) (lf 123157516910646) (lf 52232641470535) (lf 52232641470535)) (node (lf 17114800375) (lf 1103489670912180246) (lf 17114800375) (lf 17114800375))) (node (node (lf 121506572230797) (lf 100059450884107) (lf 972881985465417790) (lf 121506572230797)) (node (lf 35738356244511) (lf 125351037157416) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101304989) (lf 136347495612474) (lf 15101304989) (lf 15101304989)) (node (lf 3260687) (lf 134706147213416) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597579) (lf 3408193) (lf 7969687075554907602964) (lf 1597579)) (node (lf 29139809902627) (lf 85765396955164) (lf 29139809902627) (lf 29139809902627)) (node (lf 56630687883331) (lf 8486484153190006341676) (lf 56630687883331) (lf 56630687883331)) (node (lf 125909316706469) (lf 9371981927318366765128) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1433739) (lf 3424615) (lf 7969732114849716273178) (lf 1433739)) (node (lf 11068532857727317475340) (lf 7822320292945868685340) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16040845519) (lf 1144030862041055284) (lf 16040845519) (lf 16040845519)) (node (lf 17114718415) (lf 1144050653250650198) (lf 17114718415) (lf 17114718415))) (node (node (lf 12282224791) (lf 3892641803) (lf 7969849213937586257956) (lf 12282224791)) (node (lf 100067571941522) (lf 981884780365135912) (lf 100067571941522) (lf 100067571941522)) (node (lf 66526963769417) (lf 8265123229802647207990) (lf 66526963769417) (lf 66526963769417)) (node (lf 1121531563521802424) (lf 134702523777060) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 2214846487) (lf 475143) (lf 130854232637544) (lf 2214846487)) (node (lf 140200551833759) (lf 1117019159478976552) (lf 140200551833759) (lf 140200551833759)) (node (lf 123710025195679) (lf 8043681241621995257920) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244315) (lf 666609717644263436) (lf 3244315) (lf 3244315)))) (node (node (node (lf 10000375941) (lf 3342663) (lf 101165002719252) (lf 10000375941)) (node (lf 1026915284114751620) (lf 7379472334386467536924) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259987013) (lf 981884780365135924) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407143526599) (lf 125358956118106) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14026940557) (lf 3375481) (lf 999900282681540634) (lf 14026940557)) (node (lf 1433647) (lf 8412670146501176623132) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 1117018059967332404) (lf 1728595) (lf 1728595)) (node (lf 811059) (lf 9150621013826612281444) (lf 811059) (lf 811059))) (node (node (lf 1777849) (lf 136348770959400) (lf 1071957877524906022) (lf 1777849)) (node (lf 135802505339063) (lf 12885426216) (lf 135802505339063) (lf 135802505339063)) (node (lf 1794139) (lf 954868679756480570) (lf 1794139) (lf 1794139)) (node (lf 14093884496544902529118) (lf 134701315325990) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12819095703) (lf 1008911876090232843) (lf 7969885260326791331908) (lf 12819095703)) (node (lf 106115691389089) (lf 7084369473998944649260) (lf 106115691389089) (lf 106115691389089)) (node (lf 53332689952801) (lf 9150539929242110165056) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309861) (lf 6051252709085342334988) (lf 3309861) (lf 3309861)))) (node (node (node (lf 352267) (lf 3473749) (lf 7010510428015306260502) (lf 352267)) (node (lf 1035927981531652258) (lf 1035913683047710748) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14564270279) (lf 139646432919604) (lf 14564270279) (lf 14564270279)) (node (lf 57731273269289) (lf 1026937269984608340) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 10403111059) (lf 3359103) (lf 7010555469509138186272) (lf 10403111059)) (node (lf 12819226795) (lf 9150611967044938924060) (lf 12819226795) (lf 12819226795)) (node (lf 51132995510293) (lf 7822284278442500816950) (lf 51132995510293) (lf 51132995510293)) (node (lf 958549) (lf 1103469879568367636) (lf 958549) (lf 958549))) (node (node (lf 18143888236565) (lf 100059182432267) (lf 972878685991010346) (lf 18143888236565)) (node (lf 16711622839) (lf 704552) (lf 16711622839) (lf 16711622839)) (node (lf 999920078253867210) (lf 14630469690) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3318163) (lf 1103490773510832196) (lf 3318163) (lf 3318163))) (node (node (lf 123705863954589) (lf 15436177510) (lf 1071978764487688286) (lf 123705863954589)) (node (lf 13624713411) (lf 105564659515436) (lf 13624713411) (lf 13624713411)) (node (lf 1013431976714764448) (lf 9371981922920320254016) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3391789) (lf 828755799320117260) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 286731) (lf 3473719) (lf 891789699013197836) (lf 286731)) (node (lf 87650737709102135901454371) (lf 1026943867054456839) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 125908377215173) (lf 954857684774584364) (lf 125908377215173) (lf 125908377215173)) (node (lf 59930162520133) (lf 1117002666804428872) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 647185) (lf 3440993) (lf 999881587628425238) (lf 647185)) (node (lf 26941055131661) (lf 1026906483658801180) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 14630469684) (lf 6375989319) (lf 6375989319)) (node (lf 13503584176538181550126) (lf 1035947767908483158) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14295408773) (lf 981870486713761799) (lf 7010528450110397169700) (lf 14295408773)) (node (lf 864788446912544912) (lf 426024) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 103367511432038939215151174) (lf 139650191573046) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114783927) (lf 1103503964563554326) (lf 17114783927) (lf 17114783927))) (node (node (lf 103914654638221) (lf 954863182198259723) (lf 936856486981271620) (lf 103914654638221)) (node (lf 69823350956063) (lf 1008926169741606952) (lf 69823350956063) (lf 69823350956063)) (node (lf 53332690034775) (lf 1035947767908483130) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195157) (lf 6051198665889813790732) (lf 3195157) (lf 3195157)))) (node (node (node (lf 873787397950750852) (lf 3522881) (lf 828750302298767380) (lf 873787397950750852)) (node (lf 55528357437477) (lf 900805692213231644) (lf 55528357437477) (lf 55528357437477)) (node (lf 98531217821732469624815622) (lf 9371954890327439704108) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 134155788124324) (lf 123159530176596) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 1695919) (lf 3342697) (lf 6494019610548032061466) (lf 1695919)) (node (lf 97318390292621) (lf 9150485866255372320796) (lf 97318390292621) (lf 97318390292621)) (node (lf 1513254010252492816) (lf 126450683002932) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1949872) (lf 9371954915616207143002) (lf 1949872) (lf 1949872))) (node (node (lf 12416376981) (lf 1138728) (lf 891802893152731172) (lf 12416376981)) (node (lf 11363716796102272647188) (lf 1144014369366392872) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12691900407449987481672) (lf 9371927874227233570870) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 1007675) (lf 1103496268921569316) (lf 1007675) (lf 1007675))) (node (node (lf 4228112411) (lf 5771837451) (lf 7969885257028256448574) (lf 4228112411)) (node (lf 1144019871287591070) (lf 94561892728876) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 140202699612319) (lf 116561118134336) (lf 140202699612319) (lf 140202699612319)) (node (lf 3391773) (lf 6051225687487578062860) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221666949) (lf 3195211) (lf 882786897804951572) (lf 13221666949)) (node (lf 56628540153895) (lf 9150359765465805717532) (lf 56628540153895) (lf 56628540153895)) (node (lf 48933703852101) (lf 1116992771199516724) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407143297191) (lf 125359358771296) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11879587985) (lf 3473785) (lf 882790196339834906) (lf 11879587985)) (node (lf 7449485359) (lf 981870486714236956) (lf 7449485359) (lf 7449485359)) (node (lf 5839151171) (lf 864791188308705334) (lf 5839151171) (lf 5839151171)) (node (lf 2007267) (lf 1103466580496564236) (lf 2007267) (lf 2007267))) (node (node (lf 85231410240267290920763402) (lf 94561892663307) (lf 8781505954281794551846) (lf 85231410240267290920763402)) (node (lf 105015642742935) (lf 1026926274868150312) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584825608357357961242) (lf 1026926274868150330) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140203773386943) (lf 134701583761450) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1318945) (lf 1144024264971190283) (lf 936856481612562500) (lf 1318945)) (node (lf 106115288670369) (lf 8412535047308448284716) (lf 106115288670369) (lf 106115288670369)) (node (lf 12986944728738600517712) (lf 1026926274868330560) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3309863) (lf 7231844329804901122060) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1400971) (lf 3424599) (lf 7010555464011580047382) (lf 1400971)) (node (lf 57727649128485) (lf 7084369465202851627036) (lf 57727649128485) (lf 57727649128485)) (node (lf 14564335817) (lf 105558888153140) (lf 14564335817) (lf 14564335817)) (node (lf 66527500509225) (lf 8265123246295321624660) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 14161240211) (lf 3506559) (lf 7969849211738563002400) (lf 14161240211)) (node (lf 16040583343) (lf 819749693805658152) (lf 16040583343) (lf 16040583343)) (node (lf 102762974726248130400518164) (lf 8412580088802280210486) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2007253) (lf 134702523645972) (lf 2007253) (lf 2007253))) (node (node (lf 51129505521685) (lf 425991) (lf 101166881767472) (lf 51129505521685)) (node (lf 11585104751532957909034) (lf 15435874344) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 999919527894007962) (lf 16643981370) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3514795) (lf 1103496271203270726) (lf 3514795) (lf 3514795))) (node (node (lf 10805813393) (lf 17046683659) (lf 10805813393) (lf 10805813393)) (node (lf 14161600707) (lf 9150449846254446313516) (lf 14161600707) (lf 14161600707)) (node (lf 1859683) (lf 119860189937736) (lf 1859683) (lf 1859683)) (node (lf 3522861) (lf 7969759128750899150860) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 548899) (lf 3440955) (lf 1071933684510949388) (lf 548899)) (node (lf 15235063971) (lf 1144037459983581280) (lf 15235063971) (lf 15235063971)) (node (lf 1026937276696404162) (lf 8486457131592242069548) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 59930430971941) (lf 9371927884122838220872) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 647199) (lf 3375461) (lf 7010483408616565243930) (lf 647199)) (node (lf 59926403964941) (lf 7379562406379015110684) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027448519) (lf 16643981364) (lf 14027448519) (lf 14027448519)) (node (lf 1958095) (lf 1035951066443415638) (lf 1958095) (lf 1958095))) (node (node (lf 47832446984211) (lf 1026906483658555403) (lf 7969786163542802956324) (lf 47832446984211)) (node (lf 3557187619) (lf 126450682724392) (lf 3557187619) (lf 3557187619)) (node (lf 48934106603593) (lf 8412670160794827784246) (lf 48934106603593) (lf 48934106603593)) (node (lf 13872496543863466164312) (lf 1103472079396962336) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 6936696433977169445004) (lf 981884783653765174) (lf 108864000032838) (lf 6936696433977169445004)) (node (lf 96111964126363120197550110) (lf 1144034160575987752) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 69825498701911) (lf 1117015860944044090) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162391) (lf 828743704692031500) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630618117) (lf 3227973) (lf 7969714097152671875092) (lf 4630618117)) (node (lf 55528894275589) (lf 981870486713860124) (lf 55528894275589) (lf 55528894275589)) (node (lf 113263121064130) (lf 9371981911925203976236) (lf 113263121064130) (lf 113263121064130)) (node (lf 61029942616135) (lf 139652204838996) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 3288473613) (lf 3309935) (lf 7453250302382673575962) (lf 3288473613)) (node (lf 97318390243469) (lf 119857237147676) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085573321) (lf 1026940568519524404) (lf 123709085573321) (lf 123709085573321)) (node (lf 1007735) (lf 9371981937213971415130) (lf 1007735) (lf 1007735))) (node (node (lf 1777815) (lf 119852807553035) (lf 855785095410728998) (lf 1777815)) (node (lf 11437260579116744491030) (lf 116553870164008) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 136903762026697) (lf 9371954895824997842998) (lf 136903762026697) (lf 136903762026697)) (node (lf 893021) (lf 1103512761596231716) (lf 893021) (lf 893021))) (node (node (lf 6375858207) (lf 125351036928011) (lf 909831585313407038) (lf 6375858207)) (node (lf 35738356162593) (lf 954857684640104492) (lf 35738356162593) (lf 35738356162593)) (node (lf 9371954918371161129118) (lf 125357211287616) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3522845) (lf 828747003226963980) (lf 3522845) (lf 3522845)))) (node (node (node (lf 581639) (lf 3211601) (lf 6051225692985136201750) (lf 581639)) (node (lf 88859811084653856798556166) (lf 864776894657495068) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99135754527527676485877828) (lf 475188) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1108012517094375590) (lf 126459138850916) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1543675923) (lf 3219847) (lf 828752502127362080) (lf 1543675923)) (node (lf 4228243495) (lf 8265123215508996046876) (lf 4228243495) (lf 4228243495)) (node (lf 14295916739) (lf 100061329965110) (lf 14295916739) (lf 14295916739)) (node (lf 2023635) (lf 134702523580428) (lf 2023635) (lf 2023635))) (node (node (lf 120407194837147) (lf 954857684640038923) (lf 8191246172719034187814) (lf 120407194837147)) (node (lf 7010591510958326464662) (lf 13422362664) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610379350219) (lf 13422362682) (lf 122610379350219) (lf 122610379350219)) (node (lf 140203706269886) (lf 134703463465030) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 53330676293661) (lf 1138774) (lf 936857581124190278) (lf 53330676293661)) (node (lf 869299194036617376) (lf 900814488306401324) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 123710025212121) (lf 8486484164185122619456) (lf 123710025212121) (lf 123710025212121)) (node (lf 3522857) (lf 6493992581253686394892) (lf 3522857) (lf 3522857)))) (node (node (node (lf 80999653353768227677749252) (lf 3277145) (lf 882806692101259286) (lf 80999653353768227677749252)) (node (lf 1333122667527872548) (lf 8043600157037493141532) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 12175256455500754599946) (lf 1144019866924613684) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040878251) (lf 9371927890719907987540) (lf 16040878251) (lf 16040878251))) (node (node (lf 46732801122323) (lf 774704900767711243) (lf 7969876233336327274528) (lf 46732801122323)) (node (lf 35737416572945) (lf 11543085096) (lf 35737416572945) (lf 35737416572945)) (node (lf 9002984002601856041108) (lf 109963377180726) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8121147479) (lf 1103500665894404116) (lf 8121147479) (lf 8121147479))) (node (node (lf 10478164980977407000588) (lf 5771788299) (lf 7305793455477668479024) (lf 10478164980977407000588)) (node (lf 94905178124557991190806554) (lf 981901273039798312) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6241869853) (lf 1008922871206674490) (lf 6241869853) (lf 6241869853)) (node (lf 3195149) (lf 134703462809670) (lf 3195149) (lf 3195149))) (node (node (lf 123705863938193) (lf 1026937269984591883) (lf 123705863938193) (lf 123705863938193)) (node (lf 8338874188302428700867) (lf 900814489246040108) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6913024067) (lf 136352864600136) (lf 6913024067) (lf 6913024067)) (node (lf 3260721) (lf 7010555458514021908492) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 1335429) (lf 3244351) (lf 828747003763834900) (lf 1335429)) (node (lf 12013887651) (lf 1144039659006836836) (lf 12013887651) (lf 12013887651)) (node (lf 1026937276495052932) (lf 1026915279752052780) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 107598678076773038304280612) (lf 8486529204579442917448) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1302673) (lf 3506533) (lf 6125057707475405668378) (lf 1302673)) (node (lf 59926403915789) (lf 8412580074508629049372) (lf 59926403915789) (lf 59926403915789)) (node (lf 14966972619) (lf 1008922871206674484) (lf 14966972619) (lf 14966972619)) (node (lf 17114718415) (lf 1117018059967332438) (lf 17114718415) (lf 17114718415))) (node (node (lf 10256777044239291965446) (lf 94560953106443) (lf 936849888569327652) (lf 10256777044239291965446)) (node (lf 3959840803) (lf 864791188308672552) (lf 3959840803) (lf 3959840803)) (node (lf 66526426882121) (lf 1008906378532274230) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905775325369) (lf 1103500666699710496) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 8117414155484147122316) (lf 1026920779927552054) (lf 114361558171728) (lf 8117414155484147122316)) (node (lf 140200686117047) (lf 1144037459110920232) (lf 140200686117047) (lf 140200686117047)) (node (lf 105785658228184424395685918) (lf 1144040757645852730) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3293463) (lf 7453151215494289850380) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1155205) (lf 3211591) (lf 828753600833699860) (lf 1155205)) (node (lf 94569074278532) (lf 1116978477548240924) (lf 94569074278532) (lf 94569074278532)) (node (lf 126457663250626) (lf 900819985864507444) (lf 126457663250626) (lf 126457663250626)) (node (lf 61029808136231) (lf 15435874390) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 5436219409) (lf 3391859) (lf 8781415875692177211418) (lf 5436219409)) (node (lf 792728653582860428) (lf 136349911810076) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 123709085524113) (lf 1026943867054456884) (lf 123709085524113) (lf 123709085524113)) (node (lf 1007715) (lf 9371972933313251541088) (lf 1007715) (lf 1007715))) (node (node (lf 14564139157) (lf 125353654517800) (lf 936849888703545382) (lf 14564139157)) (node (lf 11437512784544503480342) (lf 126450682773544) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15101272265) (lf 9371981917422762115126) (lf 15101272265) (lf 15101272265)) (node (lf 1810621) (lf 1103489671985922086) (lf 1810621) (lf 1810621))) (node (node (lf 14966595743) (lf 12885426187) (lf 972881980096708670) (lf 14966595743)) (node (lf 175926222913568) (lf 1035922479140732972) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332690051161) (lf 954868679890862144) (lf 53332690051161) (lf 53332690051161)) (node (lf 3277089) (lf 7453178237092054122508) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13422952580) (lf 3342673) (lf 6272631657866327261206) (lf 13422952580)) (node (lf 100067236438178) (lf 85767678754844) (lf 100067236438178) (lf 100067236438178)) (node (lf 119310502125765) (lf 123151745237044) (lf 119310502125765) (lf 119310502125765)) (node (lf 57731273498697) (lf 139653412798566) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 5570224147) (lf 3441021) (lf 7969732118148251156512) (lf 5570224147)) (node (lf 11879702695) (lf 8412724189696705167388) (lf 11879702695) (lf 11879702695)) (node (lf 1744981) (lf 1035927976698921014) (lf 1744981) (lf 1744981)) (node (lf 1728691) (lf 1103503963892465676) (lf 1728691) (lf 1728691))) (node (node (lf 981871590655615114) (lf 1008900880973791243) (lf 999890383721447462) (lf 981871590655615114)) (node (lf 9076653869361651826838) (lf 1035937872303685672) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245066955) (lf 1026930672914726970) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227907) (lf 134705074077790) (lf 3227907) (lf 3227907))) (node (node (lf 10625756967207516225552) (lf 15033171979) (lf 972888577166475338) (lf 10625756967207516225552)) (node (lf 5033730115) (lf 1008900880973905964) (lf 5033730115) (lf 5033730115)) (node (lf 123710025113761) (lf 9150593972437638709312) (lf 123710025113761) (lf 123710025113761)) (node (lf 3260715) (lf 6272640659568023879692) (lf 3260715) (lf 3260715)))) (node (node (node (lf 95118293082253) (lf 3440987) (lf 7305766419586253045782) (lf 95118293082253)) (node (lf 10994466657705893576714) (lf 9150404801462079504412) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1695823) (lf 981894675969933364) (lf 1695823) (lf 1695823)) (node (lf 15973761194) (lf 9371954912317672259668) (lf 15973761194) (lf 15973761194))) (node (node (lf 10182836931262867980292) (lf 819740903416971292) (lf 936836690403262496) (lf 10182836931262867980292)) (node (lf 11215908654132681310224) (lf 1008900880973791272) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 48934106587159) (lf 9371846809433940754486) (lf 48934106587159) (lf 48934106587159)) (node (lf 8523800631) (lf 1103469879702585366) (lf 8523800631) (lf 8523800631))) (node (node (lf 86322065875085) (lf 125351036878859) (lf 972874283515314224) (lf 86322065875085)) (node (lf 105565801250972) (lf 1117009263874179112) (lf 105565801250972) (lf 105565801250972)) (node (lf 15101305051) (lf 1144030862041055290) (lf 15101305051) (lf 15101305051)) (node (lf 3326221) (lf 134704133898320) (lf 3326221) (lf 3326221))) (node (node (lf 15101075617) (lf 123151745466379) (lf 15101075617) (lf 15101075617)) (node (lf 55531042021381) (lf 116559775957036) (lf 55531042021381) (lf 55531042021381)) (node (lf 15369789635) (lf 8412670170690432434248) (lf 15369789635) (lf 15369789635)) (node (lf 3391797) (lf 101164465848332) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 548869) (lf 3359031) (lf 882782499758440460) (lf 548869)) (node (lf 2885984291) (lf 1117012563684425818) (lf 2885984291) (lf 2885984291)) (node (lf 117111478853827) (lf 126455380754476) (lf 117111478853827) (lf 117111478853827)) (node (lf 1859779) (lf 1008916274136924232) (lf 1859779) (lf 1859779))) (node (node (lf 139275) (lf 3318163) (lf 7969885235038023893014) (lf 139275)) (node (lf 783720904639398026) (lf 85767678803996) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5302214727) (lf 1144024264971190324) (lf 5302214727) (lf 5302214727)) (node (lf 69826438291535) (lf 9372062998708729348180) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 117108525670547) (lf 954848888546885643) (lf 7969741127546529169444) (lf 117108525670547)) (node (lf 12953460909) (lf 100059182432296) (lf 12953460909) (lf 12953460909)) (node (lf 52232641470487) (lf 125356540198966) (lf 52232641470487) (lf 52232641470487)) (node (lf 16712130791) (lf 1103490770423824406) (lf 16712130791) (lf 16712130791))) (node (node (lf 88521223348365) (lf 864791188308672523) (lf 999903583229689918) (lf 88521223348365)) (node (lf 69823350956091) (lf 126450683002920) (lf 69823350956091) (lf 69823350956091)) (node (lf 14832803997) (lf 139646433148986) (lf 14832803997) (lf 14832803997)) (node (lf 3293455) (lf 5534689831825006821388) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335443) (lf 3440961) (lf 6051252713483388846100) (lf 1335443)) (node (lf 55528088969251) (lf 819740897712603164) (lf 55528088969251) (lf 55528088969251)) (node (lf 56630687948871) (lf 8412724198492798189612) (lf 56630687948871) (lf 56630687948871)) (node (lf 134155788370116) (lf 9372062992111659581512) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 1695883) (lf 3457383) (lf 738675008263716890) (lf 1695883)) (node (lf 11068532859376786243596) (lf 8043681221830785957916) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1712209) (lf 119852807929908) (lf 1712209) (lf 1712209)) (node (lf 17114718383) (lf 8412724223781565628506) (lf 17114718383) (lf 17114718383))) (node (node (lf 100066162565266) (lf 9328607272) (lf 855774096133701668) (lf 100066162565266)) (node (lf 29140480991253) (lf 1008906378532012072) (lf 29140480991253) (lf 29140480991253)) (node (lf 12691792317210438565960) (lf 8412697182392592056374) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 136905573990584) (lf 101166076616740) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 4228128799) (lf 475147) (lf 7305793463174249873470) (lf 4228128799)) (node (lf 864796144030826654) (lf 1144040757645852712) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 140202833862863) (lf 8412616123096857378880) (lf 140202833862863) (lf 140202833862863)) (node (lf 3277083) (lf 8781316788803793485836) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11074117765) (lf 3424585) (lf 7231979442191768993812) (lf 11074117765)) (node (lf 125355869642884) (lf 94568469331996) (lf 125355869642884) (lf 125355869642884)) (node (lf 48933703852103) (lf 1008906378532012084) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407143526567) (lf 126458467762266) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1319057) (lf 3408249) (lf 101165405372442) (lf 1319057)) (node (lf 3288719403) (lf 8486457122796149047324) (lf 3288719403) (lf 3288719403)) (node (lf 5839167571) (lf 1144039658134208564) (lf 5839167571) (lf 5839167571)) (node (lf 679987) (lf 9371981942711529554020) (lf 679987) (lf 679987))) (node (node (lf 972878685320429716) (lf 139646432772107) (lf 7305766428382346068006) (lf 972878685320429716)) (node (lf 101717107859607) (lf 105558888153128) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909905947) (lf 105558888153146) (lf 52232909905947) (lf 52232909905947)) (node (lf 14093884496544902529086) (lf 1103512761730449446) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14966579351) (lf 1144019866924613643) (lf 891820485338775620) (lf 14966579351)) (node (lf 106115691323553) (lf 7379517379178834346028) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332555800609) (lf 9371900858127027437632) (lf 53332555800609) (lf 53332555800609)) (node (lf 3211559) (lf 6272613637970259607564) (lf 3211559) (lf 3211559)))) (node (node (node (lf 614411) (lf 3490133) (lf 7305658333195195957270) (lf 614411)) (node (lf 26940786663461) (lf 1116978477548339228) (lf 26940786663461) (lf 26940786663461)) (node (lf 119311039013061) (lf 900825483422728244) (lf 119311039013061) (lf 119311039013061)) (node (lf 66527500738633) (lf 1035944469373567060) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 12013723795) (lf 3383707) (lf 936849888300892192) (lf 12013723795)) (node (lf 16040452267) (lf 9371972895929856196636) (lf 16040452267) (lf 16040452267)) (node (lf 102762974726248130400632900) (lf 864791189785149494) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 958517) (lf 1103472078591655956) (lf 958517) (lf 958517))) (node (node (lf 18143888236557) (lf 3892740107) (lf 101166479114282) (lf 18143888236557)) (node (lf 16711688377) (lf 14630469672) (lf 16711688377) (lf 16711688377)) (node (lf 999920078253867162) (lf 15033172026) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326211) (lf 1103496271069052996) (lf 3326211) (lf 3326211))) (node (node (lf 12953329823) (lf 16643981323) (lf 12953329823) (lf 12953329823)) (node (lf 14161584323) (lf 8043645201829859950636) (lf 14161584323) (lf 14161584323)) (node (lf 1013431976714698912) (lf 9372062987713613070400) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3440941) (lf 7010528436916257636364) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 548875) (lf 3522871) (lf 8781541968785162420236) (lf 548875)) (node (lf 11208532131) (lf 1026943867054456843) (lf 11208532131) (lf 11208532131)) (node (lf 117111478853765) (lf 8043735273822407524396) (lf 117111478853765) (lf 117111478853765)) (node (lf 59930162520101) (lf 1144024264971305032) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 253963) (lf 3490145) (lf 6051252716781923729434) (lf 253963)) (node (lf 59926672416811) (lf 1035913683047759900) (lf 59926672416811) (lf 59926672416811)) (node (lf 7449731143) (lf 15033172020) (lf 7449731143) (lf 7449731143)) (node (lf 13503584176538181550126) (lf 1117012562409111638) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 117108525670533) (lf 981870486713761803) (lf 765702103586127908) (lf 117108525670533)) (node (lf 1466419) (lf 5771788328) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 954863182332723254) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781943) (lf 134700241584150) (lf 16577781943) (lf 16577781943))) (node (node (lf 121506840682637) (lf 954863185889493046) (lf 107764488405060) (lf 121506840682637)) (node (lf 69823216705591) (lf 1026940568519524392) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690034767) (lf 1144034160575987770) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227925) (lf 6124985642184786214924) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1089541) (lf 3547567) (lf 7010483405318030360596) (lf 1089541)) (node (lf 55528894308389) (lf 10469310492) (lf 55528894308389) (lf 55528894308389)) (node (lf 98531217821735768226848774) (lf 8486529189186280128556) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1892455) (lf 125358553464916) (lf 1892455) (lf 1892455))) (node (node (lf 927837191354318986) (lf 3162479) (lf 828755800259641370) (lf 927837191354318986)) (node (lf 103915460059301) (lf 9371846795140289593372) (lf 103915460059301) (lf 103915460059301)) (node (lf 1513262256791076880) (lf 136347495612468) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 15973613744) (lf 8486529214475047567450) (lf 15973613744) (lf 15973613744))) (node (node (lf 1319063) (lf 116553870016523) (lf 972867686445547556) (lf 1319063)) (node (lf 1387172460461588500) (lf 105557411708968) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 123709622493385) (lf 8412724203990356328502) (lf 123709622493385) (lf 123709622493385)) (node (lf 1007725) (lf 1103500666968145956) (lf 1007725) (lf 1007725))) (node (node (lf 6375596059) (lf 119852807700491) (lf 8191246185913173721150) (lf 6375596059)) (node (lf 9371810785588483047582) (lf 864785690750517292) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1144037465621479630) (lf 12885606464) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3440925) (lf 6125012663782550487052) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221798021) (lf 3244363) (lf 891794097059708948) (lf 13221798021)) (node (lf 56628540137507) (lf 9371720694350722990108) (lf 56628540137507) (lf 56628540137507)) (node (lf 57729796874309) (lf 1144014369366392884) (lf 57729796874309) (lf 57729796874309)) (node (lf 1108016365720846534) (lf 126458870415456) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 14027071633) (lf 3506553) (lf 7969885237237047148570) (lf 14027071633)) (node (lf 3154468903) (lf 1008892084881113116) (lf 3154468903) (lf 3154468903)) (node (lf 6107586627) (lf 900819985864540214) (lf 6107586627) (lf 6107586627)) (node (lf 2007251) (lf 1103469879031496716) (lf 2007251) (lf 2007251))) (node (node (lf 85232590831888008332066826) (lf 864785690750451723) (lf 7305793449980110340134) (lf 85232590831888008332066826)) (node (lf 135802505322663) (lf 1035933474257109032) (lf 135802505322663) (lf 135802505322663)) (node (lf 104576584825608357357895706) (lf 1035933474257109050) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140204243271902) (lf 1103500667773452336) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 35736342749213) (lf 14227767307) (lf 972885278631592004) (lf 35736342749213)) (node (lf 869299194305118384) (lf 8486322023603420708908) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 12986944728738600517664) (lf 1035933474257289280) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3326247) (lf 7305631306099873546252) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1663115) (lf 3490135) (lf 7305703369191469744150) (lf 1663115)) (node (lf 10920940892388331929636) (lf 100066027552796) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 972891882211819716) (lf 981890277923356724) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 13282196222757368004680) (lf 8412697198885266473044) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 7748434236364146507923) (lf 3539327) (lf 8191210140623480274976) (lf 7748434236364146507923)) (node (lf 1450033) (lf 94561892663336) (lf 1450033) (lf 1450033)) (node (lf 119311307530437) (lf 8486367065097252634678) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023543) (lf 1103489670777962516) (lf 2023543) (lf 2023543))) (node (node (lf 10477894764999764770828) (lf 425995) (lf 7305766433879904206896) (lf 10477894764999764770828)) (node (lf 11585104751532957909018) (lf 16643981352) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1810525) (lf 17046683706) (lf 1810525) (lf 1810525)) (node (lf 3547567) (lf 1103500669249847366) (lf 3547567) (lf 3547567))) (node (node (lf 12953329821) (lf 116554004594699) (lf 12953329821) (lf 12953329821)) (node (lf 15235342531) (lf 9371810775139363586092) (lf 15235342531) (lf 15235342531)) (node (lf 6913040483) (lf 123158724870216) (lf 6913040483) (lf 6913040483)) (node (lf 3178801) (lf 8191120057635816423436) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473723) (lf 675621314945531924) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 1035953267949748324) (lf 11476983971) (lf 11476983971)) (node (lf 954873085387358340) (lf 9150539918246993887276) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 57731139018789) (lf 8486511190180933402696) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 647215) (lf 3391845) (lf 7231844337501482516506) (lf 647215)) (node (lf 26941055082509) (lf 105563585773596) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966989007) (lf 17046683700) (lf 14966989007) (lf 14966989007)) (node (lf 1958063) (lf 1117015860944044118) (lf 1958063) (lf 1958063))) (node (node (lf 47832447049751) (lf 1116978477548142603) (lf 855785095276511268) (lf 47832447049751)) (node (lf 3557187603) (lf 136347495333928) (lf 3557187603) (lf 3557187603)) (node (lf 66526426882133) (lf 8486457137089800208438) (lf 66526426882133) (lf 66526426882133)) (node (lf 1693419988264583272) (lf 134702523744288) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 8117288054694580748428) (lf 1008906378532012043) (lf 1071965575314260038) (lf 8117288054694580748428)) (node (lf 96114251522628260181950494) (lf 1026943867054456872) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 69825498701903) (lf 1144037459110920250) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211543) (lf 7010429357724455305228) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2483200005) (lf 3260741) (lf 6493992585651732906004) (lf 2483200005)) (node (lf 88255274378863047984037892) (lf 1008892084880736284) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035941177416278210) (lf 9372062976718496792620) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 61029942616103) (lf 14630469718) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 5435957261) (lf 3342703) (lf 7674611231267590848538) (lf 5435957261)) (node (lf 103915728511117) (lf 123155772080156) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027448521) (lf 1035947767908483124) (lf 14027448521) (lf 14027448521)) (node (lf 974947) (lf 9372063002007264231514) (lf 974947) (lf 974947))) (node (node (lf 1319061) (lf 123151745089547) (lf 882806693175001126) (lf 1319061)) (node (lf 11437512784544503578662) (lf 5771837480) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14564368585) (lf 8486529194683838267446) (lf 14564368585) (lf 14564368585)) (node (lf 1711434936395595868) (lf 101166210785318) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 10805829787) (lf 136347495383051) (lf 7969930293024530235454) (lf 10805829787)) (node (lf 175926223028272) (lf 981879282806980652) (lf 175926223028272) (lf 175926223028272)) (node (lf 1144037465621381278) (lf 126456722931776) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3178785) (lf 7010456379322219577356) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1187973) (lf 3244369) (lf 6272586621870053474326) (lf 1187973)) (node (lf 88859811120685952419553286) (lf 900805692213329948) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12101532535098123534404) (lf 116553870164020) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1108016365720617126) (lf 136354743648356) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1812111379) (lf 3375485) (lf 7010501426313609642016) (lf 1812111379)) (node (lf 7449468967) (lf 8412697168098940895260) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 981884780365168694) (lf 14295916691) (lf 14295916691)) (node (lf 2023603) (lf 1103490769752735756) (lf 2023603) (lf 2023603))) (node (node (lf 120407060603027) (lf 94563771711499) (lf 891803992664358950) (lf 120407060603027)) (node (lf 9076653869361651925158) (lf 954873077803057192) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610379350171) (lf 109956934729786) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162371) (lf 134703731900490) (lf 3162371) (lf 3162371))) (node (node (lf 53330676293649) (lf 14630469639) (lf 972886378143219782) (lf 53330676293649)) (node (lf 869298094524989600) (lf 11543199788) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 123710025212113) (lf 9150566950839874437184) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162411) (lf 828752500785184780) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9887580933094851559428) (lf 3342681) (lf 936849887629803542) (lf 9887580933094851559428)) (node (lf 1400875) (lf 8264961085922410414108) (lf 1400875) (lf 1400875)) (node (lf 14698537163) (lf 13422362676) (lf 14698537163) (lf 14698537163)) (node (lf 16040681643) (lf 8412724220483030745172) (lf 16040681643) (lf 16040681643))) (node (node (lf 29139004465157) (lf 85765396856843) (lf 882793494874718240) (lf 29139004465157)) (node (lf 91880723694654925561987088) (lf 954857684640038952) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9003002017000365523092) (lf 900819986804178998) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147447) (lf 1103503964429336596) (lf 8121147447) (lf 8121147447))) (node (node (lf 10478164982626875768844) (lf 119852807651339) (lf 7969885249331675054128) (lf 10478164982626875768844)) (node (lf 12953559213) (lf 1008922871206674472) (lf 12953559213) (lf 12953559213)) (node (lf 6510321749) (lf 1026937269984591930) (lf 6510321749) (lf 6510321749)) (node (lf 3244301) (lf 1103512763877933126) (lf 3244301) (lf 3244301))) (node (node (lf 123708011454621) (lf 1117009263874179083) (lf 123708011454621) (lf 123708011454621)) (node (lf 1613893) (lf 8043681230626878980140) (lf 1613893) (lf 1613893)) (node (lf 6913024035) (lf 139651399532616) (lf 6913024035) (lf 6913024035)) (node (lf 3309873) (lf 855785093665898508) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1597573) (lf 3309887) (lf 7010456383720266088468) (lf 1597573)) (node (lf 15235113123) (lf 1117019160754192486) (lf 15235113123) (lf 15235113123)) (node (lf 1026937276696404100) (lf 1116987273641639980) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 107598678058756990325784612) (lf 9150611991234194735176) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 1433745) (lf 3539301) (lf 6272631660065350516762) (lf 1433745)) (node (lf 11068262641749675245580) (lf 8486367050803601473564) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16040714443) (lf 1026937269984591924) (lf 16040714443) (lf 16040714443)) (node (lf 17114718383) (lf 1144039658134208598) (lf 17114718383) (lf 17114718383))) (node (node (lf 84023517546408279781031942) (lf 3489988619) (lf 999900283352629284) (lf 84023517546408279781031942)) (node (lf 3959840787) (lf 12214255656) (lf 3959840787) (lf 3959840787)) (node (lf 53332287332425) (lf 1026920777310191670) (lf 53332287332425) (lf 53332287332425)) (node (lf 136905708437720) (lf 1103503965234642976) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 8117414157133615890572) (lf 1144014369366392843) (lf 999917876880851032) (lf 8117414157133615890572)) (node (lf 140200686117039) (lf 1035953265466703912) (lf 140200686117039) (lf 140200686117039)) (node (lf 105785658223678075989245982) (lf 1144050653250650170) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3326231) (lf 7674512144379207122956) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1220741) (lf 3227975) (lf 7010510426915794632724) (lf 1220741)) (node (lf 125355869642914) (lf 1144000075715117084) (lf 125355869642914) (lf 125355869642914)) (node (lf 1646665) (lf 12214255668) (lf 1646665) (lf 1646665)) (node (lf 108203214782563847118798918) (lf 16643981398) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1187981) (lf 3424627) (lf 855785094605422618) (lf 1187981)) (node (lf 846773498580123788) (lf 139648446742556) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14027399313) (lf 1035951066443415604) (lf 14027399313) (lf 14027399313)) (node (lf 1007699) (lf 9150621011627589025888) (lf 1007699) (lf 1007699))) (node (node (lf 1515681) (lf 126450682626055) (lf 972878685722574886) (lf 1515681)) (node (lf 101717107957927) (lf 136347495383080) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711950553) (lf 9372062982216054931510) (lf 16711950553) (lf 16711950553)) (node (lf 16376365244) (lf 1103490771497566246) (lf 16376365244) (lf 16376365244))) (node (node (lf 10671579287) (lf 954868679756480523) (lf 999903577860980798) (lf 10671579287)) (node (lf 106115691421881) (lf 1116987273641361452) (lf 106115691421881) (lf 106115691421881)) (node (lf 53332690051105) (lf 8043735284817523802176) (lf 53332690051105) (lf 53332690051105)) (node (lf 3326241) (lf 7674539165976971395084) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1138699) (lf 3375445) (lf 828752501456273430) (lf 1138699)) (node (lf 126455515504802) (lf 981870486713958428) (lf 126455515504802) (lf 126455515504802)) (node (lf 13490512069) (lf 125351036928052) (lf 13490512069) (lf 13490512069)) (node (lf 57731273498665) (lf 139654620758136) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10403094675) (lf 3473789) (lf 738678306798600224) (lf 10403094675)) (node (lf 12819243183) (lf 9150593952646429409308) (lf 12819243183) (lf 12819243183)) (node (lf 51132995624981) (lf 1116992771199549494) (lf 51132995624981) (lf 51132995624981)) (node (lf 1108019663920054450) (lf 134699570495500) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 981870491076804746) (lf 1026915279751708683) (lf 8781650069469870669862) (lf 981870491076804746)) (node (lf 9076653868811560468630) (lf 1117002666804314152) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245066907) (lf 1144024264971190330) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260675) (lf 16443179112) (lf 3260675) (lf 3260675))) (node (node (lf 10625756967207516209168) (lf 15033524320) (lf 972891875701358672) (lf 10625756967207516209168)) (node (lf 5033746499) (lf 1026915279751823404) (lf 5033746499) (lf 5033746499)) (node (lf 123709890961617) (lf 9371954901322555981888) (lf 123709890961617) (lf 123709890961617)) (node (lf 3309867) (lf 828753600296828940) (lf 3309867) (lf 3309867)))) (node (node (node (lf 95118293049477) (lf 3490139) (lf 7969849206241004863510) (lf 95118293049477)) (node (lf 10994520702000933650442) (lf 9371765730346996776988) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5436465227) (lf 1008916274136809524) (lf 5436465227) (lf 5436465227)) (node (lf 15973564586) (lf 8486529211176512684116) (lf 15973564586) (lf 15973564586))) (node (node (lf 10182981046450943836164) (lf 85765799510027) (lf 972865487422292000) (lf 10182981046450943836164)) (node (lf 106114751783085) (lf 1026915279751708712) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232775721031) (lf 116560447045686) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986798679) (lf 1103472078725873686) (lf 7986798679) (lf 7986798679))) (node (node (lf 103914386186389) (lf 125353654517812) (lf 882809992917844030) (lf 103914386186389)) (node (lf 1564735) (lf 1144030862041055272) (lf 1564735) (lf 1564735)) (node (lf 14832853205) (lf 123151745466426) (lf 14832853205) (lf 14832853205)) (node (lf 3162383) (lf 1103503968992739416) (lf 3162383) (lf 3162383))) (node (node (lf 123708011454609) (lf 125353654517846) (lf 123708011454609) (lf 123708011454609)) (node (lf 11953868501719538221060) (lf 11543429164) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15369789603) (lf 8486457146985404858440) (lf 15369789603) (lf 15369789603)) (node (lf 3424565) (lf 7453340366678639755276) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 155655) (lf 3408183) (lf 7453376395475658784780) (lf 155655)) (node (lf 2886000675) (lf 1144034160575987723) (lf 2886000675) (lf 2886000675)) (node (lf 125907571876035) (lf 136350985551916) (lf 125907571876035) (lf 125907571876035)) (node (lf 1859747) (lf 1026930672914841672) (lf 1859747) (lf 1859747))) (node (node (lf 253969) (lf 3342687) (lf 891795196571336726) (lf 253969)) (node (lf 1417261) (lf 981870486714007580) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 14227767348) (lf 6375989323) (lf 6375989323)) (node (lf 69826438291503) (lf 1008926169741606998) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10537312389) (lf 954848892238331932) (lf 6494019616045590200356) (lf 10537312389)) (node (lf 11879686289) (lf 105557411659816) (lf 11879686289) (lf 11879686289)) (node (lf 47834326425623) (lf 126456051843126) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130743) (lf 1103496267982045206) (lf 16712130743) (lf 16712130743))) (node (node (lf 103914654638229) (lf 12214255627) (lf 104465953521726) (lf 103914654638229)) (node (lf 69823350956087) (lf 136347495612456) (lf 69823350956087) (lf 69823350956087)) (node (lf 1008927827197329564) (lf 1008926169741606970) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3326223) (lf 5682263784414951669772) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597587) (lf 3473729) (lf 6125039689778361270292) (lf 1597587)) (node (lf 55528894275619) (lf 85765799608348) (lf 55528894275619) (lf 55528894275619)) (node (lf 98530627489893313900199942) (lf 8486511174787770613804) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 134155788370084) (lf 14227783764) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 1433759) (lf 3228009) (lf 6272640667264605274138) (lf 1433759)) (node (lf 97318390292645) (lf 8265042150715703230492) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750412361) (lf 123151745466420) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040730801) (lf 8486511200076538052698) (lf 16040730801) (lf 16040730801))) (node (node (lf 10805764245) (lf 105557411561483) (lf 8781505953182282924068) (lf 10805764245)) (node (lf 1387172460461703204) (lf 1026920777309929512) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 12691900403601495457864) (lf 8486484158687564480566) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 1040507) (lf 1103489671851704356) (lf 1040507) (lf 1040507))) (node (node (lf 6375612447) (lf 1138746) (lf 7969876249829001691198) (lf 6375612447)) (node (lf 1144019871287656622) (lf 1144050653250650152) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 140202833862815) (lf 8486403099391829803072) (lf 140202833862815) (lf 140202833862815)) (node (lf 3293467) (lf 5682272791614206427148) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13221601413) (lf 3457353) (lf 7305766418486741418004) (lf 13221601413)) (node (lf 1368103) (lf 8412490002516081475612) (lf 1368103) (lf 1368103)) (node (lf 57729796874311) (lf 1026920777309929524) (lf 57729796874311) (lf 57729796874311)) (node (lf 135805726941383) (lf 136354072559706) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1450129) (lf 3424633) (lf 7453340374375221149722) (lf 1450129)) (node (lf 3288719399) (lf 9150539909450900865052) (lf 3288719399) (lf 3288719399)) (node (lf 6107603027) (lf 1144040757645852724) (lf 6107603027) (lf 6107603027)) (node (lf 111830139851395718072385586) (lf 1103463281961631756) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1269787) (lf 94561490010123) (lf 7969849215037097885734) (lf 1269787)) (node (lf 135802102669479) (lf 981890277923356712) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232909840411) (lf 981890277923356730) (lf 52232909840411) (lf 52232909840411)) (node (lf 14093884496544902398014) (lf 134702523826218) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14966841503) (lf 13422362631) (lf 909834883848290372) (lf 14966841503)) (node (lf 106115557171377) (lf 100067101294636) (lf 106115557171377) (lf 106115557171377)) (node (lf 53332555735073) (lf 981890277923536960) (lf 53332555735073) (lf 53332555735073)) (node (lf 3227943) (lf 828750301761896460) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1155211) (lf 3539285) (lf 7969741119849947774998) (lf 1155211)) (node (lf 57727112241189) (lf 1144000075715215388) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027399365) (lf 12885426228) (lf 14027399365) (lf 14027399365)) (node (lf 66527500738601) (lf 1117009263874195540) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 14161207443) (lf 3408255) (lf 101165808025632) (lf 14161207443)) (node (lf 12819226791) (lf 9371981903129110954012) (lf 12819226791) (lf 12819226791)) (node (lf 102762974726248130400632852) (lf 8043645207327418089526) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2040053) (lf 1103473178103300116) (lf 2040053) (lf 2040053))) (node (node (lf 15944730714125) (lf 105557411659787) (lf 855785096081817648) (lf 15944730714125)) (node (lf 136352328261814) (lf 15033172008) (lf 136352328261814) (lf 136352328261814)) (node (lf 999920078253801626) (lf 15301640250) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3350935) (lf 1103500669115629636) (lf 3350935) (lf 3350935))) (node (node (lf 15100813471) (lf 16644137080) (lf 15100813471) (lf 15100813471)) (node (lf 15235326147) (lf 8412580083304722071596) (lf 15235326147) (lf 15235326147)) (node (lf 1013431976446263456) (lf 116561655005256) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3457325) (lf 7305676342096147333132) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 286739) (lf 3359035) (lf 909804097522712588) (lf 286739)) (node (lf 11476967587) (lf 1117015860944044043) (lf 11476967587) (lf 11476967587)) (node (lf 125907571875973) (lf 8265096202707324796972) (lf 125907571875973) (lf 125907571875973)) (node (lf 55531981545509) (lf 8265123239698251857992) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 385035) (lf 3514795) (lf 6272613645666841002010) (lf 385035)) (node (lf 24741897609229) (lf 1116978477548388380) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 15301640244) (lf 7449862223) (lf 7449862223)) (node (lf 1958119) (lf 1144034160575987798) (lf 1958119) (lf 1958119))) (node (node (lf 954848892909928580) (lf 1008892084880637963) (lf 828759099465662500) (lf 954848892909928580)) (node (lf 3691421747) (lf 119852807651368) (lf 3691421747) (lf 3691421747)) (node (lf 1777753) (lf 8043735279319965663286) (lf 1777753) (lf 1777753)) (node (lf 1144050661371723958) (lf 1103469879971020826) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 103914386137229) (lf 100064886964278) (lf 936857586492899398) (lf 103914386137229)) (node (lf 69823216705567) (lf 1035947767908483112) (lf 69823216705567) (lf 69823216705567)) (node (lf 69825498701915) (lf 1026943867054456890) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277077) (lf 6272559594774731063308) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409392645) (lf 3178821) (lf 7231844334202947633172) (lf 1409392645)) (node (lf 29140078338053) (lf 954848888546983964) (lf 29140078338053) (lf 29140078338053)) (node (lf 98531217821735768159698950) (lf 9150611975841031946284) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029942616163) (lf 126458065109076) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 1187857) (lf 3244399) (lf 7010528444612839030810) (lf 1187857)) (node (lf 95119232770189) (lf 116558702215196) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396644407632502259728) (lf 139646433148980) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 15973613744) (lf 9150612001129799385178) (lf 15973613744) (lf 15973613744))) (node (node (lf 12416458903) (lf 5771689995) (lf 828755801064947750) (lf 12416458903)) (node (lf 1499191) (lf 109955995090984) (lf 1499191) (lf 1499191)) (node (lf 136904298930389) (lf 8486511180285328752694) (lf 136904298930389) (lf 136904298930389)) (node (lf 1007709) (lf 1103503965503078436) (lf 1007709) (lf 1007709))) (node (node (lf 4228112407) (lf 123154631229498) (lf 891817186803892286) (lf 4228112407)) (node (lf 1144019320927797406) (lf 900814488306352172) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1008928926708908190) (lf 119859653066816) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3473693) (lf 6272586616372495335436) (lf 3473693) (lf 3473693)))) (node (node (node (lf 188423) (lf 3342667) (lf 972858890352525332) (lf 188423)) (node (lf 56628540203047) (lf 819740897712701468) (lf 56628540203047) (lf 56628540203047)) (node (lf 57730333745221) (lf 105557411708980) (lf 57730333745221) (lf 57730333745221)) (node (lf 1108016365720846502) (lf 136354475212896) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 14027202705) (lf 3539321) (lf 972862188887408666) (lf 14027202705)) (node (lf 4228243499) (lf 1026906483659030556) (lf 4228243499) (lf 4228243499)) (node (lf 6107586579) (lf 12214288438) (lf 6107586579) (lf 6107586579)) (node (lf 2007219) (lf 1103472078054785036) (lf 2007219) (lf 2007219))) (node (node (lf 85232590957989897410068490) (lf 11543085063) (lf 882796793409601574) (lf 85232590957989897410068490)) (node (lf 135802505322647) (lf 1116998268757737512) (lf 135802505322647) (lf 135802505322647)) (node (lf 104576584816600607743361050) (lf 1116998268757737530) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 140204243271870) (lf 134702926594110) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 53330676293663) (lf 14228217940) (lf 999906876395864132) (lf 53330676293663)) (node (lf 869299194305118368) (lf 9371765739143089799212) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 12986944728738332016672) (lf 1144019866924793920) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3408169) (lf 7969714092754625363980) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1155085) (lf 3178841) (lf 8191147084731138834454) (lf 1155085)) (node (lf 1333122667058085924) (lf 7822239228152575868956) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 1663051) (lf 1026926274868150324) (lf 1663051) (lf 1663051)) (node (lf 13282128667113555558440) (lf 8486484175180238897236) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1220629) (lf 85764591550475) (lf 855771897110446112) (lf 1220629)) (node (lf 35737416622121) (lf 864785690750451752) (lf 35737416622121) (lf 35737416622121)) (node (lf 9003002018649834406084) (lf 9150449851752004452406) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523817079) (lf 1103490770289606676) (lf 8523817079) (lf 8523817079))) (node (node (lf 10478164982626875818004) (lf 1138740) (lf 7969849220534656024624) (lf 10478164982626875818004)) (node (lf 11585104751532957843482) (lf 17046683688) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6510321755) (lf 116554004594746) (lf 6510321755) (lf 6510321755)) (node (lf 3383707) (lf 1103503967784779846) (lf 3383707) (lf 3383707))) (node (node (lf 15100813469) (lf 116557561380948) (lf 15100813469) (lf 15100813469)) (node (lf 14161633475) (lf 109962706092076) (lf 14161633475) (lf 14161633475)) (node (lf 6778806339) (lf 125357748158536) (lf 6778806339) (lf 6778806339)) (node (lf 3211569) (lf 765688909446594572) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1138821) (lf 3506491) (lf 6125012668180596998164) (lf 1138821)) (node (lf 12013854883) (lf 1117018059967332363) (lf 12013854883) (lf 12013854883)) (node (lf 1026930679425286276) (lf 9371900847131911159852) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 59930162274341) (lf 9150593976835685220424) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 81605370723245044590002182) (lf 3424613) (lf 7305631313796454940698) (lf 81605370723245044590002182)) (node (lf 59926672416805) (lf 7822284264148849655836) (lf 59926672416805) (lf 59926672416805)) (node (lf 16040730831) (lf 116554004594740) (lf 16040730831) (lf 16040730831)) (node (lf 17114718439) (lf 1144037459110920278) (lf 17114718439) (lf 17114718439))) (node (node (lf 10256632915856606773254) (lf 1144000075715018763) (lf 882806693040783396) (lf 10256632915856606773254)) (node (lf 3959873587) (lf 139646432870440) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348809) (lf 9150539923744552026166) (lf 53332287348809) (lf 53332287348809)) (node (lf 1693419988264583256) (lf 1103490771094913056) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 8117414157133615939732) (lf 1008906381418037302) (lf 972888582535184458) (lf 8117414157133615939732)) (node (lf 106115691372719) (lf 1035951066443415592) (lf 106115691372719) (lf 106115691372719)) (node (lf 69825364451415) (lf 1035953265466703930) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227927) (lf 7231790286609372577804) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630683653) (lf 3342661) (lf 7010501419716539875348) (lf 4630683653)) (node (lf 125905692565667) (lf 1026906483658653724) (lf 125905692565667) (lf 125905692565667)) (node (lf 126457260597442) (lf 100059450884148) (lf 126457260597442) (lf 126457260597442)) (node (lf 57731273252903) (lf 15033172054) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 3288604689) (lf 3482023) (lf 7969759136447480545306) (lf 3288604689)) (node (lf 103915460010125) (lf 125354795368476) (lf 103915460010125) (lf 103915460010125)) (node (lf 15101206735) (lf 1117012562409111604) (lf 15101206735) (lf 15101206735)) (node (lf 974931) (lf 8486529217773582450784) (lf 974931) (lf 974931))) (node (node (lf 1515669) (lf 125351036780551) (lf 891813892429758502) (lf 1515669)) (node (lf 11437512784544503578646) (lf 119852807700520) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16711885013) (lf 9371972910223507357750) (lf 16711885013) (lf 16711885013)) (node (lf 2007261) (lf 134702523793446) (lf 2007261) (lf 2007261))) (node (node (lf 10805829783) (lf 139646432919563) (lf 8191291221909447508030) (lf 10805829783)) (node (lf 175926223028256) (lf 1008900880973856812) (lf 175926223028256) (lf 175926223028256)) (node (lf 1144036915530023070) (lf 136352327729216) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3211553) (lf 7231817308207136849932) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1646725) (lf 3260753) (lf 828747003898052630) (lf 1646725)) (node (lf 88859811120685952352403462) (lf 10469408796) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12101532535098593321030) (lf 5771837492) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 9076870067985174806694) (lf 139653278580836) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5570207763) (lf 3391869) (lf 7231862355198526914592) (lf 5570207763)) (node (lf 7449600047) (lf 8486484144393913319452) (lf 7449600047) (lf 7449600047)) (node (lf 14698569923) (lf 1008906378532044854) (lf 14698569923) (lf 14698569923)) (node (lf 1859795) (lf 1103496267310956556) (lf 1859795) (lf 1859795))) (node (node (lf 711654513434574986) (lf 981879282806915079) (lf 8191327237512327004198) (lf 711654513434574986)) (node (lf 9076653869361651925142) (lf 109956934729768) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733439179) (lf 981894675969933370) (lf 121510733439179) (lf 121510733439179)) (node (lf 3187075) (lf 134704134553680) (lf 3187075) (lf 3187075))) (node (node (lf 10625612834976808796176) (lf 14630469643) (lf 999907975907491910) (lf 10625612834976808796176)) (node (lf 1597507) (lf 954857684640153644) (lf 1597507) (lf 1597507)) (node (lf 123710025179345) (lf 8412724209487914467392) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195179) (lf 7010501415318493364236) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9887652990688889487364) (lf 3359067) (lf 972878684648833046) (lf 9887652990688889487364)) (node (lf 32438747504683) (lf 8412535038512355262492) (lf 32438747504683) (lf 32438747504683)) (node (lf 14698504387) (lf 954873077803057204) (lf 14698504387) (lf 14698504387)) (node (lf 15235375275) (lf 8486511196778003169364) (lf 15235375275) (lf 15235375275))) (node (node (lf 46732801187861) (lf 85771235524636) (lf 7969885240535582031904) (lf 46732801187861)) (node (lf 11215841098488869093392) (lf 94563771711528) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9003002018649834291348) (lf 8043681236124437119030) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8523800679) (lf 134700107366420) (lf 8523800679) (lf 8523800679))) (node (node (lf 88521223397525) (lf 119856096297012) (lf 8191246178216592326704) (lf 88521223397525)) (node (lf 12953559197) (lf 1026937269984591912) (lf 12953559197) (lf 12953559197)) (node (lf 6510321693) (lf 1035944469373550650) (lf 6510321693) (lf 6510321693)) (node (lf 3260685) (lf 1103500669920936016) (lf 3260685) (lf 3260685))) (node (node (lf 12953329809) (lf 1144030862041055243) (lf 12953329809) (lf 12953329809)) (node (lf 55531042021443) (lf 8265042159511796252716) (lf 55531042021443) (lf 55531042021443)) (node (lf 15504023779) (lf 954873077937373256) (lf 15504023779) (lf 15504023779)) (node (lf 3326257) (lf 909828289194442764) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1204363) (lf 3350935) (lf 7231817312605183361044) (lf 1204363)) (node (lf 8338730055520019054755) (lf 1144050654123114616) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1630279) (lf 1144008871808516140) (lf 1630279) (lf 1630279)) (node (lf 107598678076771388835266596) (lf 9371972920119112007752) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1695889) (lf 3359079) (lf 6493992588950267789338) (lf 1695889)) (node (lf 11068532859376786292772) (lf 9371810766343270563868) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14966972615) (lf 1035944469373550644) (lf 14966972615) (lf 14966972615)) (node (lf 17114718439) (lf 1117019159478976598) (lf 17114718439) (lf 17114718439))) (node (node (lf 10671546515) (lf 100059182333963) (lf 101166076461092) (lf 10671546515)) (node (lf 12282388643) (lf 954863182198259752) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769429) (lf 1116992771199778870) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905708437688) (lf 134700912672800) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1302559) (lf 105557411708939) (lf 118759604682840) (lf 1302559)) (node (lf 140200686117023) (lf 1117018059967332392) (lf 140200686117023) (lf 140200686117023)) (node (lf 123710025195727) (lf 109964048269376) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162395) (lf 7969660049559096819724) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1351813) (lf 3260743) (lf 855785094202769428) (lf 1351813)) (node (lf 1026915284114751620) (lf 774704901304713244) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120453701) (lf 954863182198259764) (lf 44535120453701) (lf 44535120453701)) (node (lf 108203214782563847118798886) (lf 17046683734) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10805715085) (lf 3506547) (lf 909828290133966874) (lf 10805715085)) (node (lf 846771849111306380) (lf 954848888681562140) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15101206673) (lf 1117015860944044084) (lf 15101206673) (lf 15101206673)) (node (lf 1007667) (lf 9371981940512506298464) (lf 1007667) (lf 1007667))) (node (node (lf 1777825) (lf 126453166161960) (lf 999900283486847014) (lf 1777825)) (node (lf 105015777091751) (lf 139646432919592) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711885001) (lf 900825483422728250) (lf 16711885001) (lf 16711885001)) (node (lf 2089087) (lf 1103500667102363686) (lf 2089087) (lf 2089087))) (node (node (lf 12819095707) (lf 105558888153099) (lf 1071961172301643838) (lf 12819095707)) (node (lf 106115691421873) (lf 1144008871808237612) (lf 106115691421873) (lf 106115691421873)) (node (lf 53332690018385) (lf 8265096213702441074752) (lf 53332690018385) (lf 53332690018385)) (node (lf 3359011) (lf 7969687071156861091852) (lf 3359011) (lf 3359011)))) (node (node (node (lf 106507) (lf 3391829) (lf 7969732112650693017622) (lf 106507)) (node (lf 126456052375714) (lf 1008892084880834588) (lf 126456052375714) (lf 126456052375714)) (node (lf 119311039013063) (lf 126450682773556) (lf 119311039013063) (lf 119311039013063)) (node (lf 66527500755017) (lf 981901273039814740) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 12013707411) (lf 3506557) (lf 828753601639006240) (lf 12013707411)) (node (lf 16040468655) (lf 9371954881531346681884) (lf 16040468655) (lf 16040468655)) (node (lf 46734814781461) (lf 7379562420672666271798) (lf 46734814781461) (lf 46734814781461)) (node (lf 991349) (lf 1103464382010146836) (lf 991349) (lf 991349))) (node (node (lf 981871590588432522) (lf 1116987273641295883) (lf 828759099868315690) (lf 981871590588432522)) (node (lf 12953526455) (lf 1144024264971190312) (lf 12953526455) (lf 12953526455)) (node (lf 122610245001371) (lf 14227767354) (lf 122610245001371) (lf 122610245001371)) (node (lf 3285391) (lf 134706147819630) (lf 3285391) (lf 3285391))) (node (node (lf 10805829789) (lf 15301959780) (lf 999913473465630800) (lf 10805829789)) (node (lf 5570617411) (lf 1116987273641410604) (lf 5570617411) (lf 5570617411)) (node (lf 123709622460577) (lf 8486529200181396406336) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326251) (lf 7453232280287582666764) (lf 3326251) (lf 3326251)))) (node (node (node (lf 6346382602072256233604) (lf 3539291) (lf 8191210135125922136086) (lf 6346382602072256233604)) (node (lf 96218878664867) (lf 900805692213379100) (lf 96218878664867) (lf 96218878664867)) (node (lf 5436465223) (lf 1026930672914726964) (lf 5436465223) (lf 5436465223)) (node (lf 15168258218) (lf 9150611997831264501844) (lf 15168258218) (lf 15168258218))) (node (node (lf 10182981059645083369476) (lf 864776894657298443) (lf 999887085186564128) (lf 10182981059645083369476)) (node (lf 11879702701) (lf 1035922479140667432) (lf 11879702701) (lf 11879702701)) (node (lf 52232775720983) (lf 12214517814) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986798647) (lf 1103473178237517846) (lf 7986798647) (lf 7986798647))) (node (node (lf 121506572230805) (lf 136347495333899) (lf 891817192172601406) (lf 121506572230805)) (node (lf 35738356244535) (lf 119852807929896) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832853149) (lf 125351037157434) (lf 14832853149) (lf 14832853149)) (node (lf 3211535) (lf 134704670769240) (lf 3211535) (lf 3211535))) (node (node (lf 8265006124671624773776) (lf 139646433148939) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 11953940559313576148996) (lf 119858310889516) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892579) (lf 9150539933640156676168) (lf 1892579) (lf 1892579)) (node (lf 3473717) (lf 855760901994168332) (lf 3473717) (lf 3473717)))))))
set_option maxRecDepth 524288 in
private def p38564 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25a9bac0cf092602b29b9c0cf26e31254056478f91621e3a9b7c1ed07a94db61d981d6a6d7018c9725369a646076a9b3c3dd08e54d9616692aaa6c7033c9ae536190a212ba9afc83b1097234c425535d80d60b64056535b860e02b2963c097258e04629acc2db01594d5e24a85b6a6ab128c2db477d86624b923abc0970eae1df29a9c0c305814d4622f84c08f0f1e1c04b534f86fe075a9a6c5c324214d2e3be8096848b091412948bb91b222ec3635349870a2c629a3c30507a14d161b48392a6870ecc17d53418b8612ba99fd2c90f454aee00a809725761d623eec8850fb920ce4608832a67b083c15e4843903e210a99dc045055e4ce6107823a8eff1dfc04b52bd86d2025c95e814aa423025c25792110ef94cde16f86a8a66b4c4c1dd533381820c2a998c0d9022d09e61b48278a65f15bc264858b0a954cb62c58ebaa6574c1413687d111954c1636f9304a6530bc41dd5327870a0ed2992c8e7102323644085323a5921ee2990c8b10fb54c7e0df82e707554c7642d881f0ef54c6e249931987c210ca98bc7dd110a1de298ac0c105660c2a989c8c710494c4616d825aa61f1c54986c735118a236446b530b8ffe1f4645b87d08ed71dac432530985b64a8a983d23f0b994c163778714a607239c43cc8d910f14c0637a8715066a09a41da52ff85da49ce34186aa901f49cc40748c79192231a3c2c785012d4bf625c85e8a5f721b444788ea90bf236442f52f98dca0c441945279876a49e440747478df2164c3a352f786220c9a97ac1bf075d4bce32c91fca5e30c5c1c6836c91c72394471928ca5df1b7c188836d101e23944618714a5db125c05652eb817a4b4a971c6e506224b8a3e4c0510f061f2404b868504ad1f5e13d809725761f5a3eac8d10fa94ba6103863b04ad4b9e46087c6a5cb013c04b92c702394b8e193926506d94b86472880ea5bf02a41d747ef8dca0c9c94587148107019c04147738fde1dca96ec7d70fdf1fbc17b52db91a61dca954d2a905ed48063638735240222e294bd2970e8d1dbe3b788e324d14abe36392af11254b3e0318051040e4b3c13d87c525b3234c3eb52d783ea0f5296ac051259d4b4e033803b00fd1d9e42180970ece1e1a3c0c781012d20f6460883c8f971f2c4428840a5a31d8c17b52cf840e094a966c3dd0a1210ba17ac07305ea1dcc3f7c8d30fdd4b2e036849101591d7e3af8096a59323043cb52c78f2e23043c0475f8ebe1e0a3fac0970f0a0be43b1c7630fe94b164688792a58722c43d24799845a3a423afc75f0f32045a960c06701014afe0d481168f43234c3d0483991a220e295ec7a12577234c3bf43c5878a0eaa95cc7b503b1056e034815aa56f0ebc16e83d4a56b026c18552b38f3222c43e452b18f6e1e2e469878aa55f239445c52ad8ec61f2a122c7cb012e1d8c3c2423d847a006c122415f80d2057a955c20704a1057e071815ea553025c3f688d10ef94a9e04d809d075d4a9617392a3841a096a950d1f70e254a7e1f08436a53b007494dc02904754836020920ca5331d1494bc8e30ede235646a8734a52b01a40af51f98dde47e21d4c49f0bc10e9e1d480a7074d203634b874e8edb1db44065265a4ca203a10bc21704321b72949c703252314dc947c6e706ca1c8238ec6e70a661c723b5c76b11994a363779268a4ab4954407528b918a1fee46c87fa8ed3231c3b4882507694a2617683b48eaf1d5c943c85109554a1637e84210a154a0e25286aca5031c1c37383630e4149fe0e383ab015616d293ec7070dce0d84390527ba44a00aa93cc76f104149de1078045047d49d637d8746a4e71dbc41083b6a4e30edc19b926f904220164728804a4db14fc928526b83a60eda934c7270e8d1ff63fe83b70ed22092933c8e324cb23943fc52638652489e39a92270ff9498625286a88e2f1b7c38b525f861e092c19a48bd917a1b1a92ec7ad10c32324430487790ee23943d4525b8e061d3a92cc8e510ed495e43b925591ca230a929c0cb06154946373871ca49f07d42f4524d8ed2202419b524b8a162174434c8e510d1492646487fca48f0c2418080aca48b0ddc39e524385c60a12267c4c7099e0ff400a882f11a21d52920c5cb247f231c464888a8c4b1ba4312523d8df60e1c19a523b8dc6144c26284e4a47300640138414a46f083c1568284a41f0fa4907523596c238c43338e2ca467026c04f85aea46307142d7522f86ea1cf2000c0050006000423f84450a02109c08c922d907e48ae4588798a4531cd444b92279192236a912c21104261b72911c4990865488638185aca43f1c74382843aa43b1aa435882df2437128c0565219837616ba391c7050e45485e23e84ac8e4b1b9c39252158dce1c0c3905213818e016a908c8d110a1483e036849908f148262ea873c8b6301b41f192088b5b16c405485aca41b0324233805aa417124c2308434a413124423c52078926118421952058e6a0ed446b88d91045480e1bc873ca403239446a51ff842a0a128fec6df0e2a186c8fdc8c5112b236444a44b3896612ec05651f98e2a1d148fbc8c323eb239447151f381d605628f8c6df0cd6148c38c51ef8dbe1bd438b51ed89a6135401551eb8e560c5c1bf836aa3d308541708262a3cf15bc394858b0992152267cccf919ea148c68d4cf98a32146c67c51e5849609b2389c6df0e25) (ReplayFast.packedGroup 6 0x505e2ff8678a82b160c0ce54138af60564a08c0192581503e0de80e302ad47ce2ae91f2a81b18cc344540b8a76179aa04c07327860762121c6dd244a00ac2fd8242a80f06bc1988116a59f0b3410392cea80b055c0ad80eb0ac5500e0d180d30a02046429388750f3950060238082a71b181c9c653ff8a8616ba321c4950b69037e01380df01c210ec32186470db94ff62c2873ca7f71c2c3a653f987da0fac36e52bd80c60b3c95e43c987921cf29fbc8b110f615229fac4c70a914fce2c581d8a7e3070c05653ef87820c2a9f6c3c70e794fae42d84aea7d3010c04153e78d461d329f2c3c107494ae696292b8a7c717e431253e18d2219f29efc56f0f7d4f7605584c0a7b7071c1d253d980864b029e9c0c1008a4f4a9ebc379057d4f5616e81c726e54f4e1598082a7a3071c90d47c1840a09ec3e08234a79f17fc33f53cd87b2109a9e5c69301594f260268414a723070c9c853c78c5a10d29e2c1d900ea4f0e96d87b6a783094c0098428a77f127c21d521b85d6486a9dec49f08714eee2fc867ea7731e343ba53b787c24ed624f8432a7670c441b544b190b612c2807d2f724ca0daa803d0070c6e403a9d8c49308654ebe19387fb10460ed29d6c5c903b14eae08c93a9a4561d729d3c4930981063e0c7873c8323030c0c892c0a74b00a420b53a38dce1cf2991c5c109fe07649918118a74303f408c92c50f114e7e284811ca73b223c95c539b81761f629ccc4e101f94e5e08c933f02994e2e316843aa6cf0114960534b87b210a29a1c03b25814d0625c86b0a6431d2c2da53178e960bac1d652f1a452187a3ecc2c50fb14bbe43686c6a5d3011406192c0a5c7030c04152dd87c21062967c073262e09ea472c2c511c94b3639a882b076d062e0c5818d0e794a5e1f383e50db949d624184aaa43f20143fc51f9858a0a24472c2050fb34b7413d47c18f821f62470c8d7111a172a17ac0b300620a5417a435b87664c820c2c0cd09810206021818501010d4e1a986d506b51f2e3e5842885eb017c17a424580a2091246fc727252d1f2637a92ee899f0b543e444cd899a133a40dc051103509e6031827891bb12049a048db85924d0a46cc06526cd234e02992e891a3121c96648c98e4e47e2460c6e7243d22fe0d1938a917b0b3496748b78e564b8a45ac72b25e122ce39392748aa31ca42a8454d8e5215322a4c7290a911876370861c8c3f1b8430f414b80c2052a128c05104a101de02f807680f3017c03c427b80c609ea0a6c0610299053e030814e8857014c215442980a610a2039c05f00e511c60328470884f014c213442f80a610ba216c0530859095e028825684a70144129425580a2095208ec04f0239046602781188237013c08d4117809e045a03ac05f00e90cae372832a86531b94194432d8dca0cb2275c6e309d513a637184e889cf1b8c27343278dca0c9a13ec06304f911ce03284728e2b1b7c38a47438e4e1d0a1b5c72b06d5153e394854e8a971ca42a543738e560dca1b8c72b06e10dbe395836e86db1cac1b647198dbe1c62272c6e309c91d1639387448e931c9c3a446218dc2188230cc6e10c31186e370861a9163232445e48a39192228a435c8c910d5211646488449013232440448979192225a456c8d9117d1f8e46c87e28f5723643d5475b91821d6a453c8c1114d21c646088708f8323043e0478d91821e32447c8d126951d56468875490932344456482d91a22122415c82d105520664168818900720b440147eb905a1faa3e9c82d0fa51ece41687b2911b223c446487d911e21f2436c88f10d9219644788648f63223c3d848a5916e2292423c8b7108d226645b88988ecb23943b2420b91ca082a44fc8e5113d207e40f88b49157207c4554887903e221a43ac81f10e9216e40f885a906f207c41b4885910a22ca454c88511511f0e44287c2910722c44414873916221ca3ddc8b10f751d6646987589063234c418473591c21cd246bc8df0e6922fe46b87349173237439a47bf91b61cd2363c8bf0d8d1d9645c86c684171efc10540158eca00523b0c76100291d763ae80148eb71d6c00a47598eb200523aac75500290e4e1b481ab059e0e4a9b2c05126c94afe06c804f257d4e3e0d0938ea5ef1b9497b532f8e524cba3a3c7270e8d490e03592428e471b9c391523780d648da23cc06d08f1189e3748626850b01ac14251ff80d647fa278c6eb09e101fe033807e8c571ba431546298dd218a227bc6eb09ed13ce37584f289df1bac27744f58dd613d238fc6e70e3d1c863738720a3e701a48f9415980d205620abc06902ad0576034815ca72b1c14928522387d2488a9c9c03f24254e4617592eca71f018406a816302954e36302802aa68b1ffc3f3c8b70fcd06561ba82b88327065439d8192a663099417b532183564c8499181d68f2f1f644608797264306ac028833126610be61d982f88103019c05f8080a5571a443a947a5a6421e9240ec88510391f1e169805103564d143e392aa90370b4c0d5836925560e543e3c7c71182206a427c81f109d1e7e468879ea717034c08b47938f2623449b053898c2a3a429c3c02708354e1603481c126e54e0e013801908ce10629c0c5c909514dfe11691fca6fb00a420d537b841a09029bcc09b013e16da74fc6330a022e1474c86671d3d4dde01f805a8f07125435640978f06)) (q (ReplayFast.packedGroup 6 0x1a0c3a2502b8a3e15dc36f950f115a231438b86f3131d40a634786aaa03701b403593baa03340ac80d81651f253ffe2bd90189fa323143fd92f8847f08fc7e84ff39006233c38b4fd1927625427e2c57313b13ed6033801700d6008412082be9f4f019c03582bc942b14b4277499b8c3624fe44c87fe92770dd4033806b060a0af2490c30f065108fe11f89a691e30ddc03380692a350f2e4428784847f0d944f39529221608fc4958021050e005c11d88f10146008412d828700d644041e5910704d244321e5c06900d64274051802104b60f041e58fd091e308a409e81371f8a23da1e1c6df071a23221dec99b071a286a11fd52906ca279c010828700da019c00b806b077a0f049dd867d047e1a3c1e1836911e2248449d8659127d24863308667142923c67ff828f22490f0e1438021002e08fc051825b00ce01a41e189211336199c11590a487870f0c147905321410f0e7d38fad06623ed21dec3bd0e76028c05083c307a253ec1d743c3850e019c00b8021078623c41b48ff3047640a2478c287002e008447843bd827a0ef27f9c28f05123fca80ed22725ed0ef6a94836513ce442c1de4fd1a0b63f4447d4fb1918a3eae3fd92f6877b0ef4a9b48f191e208ec7d543bd80ce01ac03483c721a20ef485588f180ce01a414782891f610ef61de83c711e204dc80e8fc4a1a30ef41e388f1050e005c010823b1f563f4409b901d86d24072478c287002e008411d80a304b6019c03588fb11e223dc1148fab20b60da4814cfd70516444280cc06d00d216842b34fc580d640647e2816502ce40a27e2d01900ce01ac7c781631f893f46033806b1fa20594868553780da01ac39e86cb0cfd546e2c181f50331542e036806b0d02546a885c37700ce01a40f695050326066407781090ada15fc4b792f910022194a8589cf2a6a276282dd10b20b60cc48805535898e139aa99c4e7098e264aa95c06d00d215f4a95553189ce54be194952d9006219a855cfaf052a42aa7d5c06700d601a47d5909d0516427aa95c4d10ad1426e0f68198a0a7426c1989052aa53028400f8124aa4f506415f55259172226430c501980ce01ac0348faf211e05a480c552394120e344c95521857e547e00b80210481547619b95150e29546e9dd89deaa2f1cac45654fb80da01ac9f0501d80ce01a47e4cfc9203940b637a95169f9353ec81681671f9149364088806a1274934474501da03a424aa8cd515066d53f640194fcaa2f0cdc38b95158eda233aa87c06d00d61a04a8755138622498aa88c58f0a95543e9dd899aaa1b1bd418b8329243e0cdaa85c9dd0a3e273aa84c1ed079d541e4c6851f132d541603380690b0607bc0cc5503916223a2a31d4630f7d5406a4684e4a9ff1a4435654fd919e1c5280ed01d02d23ed2a7dc16302ca3e527e7c1671f9d53e6170821504b953de16d94f0a9eb1b943fd88ad05360cb210dc21b043a1b72a79c063058a1e12a78c20d04b953be9718379258153b624283dd085e4d7c23954eb80a2080c3aa43cb81960f2c18554e989120f7431d842ea9cf18ec21654e581b24b1aa71c0c10556020aa70c1bf02ad537e37b8744a9bb032ca6dc1b90159536606581bb0159535e2508438a9ab0b6415394d3841e0a12a68cffb005e410a471c8e3118547ee8fd8714a99f1bd438954cd8dbe4c0e98691ee86774c0c2a5433386661ae419d54cb911a235a9ccc0372731532603582e30159531e06980d91f0d4b1e02792c6a67f06a40a5933f02315316026802aa987180438686dca9830b14102828904f552fe2468633085152f6055809f04ba006c02d54bb837a038c092549989325262a5cc1bf05c60e92a5bc0c1010552d69248824a96752cc1ea543386fa50caa59d3d50bd152c62f6861aa95f131428884e6a95b164c3a394ab8b9a52a644688eaa94f14f42c185e2a94b160439e54a38e0e1c7aa50c0dd02ad527e36b8624a93b1344277549b8a5e5212a4cc3e90869525e361861e883b1b9c90144138826007420e5495809a1072a49c3e30829524692886d10c4d523e1878803064d523643288d6a917072c2f154898b1e521e2b785cca90b15f426884f0a907217c44a861929031b04272547f8b2e1542a3ec4d109e951ee1c2836ea8f3164c28c85cca8ef032c2f081bb243951d61878387066d0f9636b86270c4a01341f28414a8e7204c92492f8a8e316242b2546f8a2a5194273546d8bf219e2a35c1f5079d51a62058624a8cf163c2a6546590ca233438b546390c2139aa30c6ef0e2d517e4628716a8bb043427a545b8bfa17ec01554398aee50e2a2cc4d10ac54d6e17f935aa85b15c4a1641f38d3a1a6c05681f3097e1792a2bc69d0159515698983b683e707cc0f180aca8a70424278545181ee05caa27c5152875513697087a8a89704ec0cb54498e6a1acc38b54478bf2189aa22d30d0e25510e18286aca8830df4a1fc6910e9d50f61888370a8774c3438b543980c2017ca1bc1d302e150d6a18887aa867072c1e75431918e1c5aa17c495097e02b2a16c4c70a9d4bd617192f4a8570144420883d255a1e040058252a8530194244888ea84f006411d542587c2116c219542383ae4f0c0395421808e4b021cac3690729507e0dd80cd26e12346027850911a248b408e541d805e013c058941b117e4b143b8541b82d201caa0cc6e90481) (q (ReplayFast.packedGroup 6 0xfe45a9455d81d6157290dc0bd2435574e05e9342aba313442b252a18dde4a843a155cf87b611ca9fdc039089a18541ff4a3f87564fec1d24a238936157c2d94a219442288c51f822d148d288e114822b14c128865108a370462288aae6c58324050d46328864d06a204926edd5cd1b7e14546ed55cd8a2214646e155cb83da0ddc1e755c985b609723b3c06100a613f40d687672a71443637885ed221a1c52ae3c30f240157162f686590e2a231444a88bb0e5a1862a99c63b2a6556960b495a4ab8715c426384e4ab831d0c8fb8716a78b00bc9e2553d840654f23b9c7732b2156fe3b48718ab1f563c3de55bda55a094a9ffc5d727fd56ee3478650ab730aa418555b78abe0562adac5dd0e7956ce0d180b7258d56c611d8628ab5f1bac3738540a84705a40589422ab3b1a2c1e0959c9f7f05a40b18fbeab5b1b4c92847c38da61b6c1ae42358f8608d2ad5c1b12b53142408c55a7ab3616c2ad2c29500e5568e1fc8513238556860b4959f816201d2acec73f0759566ea428414ab3300bc0b380fcab2f03f4acac78d0f454f160b493c4ab2702c49e24fcd805e02c47e65591852a01daac7c85b0959563610182508ed71dac38c558b90060cb2ac4c6f30e2d561e38a9585a5160ca2ac1c20704894b5616692d4ab0309d48f5557f91c64c12a9ec2652a7955f6a7e8920aa6b15c4a9a557b9fe64be2abcc6b9065155de46295758ff62482ab9c76b0e2555c641f883d24561e04004811884df1ffc3e8826eaadf17dc31353b98bda186232ac7fb0659194632a86d10ca1425e0d18f849f9b05a49dc4fb99f72425c0b38fcc9f7305a40b18fb8aadb1b1435c850aaad71ba439e55698dde1d0a946c385251953960d494e4aacf2314ab2c7fb064d558e11692f69fa33f4438c556184621a0431053b980ea4ee407e555f90be22242ba85cc92331a0448c555d898a4a12aadc375060a0f52aacc56f11bd555e38383610e3d555626284e4a75f0c3c9d75553927e0c9aaa8c37d06b9478e41883fca2af1c0c9285069a2ae140483451d984ae4acc08e515da3b2456c8a9863322b947668f191d70c6a47628f1c6370c76478aaa7c387116655361da954b905623b2aa4c73d0b0a1052aa3c2a7061555162bf873caa8754b497c55418bee194a977c6fd25de4a12a93c7392a4d54fe33a86770c9954f61638244a4e306a40d59270aa7715fc0ce553987b211042135537840654ce16a8252aa630074011802923da13ca426c833109954a62508434aa4717fc326551b87c611e2a87c70b0e9d15762ae9294aa0f06a406c811ca997013c0d88784a927157c90753cf859a095a9cbc1a901b2058c9cb5387817a016a8c2c25322cb45943e647df84f61f7c8b2c81f0d110f2e1e58688a223515438c510d918a225430c510b90ee05c2883c6970e121d32880c6c30655434635b86b92a61430e2c185e4a1571c2c1cd8750a14b06e4a64509d8dde1c4a84dc3f92905416e36084df0c3d415e9f48196a05717dc312501d8c4e189402694929f8b15bc2c78548880f101c207802a943700649c34a138d0208ac17882a494130e1c1db4a038a6252124f7c06d00d64f3a4eec6e52039276644e87d304d9273e49d823e932f1efc9248326932714dc39048f7a2ca3fec145916a847f08fc4d3429390d2143211fc23f11ee0a4c14d898f80da01ac368867e85270a4c4f3498d86fa2036384880c93130a547f148f7852623dc4f349198456188247bc9d311ee08fc48c89778e061c7a48cc377047e028c05083af2a11241e382871e91ef262411f80a50146028403488f70b5e241c38183af12ee430c8c2838d2a46052448c497792ee280c2c98a0892ef162c2cb8a12920f08fc38f48f7847e1c7c05280a100da01a436987030b6a15aa363d4cb0b990a6e29e872085272624a94823f12a20a6c36386f511ee54ac48182931406542ca9589771f8a1b7c3958735115a200c46292f90e2e03bc28781fb02890a4e36f80a300ce01ac01080690ae6052418b872b215a3ecc82b82930e6a20641b6833104b642a247dc1fb07a923de4e7895105361b1c47d89030af20c5c37a86df0e5601b403580690cfe1b5c2f5856911ed23ee4a8829b13ba15ec2b683170dea1cac36f806d00d619fc2f588f7aa16273c90084c713b11b1e478898d132d0ef6363886509c90a6e4a8806700d20ef414d88f706ee263a47bc3bd12050a6e47d898d047e23ec37a86df0e56019c03589070aea147c47b8717118a1fec45692f705360a447f1498d862e1b7c395806700d20ddc0f68199032615b4077896f0652200ca85873491f716e436f872b00ce01a4a8788fb06ee264ca83898d0aea235c43281ed0332064c2bf80ef2a65264e1bb806700d2263e2c2909a877b254436f872b0aee0ef44f7950f131a2354a95925913260524997898e93df0ef42bb89510dbe1cac50d8681115a231481591ef0a3227ba815c9510dbe15dc3958a1b0d0222b4462873510320c5ca95902b06da05248f7851913f140aea95837d2056052482d502b86fa54ac815905baa4616e405280a10b5e4aaa815c9510aee1b7c3958a1b0d02235492c932f13a5286e37a85770dbe1cac036806b2a1622b446287170a324eec4fe43bd8aee254436f872b00da01ac28f901b20561bd438b88c5118622b48fa868129f619f450d83bd20a7) (ReplayFast.packedGroup 6 0x16ec1db954b11655cde1c391ef2cfe230c2de91f511655cd67258577156d5cce6d8857715295cc6728857715795cbe0e98a08ae5b32342bb8a56ae5715f4268804d009213d2a47c6e5291d5ca61c39204ae435c8471447698ed21c52b93c387275d5c962648e66ae4708b45b057218ade38aab8fc68111595c762628e8c95df08c41168aeead67147cb59571b83060afab8cc5711c855c5e4428840ae2b07b40ce52618e8649842e5570b90065c2ab89c51d07f21392b88c8971049430e0f790c2ae1f15c4645545f861e22eca2f570d8b2e3a42b85c6b9064d5c262b8857519615c1e2b885751c81594e0e99652ae0b147c69656cd8af25b32b81c6c90d9619324cbc6e5132d5c061148b76adff12e4a0556fd8a7e1c92a97d52f09d522a64548840adf708b458156f980364c42b7bc5930e855bce210865f0a365bcab2bc513098a595ab79d6f30e2d5bd644f88c2ade7232c452863cade308c4979c5ed0de24bcab77c30f0dfe1d92624c6f1189132f628f8cbcace759cc73a56ed8cce2dd2b75c519192d4cde99b86b0ac7f223443688650df213142c9963eac47588ca5756e9898a595c49054a386c6528ab73c5150a423812a80c6e32a015b961189693ad2647baab3d5670e2d5b8e29091eeadc31c0c3a656df8dfe1b8432c930eadbb1a0c35456db81ee5a42b6cc53924a15a9637896a4adaf129434186acadab1a0c17686aeada708c4b68c30f064d5b3e26284e6ab17562c39a56cdad823aeab65c231065956c6014801d2b615b26067830aad8f12e4354528385da4a0aa47d48f0e695b163668564ad8707ec2f155b187e20f8cad856c18a3e03dcb2c56bfad7e2abc2bb8e2aad7f15d42bc8ab4ad7b146455f56a9861e5aa2b5dc1d325995ae617686aaad6f146471356ab9136227440188652d560caab5ac2ed0571376e6ed8dc8acb34344b2c56b38a2a38dab58c515194d5abe15c82bd008a4b0406186b0ad5b144471e5653870e594ab55c6c509d149863419260a5174a2c389568d81ee4344b4656a984420c9ab1bc4912c6d5a9e11694b0ad4b196438a56a39002200c43287350d7a13a2b50c70b0ea15a7e07b9605ac0a13a2b4ec51f1c955a6e372943aaabf164caaf94aea91b52342755671ace23ae2363c5930d8d5a6668783871ce55a5e26384c51d115a5628a8acca45348a430d5693861e559ab48d2f906520c3c66c568f8cd6197c5ce568dac861c5ab45c06d23da13bc27883e3020a00aab44d4a90b955a1e05483aca47f173491f8712ad0b164c74454318dde50c2b41c37527455a061bf9620acff0e1cb10567d829250f2afcc6f32bf159ee0df83aaacf3147c38c567781de0ca2b3ac2ed07754cd699a8716ace7146473156718a223a6ab37c6fb070e1d12b36c1df015959ae4758742acd34d6c356566781ee598a932d2652765544e39586e52a2559961c2930524aa4ecab31d2f925164c12b30c7090cad597e1f883e30c49590610e820f0c4d50d6377851f286a5902b0fd61f11d159769338744acb706f40718158acb31c5cb03c8c50ff6217cb035657aa5a139ab2ad5670e31594e3fe8920ac331c9cb0c5651918a1c62abcc8ad0f7e231492495790e29593e0e98174ac9b03dc196564ba91a13a2b24c7050c99591e3fc8326ac8b07941b283ce9cbf163c2c98e5e9bef14642918df6ac8719544625641898e3f1292bc4c71f8a1bbc92b563f89ca142c21f85caac7b163cabf537f8cce4dfab1dc3bb26261c52a37c4c528dd58e600e8240a4af495c38a5637893a1ab2b1ad43d24ca4bdab19c8e30e2d58c62c985ccac5f21ac285562d81ee52bab15c3f9247558a643288cd213951be07b946eac4f4c4c935546f8de651bab12c1d30a3e5882abbd57723dd588e43388031241561618780f72b0a47bab10d45523dd587e4639304ac3b1b7c3718ca0ac3706d40565619915a23149825617870a22dab0ac727115a231484e561388d20512b08c0f709d654b4196416f83a605bab07c7030ea1382e28e851f0a22382ab06c0bb2551582e9928744abfb57f42df85c91e3958261be83d0ac0f139cb02c6c50651580e39386ef287558069868718abff147c2888cacabfb3c6c2e18f7cabf70d9c7ac55f98a3250eaa04c0b128114c8e0d39322a57b06ac95e47c98e561f223b3c48b0ecd443632c910cab4b02dcad255f781624f12468c1b111a10e561678394a81b1234a0640df8942037a90dc0672435566606a9598ab2300c4ac854a783de529aa73c48d29cd57d605a8074a9bb0b74a6e533f81b24cfaa09c5832825506e017941aa8ff1324a3f54678ade519a13cc2cf04f1237605c88dc91b702dc46d48d9890a2362469c2d111a5232636f88c8942b160450a55cf88fa573a511c1c1144556de0e095b6ab4300bcad055f3870e22ca98bc1c7262d52be2ba94aea9df030ca7748bf809e22fa2aec1c10ab948de1719236a70f00ec9c351f3838247ca0c8c043032147fe17091feabe30184031943cabdf128c17280aca84b127ca1255ed89a257ae08484f4854708c415155e98a5a1782af3c39b2a1d579632e822b0d0252c2af1c2db04c1578601280190481577e106825eabbb072c2e755db87b210aa9e7c207279d4266024810e9f9f15c42bc8ab29f7f3efc7e79098abb3160427855d78e1a17dc3264aa998fe37ec07b8aa8abab)))) (q (q (ReplayFast.packedGroup 6 0x2c6a136c22904d961b611492f69b87370c1c28d78b0d70d64c34c0e70db955261148b42a96f011caa494b72a92618435858678cfe619634a8284b0c714c42f4585d863e6172c30c04725c5617e9d992550e3160f6188983cb05f60bc33d585d864200aac2dc49509815526aa482b300f60de4374981b2b8357043584b2d870e0e3459657bb85d20972ae0c4c1092e1aaa735c6ef2f75353e37795c099df353c1c68cee9cbf397c7355859882a17ec3135857870a49a4992836eb0ab16b40ef85b4aa93011caa458538aea38ca0efc15303be065aaa4c3790dd2189c2fd9548b0a30164056584f82a204040ef8192b09b60bc2fc944729aa612e312920d0d6161262c291ed00560414278419b833a066c0ef9294b08f077c0e458459af64bdc65143558db60d52b05c3852c160dbac21c385070e334ac20c1ef0bcd60fe1c2836a9cd739842cb8e6a96ff164c2c78b7e9a870c8c94b4ce39a860e346714cdd870e0e1466e583d870a0dac9928748b077202447458398b064e8ab36c63711a107ae0f5966cb06f15fc2b1583586c60d52c19d2f7070a4992c18c311061e335ac17c3790bf21ba433f849d0c4a0f8caa28478b05b3ec498257cdaf9a59bac15d3a30afe11e2c14c24b2479609e3fe92f6b04b0c4428f96549d7b2e641258ebcb04701ec0cc58218de638fac0fc4d90ac95d0e38a93052e854ebe1bf93aeb03b092c61b581b8b061cf2b0fd61f2ad1302e3ea87b497e7160c9174bf197e2148428a8bf297e3302c28d8bf0b0330c94274577b84625dea1d6c09d01360eb2c0bc1ef0bd160562b88d00b0270b741d65811870e0ed2c07c4c7098a371ac06c53b25f9602e29e9394b01323a4b3756d98e0e5b62be4d7c90549601eaa58744b00b1c14b6c433b8df2165c264833b0e854a3e29e928eb0070fe46f958018a7a455a0f9c58303e61d32b92c4c72e491dbe2c4876ead3715d47165263861e498cb4d55f98dbe57e2bffd24707a9498e287926309e15ff61be902ca4c703bc9315777aeee186a97dd2fb0a195f4634097d0afdf1b84bf7475781721d5abfdc519191158ce3779632a8631d1ca1888e8aff3146428f8c0a85270a4c46157d18dc208c43df889724920cb419380ef0d865f4427a57f78cce2c0abfac30f0df622c214fc2ed053d5fce98e84a8afe302ec25557ef846250eabf6c697220e1aacbf5d3d50d515fa64168770afcf19643338b96a8bf1bd4a2f57e5918a5e62bf1d52d09d15f861fc8decafbf025c4418598afbb1be42648597067649a2b7dc2312df55d461169750afab1614bea57db861e1c0445857d98b12237abebc147032d52aea559268afab4a4436997caadf75bec5df550986ca5422b00c7052c015f4e2c98e34afa30fd430f57cfabe65f3693396d0af97042429b84f0af931fac44e57c7a96a0ca231fc24b0c7d5f1624d85aeaf8714dc8ab57c187f231d2bdfc625009a08eabdec53f22ad5eee38b91f70e895ee605484c0af6f128c2d757b58e121d3abd9d1f520a5580e36f9602a4c322b444488e724c15ec63c5883aa4c31be42c99260af5f14fcbb857ad808e066abd5c4070c495ea631397a78c4a4a6e026929b082958061b1871ea89758042b441418282512abd2c2f12a9d5e8e2ba8c86af43027c2da5573915a239c3a1523b8de655cc91d579f8d3612d43545721861e498ab56d6ad1c9d5c1e2fb8628a89f1bcca2756e7861e0cdaa88d7072e4151260a38192a483490438b543ba892200c19386bf0d7250ea73cc4c72a2137f66fe865f0cc22d526fecdfd0cd62de2705c30f0dea0cd26fcc2f1076937de6fc8e0b1bee5e7a70bd1dd21fa170c8f04df99bf25b9c70b4df99cc239e428d8df89c2f385c2898e94af3f399c28b8dfeaf3b1bbc37a86f11a755e6e28c8c78ac5f126c24e96e098831bd43798c40ac03126c2da488bac5e222a8dbd1b71972162c65751b78b26163c65251b58372065a876c6df2c0143a687491b70b9243b2874c5c10b7e43a2875d0eb236a170c8dc57998e2e5e5e37a86f319c9498e3729262a893233ca24579581fa4ac40ec57938a32148c70657918b0a042429a84f6ae2b0424b8a578f8a1e13dab3bc4c30d8a59da276c6d309da4942aa6d54d0e895e361148326af17165cab457898ca6193c2508432af0f59bc1c3954ca543164c28c92a0acef59dc27a578584421fbabc1d22504755e0611496d0ad371bd4b4d577f90460eeabb5c1d32ed605d2aafc5112abd5df614a832caef74c14bbcd1fd118a1b0cab257778d72554abbac8cf23dd5dce29b977186ca1c92bb7c0ef2edb14dca42576b8dca1eb43d992490e6a1afc1945769927e52c20b7c57702dd5d7e340975eaecf13242a457658462308ab42c58f2d095d8e2b78e42aec30e1c3a34afb846208b457d575f8462523abaec70d0c061b72badc231045a2c02bacc5970b1e3a52af5c5852bd5297ebac8a5f0ae632c2bacc56f0aee2972981c6df260634dababc22d15fd5d5636f943aaea736c42b78daeae9f1bbcba7575184622be2ba7c6f31d1d5d362b78a32a88b1b7ca22563b83a658ea8e0c451089e11248e0574b8cce2c72ba4c0ef02e55d1e2be84d109de52141f1804b082d5d1637797438de2396aba0d2230ca15cfe28d8e90ae7b08a45ca573b957615dc72757398a6a13c2b9bc0b72a7917161c397370b8a) (q (ReplayFast.packedGroup 6 0x122ca9c594b88fe1404a9c40ff8f2a1e2c07f53718192071c9b8594980d60b840565947890a0f74213594581aa06840a6421d850a087433c539f83624e7aca1c3d90882650627083fcb27f11acc9ec0c90bae616ac9dc0c309224b0400e8478b27317e433d59378d221aaac9ad921104564ce348867aaba315f4ae859318afe4e8ac97d2f9325b54b4a57592b8de655eaabad57511cd648e3419922b25305840ab5927aa9662022e7c8cf1056233444681d50b9e649605d83baa87b19ec13a943cb24711bc33c54538b0a514ac90c8113231647e0a4932eb23b03dc49057398b0a0424b9c591b8afe4912c8cc31106d9645e18b83348a17131428559158d06353ac89c1471169644629a913cb21f1614922590d8af213aac85d66f307648f2c84c72b06221d92b3bc7fb0e560c443b288ad0ada59dac83c31706fe0cd2c82c3050d55640e462990190be5552c7fc40b205563f632597baab4b00bcad2439583560e52be5c5852f95486e0e3921aab2302ccac8541b8162506ac0fc57f303d52762be949caeff1c1c1b1829aab8f1b94ae353018dbe4c02ae2c6e12b891d7e027875ea4e306849385571809e55c23e5c63b0f9654cabbec1a3311953d6bbe82998e5a0a64a7a977eaefb22b43df882324925df41dd571f8dc25c7aa54c5cb295249a2a46c6e329190bf618182fd015963ae2bd98eab1f71c0c3a682eb2c1d63e626481490a9563de25f839cafdb5fb440658f581ee4be2c79c0cd25d963c60fe839cb1df14c4aec5455a8aa1c52a2bc69b28ad63b62d293e6a9b30b7ca6c439d873e0e7405656c38a625b0ac75c5a10bc95f1ebe398808b9b074c2bb85cc91c7238c84e58e98cf647fc32b41e38bc217a40f1921cb1cf01a40368568b1cb1b4c36a80ecb1c702f404145fb8bf6102431258c9b19236bac2cd8590c5563861c28c50b1bf192436e58dd86ee07d4a0a58db898e13a2c6cc5890bc5635e0e383aab1ab379c2ba8decb09b134426a9294848761342c28242b1a717f411b8626b1a306d494a4de586424a52121c24306f255aa69ecd3d1bc9633e0dc8192b19b17f4313584da7c6090cc268243082a632e11c9446b09b0f8cc26946c91c3164c47058c1821207bc29885e303261574278565d870a597497b589f8d2a62bc356424384866304c4f548b8b12522c1db570fae1e321ac64c5711b55090ec3a98c90486143c0849484b19337dc12158c78a62178ac62c3113175090ec4f8243318361d4c42c109140561feb3180ef140561d62fc989d0c4d5526c3a8c66a89308a4c3f4d9185120ed23a4c1cb2891090ec4f85f90486364431442438e92627c20895491cba1344a9585f90dd2189c11094272f7e090c37698850e2d5526aa4989e9b1b1ca43958d8c8e93627c3a498a5a05655bc2fb8411267257b2c45cd650ade358aaf6c68f0cf555b635c9268a96f4bdc6aac28927651d262fc989f314a63146aa989f296e62946db85f92a9213446038d6b19261d241148b6c8e930e14c19961725ee09d40a387f90cf615948fa86830b121d22aa4c411311535566aa85f90c52627c6c8d8a52bd93556a30989f2a92104446287fb0dde17e43138221267219ec3418d4f1cd60e146aa8c5b1b22356419386c32de635f26aac5932ada2cd43358d54aadb5184461886918a635a46a98d612caa164c210956cb117622ca235549a96e6294c4f98c128c223146a087fb18ce552497b58c18bf26304c62c6292bdb57b4c4e58c18bf210445f18627267219ec34198c11cd5630e13a93b2b1830e145ea58bf870a61fa8afc3851bf1442671885751c9d26268af89892211614ec298e50b12701b4c4958bd870e0e145e058bb870a0db2c5cc5750ba162de2ba8daab16b0264051830ab16719ac32f8ba4b03f0554c0f58b18b6a159ac4cc0ab313162be16c82df0cf562b62fc956f0d1e62aea6a867ab1530b64142529ba0564a6cab758a78496374ac52c585313d5ee604d97b8b0f717e4c3d8626b1470bc413958a1814e4ad2c4fd7a7288d622e99c988ab13b622c99c85f93129626604f830aa96f1ba41bb981b06ee1ba49fe94b6abeb00ccafa54b786ee1ba4a5b873caf7f1b6410897bea96f07b4a5b989906ee0c1415e83d105c6556c1af83af01365702c42d88511895e9e2fc97a6b13706fc94a5899a88e6264083823b005217f420a8624b13315fca2394b70326509c94a809b26ed509e0129426b12f1bbca3088c323ea49cc3a25895809a1892c49c3e3005562461f1963708f1585636f9614b11f0464004888eb11b034c08c588b8bf219ec33f86932b6211e2c44c3050581621e18295c0b10b1fecc37d86f1ad961c61bb956ab05f0fbc23c57598bf260ba754d7591d1a164c75447fd8ffa0c9a2a2c811117615141b6561d8dca5872b92c2e704b952dec3894b72e4a011411d85fd0c49620e0a88197036e03b2a3ac6fb28e9539628494e49a7b36741bf8d3cb1030e141db587f9bf252d497b587d8bf261eea36867f041e619ac38c6e906f2606c03d94b730e218aab92d4b70c555c76b92971d1ce161e6b68921f28e961de0a98564a36f46dc6465875a60a23143fd9873a5ee3502c38c2b32b815466377951928c133be386985d0db9337666e8ceeb0df4bdc64a5349870a33325a8ce230cc22d7a59fcb2b167e0dfc5a84b2d845258d258dcb2d2692) (ReplayFast.packedGroup 6 0x172496487b9275a0584cd959cd82d22882ca1d9cd03c63c7c79881e333ae10f47ae81311e1a5df43ca879d106221d429285c91ef648342308f6932863dcacebc6e9007e0904107823d0e724e1c9c982bcb3ab20e443759cd8dd21bac5b099cd045a398ace9c6e90dd639d45ba822d19356746b8b842ca61b4c34b5243498d020d22957c1f50bc53de695786189e334b6cad04c838a1e57f478c85c10b923de2555c6e70dd637fc64180f71555673e39b81e7038e178ace6c6eb190d672e37a9454b36f12fccdb52dd80824b72ce4c0a9092a4872ce3c4a30c99671623086a89a73143c37386eb1a2a34e428f8d2f33771cdca3b4931a9b21aa20f1c50f0e6e1b9ccde99bb161a2e1c49880f70a42147c5188b5703c62e02cddc9fd0dce38f20f1d9bb0972078a4fec50f0e6e1ba4290851f0cce3a4470389fd28ef12e49a0947725f966f637386eb337a399ace1c0f7146928ae58480f7145567062309386b37f12f435859bd8dd21bac731866716e166ee39b99b9897666de0fc85e8b36b212c2395943806e650ac73c7370d9a0294c7385aeb3671bac5668ca701ee39827b7c50109fe3dbacd8c70d06b966be2ff867ab35b08b4c16463f8dfe18facccc6910d52666435559abaeee578c355530ba28241e4198918684db4c2c136489f913e1fe2cd4c5ff0d3e19eacd3c0dd2b6d5ad61bf91eb076a09d4b5a59a580f60b02807c6eb06f24ff232bc311201d0d26118966a842f1b7432b821706914e9600d93a486930b9c1a4825ab34708b4b3554d989465362cd0c38d0dea1984c8b95152609667e251849b282d6676384869f0c9d645e125991685eb0ecc16482f4aef71bbc340977ab3371bac2be873cb3335b849ea925aaad3163cab452fb898a1be43a385930a224beaccbc53109ed5e5606981a32f29370e1c383850762370cbbf8cd0b32b1cec15e595b8b0a656a426c3db08e221341ff58e38076638a5d5cbdd175608b45765993809613baaf6d55524971314925554b871a0c5c1b54fd98bfe57b27d9d54b1fb23ecacc8c7f105ed663e02192e2b31b161427a598b8d1e505acc4c7390e6e065aaa5c1691f650d56369835499db378c6a6838d19d94f160d280b90f0d4f0e37f824b320d43e62498438a12b47ac1bf9278a0a3414488f916b04ca4502828d05104d6099c8985051a21e09a48815031873a1d42817d54b14113f2e371857911593c3e29792509d9b18dc31d90509d973b3478781691d953b360b381631d993ede7db816702c63f2a7dbcfb702d2425280bd0171f313f1e7e38f8ca04f4ec4811c01d00b540867cf902302ca40ca80fd01f02ca40ba80bd03102ca40827e3d01702ca409a3e5cf971f1a3e64246820307b211043e54fb39f8e058c7d95091888213845514fd982ce4242580cb9f162a08c45804cc3845208ac6614ba99752311c1148bca975308b41158ba883bb07747ec50dd807e5e0a84fd0f521fa110487c41dda1ba40e405881692b424f0c0ee5035816240d484f81a127891fce3dd87f2b30f098412e8347042d661606c8118b30317e4cc0598381b20532cc0d8af26e506661bb81988437086c142597f8936546a1f3c3e7082d65f610d9242a6371404292445988b24c6a67ac6f50de633d2c31c58130c565ee2879754a1430064850436d862e0db29b4c1c102ad43563b188da9f5f018c0308faea143009c20b4d438052009c6a1504583464da408b503da41a17a217dc2c505f520de41b877aa06f40f481b9045208e412430a863704ce2e727ebc03f0c4a09023c8c379307114ae86a91232142068427080d527321e443c688750f7214ac0ec843d01624e1c7eb53ad81724eb2875d5e1024943a687490eab2f30854170825ab2ef3adc73e851f1d8565d624c83e9087565ce067997188c2016acb7d42b085265b6006801304894e062229380ae2f5c5c344596b891e120c2e5468d891e1a3219cc04f00a20ce2cb1c6590c814ea619c9963009e4ea2cb4d2c90eb6132cc4657798af616842b2577785d20982b35d66b0d6a5ddab35d7790e29521e07b85792cb1517e2c59486a5371b94a2f462fa53618bc6038bb112a22bcc3308667180a300cab797ed04423024a3088c50ff64bdc5ea529b97fa18bc603851b0a2a2fbc5fd8af30cc2199c60298ff1805487e23e84aa8c5f2bcc317921f06c62f1a90fd66b2536487cbde8c08a5372fbc3318669180a4a6c601521fa43e59accb48c0524da2fbc94d8669180565a6331926d17dd487e5d8830f0c5e1b443828c050cba092c601862704420d945f1923d243e5b42b35d66b15e614cc9ca871d180a1b4432e9469180559ae5f7853715e6198c9ca8c04ac7f0134bc492ef84b208ea317c7250c5e14dc5fd462f8e4a18bc29e8c008c5f1c7c5fe84c517621c1c5e3830f0e0a3014392850f0dda25dc60487270dca164c2ba853f17de4bbcb1f862f2cd550c628c9430abd3160425c95e8b2cf03bcaec59658b12553ab14c4c50a2a58a42735963866a0ce40d78118aa07540c9345961893611e2440c599029a1e84440595f9b1e0e34696595d8bfe193acadd1ed09dd58deb1b86930cf1656623b8562b2af14ecc20534786ea4d1acaac3170aee50dc1bf87a925c20db2ca9c51532065182c3cc6fb30f1654631d86352325424e37d909311650f160dc83c4b29f06c427f988cb29b))) (q (ReplayFast.packedGroup 6 0x4c742554a2b94562d525afc307087a36847b58b5f23823d925afc3051b423dac6d39001087a1b2c36486cf0e721a9c3268b5f1ed23d8c2248f6702864e1c099900306b12d7e21e8b5ea00753e4a7b82bea0031b9c1b38f51241a3d5a7e9c4131ed13dae6d0843d0d961b243678739060a3dac7bd8dcf0d4e675c9c38da70c9a0afc7b994f908823dfc0a1813306b13dae373830508863dac1b38da71ea53dae22784431b4210f436586c90d9e1ce46d38f6b1eda1a9c0a199d7270e04cc326835929f20afa7e3d2230cf13f0e36582ab0cf5373e37399dc9b4f368421e830700b600740208da727623d926d3c43d1b420c1c02d801d1b4e113c8138f7702863d5a6e1c01d2761369e9d88f7a9b433684226844b1b473dfc0a18f5c9b4310f437486eb08263da42288f6702863d425afc6e90dd6104a5a0c705155b1a3ccae4a9da58e55c454cc011084d2a5eaf199791fb12a4e0f385e6943b079c2f141ddb3321b9c3a181dd2412368a4c7d7bf047916ce061985a8a570e141c38cd6878f16ccbe380ac83bb1d0c0ee92513332175c6d1435b81d2055a0eec743092a6664368898f1b46462425f942f0b46077433f902308f107763a199991b46175c39286d1231212fc0ee83c72b710bd630a8dfa83bb4744383870523d2263c3a199991b461b448c4942f0382071c0e285d70e4a176c25f85b9277a28743888365270e48349bb93e305ea0d6c29589431f923f0c54b81dd08922d046d2865d1b4d14ae0c98a930a562a5c86b90d92122409254bc3b3152d14ae81b852b22412a5e81a8fd2952707745498a290cc62a721add05f1f7e444c86d9123220a428c05b835a85eb1d0cccc8da3097e175c392898f0da24624a1781c523a2176c02d802d241a4f8c0e0938703264ddc1b286ab0d061c1c38291e904ea168c0e3819f0b724ef450e858915320bd47df8a21050e2ab454b8b5f281243f422190f296bf400c2219010952f45d48d59085219a43dc80480b72392569217ac19316be28841438aad1b422a5c8d290f1200245cc6e182f4952f13842278a6f15062a5c1bf91ae9b874714133914c9b434244224909f28124012556caad14fe2954c1e8a9296bf064c4a18fb708821384554972318ed2a663889037032616e41bd82871b9e2d7c6d08a991b86144cc214a998326338c6768513168a2a64672824b1f8d368681998c91b4140ce1c3934896bf36146e2851316be387c1168c849b9f3e7c7df94092065371668c8d7b06fe37126c2cd851a420dfc6e751d18e8666646d185d71e1f04dc3924b07960e2bbc5a54a1d8e86666478791d314393c3e24a92511e1e5ee48e851d38e8666646d1852f0e861b4c39d920d09dd4626c5786950d55368e24a97b90b692876373873d333616049104743943a1c941b287429b4336a46d08d3f1526368c0a4833a8e87287492887070dda462435486830d620bb42c499991b3e37d43a191d3340e23b28e9cccd2a9e34fa50eca1d27c64624354868f0d06162429b99991bea528c6f886f70e8623a43938def0bda37a46f384c50dc237a467997db18e9287635486930d62666450e91d3038247449ad91dd1446685a8eed1d30382287435486933332686c2db51d38d521a4c99b86b1333214f429b85b50136071cd0c91d30e76591420994472a8e4eea8e9c6a93332687429b9a190a7a1a4c99b86b134264e8a8e5c36306a5462635891c32311472606c87750ee21ddc964879f0f764afc9a7814aa3131ac4354868f277a46248e481432396466c21f918ca397110c223918aa393031c02d80412396112422184472391472e8e991cb088247728e9c43f088a47328e8c52f0b69287600b80232036287420c5189a312474c35880c723a247048e251d1889647540a19192a3131ac48c491c3818e4706020805aa31347040a19188a38347048e1844d23a146268c4844d231d687629e85acb4371aa434986b10a5e168c9ad9a17343319c4d0a5a17b0f6104ad0ad01d0825684e2b485b50da61b5c04d871f0cfe0d94adc5a11a88e683ea6a93bab41b154ccbf5999a9f66662d05c5791c5d68262c181ef3019681e41593268133406c04c5a05898a14542735021a3de49548f54fbf9f7e4082d01c52d25f92856205949f1429026604c89df0cce24aa9ebc06700d64f5ac58c52d2bb140be81795f2af8f0294050806d00d262c2b5dc70524d956d636a86d90c9942362bb96baa02f0c44be34fc39f8642340b390249f7356d43584a1d814a0284a95852f0b5d2866264854a92873ee480b4099a036026450c894313de287204cc099002e016c4c7926cb4033e2c30a8f96b3ff0e3446f59fd80da01ac33f59fb82ca0762cfcc83d085167de05299f5814216d24a1c65d128567ce137832aac87199c1169643260967c639999a38cce668ac03c385300e6202078c31501e20ca2cf7c5771159676e37499dab3db0aac97559eb8e7201ac03382bd047d650ebe08c8e83c7078cca18f5cb3d32254ab2d5650d861872b9ec6e70dd65cf464b59e78abe4862ca1c13d3285679637386eb1bed678e73f822d16f5678624d84a30cf1677e37a94fd2da167761b38f5cae7b57fc6534bb7962232ec1158bb695f72becb9e8c248f331e645c059db856608f2cecc6c3064d650e0f1850f0e6e650c2708f1f1eba3da4098920d1e1a17a47bd977d0346) (q (ReplayFast.packedGroup 6 0x1aa4592846c93fb1cdc2f486a90c964f447ac8c831e023d747b789fc9db31ce48018ed58d1e1aa23ccc76703961b2c36487391db21e643538ee120063b543264ee1826e48347768ef71de61b9c39b86e905664e1c772980d1d721854cde969d1d351e6609b8767060a1b9c1b383451db23bcc0e587989db304dc37383050ece0d9c19f834503960a1c76b8f091db23d8445f82ab05661e547a48f2d25b20814167827a9daf04dc18286e706ce0d1439b86cb0d921ce40f187990d4e3b5432694f720064e1cc068f271e053b56903801d32e51e6639b86e70dd617a46fb80571d921e64768c6a9164b12845924ec98dd24dea592d8fd0c9600a421d47678d921b3c3738305050e1d9c5928f3f1e6e0d9c09b813106ba3b9c77f81e3283a140427f8ed11e7a3d049c3921b33892c960a18f368ecf1d9c09481311dd6072c3b38305026634e409882ff164a3d6269cc7370bd2178c25b81c521212c961438f271e464c541538ed31e8e02c40b4802f259d1d9e1438b250ece34e40a18f01283a04e40a18eea9a73050c76947679d922c946d38305050e34e43b38ee11dae3bd476a8f05283a3bba77ac0b91dbe215442992c925b64364778c1a30a02046a770c6eb026e00f408781611da63c047a98f570346172400094089a731b2436790251db204dc1ac476796be483435386c91d922c94367830705fe0c147b5909101423bc469c835d26e206fc7c18f0b0ece078c0588ec68ecf3c2c0f18ef91dda3bd477082d50ecd34e636486cb0ca6373c69c90a29de31b2436586530d9e04dc01e835900b6373c69ccf451a713b7e23f93809db717047494ec98d9e1b2418286e7164a3d2c1b3835d0d960c1c09b81431d921a9c24984610c9e016c765c01d08693b261438ed903961cdc39c819d0dce1bac2f48ed70b923b2c7648edf02d2078c560851515b93b2e2e480b903961cdc2f48edb03961cdc2f48307050e1aa477b84a1013242449e881bf1d953b6e3748307050e3c9ca0e81e31d9e13fca8f8edb038e487276cced91e1250747794ed79dae3bc4a0e8f069d97072c7ba80d3283a3b2c9918eda9eeb3bdc77a84ff13f93d2e0e587370d921b3c183828706b23b4c780941d1dd600f409c805b1eb260342308f570b92340a592c1cb0e6e1b24367830505663d2c7ba83591b9e3c8c9c3846304ce60342308f59164a17247ab4f758d9e1b24373830506ce0d747ba99c10d513dd62509091037e04dccc495d29e971b3c36582b30556072c39b86c90dce0c143298fc30d4e3dd41b3835d1e9644841338f29270e050c90d980d20be3cb2890c1370286486c7c1863716d53d2e7a58f0d1ef63dcc09b8063059a068c05c847f15563bda7bac6c90d96194c36783591b9e3dd4791826716512aae069875e955314040f14a2b8dd21bac5558aa90cce28aa889d21f220b214c87bc84b08e143ce026841aa1e3012c08750db8c6e3c8286ccedf28363b2286bd4f90cf5428e37486e71e8a38845ad86671c35427e37486eb00364df2848c6e90e720c1c9ad935d00ce5482842c1a924564b0c3dd811927e6053281bd8fd0d5140d625086a8a04b1b9cafd4f6b8dce1bac25a84b71bed3d8e7918eeb1e4f3ae40f147998f323ae4781cefd0a023ca275cc6e70dd63ae478185110a323282781ceb90dce3dacce94eb98dd21b9c78199d30a2a3ae41168b989e071ba437386eb0a221464cf147998dd2078cb9e8ee51de23b8c2e487989b4f0c1c00c805b060a1ba4af0801f0d961b2437386eb05fe3c0c3548f270d3202b408f90251b4e194c7b1845d08c60d9c7918f511eb23cdc30a826716ee2e7c28a8b829b4f006402d86a9023e409434c801f004a1cdc36486cf0e721b343259311206a66ec81b8357026e04f46d398831f06417c7bb8f091de63df4afe85093365417e64189fd1e17140427e8f0aa06f0094988801f27a20cfca6e8f59190627f47808f530a123d6a4fec6e70dd639845c089fd1d2940d608f86c90d9e1b340a1813906ae06fc0765025833e18b421e80d11ef6373c786832f022e1e744218f630c963dcc23f842d085214041ec8f7f08d23da27b1c6c90d9e1b34cd88359037e04dc0764f27860a0bfc1838f030d52007c01286c90d9e09747938dcf02420d741ac8f0d27a204dc0a18f811dee3dfc79dc4ff03c53c9e79d82ff004a097418283071e061b243678f631eea3c9c090814306b13c9e18282ff060e00647818f631e4d3e0e7828f6d1dde3dbc0f14f758dce0d9c7a986371e6d3d8e35480271e853cee17f8305060e3c0c35480271e763d0e250843a9e771ba4af08f431e76050c7914f4385fe0c141838f031e76006402d86e908d2050c09981391b4e3d447ad8f011ea618542848e989e770bfc182830700323c0c793c05b0dd21bac50d846c9e07006402d86e92bc2007c01286cb0d921bac3538461270612e425a846b0c9a02b412e819f023e3d0c7b48f031ec63c9c7b38f3b1e8a14041338b849e871b24365864d0dd257840688f431e623bf47968f291e8a140471d4f438d961b2432680391eea373c7c18f0d1ee63d0c197804f022e0f64101863b245627843ae4f758c2a40947a2cf450c6a18dc7ba4f459e8a18cc79e50258dd21b9c3758b9d32ee099c79f50018a2a381a7b5c515197d3d9624084aa9b4f007c36786cd243a07140e080ec9b43) (ReplayFast.packedGroup 6 0x3e7c81b920d32e61a9c7cb8f991f4a0f64778922d297d40de4578f891f3a474481b8f98a3a302e47788da59dbe216c3ce4d5b9f260cfc7d180411f2e050c7cf844f1f2a00fcb839a0101320d7c02b8da52fda387c1c28d5aa30b11f41ed847091533e5c1ec88a8a2cb1184811920aa2470cc49b287cd10861404aed51218c5a0f2c7ce82e11f1e018c16d8f9105d23e9402782c329e6223c44287b50d1602ac053873f0e823e842da85b90bb63e241d981da87970b847c7806305b63e441748fa5009e0b0c05d8483079543ae0d7804f066200243c092e525ce003c12b40098012002c8ec50d985ce3b647c650d785860b6c16e8f8d1f2a081c19890a384ae4acca83434b834606947c2834b1f29427e14482f6a12316e40ed505f869604940729868a04b0f0498b501989024d32801c4831f393f0e9f28f929f6754dc9bb8f8a9eeb481c7ce4f6f90aa2144964988e9ed7031c0564f638abe057a7afc063059e1e02097c12f1f253d5616382cd1f224d8c7c74f4ba7f2481a7a4c3e9240d3d1e02c93d09e8b4a5ca624f41817610fc42a921e9e7b34f47c24f27888a3b5a78ec1331f3d3c5e31b8fa29e2308541068f9d08fe014c4578f891e220dd415f4f11842a083415d8021018e4d647ce801b00b610f416d8f8f00c64874bcf8fa1075623747ca885b059e4f12768c215041a0aec00d99731da13c2e106801b1f163c1402d84611da13c1e7c78f8b1f220aec1448f069e0b086410a8f8f0442027c0638f9105760a24782845d1f4618a4d008f0784d62bf2782c02908653c0e2318f018866027c02d4effaa7248347cb4efd817612ba77dc445027e3e7a77cc28926610d161a28f92915318cc7cb9a01088652fc454866e9deb5be402d47df85a21f7a777c33f1f253bae1ee83db1f323e5c773c45d23813b8e031958280270324009843d26ed22be09e8f9280270b54246863b1dc2004c45786889dc309a47d14ed985aa18ec24680bb1f26050c09e8f9f1f123b7c42c88850d11004e31d848d107a4b9c21480132a653b5e7cf8ed382863e4a74fc0b7034e09126e7c0c927a2370e04c8fa28aab15547c7916525a9155624f81c71d8e0b8ca6480c50aba3e240d18f8502be503ca5d8555069e33a410d42458c6a09a4163824500164612122c2c700a209149548201040e0a1c9218f8e9b4f488c7cd4d9b8596111c23f940d10922144bf84d3d82623e4a69dc63b07b212342174d39a8e66462676c379248533a61bc807b033933766fc94b52f19336e278945329411e0e05694570f064f9a66bc681181128aeb5296f51455320e7d99018985733b46cd837f1a752fb669b8de106fe36625e8cbd119d60e346a54bd1870e0e1466c4bcf99da0e1c1c28cda97872f3c5e18bd1071a2fb25e7d8bd179e0dfc5f04b5f99ba34f2592d1ef1a6d2aa6674838d1a9128ae2f6996293fb30d4615851f182d22fe2bf98768eb302dc8fc42b385661b9c18289fd06ce3c543ac813f20491d6618286e713fa0d9c1598f15025a3c043ac8eeb03c6140427f8f531eb606ec45f49fd8eb20acc36486cf13fa04f40a181311dc63c6c77d8ed703c6140427f835d1e2e3c740e388be93fb0acc78a89fd027e3d624fec7591dd60acc78a81e3025a0acc78a86c90d9e3c041ab850109fe06e47a98f5b117f127c84847679e5a3bf47948aa91dc91d661598137026a3c52159cda70dce1bac18383050eb20cbc1b382b3007a04a402d810f02723c0421e8161204a068c3b38f57017217249d687bd10b63b7c2578f5308f6120c23e8f5f1eaa0fa4347843a8ecf409437383671e021ba436586c90d4e11846e78f5f1ea6193474f42b3860a1d6419786e706ce072c39b8739050e3bac159819d1da6506c3ba883d0ece1a9c9068b5f1b9e3d7c7a88a2b08c23d4c3ccc3d9297d1d9e18286e70eb20cbc1b38eeb050e0acc769941b0eee1eec0b481cb0e6e1ba47ab87671e0204cc81285e91ec64eb40cf90ea8ecf506c3bd885b0eee1eec0b4802f01621b9c1b386eb034650249d685b9204a1504231843d1ea612ae23f84aa85670c143738759065e0d9c77581cb0e6e0c1c15582b3270e00ec7a38f23301a018c1028f27006a4094099846b08c611a47808cd71eae3d4c7a8804f0346034c7a780b908fe0f6416792ba8eb31e6409c876719061e640a18b250e7227f4cbc93111e023c8c77582bf1e8e080402780d3117e00d49c380630f2a118c23487591ea60f647a849fd8ece320c3cc8143164a27f436486cf060e0bfc1ab8cd700363b5412e4cd78286072c39b805b301a118c23486a91e46335c7ae8d391eae170c7ad4d398dd23c047a98f511eb614249c44cd7a7a2071cc734c83807e3b22592c1330f3127f63cc89fd32e6117c6e149fd8d4e1e643b381cb0e6e1b2c364830705fe193412e801b13fa603402d49fd88d656ba3ccc76703961b2c364879913fa1a9c5928145007a65cc32690d6964b1a9c36586c905fe34e459299e5096a1184848864d02460982592c6a71b4e1b2c17f8305204a3dfc091809921224dd425a8351297927f60e587370bd21e643b389fd02523d64cf280571d923d8a4fec1cb0e6e17a43cc87671b4e1b2436786eb060e0bfc1828145007a043c76493d71db20aac0bd89fd06ae40947ab8f471e223d3c2e4836919ad27f60e58145007a016c4fe825d213e))))) (q (q (q (ReplayFast.packedGroup 6 0x373c7d08481299601946d34dcf894250942198f9707ae4fec7d148a985be4bb217dced7019212547d98f99115e3e240db8fa3013211240568ecd1f2202dc4548dcf05d20b947ca8f8d1f1e0ecc1a2863725aa4b9c3f882fa91533e447d180c91f323e9490693771f1609ac4544ecd892a03240db8fa3013202b47cc935905be3e347668651068a2d6a8e8d571084d3ece7d193b507d23e6c1f08f9707ae3ecc7ce847d1da63e742268da5115e3e247cf85c90952215441993fb1f16408e9c986b09f674ed40649022915706dc16182cb08573dac7c8434584ce09a47c593931f21085695693ce836f06dc21e842b1f3a026c7c981431f3e47042258f968373118c91141b788563e740db83451f3211f47cd83e909063e943478f42836f10ac7ce819f036e3e2410a8f95038606fc0e38f85298e3e847698f9f09fe04640dc879c842b10ac7ce8da511563ecc0db8f89042a3e34028819f05a647447c281c520323e828e8c2151f1a01442158f9d1b4a3ecc0cf82d30f024b9c1988257001e1d7a7d9c42b1f3a36941a28f99042a3e34054806500c2023c7cd8f8707d206f40df81c11f0a3e547d090eb09fe10cc337c4631f3d06e642d88dc836f10ac7ce8da5042a3e340cf81b7036a06e43378f849b4b02e430148ab8c5a0d147cc842b1f3a22bc7c488ab08ba118c7cb8f9f0b920d147cc997508563e747cd83db220a12a2455c3451f3202a421c4345868a3e1445581331b493c0e21f93cc9b4b10ac7ce83451f0a06dc7c481c51f42170c7cf85e7088a13f470248ab88563e741a28f85037a3e1c030819f042a3e3402881b71f1202e40e18f9505a607147d0843d203119be7ca8f87298e0b4c1989322868b3b5c301842b1f3a02e46d28344885708547c6809b115e3e247d1842b04ce3e4c7c5814326ee04c47cf846123a23e147cc883f24560d12215c42b1f2222bc7c482151f1a026c4558ed31f3e19bc3ce8d3d1f0a482c1a28f9908c23ecc8ee4345842a3e3477883451e05482e7d182151f1a026c31b920b1f320074cb848ab9dae1f34337c84323a23e8c10a8f8d0136483402d866f003a482a337c42b1f22210c8e8939311563e8c7cb9a01089e19ba8e8cfa3042a3e3421e846b08c2119c7cf8f991f2e18dcaed84fd0a024c447d0442b9f4622bc7c482151f1a067c13482c7016e4d8c21e846b08c2119c7cf8f991f2e18dc1ec996f23a2122c3e68fa11086071421585011f09482e316863724163e629b1c2151f1a3e8c134809b241a016c9bb8f97340200743158b590886481c7cc5311838a3e128eec6a71f49474604a82151f1a18dc24582551f4207140e38f851e070cc47ca4eff8cea3e6a768c0b70c0722bc7c44345833e070c0df81c71f0a531cad48fa0842b08541a28ed0868f3bbc7ca42159da63b444578ec7028a0cf41a382151e164d8c81b8f4b0d5d085645781451f3e3e14768832f1f12180c7cc85011de21e7442182151f42122c2e08eff15262e0210aced1068e0cfc3018f03042a53e49b195229e0707047c38f9523a23e3a768c603014e096ccbc8f0b1f1e3e647688f851f26050c7cf85011e06071c0e08f951f0e47461b48b349e07180ccbc80a704b6026c00d8f0b1f323b447c2805b1f26050c7cf8501115e3e247d085c1170212e42f34ed19f1e070c0de81c502663e547c38fa11f3e0da427e8b348c073cf476899791f1e018c053825b0052006c130804f013622bc02d8f89087a180c3258f0308c247747d28f9f1f3a3e541688483017217249f593c48c07029c12d801b0136016c21e88af1f1265e47c78063041a3e2c130862d033e3e643018fa304d63e4c7c881431f3e14043538f9d017211fc2168a9d107e0b3c9158f95023206fca6346039f32029c12d801b0136016c21e88af1f1265e47c78063041a0864130862d033e3e94301848d05a23e547d1864d0e123e4c0a18f9f0a022a7421680b9107e3e74915920d02326804b8394c726223a72768ced1013609641978111115e3e247d190371f2209ac7c98f8b007e4ddc12081430bee3e7c7eb845d241a3e648e88f9c9da322bc7c4809b014e53c412e82611f160cbc7d1826b1f263e440a1835f06163e7c7688f990a023bc48e8879d1f3a210c77f86a7091a3e929b1ced3014e09747d198fd1f32096c197862d033e3e7c22481231f0a140408d879d1086576c2168f9708fe48347ce534f89fa65342cd8883107d4d362c084f488bf117c91153498a1210b2988c74126214c8e030875ea62b00347c7842f0c5a53e2988c1c11f41490e197825aa3bb192c301c215041a0b9c30180290042006c457805b23ba3e64781843108ba3e8c9f886293402051476893ef1e0d477600d805b087a08547c78fa505a2096401280210c5a1234921842d262247747c25311907e48ac4578f89034655c408c80b70172531c7c88f9d037e4a5e25a9358a48700948ee8f850a023b5a8f4c2151f1e00a401082d11f4a47a49e88fa10a123e64910c64b1e8547a616280c71f2147760e18124a3b30b141688f911f4a033c24b9358a3a7126c7d050379f0a22bc7c4834b018e0b6c7d18099065e0974316870d1ab6016c21e9037028a584c23584631f2e3e747cc83d908fe10a441f922b257e046c08b8f870a1203447d0802b03821804ce38f6aa06f031c02d843d115e3e247d1832f0286) (q (ReplayFast.packedGroup 6 0x3e44768832f1a7a3e140d8802504be448412d408587963e4408b8f99012a3e9431d84311a7a3e140d88509011206dc1c98085001243ac1978ecc87270f2c7c881171f3202547d2863b086234f47c281b707260e541978eee8863045c7cc8d3d1f0a034416c82dd1f1e3e541989045273d02561e58f911a7a3e140d881171f32142404480d105be025421843cb9a7a3e140d881171f32142404480d11da20f2c7d28431878a4b1a1e5ced11a7a3e140d881171f321424044863b1dc209421e2c06300ca3bfc7c743939a7a3e1404481b1022e3e6428480d1258d0946a15996d085d039e07383c51f4a0e4c7c68d3d1f0a06a403081171f320224068801f036e0b7c04a8251015a033c7ce847f1f2653943af8fa1065e0cc48128f9484a30f147d28d3d1f0a06a403081171f32013c044847b093a128c24b87871f363e847ce884304a1039e1e28fa51a7a3e140d48061022e3e6402780891f223b4421887871086039c24e84a3092e3e6c7d08f9d04a30f742848f27084d039e7c88ed11a7a3e140d4808900c2013c2188787110e0e4c7c680e706623e541978251078a3e940db83cb1f420ebc08b8f991a7a3e1428481a9004e1cfc2ce85430a8e11e47cd44319a7a3e141c98f8d01ce0cc47ca832f1f2209441e28fa5022e3e640db848b1f420f2e3a583ae81cf3e441288ed10796045c7cc801f036e039a128ced1078a3e941c98f8d1a7a3e140d481171f32022406881b701560bac1728f951f1e0cc41b482510796053c24585431f421a942db43c587263e3469e8f850352018408b8f99091a0f1440e80ab022e3e641c98f8d0c7634f47c281a901a206dc16c82dd1f1e3e5410390d706d20cc4851850111a610c47d08f9f0f8a36943d08f9d27fe053a40ec1171f320e4c7c6863b1a7a3e140db881d11a23b441ca8f911ddf0cc4766cfc31f29234608b8f99091a0e4c7c68d3d1f0a06a403088d1078b0f147c848d19a7a3e141c98f8d08623e4c1988f95022e3e6424681a9011201840278785110a207431d81b72b3910c608b84311f31207608b8f99091a0e4c7c6863b1a7a3e140d4806101120344197875f072b045c7cc8d3d1f0a034400f81b7015e36940568f9d092a12447d088d11f350e4e012839507263b44ae48f9087270e5440e802507260f2a40ec1171f32007c0db847b091a11fc7d28f9d05d21a8606480ac872b00941ca843b85ce3bbc12d4395872a3e8a218c48d079734f47c2806103520344044875e872b3e540a381171f3234f400f81b707960ba41ca80e788f611fc07380ac872b34f408b814707960ba404a86450c5a3e140d480611f32013c04480d1004e006400f8025036e3b1c3c28787012e2074421922b0d424e7c7d084a3015a039c223842907ba3e6c1ca873f0b6e1364677825a872b0e5433a8f8e87976394ada864d0dae03b208bc43b0c5a045c1978d3d1f0a00944578f89034610c47ca83311f1a3c0412d846107963e72218cf011a7a3e144578f8903463b3421d801f036e10c423080591f3a3e8c0568da505d60b741738fa51f2209147c64f01804e00647804ecd9eaa3b347ca4f55812610ec3168117065e34f47c28027004a0cc47c6825b07963dd2766c47b004e007c0db8dcf015a0bac7d292072005373e02c80c91f663e742408fa08cdf34f47c2801f036e373a21dc0270cde10ea6e7d3d5019e3e549ac83311f1919be69e8f850112034423d849f0932124c7d08f9b1f3a06c40328da5258e34f47c2849f1f42009c27f866f086d045e08b849f1f4234f47c2847b0362124c7ce8da501a2022424c8f9b00ca1d7a08bc0270866045c3ce885b087a22bc230845d08c63e247ce8f9f0b923b346e78f551f21045e69e8f85022e47660d18602822f34f47c280d1022d3d5669e8f8501a23d5416f82db05ba0b647d28f8d1f2a3e3c7d18635279e4ab43cd9406a08b4acc9e74f55803e06dc7b547dd85b61a86012924288574b941c9c32f04bd09463d3881d0fba1e8c9738207066209e412882f107250f16768863b2a7a3e2c76c80131f390d1e0db82690855025600f81b7015e369405684971f39022616180250112025412d40e781923e7204ac3c51f4a0d1c7cc8089012a034400f81b71d8e0cbc1908f550c5a1a7c350834f1f46039c26c8f850b6e3e849cf88d10f3a3e6c421867526923e3c22391d91f393d5604482c3004a09721e2c0890586009412d82d71eaa3e521a3c089078a0d1c044802705ae48847d24f559dde02221e2c0890586009412d434f8c8a637a044cf8d058e3e440db801f05863dac7c68f551f3a0b347c782c71f220b4c7ca82d51f4a022416180d1036e3b1c2518fa126220ebc1e283ab065e0c847c483b1078219cc2e1986b069e41147c2531185aa1a8c7d24f5585aa3e940db84971ea947668ec82cd1f194bb63a686d10cf104be0d881a71f0a04bc7c4510589063e6c76683db2209428e16a85090c76428a905c48305ae1e028eecf9923ba18cc7d151dd9f320f6423f843d1e8f10a441e885511b9373e6d28dcf1dbe3e626e7c43d0c8e23747d0464787d210f42e48ec71dfa120c7d28671241e373c2ad8f8b1e86191c9128fd69d9b36947cd847d0951373e7d1826b013210f46e78f471f29373e2e48da511b612c43fb4dc3894206dc16f8dc31ed5369e16380b70406094c3e292ad1062) (ReplayFast.packedGroup 6 0xfc106802b0c0219341a8870d1f0a4c24cbc92a503463e447c78f951da23d7a128c683042a1944122811d1f3a483406481b72e0e094425a994884af0b2c3c042519f4604747ce920d340209140648099036e4a5c7834245823a3e747d182151f3248347cb84431da63e7c064937734020bec7d084fd1c125c1c703411d9dae09144f082151f323e8c2238da5091a014c04c88af1f123b7c42a885b107a10a421683dd09fa14047cd8fa11f0a047424d88ab0f0d091610a8f991f46366c7c880c7088e36942468683013222bc7c481b70ca24d6412282511f2e11a47cf8edf10aa20f4214842d07ba13f48e98f9a84a308547cc86830ca209147d18099036e366c7c880c726b2111c6d288af1f1203a48ee883d1f42215424d921f1f3509167d18d9b1f22031c02d8d5b1de90856341821509261aa210acfa30132007c10a82451f2209a41358f8d1f1600fc106802b07c20fb47eb4245842a3e8c04c88ab115e3e240db80c726ba3dac9ac8f8f05ba3e3403182071a7a3e5402883451f0a069423083311f3a095c6d292e7241508567d18099036e08547c682451f22031c9ac4245842a3e3478582451f42098cb6a42459f46026445588af1f12091421d8f94848b123c3a088db0d1621243f642159f46026445588af1f1208547d081a7048a3e5413e8f911da2094446d427d842a3e841228f950e823e8c04c88ab036e031c9ae8f8f25aa1f3440f868c848b123c7d18099115e3e240db8e9f1f220b747b542159f46026445588af1f12085404981a503423e542aa8f86842b3e8c04c88ab115e3e2410a8f911da2094446d8f95048a120c7ce826388c23eca128c0511f46026400f87f10fda4b9ca1482532a6e3e6c1008f8b07d200fc01542159f46026445581b7018e4d747b58f8f05ba3e5410a83311e79085696a87c51096031c00f81b704a2098c40d821484c74b543e292d9040e0e1413e4251803e06dc3e382159f0e4a542a1855f1f361224775847281230b1c23f84470c6e3bf442a883d25ce4f02005c00b115e3e240d182c700a23e8c768809908a240647d08fb300b21174048848308fa3e947cd93d10c8e3e5486a885881230b1c028921080170b1c7d180650122002c7cd83e9093208547cf84511dfa2154973938b04a5085603281b91f3503ae23f81a3088a1404075800d153903ae22280ea825f127416f8f6a823b3e240db81a703423e847b18f86822f22bc7c485c91e3903ae0d1850123a103a623f843f2695039e4578f8908fe128c7d08f270b863bf204acf991f1a0b1c6d2847b1db23e942518fa11e4e04bc78b996e811311f48894085819e22a200fc027022e3e640738f87003e11ec24584851f420e4c7cd401f8c06047400f8fa5078a02147d0809501d634f47c2808901a2068c963401f810a3e8408e809501d634f47c2808901a2007c0db82151f2203a47c481a31ed6126c7cd8065258d03a608e80851f42039c7c382151f224e147ce80eb01d23e3404481171f3218ec77d971729cd085608b8f9901d23e3431d80851f42047404a80eb1a7a3e140448ee123b2094208ec0eb01d23e3408b8f991a7a3e140448263023a0b847d2863b21d63e5416e82e31f223e3c77090d925aa3e743e6884329d234ec7cd85b11f2d047605580eb01d23e340428fa1022e3e6469e8f8501a2021c6d28ed11f3a3e4433782df05b204747d28f8f0f3618ec10a42e181d603a47c68d3d1f0a022406882eb05ca3e547c781af06624daa131c0eb01d23e340428fa101ce3e1c69e8f85011203442af8f9b00ca098c1708fa505d63e540d7877c85c3039c7c380851f42157c7cd854301d603a47c681171f3218eca764263815603ac0428fa11a7a3e1406880871b4a3b447ce8f910cde04743ca884b04c503ae69e8f851f26045c7cc850102863e7a074c0e901d60b6c7c88ed11a7a3e141738f95035e4482075c0851f4203a41708f8f00c6022416d8f911da234f47c2804f05ce3e540d78787109e098c44787b5015606dc0758f89076606bc84885ae84c7039c7c381171f32150c2af88d91f3503ae07482e11f1e018c04482db1f223b4469e8f85009e0b9c7ca81af0f0e213c05580851f42039c7c381171f3203ac2808f9f0bb20f2c90c8f9b0a862362075c0e905b63e447688d3d1f0a0b9c7ca81af05c23e3c031808901a2009421540e9869a02147d0809501ce3e1c07580e91a7a3e1404480d1004a3b1c4578f89034610bc7d2834f078a098c197875e885f045c7cc8d3d004a096c7d190371b363e421e5c49b33cd0e5624d83938abe11e21a6c0851f42007c0db8f9d092a1a8204ac01f036e02bc6d280ad092a3e72042c025010a3e3404a82e7248602147c6809505ce34f47c281b1022e3e6428480e71f0e03ac074808901a20094763939f0f3a210c1c992e500c601940068f8f1f3610bc31682630cee0d3436e4393804a0e5204ac0851f1a00947ca809507263b447c882db072b0e54316825c87273e541c981171f32034469e8f85012a4e7c3ce8843259202147c681b10a12039c7c380e9009e022401292e51ebe00347c7842f05c218b41e282631f4a0d5c385874113fd0e4e08b8f9901a234f47c28095273e1e7442192c9010a3e340d88509009e02241c992e51ebe4c521c9c0e71f0e03ac7638ed11f220b6ccc3862d072902560428f8d0fba))) (q (ReplayFast.packedGroup 6 0x1bb43698e37069a15fc17d8d73062e0e341a88337116655fc47388e90ff6202419a8b751936099c97b4337871a0c5c37686d30b1213fc2b28337028e201c408834e86a30e34a309633118a16244088565028e0d3ec8c8c9a85f7094c12b8e370a2a518446191f505f60d3c45942fb84a6162417d8257069f0e346b242fb869a15fc3698565028e094c71b870d04ae0bec1a78d650a2a39ac3419461118a204418b837304ea64e21a7c57f1cea363ccaf969d28c258cc4628589102215940a3991919750d3671b82fb04a61c341a68e751d4a5a742cb995f2c650d3671b825704a61b44313862504420fd41a68e5f193635cc1c692f724ce22ca1a6c51532a65a4cb84434ba44e5e021a2d979241e194217dc6ed05f6231438a8667068a2e021a3c0b725510d1637687170a2a2dd2198c33709fe22ca17dc25704a61c9c0b086df0e121bb440882fb0662359418b838d1c6e145426294612a3258cc73588bb1186045408985970be2201419a82d5067b552c45a827b0f4a0532198cc0f06f20cc472f833d06fa0e1c6df81ed268d0cf6b76957e866320443fd86d30afe35cc1c68c9b25f2646407781470aca15a424d985485f7095c3fd96d319190b8645a838d028e51c4b19427d8cce2e02131c3871bf1095e3868d0284a71c247284251838e16d2122c2eb29b50856922830a836f02dc12b412f86ee0f4208bc1bf319d039e04e825a812b08347a240918b86166a00fc5190a3e36ea009c43d2445002e0db8fa30132004c7d2812f003e002c7c882df0d3202b2005c01f025e18b40058f9900263e947d18099036e02447ce8497241a02b47cb82e905ca0bac2218f8d1f1e3e5476982691f3e448c79e4091803e04bc316800b1f32004c7d28fa3013206dc23f8447012a0ba4056849d01ce3e6c42a83dd33f1007e097862d00163e640098fa51f46026400f8ec7013a031c0648f911f3a11fc22380911f1a192408b826b1f163e4c01f92a3041a0cf4015834f1e8a0f5c1f78f9708523e6c41e8f40822f04bc0098fa501223e3432486451f46031c7c880c91f3a002c7cc844708fe22bc7c481b71d8e08547c281171dfa21643b188db20be3e5210ac0911f1a3e8c0638f9101923e740058f99088e11fc057812f0c5a014c4578f89003e068c10a8efd10aa2164428883d0ec610a4074842d11b600341ee8f971f2a223c7cd804123d2624a10ac12f00263e940648f9d018e3e44057809f0c5a002c7cc8fa3115e3e240db85b90b863e8410a82c926423e5210ac1a3088e11fc02982151072223c0068428842b111c23f92868123002c7cc8fa301923e74223847f018e3e44057809f013a04bc3168099115e3e241a382c7048a0242097c00b1f323e8c04c88af1f1208547c68637025e027404f80af018e03241a38f911f3a0244163847f088e091608b909732dd04be0058f991f4608547c6863700263e9404c88af1f1206dc04a8f91010a0b7c0978f9d015a3e6c23f844709460f747a38fa0812b3e3400580131f4a3e8c04c81b704d209140568497012a3e72122cfa304d2002c7cc863700263e944578f8905ca0bac7c78f95048a4b5210ac00b1f32004c7d28fa3013222bc7c481b705d25ddca7c97bb29e20d2c7c7801b1f160854056805b092e10f478888af1f12004c7d284971f3a128c7d085c31b4a11ec031800b1f32014c257901910ae0b143dd8f9103b60ec4c4c421580c6002c7cc80531f4602bc06380c91f223e74162828904d611fc954400b8016004c7d282150942016421c400b9f46004c7d28dc31f2208540648f9d1da2026400f862d0c963e34163826900161fc43fb92e710b6094c10082031f1600fc01583e107d23e5c7cd844d243d002e1288f8f00263e946e18f911f46192c7c68269058e18b410a80c91f3a3b444578f891a7a0bdc7c2828700b209547c58da71f3e17240054255807e4ce2128c0131f4a370c7c88fa30c963e3413482c70c5a085476888af1f1234f47c281a31b9e3b8a10ac0131f4a370c7c884a11f4602644578f89036e02b416182e905ca0bac7c68f8f1f2a09a410382150c5a094c122d2e70fe2236a10ac8af1f12004c7d282eb1f2a06941728f8f00c6370c7c88fa305d23e34134805105863b4408e8f9d11b61fb4447847d1f360fa47a140139f46026400f80130c5a18d43198f8d1f3204747ce8da5090609147c5803f041a53c4015809d07ae0fa410a8f9b087a444a122cfa3002618cc7cc86351f1a18b4122809d1e0a0972122cfa3002618b43198f99023a3e742418da50c6a3e34a7c8f8f05a202644578f89036e085421e845d08c63e5c7cf85c9095e441442c84990ec64d647c8826b213d085602d94bd1d950476064916480273e8c10a811d1f3a48347698f9f04a23e340098f8b04ce1f2a009c11d1f3a08547cc848d1f4648347cb844307b210a442092ad048a09447c682d504aa032404c81b700263e4469e8f8506623e5416e84b5015909560648fa3036e09549e782691f1e3e4425a935c84a309444f08245042a3e642468fa3023a3e749068f9708860f6421488430192014c04c88af1f1206dca7c8f8f05a2098c1a587871da24a5c7c84263a9f23e3c7d195e32bbe3e4415d8f8b04d60a2457f4251842a3e642468fa3023a3e749068f9708860f64214883d00a61a0c04c88af1f12007c0db865104a2) (q (ReplayFast.packedGroup 6 0x16361bf831723de588481688c5119e069c069977d102220ac96491eb06da0ed43dc8063058a058c9cb80b72b6616340ec50d7893a11e286ac73b1046239c1db909125191e6e37a837f062e543419487f910061fec40292e1119e208c705836d26020edc1da82c724e2036405b811925a21e6a851d5752be541ce43f887d103223ac83943a98e76124c1d4509f876e4c4c9825037a06e189284bc275335d2a46548832ca06f516c11c862a986f634cbd54a9f953e1ee2534cc3714d203dc6684a9198c62a4407b8d7a953f4b247884a6ba06e2a7c1c68a6aa123072cc6c5073aada62ea515c6f11455417e6b28577150141760588076a0a741e482e861520e541161bf836ca06f0e141bf8a7ca063074cc4050259abe147c6b2501983a6601a7d9ce51157a384c71942d381ee3eca167c2d3059e44ba801c16331010caea96832a9f870e14b194fb383a6405a5f6ce812d9a2b925e8cbd117d91f163e285689f630e343a34faf871a22ca7d2c6f50dde34827d1cea91d693e86081810b00553c5e0d08f169b5303346d440eb817203aa76fc0b91dbd3e7e2ba97129f3b1be4b7b4f9b8cce66b27a3c7271e8d3e662bc94509d3f15dca1b44bb8b023a7a1b9c4bb06e510be1b1842e9e0711fc7814f97855e49da77ac0c71de916ce2ea85b29f2b17fccce4195860a06527c9c4fd32993e460b199449f1f15f4a2c4f8d80be3eba0afc1bd02bd3e2e06194208a8b1cac2a24f898dc6513a1dec6e307793e1e372943a9f0b1b8cb514f758de65bca7b1c5792d193d7e37895c49eab160cc604f478dca5fd27a2c6e52fb50a8e34082a29e831614b454f3d86ea62220efc57f03bd39e62b88e78863f0c7cbae4e138af25b02707c6652d1d380e7018e130b26383a793c23d0482083ccca40bf817e50821a8c55f06a13c76024927a9e2f02c4cfd4f1183526612785c37931513c1e02383e3082d0efe1df873c8f33110c3cc4f0585ce09823cbd1070f2e20323fbc7f705813c062c994a89dff202419a4efd8b263b2a77dc6690e0210842f6824b0c813bbe37f99169dd70974a7b98cc9dc711643284ee1861266fa76cc59333fd3b5e32c868128893b4e98395889da30c143fb988884e3198412582709d9b1344b9c4ecb83a640ba763d443268e1294aee4e9f8a5e13c217dc58306ee52cc17d429385261c4a745c53128a539d62c1924e9cbf03bcbeb4e078dbe58626e7c583255d18fe2f6863e9b870df4b504da9892e09126d3c5812d85369637594a49b37198c125915485c30dd41704d8781ee64326b9cd73221935f6b7d94b089c7138c8864d7387ea5a94462967711851a8e0d381a511c516a605685a90d464bb26add4050acd352669e80ad0b5640c269ec5a927cd0c8e37086e31bf503960728322926324c435847d780c61f5a69dc5df03093396a1390989963160c2f44369a25e0da48994c5b8dc6518a3e3c7c70ea12f6e9378334965f1bd44fcc6df261d26be116861a91b71cac18b88ba91a7217c372981911752346abf85bb0b7a444241bc03307fa20dc03a461b8dca22e439a88991006186a457c681046222543fd861bb3b2186a455c5eb0d6a414c33d48a9870a580ca309633119e16f44159880910f3ec4a30487182420d72427d9a3165d212628c9588908307142da481d870a1d1a40dd247025d1fde11e933d04811fc69c6867e8fbb11a420947cd83460762190c6d906420c7cbd547cb8cb21bc43f747c7879e0f34a6c874e8f8b055c0ae81c10ac51df63be8b6880df01bc14589888f2f0b9c9ed477dabaa2d82390c0bf25a51a962bc96108a4b1a44af3408b8a4a21bc43888390f72109c049808b03b11a8624585c109fa109ccea85248d330dfc1c68da88d1b124423c468ba75a4ac49cc4279840e1e5c13c46198f7e1aec30c466f86ea666a324c0dd02b1191ec218ce48c8b19fc301c49d2a3518067548ec08b3b168c45f459b845a0f141964555af92186a2a5c5ad038e2032250c8950ff6440430d4451845a0c443f744478dca481221dccb3161e2ed4af28cb48863662c7ec920f2a7d10be29f87070e4110b618286b088571a549e544298d7647f21f6d74f0de61bc474589f92fd90f9e1bc8196878b24fc30e43938b0217a21b9c1f928150d460e097c4869f5eec33d42fb86ee51aa170c30507990afea3683e70cf1095ec7699b70159094e2bc80f72a8613aa0f5c29d268a0c9a08ac40b293e13ca089c2fb04ae094c37686d3022635f408a833728c223143fd92f7194d045626d8161194e514c1c683170a1e58cc816957b036200d406993a08227044c17d858504ae094c36994530212143c08a82e10b12158c36982fb2e7257ac1f18d59021226bc2c28475069e363c20b8665008e5cac62d834917b60de40ce82c1057e0b640f5434f8da60bec38297390e12090a170c25304ae0bec2c2811302121b4ca29850f022a518446191f50e0a5ce4af587090da2353caf986831a920ddc0f6819d008e090c20b84770cf10456a3088c323ea231443c8d870992165caf98d4906ee07b40cb81473116152a089c2fb09b6095c12981610da60c5c1c682e128a6143ca30902d2c66231408a81130b2e1fec4088cb13256646497b814d006a565a1a6c78d01f90b8617d86d305c20cde287945285c30bec369858504a6095ca3088c510220b8217dc25704a6) (ReplayFast.packedGroup 6 0xdf487551b5af3631f2704ce150a3238227aac1bf23693a2e2c28f551d16042429881ef273e17a42f180470aba4faaa59d9f1135d529637989f8a7430304969505b927e48123e9c22b2bca0bc444e87d3274133d63408cf49da7162c7694cf584624b9a191d99906451a5e4329a048b530b8ca1f43239bce416c44b83230d2e53ec29285a9294a37dc6f794a9294237cc67a86592fda37c2a54c69132095296a7d85a1288b4aacc7b9444a0b71a5c19183770afe1a44a7d873d0d921b2c69e943f0e9a19e41ce855f061207c4cc48ec30332663c35641f386ee15fc0f9873c86470c8c82d8df31bda31d47098aa08b5302ac04f80a90b5152863408beea91b1a44955874d0da61b443858565297264ca82dd49f0d2d225e2bc8aa083e73ffc2d086cd0d9216740f943238d2e15fc2098d530646527cc6a8df70a8237bca508f670e7a0de45f78681281a1efca80948d112e131482d823118f152866fb98d5281a3874bf08c751bd20c44a3895f8a93f1a442d0943728c64aac369870b326652e4bbc544583f663aa67ad40d19ea5112a48c22d0bda0c3cb779646a91f14f4c0b547d84ea64ca427c84f18a151c630b86112ca93846bf68e10a7ab17fcc744f5fa44663a2764c6f106221fbc30b8f5e8d2f1a5c1918de71bde37ac2b884c7042e37c42f687030d225b84a1f858906fa085c6f88d531bd650346f486fd1d924f52a15d8ed285e59a29a9c2e3043a473ccbe51c7a7c250acc99469786461a5c6f34ec9862231d234bcdeb1aa6471c10bd107101a071c34b87090bfe662c7ec999f241e473c23c94c92cc263a410b801d060e3b2439c93530d59471ea068df31bde131c6f891c719e627249fbc691326e51c435453d591624fdc409846f06d609d49f051c78de217b418b91c696b7199c32c8b5aa5db1a44354993729f64bb433c93d50da250faa38c70b2a1e4f9e9ea874ca39f1b4cc17938127cd471e3b288c32d49432e8e791c70a8e432a706c5151c1938766ff98031c3951ae26b99590055518e2bd85a10dae1b442b18671286d516693585cd28a30df42c492aaa89f17e4c99543b8b423ffc99094378b421d322d4c4750b5150ae3029960a85331d46f380f71541505e2d09779143a336aa06c72b1aa5501ec68819c867f0cfccbc5405898a316a96bc37725ad4ffe2529240a7f703dcb1153f9ab9a020a9f9c65d27714fc62bd873ca7df15f4a3e51bf88fe109a8d8c54308f1452e8df914b0c6e46c26c8c37f1b2247aa9f5c19729de064a8d6c379057141fe8d6907ea7cb14647695165861e45929e7c5790a2a555283ed1ad20f94f2e2c09a029d8707c4c114e2180965eb25d1c39d0f8d2d765ae8ba31d8619a47104ba38cc6197470e4b5d96ba2e7c32d8ba2a78b19e433f82e504354f0623791e6988b0c5c1888c449f0b3e1419486bf0d8a592a22ac66908a94e8632e91e4a73f161427b53978da251a29c5c5372921045629a8114a71317f41068626a70b0dfcc8b95152209306618887fb25ee22ec11085eb0c4d303ebfc8c190a2a303a5d9c51f17654d2601e805a976f2bec5db529f80d2586a8efd1df1ff202ec7f851df816602d48b451d19ff605a487350ffa1fe17248ef4fd588ba4a7a6c3c2891fa9096e3a683ae81cf00fc106825b00b6027404f94f101ce4c647eb4a9d9b0e03dc19540e7807e096c02d809d29e21a3c073407780ee12b2073c03f04b6016c04e94f1041a4d24073400d953a00348e84fbb80be01947dd53838dba4e062ad849b305d4df60a497dca41702e4905425b841a096c9bdd7bb2b921aaa7d2c6f31f494c7623e84a900ef4c7403b536b8b0213da8dcd1ed09e945b68b7850122d945de28084ff22ed46b68d6850909fe46aa8d6d1ad0a0246e29b2c4e10d414d8e7d084f2a6bf13246de440189c200dc20053598dba135e26c84d70055096e12d820d1faf00fc12085f71fad096e906820d04b65724bdd86ae8feb0ecc3fa425b84b600fc22e868f26914d2e28a851f17014d2610695d704814c2624184ae84b74834106930904b60ba4357534581c24262991c5e90376178297ec13525f94c863a885e31b52178222ac84708a9264e1b1870713254c560228240a62712fc35653118e4e1cac6ce530f840e0b3413d53078c0e0a0c33d52e78dca15e407b958a81db136407652e580d657ba96cc4ff1e210d6e0df835aa5ab37c471783f91ca548162f6822d24094b46b868ebaa567163c2c58e0ca3ef47bc8fb966ea563445c1339134a55f1c9ca475059834e06c482c50fba55e43ec2df8e1681cf039c02d52af8b82385a952c23113b94a8eb7d8b17252f08ac1168bbea50f010420d527b9c6215e455d5277995e1454651527189461ab2937c501328d499e0c9819d0afe626a927c2310f953f9e031805f1fcd236646c935f328d40de81b98d3080d155634082f10456155283dc4fd09fe41ea926ce550d02301a921c6810c5d489e11695630cba5da2910c3791575487eccf85aea4331cec29d9476a4231c2c2d08750a40b197430e51fd8dee163c9344bdb97b60eda8f4c1d30292203a8eec7290e5631628ecc1492089474e822924d2785203e1bf880f2089459637a9586a2471b7cabc5121a0663572889c69f282d441637886610e293e7e1c2909e8ed719943b58f9ea203163c7e150ebb26a0eda86cc3670289)))) (q (q (ReplayFast.packedGroup 6 0x4d641af8e7b081e36a431393890246026477094652bab12d4ad4c42b0d512a7686e84c7098a2a7465254658c9a4d6412c835f1cf6103c6d486272712048c7708099231202b2091c35f0732048c1a94a9d8d8a131c2628a9d15954f26741866116f94376a3284e49b5302646d4812128b539ee67786e90c4a18ac36b86d121b9372622e95a89b7f39ec28c8e68803f007c6e485151b7d4d66326825920560264190870d0dd217dc20793c931a64d6421853c98c9a0964ab7902b081e4ce47ec4ac1ad2a2b029b3c6252792189a9b1d36705790f061be83c1312d17f62fd80990c4a1b5c2fe93629b531b646d4425984b25716ae28b532b9319846f855c58cd6197c5b555b9813218ac313841128b54e269c497bb320a08ea6d4c6d106ad33beaad809906b364142168da905c10d5e1ac8cef06ad56d62c985ccab5f17f47d04b51b1662d42677d3892e490966326902b2ade01342fb870d013256bc2fd978904b233baad7c04d0e1a10541f095a981ce5502584c70b07462c226aad461119e20ac4628811070a221c6aa93269c5f15d4717559d81324fdaacbc51f1cc9498e29a948524c65272ac1c405309155ee5c686611d59550e28f954332ed55e632c86672fce147c5bc55759bbe19845a55521897207ecab695212816128c2ea55718032020aaa1c66116ed54dea9b9542aadb07ecc06541fa83e4d1a70dce1b172954fec368b8caa770ddcb8a464d8c9a54eca9f55598cc23a62aa3c65f1d894b469688ea4aa872e843308ec4aa7f394c3308b68aa7719643338b6aaa6f19643338ba49c37198475b4e0f83c20ddc2bf815320ad2d6e014828496b3383c5ad8e0f1c362d6210ec21d0cf954563869514aa6713040c280cf07a50e4e29881fb0725548ece18b74aa43026492386b0a0af415c0cc456989a215f43e280dd0ad154567ec868f155a64148ff550d86ee54eaa83c57516cd5406ba88b0ea9e7026cbd054f1808e0672768c3751da153961d183a10979531ec5884f50afa16b2a5ac6eb09a21b72a50c09926b61ac2677c6eb23da33ba326c68f0d521c342ff864c897b12d425e80ac8c9b662c7a4864c9cc364044734ca78ac61cdc36e4acd959a3984a438ca6a8df2dc428c8b74a46b3ecc64a427da46a5a7428a851f04f951761d080aca8775fdc61845d58baa1aa298ac5b5038215a26acca7f03a635625abc2b9262a0af25aacb570a2a2d52a0ac2b331414df6cc984f0a6f31bbc2b7858f24813c7678e84f482bb03740ae4ed38ade3b4a9a9c5850db66174206945ca54b15eca1d44b38af617a42f185a309654a662b9937ca4c710147d0524f8af251ba1b9d37906e5471e97b94b5264d167e2cf84750ac505560aa80eca3730e6ca7251b5820a46e2890c727253143aeafc8b82a1430e64056432b898a03dc19584e6a003164c28c8d4e9ebf164c9f24ed7a8622b3a764d66f2daa604263ec57718f9225e44b8de69c430c3cbc24e15900a382a708ccfb1be53836966909111bd381629885810bc5380624792a89bf740046fd4d579c1a380267dccdf1aa637bc5a98f9b18e933de701858f0b2e381266fc3231be931161c691f525c222cc2c48c4506d932062c79558988b051cae84bf7a12e4eca5fad9792e812f160fa812e954b09d445542fb83ea23c417d8dce8d332a9434c8cde954f07bc9c394148d332a9434c8d3e954b44841bf903319f5213e85091b88647213cbe1832294871a449a9943e93931c0c348943f2dc2071c34894fb287e471c171942a909f37cc6f7884f21d65282427cec90a4a213c4e48def1d920c8c5218161154a355c5fb8577178a2a9ca06975f0dea3d7c8da8ed719012a9e5fa857d154d2f16a068cf718762f14268857d2fa12fde6228f5f17ed355ea068d57199a3144a6c84d10afa498a552c9cf064619bc6ab8c7b1ae63842521cec9109e27246f78323281a2a94679941714aa290ca63975e954f50345d78bf509a2498a552c66f201e2a92427cec90a4a213c6f786df281a43ac55381490ae6385446a92e106da0df440696df19035034640975f17f13856a068c3b254a2f12553d0eb139237bca068cf31c2a290c5538a550ade5d7a70ac9c91c2a15bc6f64e1586463b241bb8cf30dea5034084997b1c412fde5fb8e15249e31f2875d4a91d91213e4278dee9ebf1a4438485ff1ebe662a4e4cec921d62724af3869d2156169c38598ed248e50bc35850eb9d92273c19185811d92369c29890eb0b4a491cc9b54ed861e1f2aa0bc6eb321d3b267648df2a43f52846f750eb8b4e2872764cd9f064637bca768ec9294231d46a990eb282d47a6883854b243d43ae3998ded03a61a44875857d291a37a42c493e4a1d737b40e991e91bd6543c0a490eaa82f403c5504ed38a323b4a764cdef29da0c8c298941718ea354c76482171be13b2618886590de23b24ac384c332cd53b66f78c7533462d4a6b9c5ed0de21b7c6b951e99bd637b46a991e919e5386e3308e1aa9d31a44354510ba216153a9a9d353238d539e1fa80ef2f1d5396385835f0f8d4c86990874ca82f16042689416a9b73f440b59110a9b329fc2bb8d58a98f2a842bb8deca98b08a41158c7ea80f006c1424b098b4e1d42578caf1161138862c2948509e213dc26a84d3082e38840239406a97b626c09754b9a52a0662578c23115e138867108416a1d7) (q (ReplayFast.packedGroup 6 0x59ceb828d12acdb1c5430cc8c5118e225430c5669a70e0b02b30c6c109d136ee0778dbaac974f5c9ad99a50159307e60b8515183d591e74085151d39591611096b4ac7f3a942b98ada98f331e4290851b192d31e663c851518ed5866b5b8e2aaa87148c28d8e92957f2afc5628421154537ee26496189937550c64b8519193536a66d48dfaac470dfc8228163339531f663e8a549b770fd49f7435b86b61b72423d80f1b75114e466888d1196211c2e5850308a5540e1328b70a70b08b4b684bad821a0414a2d4aef95de2c1c1158baca6130c446674eeb9dd629b2761c6e532112d761ba8ec296b32d645ae40bb81764c22047c6f127090236359808c8013023c0044091890202421adc6d506b5498ea95926282b706fc0ad548f8b06523a052c09f0149387e1918e1e9f7701847dd43318df20cc2986c6e5261953d606d9968a3931b94a7a46458c8a19ea30cc6e10c314216393950288a3199c2284f6f81b24212440c04f1edd06ae0d591c8885306b4440408d8e5a10a2037c2ed00dd002604680088123069c048534f89164d3a77cc2c51df1586e0a1905099b7613466d56198dca5bba4eec72b13b9029605299c8ac23406ccc055fb94ae15cc64555efa31a464c21f919a95832b0428f96bcabcf5d8c72555dd86fa44421adc6db06b65de2aebc387230d4d7e1fc8cfc9cd30fe46af4d579aae146c2908e68a36b15bc2bb8ad49b774d7c6dd48978132102c2c285fb112e46d4015419983ea160cc6e80dd03315716084858507cd541e8f69738a91354d4a44938f1cf1383e04d8e0e9dc7541c5b04d1b9dc62ada688d5c51a363442ae2c51f0a323432588cb110a3e5baaadcca2d2b3b15cc5b25579b4162ae2abaca570af2321aaa8c0f73409550e28f96b0aa83103402484f6a5a35a14968415182a2047cc23552f9976147c64e5521a5ee5b4466c4d1b8a2a346a6dfc46101ce1942615d6b31b7d2f3e5e78c2aa9f35c647165359a6b238b2a50d69d2ce5312637a8c48a8df5a6c7255465aaea19643338b4ca8173a0c28f8ebe997b32f464f4e1baaf21c44aa197e71c354f26bd18c8ca77736e41bf8d6ca607340c2ba8cfc9037580c98141f1813a026c04f81f1075e206a9c4ca6d0aee340a9bdcabd0af238ca9b3cdab0af22a529b1cb670aee28b29acc579156d4d2e1c39430a67714d4a4e529d96c215e4516519d83f64f2a8cbd363057146462bc80f72a5d15a62b49484a1bb0524b1a4fa191aa47d4af983870b824b321adc5a106b61d427a1c0c305793c760da98c69dd715cc6804ee38ae6390a73dc6ef0e8939de11496929ccb350c20a4e2f8ff2201491e4dfd96565a4c58b4de18d7a13926e4cee30d5136f61d783d08d2f63d407b8697100136a628d85211cc532ae04c97ec96eb1a0cb5c9810868f47bc467882b23ee123cb3f9811034e0d1a549d0211bc128566aa8bca90e307dcbff469d879a0f3c0f2924681a35674068425782aa1c2c2c08b090a62095a326c6f30de232aa16dd4f905b517de022804903390e862fb954107c25e220aac3a10d3a543a090c12102020552311c583248917f6c1b940e8773135c2b143578da221c216dc25d05b60ae212cd34b28dd03465ba864d04b217f404c8623206e5d14b6380271e864d0425c93371dd60344216868305da0c8450a832f0a7604842368a93094636a4a0585e1039604d409e856d0af60d5c1a998e506fa051c1dc93c90a2a38fa1dcc74511da20ac1dc8dc91cca5f746de4dc98a2a36b2549d4a126462a4ca239a0d054e4eea6d4c53b093a128ca05813d227a464483b91972cda46725bac64d0bfa40ac3868dc92add188e12c85fd09724cdc9a0862316ab031c1854a9d89723b52311c64d04b217f425c8ee10c4602a4a904623a66e026405681e9288e61ec94e84790af62a722fec2590c9a02642fe85810bf6225c31198d316a347b4566cfa131dd2a762d185e4912f006420888972b71296e2b98e448c4719342fe86232b89225e2fd86e90132189436b86d11e39188e2fd870d205655bc2fb963e8bfb1c44326824304b217f452d8b511bfa225c3778acd0d624e2411082b10c460fd4ab5857b1539188e2fe864d159a4e2411c86a90d06296c5a898d326f6026431286d90da2516c3118e6b02425542566c2590c9a12fc9bb9446953b188c54e4a5b8c9a40ac2fb936707c21a3caeb45fd8c9a17f432685f926cd225e44b866b0cbe682c51c46238c4657245aa46238cd6197c28d8b848bfb00a400e823b30b10d3ea7c834e84b317f412c864d0c461abe20597908c474e242fe93590c9a09649f1840f07ea17e404c8623206e5d64a6a933b0502613c25e86af0d266142311d74514b6188c38b88c510be1fec11093390cf61a0c5ba98452aaa2b325baca5b0c462b34ca9900116e92b367328e7b09c9188e3118e2f0aea19845b0462396ea541c3308e4c8bfb09643268623081614d42fe4623a6b2188c52dca5b1cca14645ba4a5b8a3e145474986611701188e73b864d2712188c1108da926b25d1438b88cd111a23143fd83f52d7e296c7328b75308a40042c986830b9619ec25294d50d5d296e38b88cf1056231442f87fb21ba55543628acd064e296c6578c6b2062315a9c4d4470c9939ee3628e7a9cef4f8c3264b759cee19845ba4e659cca19845b84e7b864e32226d4c64d04b2) (ReplayFast.packedGroup 6 0x520c462930516de307c93b89191136227443288032f0229f468c93cf1a415e3eb7997230d02654c5fe481baf3a1c4cc0c88c52906206ab8cd4470af655b4209552fa8de54bab39c8c510be59cc32c8667171e570c5bc5673af1e198473e95c31d59206e9ac881aaa5f59cc38a88c50ff654bcb8c97811c0e2e82b8cd71918495c1eb7987150a3e23145db97070ff659cc65dd6d11975520e44a93b90c42381cb7d8cc69037381c69b8eb115ca3a04bff8cc48d7b5444bce8713118a22543fd885f30321af49dc94831a2a327cb698c128d7b1af440d58198e26231442f96f32b86605e721868117fd186630c87129d775e7470d91fb2d7e3aecb79851f29e35c1c7254ebb9d76147c70397a09d772edc3108e071d7537865b38b61145a384c5854619918a1b7c6f08e070c323a0291dc52124750ee6c4983b8a63b02d498e4107820e53c2c0ace3b0a323932c07c5f90cfe180cc9c4de190be3782b0cd6b32c314246946909131015e4e2628ec2ac0f473c33c536f86ee0d7c9b74bad8dae2eb4cc6557186be0b8270cd7932c0e38620cdc585003204340cd553b8b0a54eaa5cd5710331415e0fa858306ee415a938c5b50c8649c2711c1391c4506660fa8583033252e2b03c51b1d2d1f1e23a867887370e6c38587c6a517338461e8ccf2cca342a868c51f251536f607b90d12c0e1c4a05fc375060a3cf40ca828128423e2c05f809b29fe36f2c01ce071aad5ffe26397e2aff3148427257e381ee5f8cc8e57f7990e570c645528b8dea4a2cbc057f5918a5cb436f951718a55fc6a7e9780afcf1cac59841fd83d207f2be8c715118a1fecbe889f8adef0df49d946bd8d7a1394b7b46998c8e1a642108bceafc31cec16047c1859a1f02bedc1c1015907e60f381f908555f5e11499deafa33bac49095fa9bc3378445657c98a42570abe2c681178d5efe3408af2af6b359cbda8d04af77346c6b39359188a3412bdad305118a2044cd0954b04ea3f6472957ada4862da2bd1c727260a23145b4971f15e558a639996292de55e867418e812f422df2b14d6292f450d163478fd9068a662abd5d7232de6654cbd1d74f17f95e86af28c16a07b079c81e464585061912149c6f305255c6628f8c10a7c30e8ca2e46058c0a1a44b8c93e0af3704f481e4753892e12543a9578f96ee570c5c64d939b2635e42888d82af0b15d45fd551d8dea0c5ca8e4d8b8496362abb4c09d05fe0b8c8cb5763957615cc723575d982a30742888c28ace308ac91453dbace239fa36cc6d90daa4f6c1409932ae2712f4a214ba394da5c4c66c48718f8e0e7c69e887117455d3e3408e388433097ccbc821932655d1e12c8b99170e14445bd57458d224f8433c86d10b51516ea2d97aa9b3710846cd567b8e521cac5ec563f95ba2b1c2888ad0a36b0e7c0ab5107a36a58fa2d3c69f335e441cbda82810b4d1e5e3cb8f94a7071c242ff91072706444a2d4c5a927b53bfe175967a896714ec77f84b2aa171be437b8e989c3b542c70e52f18dc24bc29edc69127b650fa26bc4d70055407e36b8605082e13d27dbcfb7203e002ab86d2ed14865c3436899328b4f169c1d25741881a4fbab9ec67b0cfa181423c569dad3a358a9edd3db0e995af6215867a89af135cb5e56f5adea487ab91ccd71cad59eeb3d98d70ac95c66cb084790ea602a451f44b3815a079c25957178de61bc474c56f9aa565be2b8ac6b524515c4e692991f1a395c3634899370d5262a4b84c0290d19290e3488a430e9934ce38886651a6540b618b837f205934ceb638e10955365ac2ca8d4e8a5734cc2958aa8ae0f1a046004569ae8e15a2b82c7270e523ad2b7cd38d29695606c40980710461a0c4089581327116762ce80aca34f469422491a6a1f3535c87c86a8a933144c5634d85888645f221ad499086a00a46c25687aa16197c96a4eff8a761ceccdc43a9875210e2712d1bb088646aa6eecddd071a0e1c6a04ddd999e0e146704d9581565a1a319c6350c6645121f9c6d30da20fca699cd951bba0dfc6994e23b1c604fc0ce4d858c0a5bba323c6471b09351637d87451dfe23a2323c647071a610c6a24e1f9c46389432c8e1eaae71c9cab956f78e4e1ca473956f5a49a1484b79ce2d0d022feab5ec47707e5542eb7996f51cfd3716b5e8e710ae62b1a671cdc519c60e141c38cd092a3542c4a856f587f23952b79c3f91c6154a62158e02a4531b849144435886a54a4a4c80ab04395bbec3386788f8b009c2be84770f895bb6394872b1b114cb69968eb0a897512c2b24fa38d1a483c2364ea98e563662300cea90c023e8c2c58ea2add70fe45fd56df81360eba07fc0d301fe6232b66c02708315b0e93383d097eb1a3ccc58bf51fb15b0634793d486b30d64aad52cf82ce4b3a9afc581245d46569af86350c6e46529afd1370c66450a959d35f1a09380e33d867d00da4e32325c64b29ad07f60fe945686b324ec1ac4cf799ee380c9598e18ad7b15e42b88ad8a5bf02ac96f56b7a32a450c31b91a2ad631f3c13952a58e164a92b51ce450ade3932b4ecd610b1635926e0d69d1b814bf62c092fd09ed5a8671c85151c595a7628a8dcaad3729142b98bfead2b358c2b98a80ad1f36bc2b98a94ad1b1c2ca1b4a35946a15cc5c54dcd8de21bcc6e65003b18a400c97c568b8a42521ab42d81519f959de53a85731a45))) (q (ReplayFast.packedGroup 6 0x175434e9447014210ec2ea86eb0dbe1c9c98288c50ff6066435d977b191a67bcc878a56909b5cb4b8f46bba88e175498288c50ff6066439394b3176117565b486bb155110eea23884d0142511c21d8aa9181217547288d0b21a2325221dd44701420dcc98288c50ff610ec35d40a18142511c426493f927e5582050c0a10d3a0284a238aa9998a34dcbeb8c30948f1bd4a7e469d98120d2464a45d58692328a052c895115e2a9c31040a1814a02842ea9305118a1fec44a94472f6a066448c83f50b021bbc3938531293a13dc07797d08bab4c1446287fb288e1752050c53101410296a239305118a22540528a470d3a5dec48c8aa70b0655b2553d7c1190d1a7698288c50ff61a72523d305118a1fec2eacc030332175250dc5212135029698288c50ff6286c05281991136381a50dd305118a1c9c50d889b2e3d286e98288c50ff64d6470396f3156e5b6c647489bb3e255d2052cc111772291cc8e8bca80ef511c3888077014a54dc5ac9417233a226c50d93632f5a1c9c553865916265d7c5944aa78e4e4d8c8758b9494372bf432c8afe9137511c33386611ca50296a2380a5109b1af440dcb0317420d2458b46bd96d209ce579977b16150296bce9447014a5c8c139929725e6331c1a48c3284e7331469b97f11861029698288c50ff601dc13980a503321af43e3d8e32a751af670399a32e591aee98288c50ff6300c34ecc8f2f023412139d44704e61a745d08ba516562c5cb7d94ec8d3b09cc35d869d252e447a35dc0770a620e4c2c084a08d3b09cc30cd4471cad1286906813709ed09ce03b8273288e04ec98288c30a620284bd197bb16d64bcc8868a2107ea15cca4e8b6484e709cc2878077288e12822ead9a31761128698288c50ff6225405097b50332668c70395fb293a0fd49f989191775028605082fa88770664703427380ee029498288c50ff606642988e8b1c0e668cafd8a03026e467a052d4472f6901dea2386df00ee0294a9b8e1b0e4e518446287fb04e63b8cbd688ac84e7199c3308c2d19825e0469a40a580ee5e74a2380a52e0e47eca97843b176e09cc28f8b112f425dec57a443b8c4252c465e940b260a2314bbd84a109c2304a139cbb7045608b45d940a580ee5e74a238713118a1fec0528b1d1dc65e8c138cb0317425b4c58b410783da04ba052d44700ee029408385d5087609cc138443baf3a1c4c462889506e643b439486bb08764dfc758427186ee07b41ea81ed028609c22ead44700ee0dcc0838e0684e715fcbe3827286e751bccf893c884e3467c09b98e32a19041ea238077014a5c8c13881ed020d09c6bce8713118a1fec0cc89512e46232c3e880a505da09cc35e8373087a4b5413892b286e75bcc38988cd111a231442f87fb1c8654d401b83730b6f2edc65d8d0286e71ccc554884d286909ce1848e0f3236491c21586cb0f8d041e1bb812f07820f52052d6bf014a54dc70d94612c062314bd687fb020d0296b5f979d014a5c1c8fd952f04e62c447038d7d281509ce703940b252e52c2052d6bf2f3a1c4c46287fb1bc2041cb0a80a4820f5bcc08381998d025f149c28bb0820f323ca438ab6814b2254bd080a5252e52c472d40a595ca36f466240a1b1c604dcc6e407780ee0ddc0839a090142143c73a8dcf097e415c0e0819927d22a9a050c711288e01dcd048b590b060ddc71183771cea373c7bf920880ef511c0838a1b03f65e7436f8077014255b4b7f8589014a54dc2ea8683113655cc30896a0814b286c05084b903f65bfc40d80a51c0e591c60f927716de08ac45787cf06e616dc25182730d590dceab6873b03f65bfc0e383d104e70bb413940a5ade65c8c270962881431c445ac96f5300501de0fd8107288e01dcab696ff0b120284a9b99150ba902861b992d3097207ecb7f8a1b2f3a1c4c46587d10c32028425186ad05da0292050d56d0e7607ecb7f853b0b6e02840e081c70d3a0f44176813704e63efc510461996de585409dd7bf16d10296bce871311961f441398a21175209c40529615252e3b12052d6f3290e324203bc711288e041c50d81fb014a2d6430c881b25d61df4cd58077015210e467d8c0f0bba04ea03bd9ab0efa2d6403b84b71aae586a03bd2eb03f616e487c8ebb08f6050c88f90e71ff6466caf78039298a02c403b4ebb8d62355e11f924694374d6494e99f12bf518665ac92eb0c31041e0838711288e15ecab68b5914361c44a23857b2ada2d641bb8e2306ee15ec7bf873c820f1c44a2380a50af655b45ac92eb020e286e6d48bf11aae5dec63c41078e22511c2bd956d16b207ec083877d0c32286c9de85d719f6303e0a195ee943707ec2bd85e5096e286c05382610277586c09d911f1eba2ea41df8133261504ee09d93ed1e623b7478f99cd1ded286e2b392473356586a2b3c06900da159a30cd19f21fa44b48088a2102d204dc827441b8036097a083d18d225243d48e69005144204ec0b4904a814b0fd4a239483014a041ca9b8e1b2ab1041ebce95112f561af412c91fb2a5e246460740a5a906511c1fa86190afe5f1c7078377143607b4083841b00520ee405285b48c335e7475d96bf2f561864b019536a907511cb8c9482aab359cca30548388260fd444dc1fb2f3a1b7cab69a092dfe15b42c4881b2a6e175434195732de65eb492199532ab1206e40d96a12f1e) (q (ReplayFast.packedGroup 6 0x1384876459d8d02240c34b892b0b3a1fb63858b090d2253ec3f6492b92de24ac64a469797622f54b79869717f9240e4818abd148a24ae3858b0912553b7607b832d0c2e581276cc14101a24c14467882b118647d4462885f10221fec703868100ee239475d8edd1db23be47cf9003251a072c64397f70b125bfc2908c749df3217c3fd8c532d3e357a76cd305119e20ac46191f5118a20443fd86171db23e7c801928d0396321c2c496ff2f813b7603b814101a23aec98288cf1056231442f88110ff6381c2bd8edd1df2400c64393cf19113be66298d5f249e358276ec14101a24c14467882b118a1fec40880771d76230c8fa86171db2400c8488c870a765f0276ccc532c9a357a75dcdab18ce599c6a048e5a60a233c41588c50ff62a545408a57264e6204b328f9b25ee02dc472435b8dd61344a31835a9b031bac65d80ef0d6a0fd44fc90ed261a1bcc28784f30db64e0c6c04aa5acca0e14552492b8d221fb60aa942b0e99167e375999b1485050649586670b3e050437a8715118a1fec9c2881100ee3784a4f8e0e828301dc38883670cce30f411699a31e46050436ccc3d0db2333c9c183110f96341a2cfc92b0cce1fb4685859f19291fb603b871112560d9c75d86670dde4c1446288c3119e1fec40891f5100a20ac76c8387270a57ccb379811076e295c4b6896b091e0bcc17781cd111e314c1d387ed23d6641c77c91149db324ac61e8f9b199d3aee495807719c21bd43338c6729fa4e1273bc275307d24ae03b8b43163a24ac73b86590cca2dac5a997ed153a2d8c5b7934b16cd39de58e86f500ee2d0c38a88c5102228b4585957d2c462cc273ad6b51661181630299329ca73244bf68c949c473234a188c889c3f340c6708a6d03a63d7c67f4e0f98ce30f46468a570dea074c38a99cb119a233c1c3888d10563254bfd94589c1b29b407b8cfc8d6b1b7cb3686b50d66549221dc43b191537866338c3d14ae314c8ec8c8a9b9f32546858db9157a35b437a830f06fe672c3e481632b0d372636b85649b1f09343ec4d7d814e0b8cb5e4d5787f248ea677c04127dd32f63408bb09977448c35986bf2b0d307e9828e07118a5a6c45795fa981f1c4470f86652a8d18fe32e863e8f8b13443e2471da72e1c725e5c7271c192f163938fa097731b847bc4bb3870a43525d1c6f91db12e6e02794f4963315cc885408987b6022214cc73305311a5e2bc8696865715e41954b118dca5242581c56728d51dae28f876a95e71be47804a478b1243ea478d6eb22190e7e03d953a80ef01dc184d2ed326e1a44182830106121aa4965839f0e9e4aac36485ab2e191a6e04c86912fda5b1c5ac459f845a677a1e0c5211b790e7697b902483fb24ecc82869b03fa4d1c1ce84bf085906661878311163105060cc8a472f890206a7d97ec80ef511c03b8081109a05042cf8cef060a6414a0b81070d1e386c1e0459f80ee0656ae98f3c8283020403b94470e2202fe34e9905014b1a3c5ac40818102029403b8375017e05040ca83990dd64ff21cccb6f1ca235b4719822d304906560a08081017e029403b819504ea3ecc3378b6f157a35b4724822d21b9050603b859f17e61b2c0fa8375060a06549a381412c6e0a041cc964a8c33668c5b7459f814a020403b87c70b3b4dec55e8d6d1c661a5c71f40bf81021862050c8f10b06167c2ce408180ee020418281ed15e502060408077032a09d45819305118a20443fd80a5014219bc05f8b31145a59f45b240bf814a01dc7cd8359270a0d7c66740a1a60a23143fd8b1101422cc4c7a8a2c81433e6c11690251ec62a02040cb03260a231443c8811288e029403b8f3d032a09d4140835906be020405080bf17364fbc5d1954b1acd2e6e0508b9b1c262a2caa58a6c973735d4aa58d1296072c0c03b4b119abe3e6c5b04b03860a07ec579d34706fa2aa693988c8909b54dc40dc68f3209020604093d92dbe4d1a052c0a519291f1e375935e8d770274b6f83d0814b029403b86bb0cb2199cc82868f162505065f9858306ea4b5c5e282b905c64bd41d78141339d1aee35d80768d7b55a4b6b93788d7716dc0ca8275260a23144088c3d2a96314a34ec30526811756182936e8b6f0d7c1ac40a5a88e323a050cd2d2a96363a03bd44700ee028405285b72e4603441a499a3160516de0528c94853f0234b8a89f8814b028403b80d1014a5dec14f8af2814b029403b80a1176216dca0b80d1260a2314393884c8b6f02943758581248a01dc05080a51762034498288c5112a1c9c58589192e3e0fd4afd843b8a625272052c07701a20284a2380a52ef62bcc068977b053f3e6c5ea40a5976202940689305118a4f24393971e814b2ec406886bd260a231444a868104560294af28a9d19210286a2380a11cad09c691196c08143511c03b8c03288e2da40689305118a1fec647986d1acd01dea23807701422fd421d9723053e199c5958271153a2e244018b9b119e212214fd43b198a2e8469b82292f021ffc3478fd90fce09d414f86aa887710ec5fa868f1fb20d1499d99791b9110ee317843b04e6199c9218ee304b2580a21dc5b70f8e09cc377872728de528421d97548b6f09cc39386df2e6a10ec39a88030b6e57e45c18d1d2f0232a221dd7ad2e9e323c6828e4b0a3239da139ca9d17e90286a2385d5014209cc40d40a1a88e) (ReplayFast.packedGroup 6 0x5b1a1adc7c7047903c603b944701e236cc55b835b1c96074cb9a8c8f070203441c18e571c7214649f291110b12370a1c1c38101a201dca2380f11b662adc1ad8e4b03a63e7c6b34381a88e03c403b8db3156e0d6c7258d050702395c0e997351c7214649f294512c410e067098e2d03a6594c765967f01de163c28794851c850d6e078944707024d6468d838306b603c4a23838301a201dc6d98c8f08a62ada1c1c0f1288e0e0468d80771b66323c68283831c710e06a2380f1191e0e04a2380f10746395c0688ab713be095c71696a11b790e06a2380f1191e0e8ca2380f1156e323c6828e571c72493c71687110d36459407798ef14061a441c043a380ee511c0788db3156e0e8c68280d108a74c140fc8d6687470e3c1c380ef01ee38b471c8a031c86165cbee8163205d0e3e49087f90ff647d44118b752cdd0d6e72b870b06b50e0e1c1949f1cad0e0ea2380f11a364d641878387140603bcabb892105521fe21c0c6d72c0d0c7e567881d15150aa68fa880506610a4e68e94311a59085e28c945883f3231446787fb102220ac80141758e4e3aa20a0cb090e16515c3a6950f0b4a517207ac6eb09a20c7c93140f180ee05d4271814101e2034407a81f9042e668c149872b1ae64d8c35a90ed0d2e32ec1fa850f0afa03bc2799815239e444a149d05f0c321ad46dd8cba842f35b472897310e5657e471f41f998a65cb4646872b2bf2322207ad3051c0e2314467972d2e66417c3fd881110560e1480188d1156903c6078807702ea138c0a080f503f20e3c149857d05521c2c1c083830e16055410b943f0c0a0df413a93b31026204446388232d4a49ac72643839aca085ca1f8d6906fa589cb5243819a8236bc10b943f029236d41be991924aa5a92154cdb91ca239240e9838285271ccc27186eb028201dc229838105261c2c0aa94fb0d221cf4a1f86050e9a0e8c15492330f050a4e0a0870b00ee138c06882932a561c2c068944702aa1a44a1f8d3d06fa0e8c9ad80ad0d5a030ca7282bb0ad209d4287985e85273594348943f291a0df42c482931ac10e0603b81410e66114c3408e5103a60e0472483839da638fa1c0cd6d09c60504068982103a60c444f589e90e2a561cb1d88c5119a233c07787fb111a20aca429563076e38fc287838307024f942e885912c19114e0688db11b72350438583110d2250fc3a6837d0b1236b4379884927ca561c462816332410e3e0688077152a2ad455e870b0d2250fc3a6837d0b122ac4149c7330de614643b49283248107e61bd8cd70e16167a07ac07702ea05046338a5712de3254646869103a6543c1be83b7104a231cbf696a5192103c6340817509c605040688077260a2394467882b03f2034498288cf1056231443c88110ff603c414990031b6236bcc8f8dac81e3034498288c50ff603c4467882b118647d440886ef0e660a4c801966325ee57c44dc8db101de03d43068617044e5214761850f0a6a36b46cf94311f3a164c2658453071e4f943ad920a85271ccc6a08d6503a63d7c6b041f98d3e319a0bac4e302ea07e42c0814101a20a4ccd18a2d09121c2c1ad86190e56567434bd0ed0d6a539c65d4619ad2a36043948d6289130504271817503f21864149c0d118a63254395870b06b63224afd94a483f3050448180d100ee07e41498715118a230c3fd84890fda35b2244c72f25f10a4e37987ed1c7d07e61bd8da482eb050406881751c0e138c0fc9305119e20ac46288110ff61bac03b829309121a5c4b78c532bf60e1426887c511922b3434193068d2f67c48018b3089130dec9f88c1e85275a3c633987f1a8107e60a080d100ee295c1a488e482eb138c34b86810e6605040689305119e20ac46191f50b020cbc03b9447125614c48488c53134e35840ba851b1aa64f2c0e581f92cea1aaa0bad305118a1fec0788581119e20ac46191f50a6242444d2887902ea072c0e881cd2796178c2b485891ac6587c471976709920b5c244875f052505d62c09305119e20ac46191f50a62424446287fb0f561bbc84f933507120bb455280ef2c860cb40ba823301661dca552c5310b02280cc7784f71ac61b5cc48978b0d0619e2495d305118a1fec46186ef18ce3504b31872fa5ee03bc3068ec3098663ba34bc6810282034403b88e48b3b13845b044e389c65afc0a080d10e5e1ad434b859d190e3234bfa96788e5f1cbc27196bf0282034403b892b154a3ecc38586910e9a16245578dab1c56074c9f28e26955f5acc6de4aa581a2319c64a8c87191a1c2c28f8a4583a65774a1f492b8d025afc0688a95156a2af45408a57155e147c38583110d2250fc38c96550e9a0df446288cd045a089c2c495bf102222342e5939b27651cbe27196bf0282034403b8e070d024c14467882b118a20443fd88e51d761a7c8018d5f1c26359234fcc8d2062314a2ced9a3197603dc5b044e38282034403b859d2aea4d9c397937b09c615cc2bc8e291abe4844952837d0a1e536a271c73301a22a045578fcf2d1a4a9434f850f1572138c7e8472fa60a233c41588c510221fec39785792006357a397d305118647d4377872f0dbe2a0455783112cc62a9426e87648b3b0504a238ed90b39240e4958cbc8b3b03442ce86b50d2e240c65d80f71abe1cac4fc86f31c4d240e6438c530e563e2464446979502295c557872b1976)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b4474e4ea98d2253ec976993729d2033c2488ea91d7664cc36893e7287d3aee16c935d0b5652342bf94d301e13aa697694e9092264dc348868d2e7a00a4c544e778d8639dc4554e79a0b6558a730c6e52b15397e2ff867b054e08f2729c8c5118621e48fa84ca895710fc2554a99a58a20e4284848b153256aa728d2d1265939368bb906f09fa41b271cd16d20d52cfe83d907e96372c6c59f4e23a24e09ac8b84e2180325b3270fc6e10dc62dda707d5ad09e515aebdc81570c8615aa04ec09d27b938362bf944a9c1344dc245913e9bc303444644dcfac2618925d6c40b175a18926e1cfb71f7e11044a14b5195ba2b1c57492fb15a10e8e2c783a2881316042988b5123da10242774dbb8af25542195c2290655048e77094470bf208348c481230ab712f4ad44115a8d204542fd95ae8743156c2d7404d8e1a40acab783a1009a4bba6c0d4d32d7935ce37b94aa9a37134468d4d338de61bc47494d1b8dd65cacbc1420d841a0d3a681cae5198a03dc7404cf98dc61b9464e4a35897228d2458d6ab0c411a6e1c2858f0d360524839433b86221be42bb87270292132419d991f0d0621ec43f88b1103217aca1e456f8aee15bc0a64cef81ee2dea65fcc1501ee292a51aca35279532ee3868fd923fe2ab25f0c7270e562f8260fc22d04562eba1cdc37507352dd62c986f90e4e1b1ca1988de96133afc0e98ae696075d5c5dd420b8492082a206d5012ea208ac5da410d821a1034cc64aef8bfe4f1490793d4959b04346774ab98a5e49f2557c10d2e812a961fc8c8689af4fbc0868105271a135a536c3f90a3928d649895e893d71a044f548e18e4e238250dce611f3927ae1189228877b131437e83bc8a3b147437b84210b2657b24f4ccbf2bfe32824efd785180126e630492d492df1c2c521492b82c64cba481c59731f123960e0864284e309c4cc548e38c122bba468c283017d22e6aa18e088c8b5e447669739081a1b5c32291ec833701f40cd489b88565c4a1b9c3731dc52136ac1995a8fa32fd45ac45a98da61b5c2d441f18cca0d2205fc57f303e2c0a03dc07b0e2218240f880bf0db107c603d809903fa182436c8309201e64140f886830d1e10ac0f0934706fa386c735884c8f071a0c8004773a56e0f3a3afc5ad308d1cbe7cd90248d2b00a4b1c439fa5f2397cc8c4399a0ae52e494a407b8c1201ec083d4a90d3d01ee0fe860900f601dc34f95e12a3e0c143378107073e4b7cc4d9905048a571203dc60903fa0ddc36c8fb5060a01dc083837d00f607c4ae086950d0623241cc8c948d2b57841bb830528864c1c25a824116ae01f402490a52d8501eeaf083771f6a0c142c181f52b9a17dc36686cb28323b44b1b8029260e0a0c03d86950fe2028423c46d98c121a7e11e80768b5316a4c99469d8d0259c234dc1491cf11a5e1fa861c8c333f8431d900a8b4f46bc31d91488b4b66a4cbc8f948b3f09d4cd44591846259ea271c82d26c1132eab499231f89114eb3b857708a5122651a85772e99114e2b78a7283fb18240fe43a38b262b2a1c1c3f92f910d6e29692fc84e71c9c3948b9283fb03c4110838304e607f41ad80990cb2114cb6887f92d260c3c24497ed0996138c2bb83a31fb21a3c92182a70d55138e6d88e51070e0aa471b44cb956a1464558448981e20884c0a969288a74e246838e1f2fda342a1adc0f10442677c07882210692340c5368ce1178e384c67e86eb06b6341c7ec82750db2333cb328dce87070e0c32c866701e2114c5b5438384e610ec1c144538d1e641411e443b8dea3884078438383fa09cc0788d0314da0e0c7ec998b0d1e08f47cb94431c263b4467e801d2e561a321c1c2211a0e1bc498487ee83fb09cc07881fd07060884ba596d10ff21fec8fa88232e96199432c87110d3610ec3478d32887736d46f88e5b09723b221c1c1fd01e2199432c823d320a1a743478df083fb07f413980f10442677c07882212cd65f141c18d071fb2169c13a928a870703c4110835ba6121f2a0fec0f106b63f64cc5868f047a3e5c1ba830503fa510c1408ed126264b2c00e81e90d1a4d1c2bd93f10b464bd4b62435b84e603c4110966b01e20884cef80f10442341cbe296a50f8e2314706865484e730f44b7827318ce0d6c1c186591ca60e1c711438386b609cc707435b86b619643328c91153a31d21adc27318ce30f437a8715118a20441ad8fd904ea47ac629435b98ce30f437a8715119e20ac46191f511961f44462889501e2088464885ed0c3a0d6c25c8ec9161632548f282ed29fd0d6e1fa88c5102231d41fc8c871bc2150c21d427386b609ccb968c3d0dea03c4110808d0e2a2314b8f8bb1103609ccb9680f10442023461e86f50e2a2314b8f8bb106ea20444b7830507063254a7f92e9057a314c13a8281062e0dac1be941f25550e0e6488c3d16166684629427384e60d6e3338b0a84e70e0c13980f108a6231454e8b0b06b631d444d8a1b190d0e0e139838288a74c1464a81fd047909ce61e80f10442114c1398c9088a71964b5285ed197a1f1c64388c511962254452861d07f231d425c8b0b28861a0c31f43a384423e1cb3580991fb25fb410783a31c3230ac93183448747662c7c3850f0dbe1c9c95788b90e6a22644018327065a1b0c077861f07ea33e468894852a623e8a1c1c0f104424bcc64843818d22) (q (ReplayFast.packedGroup 6 0x4e43929141013204540849141027244f4093913b026a437c2e48e4f1c9603440fe41279dee0afc89a8127274e616c09c913f226e44f422084fd1bd1049e15f9135024e44e41ed84db1dee10f429a913d02124f647ee803307fa20bc41c8461025244dc9379060824f3bdc24884c132223bdc24884c1087a0afc26d850f293a11e4c17920f0052009c00e83d707e213bc89b8f41035614040939060835744d40c88fdd00661cec89b843d092201b48a09189085604d486f80b10d4244fcadb9371038a42a48998353079e41840b2933f035601cc5358287050a64ca15fc467057d10ae04c91371dee02b421582c32286465424699d0857f3bdc02597b9013a13049658497057d049e09390df0d4248c489f4f1f8d4e44c26d0c13521bd220e05a8da100e912be4418857095d3c76bf995f489c744e42a1847d09c6573a780c85b1dbd3be609490609def031c06486b09ddf05a495c977c9dc704cc8304ec9ab6e42a270ac5c1227d380677b873c9b9f208c8af49dfae2257921bdc229317d0dce1b98ee306f644249e482291b9e4c0c06889de86f70dcc771837b04524f221bdd3c906e60dec7648ee305e2373c98187071c02471ca24944130a5373e1b9837b1d923b8c17893af1c01277e1b9871106923bbca3788c5288e1fec11092f71c010dee1bd83732d7e15b4c38946f00f603441a493c893b32764af2437b8ada5afc1bb93a322110dce1b989df0ada5afc20e91091b9e034477788c50ff638049e4837b25ed373eb5f856d00f661c4a3743739c02373c70a8eef06e62312777d1092c321c621b9c7fb22124f2497b8221288e0dca770c2ed24f20daa70ad1091d9203449818ee128de511c9e482211c025b449d78ee306fe1fe41348e149dc3199c7714edd81a255fa76cc70730693b26c5b8db09c0335942ba8d5e91a30de416082b900fa23426e7c9df2d7e33e62b6841c99cb144caae4cc38b02665a65fd80f27c531fe372872b0e6a20644ee8221088e4ecc61bc2ed04ea46b2617c6e31f09307e37d838d19012d5643296608c471ba4311425584aa3f625a8c7272e512cfe372951694f729ec07b8d1696032cfc83e4adfa33653448cc931d1ff52b062c996891f392a268d8814c950b5fa403a4a83815257342604a758dc233e2538c7b70f4203640a68a1b8a8616b24c7c1651ff524c665f8bbc9167095431347c3847a3cc43a1cb010e86330cbad8bbc8e872e7c6618c2e8dbb0884a234671a89a3e622f2c1c7299116d639a970b13f1168e93292f8866b1bec19a983b116509b6125978105e209b22acd9271039154e42f87fb1f9611462bc8edc87931984cef437b844201da1aac38d1ddd09e646282211f5508e61c284510cb23e7cb328349119255fc3b480b7034e0b44700421581a25dea0cfc4fd0a124222091c6e10dca31fa08fd97f0b621782088c82b1006206480140e5990a4bdc6ae400180da307cb2f800108f2027c05495a88003307c00086b0812b63846324001812a00042ac8c1f0dd20394088842d32364fb41e48ce50d52503c3388dcf2039044604a80010ac2032c2d58a232cbe01b4088981f117e047cc4c85f9315e3daa08fc239046e00aa088c09500021564374811105621cf2088c09500026284a13815681cb025460f86a90ce251a49c94095983e189c33886a8800317e431385f90c4a032c60f85ab00da1ba4000873b0d520dec24e95d10aca407436986db09b2025407287c302620d52072c6a90d064cdc158873b01ca3dac36993d307ea026cc50821527da0f249a2871f1906047c0888a7515120e3456f4111ad7e044455e411f958258fa088c5a3071a29c450d8a6e81cb1b4c9e993371ed6026cc50821527da0f249a2871f03923f240888b51158211a48c14001983e16ac03686e90aa6127439e837b3336155c76a901d0002491c08f97af03ca1c3c0e480e50db9047e76a81228003307c2a9849d1daa53dcccd901d01960dec31294d527a616ac03685b5050e30dc9ad811f033e072409e845d08d204d41a98279207e41c485e916122663fd48c0917f2306000405a92ce84f314ac67186470a22430489e916304f241da2dac55305be2d522d1ca851506286c5444553983e1aa21bdd3810aa6511c60f85ab0dd21aa4ab58671056219d47ec94f706f607142d193ed06a6263c36e870f2f5e07722d1c553288e307c99b956b05624ad41bdc49b019616ac2da40cb983e1aa433885ab093a1894a8d80cb203a01b4374921927e1032e354849d266e1ac4036837b019624c494f95d086f71ac4313806d146a1aa437493f1056215ec24e85e50b461d0c923824306f5307e24885f927c6307ca8d8ec9097215ec25f9a152312574478e92ca84235ab471840e584220392769d4d50d553b26764846727c53b2624880c90981393672691749d7f454427f9064983f01b42fc8c1f0b56190c8c4942e983f12449f1951b0b46119cbdc4be7969e2cf41c28ba68b574aac348849b27c61aa4355951b0b565842583c05300ca12143c048e391c62c1c637822917cd2bc6871826921c12136608970119390416268810d109a00ac05f845b020a531a30bc61723992bbe60f8af087df3afc386868f33161bac76483ef08ee403c5774ec98e1a17fccfe8ec926a652d475d4ec9a01e1c341384ebf97ea3b341a24ebb88621c341a24e519ca2) (ReplayFast.packedGroup 6 0x44dc2488ef71e6e037c235993f098244fc0398fdd0076020cae695d281bf44dc0e590a90922000c77b846b327e130489f85dd01be3f7401d93eb25810576001903b02c6035489e9399021e44d209acef725961244001903b0f464e3c09a913126ba0b741b44135800640ec06a81a10f4605342a18ef72596049c8a181350297483c89b413583420184029848d036d049e16f82eb2262021c899410f87c6010423395a68203072c001850f0289038e7a49136810f02dc9b64073892216e4036800320763bdc017810121be177c0da929f0586043c04381b3036244cc83082e3048a5374071912f22620a2c093992900e5049e897913d00061dd43b8883d0faa3e4c89a83e30b625214c9c94c121e6440a087d13d00be124403680031dee043c0599131010a4d74a6e914322661d049a7913507c616c4a429939250d043e27e848b00a61e04bef883d0a863e4c2d891348203017c2458053000640ec77b81a7016205a49ce81d905861ee496592c9037a4184284988c81bf000c81d802f00be122c02985b901aa06b40b380df227a177c86f80b11e2e50249ce87b7050e0b0c3d0814d271e150c13b868d16b644ba06fc0032076035424584fd0852150c2d8913501bb3e4cbd893988097034cad5404389fa1424771913c80731ac49c98626801b3bdc773800d027e003486f846324463b8c89d913908fa02e42dc80032076068cafb8fdd2ba60584ac787cc801b000c81d913522763bdc89e800d20c2034c01c90df0bce068c345816902c63f7485481c1282617a201cc1e702963bdcad4400d825a32c486f9135227a000c81d84e1001a45043928a2f158e199c9f18ac2801b000c81d8ef702d24d0c7ee40039df2003408080dd2152000c09c8043004e00940259137226a44f479b813521be043c89d85e70172450406f93bf228618b47eb92752206215401c8615259220cc45384031e221454336410f801a009c0259207226d04060219135027244f4070c44f228100360259137008604e400680031e6e04d401e810f0b0213bc36986db1e96618a025c043226a04e489e800d000616e4220804b09b6160427780e102524184280931b10de20e49628a99328e3c4489f8ec92271012e77c804b227212140068043226a04e489e84410a024f3446c883f0a8648ac788815d2151012e77b800d27b23f74025913b083e04e489e80030b7204a48308501020238242ed90df024e669c8544127953e3c5a080c00d027244f402191350882000c2dc8501279a20fc91588731e2214a485480f101ba4262025c139227a010c89a8441000616e423f80b509522154094883d32964182021c043241a44ea021c043226e04e489e847f088a012c4288129026a418486f85010346046a025c043226e04e489e8135024d010e09c913d07c211740949061050a116489d804b1bd1003679b8003001a3f7477b804327f100366d081652276000c0809135001a04e489e81610b72072c2f3817d226e111423f8ef903461f34280811b0f6905f622e93b682cb040408ad20d22690036058800c820304040588da082033be4001803302c216e403a87770f761f34006c1ef21bd000e006800321be06240c380919e6e1cf2001c003027244f2001c1ab012211842878725022a04a483081a3226e140401e8353226a0f6402981651fba00cc02f800d000601b40d58f372e8e04040bb818f27560364854817d02fe1cf20c7c2010446516c120910282ef326c4f44165801a05dc048400d9dee4f640488353226a06ac09c8461025244f48a0913720c2140400691030c2a18ac39280f11d35003609c913d022a1c94ba381ab0122118489b8139227a04a48308501228204d486f800d22621a9c0b28dbf232a3b6c89f400d8252418409a90df1fba02c40d5809108c204e489e843d02ca068c89b8501227e382454c85c1001a05ee3da82ef03b5059609a90df012204e40d5872508c244dc89e81150252418428091411fba000c2488353087a4f8cadd842b1c3639640e0865d21520594571417783223cdc0c74003825204e489e9061012206ac001850108c244da001d06122720d4c89a8091035610f42309137328e20ec41f92db24563c44854800302c205dc0bd90df1fba00ccacf4003835610f40488461226e651c41f922b1e2242a409a90df03463bc408c832f000606ac21e9947107e21cc41d883106a644d41ed88d907fe150c0fe86490a52070470a43538122119c0d5414b81324502048c135012244d409c913d227606ac21e90df08ba04a489b90610a0211fc0d1811b10a23b7a08dc839258a109c0088118812304e489e913b035610f40a5913f026a437c77c81a7017212042df84ff06a602442cc8543023642a43c992d8823703741f88159095206fc42a888122664b241c8811a87e305840bd8f1d1fb90d4e05c84ae8297368477c913b027244f42e480b9035610f40a58353215203740e095b709c605621a9c14b06a644ec09c913d0b923c5c7ee8ef727b10d4e89d81ab027244f42e480b9087a12c43de414b834644ec09c913d0b9204540b093ad0f721edc41e92c90f424b6cca595f5226e3f7424f817b2152036453892bf0296660c90a85430b5e071c89995cb06fe376a15fc30f1c5e2482142c4ff276a44fa08ac11503573bdc9a4404b9dee112c89a804b00b5049e76f90de822b))) (q (ReplayFast.packedGroup 6 0x1c8308fcd1fba038c074c01322720f6c001903b006e0ff44178835105a1e3c23980fd0a8605840b1965b215102ee009913900ca02d489981a505ae000c81d80bb01c63f740588f190efd038e21e93868177003489e80b52266000c81d84e107ea44fc05d80b9016202dc89d8fdd22624504071882f10721e6489b8461272616cc881862b09ee0bd2071c01322720f6c001903b080218549e991028177004c89c8065034a0b5c1ed80032076138401b878110660ff205ac0032076003489e80bb226a138489f8ef7016a450c90d93d11fba01a47e680d5215102d689f81c71dee02d424a94c900261a0c33e40bba41a02d6006913d22763bdc89f80751fba019c9e89143012602e42e480b5226e004c89c83dd228252fc41e8134816b3bdc03393d12286071c0099139093e02b416182dd226202ec42c8089110a44d434483e108ba4f1a049d13d087a112c2229135276e44da006d13f001a024c023c075008d024e89f800d327901d6001903b02d201d2039c0b1008f4e1c7ee400d88d214ec235800d226a004c89c913b017210f489b9141008e42a40e084ab10aa214c41e884b01d2573c8ca85432f6d011e0099139227602e4001903b1e6a3ce425581630342035405c803707ba014c032885510a6215c41e878d10661d6c3d087bb328e03a407d83ff062617c40a684c90dfa18440ec85c7240100360e584631dee000c0239425093e10cc1f58073269a0032039d3bd120e01ca045d3150b5901ce24f843307d6007477b8003008e50942a093ef331a16bc96081c11fba320c03a4047893e175c9a84013800640ec009809321be011c7ee816900ea117c0238fdd0126437c001903b02d201d40398012808f024c86f80b5227602e4045849b008d022e00980e30116004c79b95d331c60de408085d30e790406c7182872ba6058401d80b5227611fc029808b0126437c05c800320760d4485483e700c203540d0857f0b5e071c89992bd225e19d4a71914322620b5c3fa408b8126437c05a913b0172011e89f81a70b86011c04581d8808f004c02380e3837244da023c047226a1ee441e913f00863c0a05ac09321be004c22f8072812704fc0094091ab561424036c79d10864f32023c013000640ec0238fdd00da01d40b481aa80db004c0c4849108ca05fa023c0471dee004c234805a8027000c0498fdd00760244009913508ba0642009c12702c202441f48499002642a4036913f035a000c81d80d5227a4e643c4879f151102460498fdd00763bdc960806d227e44f489b84fd1c12000c81d8013215203540b080dd226a043c89d85bf0852150c8a08603232a1944c208e9280db024c7ee98e301263f7401d806d226a024c7ee8ef72582058405a90df031a024205ac003207644f400990a901aa4e643c681a10d1644ec05a81c5020102461bc809080db024c7ee8ef71e6e5004d0692032841004e0498fdd1dee004c89f806d02c25044adb406d80da44ec89e8013227e126c2af951b226a000c81d80e320c2034c9cc87891072652c0a5413590aa3b7a071c01302ba44fa009c06d2276024c7ee913d0b7e038c093817921be069c05c81d90f7a216c00988dc824f024cae98fdc81c7024c0458fdc80db024c7ee806d01170584ae9406d826a15840498fdd01c601b445f95d280db3bdc0498fdd259601b4960801902ad01b609a80931fba038c89f913d00da05e4c0f90df034e022c161803b31c600ac143828104024c1c897827b1816049a045c5c1000640ec1eb83e307d244d489b84e1088213f4045413581263f74071913f092244f4001903b3276546c907847902f244d489b83d721be138422086a081c7157c0e08395004e4a52049d13d000640ec017809321be02c40b480e300ea44fc09a90a90abe16c489a84e102ba4184bca85b906a105762af815e826b024c86f80e3227e000c81d816900ea44f408081c5016a1e340ae40b58f7204d2049c09307d2481c0498499227a000c81d913b00ea059c854812d20c202d4a49913e816b02d424084ff02c9024e89e8003226e024c89a810f227611140ed4093a26e44f409690610882450489b83d9000640ec2708053005e017c77b80d30a02091489f81bb04ee54e4aed8093232a623407f93ab25ca1e543ce8313225e20c443a820508021f2c293427789c200bc8f1883a848b653c9168f9283b744dc89e8003207644ec03a80b502c2059c854812d20c209141e5913f0b7e076a122c5b903b644fc2af95b7004e65820edc47f15324d82071c003207644f405881a702d2170403a81d9021e1ee489a883d1f26038a0c8c3e32b36483a009c445002644da008d5f50eea1e3405a84e12732004441b4075a27602d4001903b005e01d489e8191226a112c27095f5106e1dd4008834c832306440d9cef71dcd064603a913d2276000c81d802f226e111423f8882831f04b48304075a27602d4001903b005e063c89b8463244644e423e80750ee21dec416885b095a064409f942521be170c89f41918b72118c9119139227644d4ae78543032244fc2e181ab827e437a0c8d3bd093e152c2d7418fa276000c81d802f08fe063c89a843f1105063e77b84692381062622d922282ff01cc69d90de82cb017c001903b1dee034c0d892c7311a0b0c3ca929f25b6568486f40df800640ecbbe8f190f29020ebbe906080e7) (q (ReplayFast.packedGroup 6 0xf2e37d9580878310f4b4343b986ee5b0a1cdc14309410e662b383b8872b15e4bf142fb86ca14f417d42978aee0a5414b976a87231be42628385103a237c84288e70c1664021b4d72b082d0d861c28e7686a71b7c2da434d8dba5c9a1a5c0d126090be6412928885eb20445fb40fb81f6511a175c2dd191a17e4a2382211aca4bdc3fc92e105d64bb433f852b31850baea2382211aca4bdc3fc92e10002096c1d342df9d7a34c20c2d905085a125c04e97b9030a4d1c34883ae85bb10b490693e285af0dcc1e08e2a859f0d841cd428b829235920fdc5ff1daa07ec3554285975a090a13dc18d048509de2fc987d2b6211e4055809f0152360212dc691289e51b413a96f70b5508ee37485f91166646c65f41ff99d22d7407781471a7107eec5796c883e7088407841db845a0bc445796b0838b264c71541c38d1e2d0454b86aa837b1fec9c241b986ce000a0d9c3f908a9028630c90128087527c7ff85a1288a010c2d090ab0af602ac04f80a903f663ac2488753092e02846ad40438b4215ec0d981f30372158c23a857b0b4206cc0f981b90ac63ffc1ba873d0d921d4402194371a9263c433a83031e8663aa0dcc6d309b246d43a841b38af65de4366922e83573abc1168b90832308c44ee418fa78219e20c6c40b27c50626088873482ff13441f2417d8042005c7d3823a82f329a41964165a5ee357a0afc0f7185d05762848eee82af1b44bd4414bb12a189a09ad0c5131e439a093cd1516f2327cbc08c12824b29ec625411589fe475a087ca8d14c660b457340cb81961ac425f944726824dda065c5f920361ba4c579a1101965b1c31286930c0612cc9f840cbb42217e480d94470c4a032cd0a8da5246e64e434986a729ba618a080d8992c6d03ee769993881d362b481440e397522c145758231164d03869518ba1186208a466240df8bb207fa06ec7431e4502ee2bc8dbc81731be42c984c50a221c9c37186c7280a238446b957311be069405c886d09060b5c555850c8143096c1cc86d3014102d60ea99253171024e2638e528123092c0014039a41a00e2041c3851bc101fe372834a80eb0bc4039c3872a9901a62c180f0808f640c42440438b4250dc17587508077291c87f8e168027000cca896b6800f2bc48774003807606cc003913d008644ec0099139000640ec89a803707b6112c27083fd105e20b48c24007800e06aa021c00721be04fc906800721be063c001903b227a44d4270801322720f6c01b803b08c2001c86f8ef72282113c1fe882f258a653c006913e8077001c86f812d226e001c86f90610076140409f913c8077004c89c91370076651c00390df027e03ec89e403b802644e41ee848521ee20ea006c5db30b5001e003800d008d001e003800d2276170c05c80132272121c001903b087a00ec89b8043226a00dc1ed84a910aa118c41999412279010e01d845d226d00ee21e801322720f74003800d2276170c05c84870952215401d883d237d0036034846b00d2001c0d38003207601d40068fdd2b4257dc3ba858b25925df4771400d80d2003400381a7002644e4001903b00fe44dc0398b072592010a03ac0132272483489a83db000640ec003848701063f7403f9137336a01d203fcef71e6e01fa041c3db2b425fa4239407fa76200749d392c129de606a03ac00d002644e40038487034e019402980730efd009e01380fc808704cc021808280d344f49069135002644e4001903b000e01a4854809100ea01fc0708de88123004c89c920d226a001c001903b09c20f6c21e84610d4244da03fc1bd0b12004c79b84fd297644dc24993b108720faca6185fd1bc901a606a81630a8e4e64013d5951f2100360038ef7001a009c01d9027226d00ee0218006804f1184235913709fa44f2006c0132272483489a83db000e000c81d800d087a1184235913726ca44f2006c00d20c2009c89882c3241a44d4001903b007603548548069037a4dd489b8de9088201fa01dc00d20c2009c898803b225e0b44353914280770034830802722620b0c9069135000e000c81d806b0d4e450c16b913303864dd489b803b01ba01fe099913c8077000c81d816102d267b47ee40279dee0b2416282cb226644bc8a1806b272100369069135000e037c7ee9387000640ec06980132272121c21e8461012244da003d13f001a004c89c8007090a44dc23e913b007644f4001903b08c24edc89a84e100ea07149de93b10e46009ca9891411bfe034409240758006072c0a2403ba27a10f49db80e12269001e006913f000e00ec049913a80770454006913d01c2001e05d9143016a44cc006913f0396000c77b8075000e00ec16792e5038a0512003c00d227a44fc001903b009e001c0299061226e05f489a84e101d101d605c80b701c500ee89f80bb2286128c05a9133034a003489e801322720194001903b1dee1e1444787630f6a01d47ee8067007604040b0816300fe42a414381c1015a0b7c17c913082030694009913900ca223c3da8087275a038e89886a7227501d60d28003207605a403a80871e3d02ee05d913501c63f74906807481f711248a040e3817644d405a913305ae003489e913f1dee3cdc0be913700a6038c89d849530c23e2c233837924121302071c1a5002644e40328ef7017217249ce8161284102ee006913d000640ec27080bb009e) (ReplayFast.packedGroup 6 0x2794bb8853f0dce646c0c295570602241c38f832913c210d4368918904c20f4c23a89e100c2017c03180a1094e3eb47ed92f50cea54cc3544301aaae1b9cc8d977100c2017c031871b17ea66ac4f0843525d60f4c05084a71f5a3f6c2b08300814327841e9805f00c63fbc33a80a0894f017c31a8637201a19d47f343d380ca017c8038fde8603086c180809d0b310ca639093a107a64b4a167c9db13ca25b41678329095e15dc257870300c2017c94884a72be20c44409881724921ec47cc978d1259129e381929100c2017c4d480f71f32497425344af91fa57c4188881324925e3447743298dce646a167c7030dce0174c8d82cf065223ca167d2930aee018402f84af02e60b3c3d644af8e06017407b895306530d941ba8870859f218492497710a1e017449083290d8a139c4c582cf12a5129ebb8853f134226a425789aa859b15fc20e42079382271402189c283531a0460240d983fa064403d81610352007c5f78bc7180218bc37a8715118a204446188050a461bd44a78be317aa4084c8390452d0240b4103930f059a06840ea80d90fb61f5c9618f6f094e15bc92041a983fa403c085419b89aa13442698283033600aa085c01f06e6042c7158ded053e38da085c01f0c1233ec0d483f90ed61b04332851f0e32231444a861d0442042c467882b06e6204414f81fd03222ff41bc8cff2d6a35820d4c01f1bce33f429191ef118a33f464381bd16c1042e1b9801f00f636ac03d8d9f053e36b200fc07b0216167c00f837303525e5cbcc88c50b7e01ec36f8dab19c213140238d4111b6183c30589dd18cd16fe085807b1b61167e03d810b03fa06448078be2835301ec6d6810b83fa042c0c8859f0b7e06a44d3864517a906a6b5288c3100a231432c85ed0de207f40b081910352403c5e341a990221b7c1bf91eb208a641c46d951d261e13243d281a88b7f274c3228bfc8b3f042c0fe819107de30144f186448217167c333961916c65624462885f0cce19641b986df0b7e22b4308810a8b7f1c9c3958d6d195635a22cfc1912c321c6446288c3119a233c402888d105616fc2eb8c8d1882321c61e8c530ba640842cf8c908baf175cb0c8719118a217c1b98cfd19fe333caaa8b3f062251c22ebd6190e3223144618805119a2234467882b0bae07f41bc88110ff65b449c282211ce9175e3fd819118022f1c5fd8bd517621bd481085d3320e4e1445e45bfac321c64467882b118647d446281910bae07f41bc8fa510221fec03d85d91bba2324abf9455076a1a0c2c481cb016e0bb498385bf2d3a46dcc1696651f3647e22eccd0b192a35b4b2296d08baf30246008bc72ec22ff22e9c81106fe641c9e191eb016a363c1da45c78d0616240e582ed260e16fe1bc857f11a217dc05f4337a902187214fc6651aad06460c885bf053e0cdc0fe80d10692299a19bc1910b7e0cdc72d83ef0b8d0cde0c885bf0d025bc464a4191832201dc1438609047906460c882150bae319a0c8c5d71a82171c2eb81912ea613442e98c6704620cdc44341918bae1a042ec85db032230e22edc6810dbe1c9c46a85d70dde171cbaf8c45071a32346408c6c8bb31c9c665975f189d175e34086df0bae03442ec96030bb6359428c8bc519a5176e36f87270d0222b447388232c06620494685c1032232322ecc5c70ba6175c06886590d0217642ed948507de5a8a2edc5c70212174a2ecc50f28c217644618d651ac247d46ee87468bb3518446191f51aaa16ec64645d78dde1c5446191f50d021c9c4fc977b191a16ec62945d38dde1c9c14f868103fa034410a834b13f2230c8fa8a53191a29442ddc8a90b764a322e3c5bf06e61a042e38c2b2fde16fc64a85c786e61a0438885c702ee580a2e3c72706e61a0410a975f1a22580a2dfc5bf0a4a01ea2dfc2871d510a7e14f822102c203c214fc16103fa03441a48681053e15dc64643d3a54e0f4a1cbc397214112062408c8c8b6b0a0c12045af8cde0c142d745b383a62e52160d33d058116bec6894bc850700a43038282842709041098283850616ae33d90d70cfd16861938c8c88b7116c646459b8bda197434e459985ca1ab2097c1e1025d159e393807e8abf13449ab454b893e2302294c229045a2bec5d5992f1821149e3948dfa8a1b1bf43808b2889ef24fcb6943fd87f20ff2271c22d0452300a26cd81d18bd128611684a089670b0401f8f26879b0f3404844b186ee5422257c5132d9d12b62b684ef06e50f3678295e3079906ce0d9886289574f441e844a9819608f2250c2291835120e6f785230905123628d8e9c89075cfc6f74481a5f23592232c30f2f9e0e1caa782650669118e39a92f11006676222dd2f71ac9116628b88e088ab0de4b8d44478bda27aa215c92b28bd10a635c842781a21c5220fd2490dba5b4220bc5ed270a08b432e899a88071974178822b13b110064ef8df887fb03dc1f8c22d065a166c5aa880087d71b9422389dd0e6a0bb4110881931860ae20c2d55703090fa644a822d2ac90f9e3798713119a2234b1892a10b261a8c34386850eae172a085d55516c1040e08581030f8a6174b7c41fb8d1e07ea1f2c6f52dcd01d637d8074810f069404340df8376037a0cdc3790335028e0518d7c819b010c4e4400d819a00321f1c57127e90f862b898da835306a4cc143dd8e5630621ebc5f9203d)))) (q (q (ReplayFast.packedGroup 6 0x3bc2aa41c780863234bb78328837f0714030805f038e010c64681bf1c55071e0c0806100be27dc0e388170f6207ee7cc8980838f060426941c5830207144f2806100be018ca1c99550f524b84af8836f06fa071c4b8898128721ecc448960f0b1225cc28885cc838f27944c98962838b150c4f280090142018402f820711fe15dc4b395f1102e1ec47cc81732ede26f20dfc6712be10606061818100c2018c0c594390f524b84253418b801224020c0c0a113762694030806328f6205c3d88813249225b4004890113ca018402f8f990302032c0e282ea83032794004805d030228344f9857b08ea14f42b44181aac624d44f2800900ba15ec23a853d0ad224b2067c0090142018403188fd28f623fa061c0a11375028e2c098630a62330cc778f8b0b62178c8f98fba8013279405080a3018600241b1806100ca017c7fb8599217d030e4d281bf0012030c1d386e700c2019402f80cf133a0dfc86381811ff9033e0df800901860e9c030806500be0e1486385991ff9030e030899f138a270c4c288b5103223b47d889be801301840618589019e00240c5899f130a22d49928fae8317002406780c30b120184031818b12ca0f4c4b1418b859a030c2c480cf0012062c0df83a900c2018cc2b96350dee1bec110823113c255bc4cc418b80c2018c21a894a801306fc0618589059a062c004835083170b344a6899f00c2018c1d04009819e018403180091aca51ec4088dcf1269002606782cd001247fc0df80c30936062c41188e7038e457c40e892e838f248c0e38df8831719d4030805f00c61f8c408947b1246284c07d89b2819f0b3400491ff037e030c24d89c512c226dc0c580cf038f0df442091ca819f018403180cf06dd062e4db8961138a01844ce837f06da033e40888231bf22512004c1bf059a07ec166806100c600244a683a1133d00260df80c3144601840318009019e0e9c4c18387215d033e030806305c500262c4806100c6615c1c286f70df61be485783a7038e0eac17390ad214e0d0400490548187018c067818b0186017c2cc8fec8743259cb1a8229124d0d460308063129a252c4b098570df225520c5c0cf03163f644f042d9930a0e144c141fb92c226dc030806313022cb44a2418b8c5a033c06181bf059a017c0319975031607ec16c89ff0b323f9c27e84211fd614fc4e542d980c2018c2c986f71356582c4df418b819e030c0df862d32ea166402f80631fce18ec7ed818b263e3f920c5c5610e8227144db837f1339033e061818b059a19d435584913152033c014935d02a61a320c5c6750d51030e061867501860b34030805f0cee062c7e083510cee4b8c8c494068317030c166818b0d560b64b64418b818619dc166806100be062c7de83518d5a627c999418b818619dc16681bf031603ec1a8418b80c2017c2e186ad313e4ccc9298fa88187018403190b901860e8485a9939037e0b34373818b06a10e86248973d0cf615fc6e4418b9f1a0184031818a86a3018402f8063138628446b2895b141a51ec40a87e7054632320c5c5c30316423a061c06100c642e424e86831f1a06fc16686e700c2018c0c5908f03f6170c2e090b5216e030c29f84c083f7018403189c314223594b0586f703f627820dfc1bf0d225b820dfc703037e50fa171c363215906fe17182cd037e0d443a5806300c242ec33d806100c617fc30389e132ea42c431d9725214d0d46b1787030dce19d492d81c7074265f20dfc2e30e060b3437381bf0cea5b8492d855d32f906fe171859906a2583cc7d81bf0ac20e92171c2cd0dce15bc0c0859f059a0184032806321660b8c348821c8b3f1c0ca1f45998dce06060c081830e7915be38186e700ca017c0318fe91f7615bcb07925b0aba19cc9e2456f8e06017c03280631fd23eec373997d05c606fc2ae8691147d158602f806306c63f8a2aac32913010b36166900f139a275c0308065285a25b443f881909ab57c44d244d3abe22602257c99f2be2259a253d47b1349028e3c880a1291e12e405144758a7251da051c53d0146259c4b4894700be032c4bd939513c217b432d85551239028e29e80a330710c0606589b281475dfc74594a70b1211d405189a9134226ac2899395060111d6030806500c625344a9895512962524af88701102e615c43e8961285a010c4ac443592920f4e37d98568753267c4c189b72f4a248a180c9a11356018402f89e10752108480481812199028e03080632c6a08c411480cb1271028605080a303ff14f4bb841f5819627ca051c97f0146257c050805f00c626d4af888150fce0a8c21a4185a85a21dc7cc40a381421f1c4fa80a3102e06144da40a381462454030805f0f623e644bf40a387a602845f986cb12fe0c041be858303ea0ddc02e83052c6e26d419481ff01de028c7aa80ac886b032c50b43d39282257c0508623142e08ac030806312fe58d44da430192fe26d4af8881324920c044af986d12810c0605081f5268d0616af8897e814302840c2830113c90ca6a3995f08603275cbb885370a7e0d9418083652ee214fc29b82cf10fe2064af8832886030b3c43d886b12e625a4180897086530b3c43d886b135226ac4d083018b16339448389e0859f0184032942d23ce27b20c2c0a100c201945078a012ee227ec2648c8d0a6e0dcc2a7887f103257c46b240a1859e) (q (ReplayFast.packedGroup 6 0x13847e64173893e12548c98011233501e602d803d23824e1c03c8193027e07bc8cf939f0e4a37da03cc1610156016c01e9043238246349bb911f005a005c9c38ffb02e2464c008919b00c6468402587752b4201e4ac890e7050e45ac0f6830a809720f49648f93233e04cc0259078802300248e0918d07b2014c02d803d20864ddc88f802d270e3fecafa843f0eea2d4c0088833233e0ffc0999053044a034c3ad417188f646347fd8499092646648cd83db2bea1dc4416847082db4e1c09c8ffb29a2508c82140cf991a60c42d040c399de2c52051d92d065902863858d0880cb46ec8a3826922dd018e24a97da80c31974b53405f81de398202ec5950d0a587a004c0090142231402e84270de60d2c4ff80090142231402e84270de2028c4f0405d8142231441188070012017c02e8061136e260c4b2830f12464414980898d13c1018605088c5100e002402f8063130e1bd4c8390950e2a09a417699371289017602e806100c6017c00486ef2c161a0c05088232d724c9a02ec065102e1ec405088e700be260caf985892cde1a0c00480c31aca0364a1c89b300ba23f2061c0a111ce017c4c195f30b1259bc34188c500124c14067805d018626ca02ec5f928da64e49f1814b2cbe590402e40cf801207f418040658142017c4c188e72be61624b3786831046033c03285f928da64e49f1814b2cbe590402e88fd2e5e02fe0658d6480bb0284462800923de143c02e9849017e26a42d896e30a3e2684cab8d64819f02844628009260a030e333892281470174bf6405f925200244dd805f00ee44144f0881b04a9028640884d512d901964bd95f11365017e4d288c5102257c44b640098186028400489470142002448d818b0142002402f895b28721eb443089e500ca25244c989532c5a2552032c0a10012062c02f895b28721eb492489e52da264749c2822112a64e2c4ae405f801202844f280cb12ba5dfc29e8949272a246c4f09385045a1974125826e8013062c02f8063038e019406781cb03a624d400487af0fce032c49c82a31239002648f818b00c2017c004892d1f322472004c9e50a7a062c004806100be16042f18589123a05b449980a30ae65d220b6d49b008603bc8518944819f01940c589e500c2017c067943902e205b449a85730af203bc499949b1259033e03281c7123e1eb492480cf04425b4448e40cf8f5a492403281c7123e062c4f2891d323a5b4c496938b127101960c5806100be018c178806502e60a8439981710f6220a4994406580ca08a40c581d3191a0194114822b019625ea032c2f1038e062c004806100be018c14e87e50fd249243d8943902e6072c0328f99019e0cb44ca898b01de280c05141738fce209c994406583160bc402f8063053a1fa43d894390fce209c3f09259038e00240308065039632344b182631302010c4ba81fb285a05cc0df8970819f0c3c02f806305e208a40f540a1819e2794be181c503020024050806100ca017c0c2897512ce23d46468971098e074c58c418583ea07140c080a1040e03dc0c283291359081e4f88e2b137a0b3c43b9438830b0184032805f030907d60c0800900c201944868905285a21fc40c95f111f907160c08009038a07ec0fa8207121a15c448242078ae615e44f841fb92ea15cc47a41f580ba27940678703038a15b429793210b12060400481f511fa15cc4d641f593ca0024050806100ca57c4194881701de21f425d84c30aa224344e0816b101e07ea0e2c9e5019e1c0c0c0800900ba0184032805f038a160429793210b1207d443f854d121a25d44d695f10652205c07787b102e2072c05141f5838a27940c08009014201843d98819095e07d4af890452efe258a0fac06100be23f40b88173039606fa0e2c06100ca07143d687a9249249640fa89e503020024486897513e203dc49081fbaefe26420e2c1810012018402f81c5121a25d47cc89f0838b2794004806100ca5dfc0e288f5120a23e4477942d10f649249c28206838b018403281c503eb50b42a784c913d907164f2977f10f649240e28971125a262c9c281f4838b018402f82e2819f0604004806100ca017c0678a07122e07144fb942d10fe1ecc0fd41c5838a033c5088009122e0604503857300c2019402f89ff0992153c58c887f03961ecc0b981bf81de028a067c1c513b606fc06780a1137615cc4f280a100c2018c166887f10fa2064475947b1356165cbee977f2be60b62171cf9912d90b36030806528fe2742103c0cb1225033e103887d019d081e0c08009040e2432067c817019d081e030806528fe24220e2c18b01420604030806500be071450389c503a62c6426489fe838b018403280c328721ea492c9467037f275c0c0c181037e25920c0c1bf0142267c0c581c513ca081c0c081bf2872074c3d687b30f6249244488829124264741db80ef06fa583c2c485cd0a1e52144d441c5840e010c4ed4181830207140df89b6840f06fc0c089b6838b06fc0218d6513ca06fc0e28993130507160c581bf0142267c4d4943901ee1eb443094af135506fe0c080090e5606fc48b804311ea243c37295f11026206492481c5120a0dcc39a81c711f25b44484822110c213142888f452aaa17ac30683f50c52244a0e3d4a313c9071600481bf11ea0ca4077976d13c906fe0c089e5038a06fc0e38a112936) (ReplayFast.packedGroup 6 0x1e4a51817f874e0a3a0a8cb0d074e2c6c5808b4516425f345c440398bf2189c01c82b1309500e6a51834b0072054416e86270c4a05fcbde83a700020d44906862482ff052c31380cb0dd205fc80e9239082a350c381856b06a3683c358434b807205440658587274500e6312871d007105460a586250dd2528c1a581510e065ef473241518196528cc9882dd0b5a0e9c1a8901b231203ec349985102a240da1a8c0390c490d2e27697ca868f1bf4bc9434183620612031c06303824872194c6ab0e9e5fac3a6430b956a0e8c55e43018a2e4a1217cd05f05f237a46ae8d5928f10be62918a811ac256d46b642eb81ea230c8fa8f9d010631aa173d2f704d90b8e28b8af285b34bdc54842cf927610b4bdc825a859b1c2c0688a448587341c6da82212da21fe43fd91f525c2208c6b491eb06fe09d41db80cb0bf2513c33d97590d0659bc58441bbacde57cc2478387061e20ac401876d076a0edcb68923d016e069c0dd40d584620d8c4c98f2506e60352152c72927bd0a8e31985a681ab08c406a42a18dba4bda14ec42114550a3e000987a84e317fccc5868f272a592422f8ed484df0c3c66e40c1a7a60304a00862a84db357c05d8a80847303d446280d10dbe22b47038d8c8283148c71540f581ea034421386f3260a38fa07ac14101ea109c37886f301a24c1429295151d4103d621386f10de6034438c80f529f608e4bf695971a6508e6068871901ea53ec28784270de21bb411c88b904e247a48078103290908e621386ed287e0df4a7d86f10de60634bf694e5170a5c5c6e6864d29fe08b411c82f881eb034438c84270de21bcc37693051c3230ac75080f508610506a7d8141097e53a2131c23d01e1096e21698f33209091659e8b3903222bb20d2c73307760ed415281a52b2508e692488c708520c9a112c3530d661afc3f7420788ca61e42828b10801300241f341fb80124eaa05cc009017107d6004823883d700241a341d780124e720e3c0092e6d06de00481b6838b00249d441bf80122e6a0dec009257506ee004953c836b0024ad941b38012532a0c5c00929d5061600492c6830300243ae4015801200520bdc0090ea905ce0048786812f002404b417180121dfa0b6c0090f01059e004878482bb00243b041598012133a0a2c009255104d600484cc825b2ebc072982d17a504a664686571ac9046ea8f93d681fb365412840eb827e11b206ac6810c350316bb28cb481631a04118899b2da1026e9c384b2810f647407b965680ab198c136401f9c92007c02a83232f7a391a02acdeb2f3e0154976401f861237ac645801f1ac501e634880fa803f007c03c80cb1c8501e600f80790442511c7214079803e4bdc3fc92e100f2096c7524079a5ee200c46787f925c2007c424825b1d11007e6d78d6319160c4400f80d90e160554a7d943f0c0a0df4a7282751dc253fa00fc01f19160fb438a88c50ff64bdc11080f1097253fc20682b32b99007e0688381003d01be38a88c50ff64bdc543804b1ae10156a8d93e2809703dc19683ed29f900ce0658c2a802310845c980111ce60dcc0d9962a8023004475a851b1d1d00465c9850f002234ac0198eb11d1e4e547598efb114206f465c40339d1e145c0658eaa80235dfc75585171d1d00364c4806f051e443a002d3871ff6003404d809f015e032406380c5233645ac008805500f204e4094804b21ce41e48cf85c91ff600cc0b081350c92488c2a1919908fa00144299216800b212c96d8473000a4172019c1a3281200cc98c918c80f3003402a8011018a439c063916b019202bc9c38ffb29a2410c03c91d128361dd43bb878d0f76021c8c380b120f2051406981a3283a1f340b680fd065e16e41d884db075a25dc2a040b19ff6410ca0d87770f76466c099919f0b924eb40d391a1276e488c8c6844b15bd00468c9800d0192466c23f80c521ce031c8b580af270e0154008919f0b9211145a980b1025241e428080eb0346046c0bd40b1a1ce3fec821807928363c043bd40118012003402a80c9233611fc02980c521ce031c8b580af270e3fec099813920f2410c0d18011234201e40b6941d28360ec41d9832f0ee2461c44793170596468a03cd16b1ff6012e143829511ee4ce488f40118346170c0ae400d80124e1c7fd805b26ee470401e911f231a410c00691a10022464c245804b0eea1ee403c919f026604fc83c905921ce4744069850901625694a0d81d7258e45ac14383b105860c2a03cc3d909c2110412286a120f204b48734011801a468402d803d003247049c3807900224634821919f09c23fec06a812d20f2653c3ca884b0f16566486281b502b2488c2a1919907b6121c23940d5a086467c7fd90e7034e1704afb407980b600f482191c1003a4e1c09f91d102e210ca008c05b003a01e4219400d80b6007400693b5232500369bb93872382016c00c801d007a03540069043231a447c008919b030a143c2708441273e2d4c63b822d0c5637ba06ad043231a3fec0b091d102ce04fc09681bb218a467c83c81592b6e150c8cc93b52326110428088d8801b016c00e8173001a10cc8c9400d80b647048c6802d00324e1c7fd83d90022466c00690e70162035486281c102b256dc2a19199090a2a1423940d5a70e3fec02d91c1231a00f482180112336003487380d503020616c9f919e8303))) (q (ReplayFast.packedGroup 6 0x447493f94f301be445486983851ab10ade6f485931bd907ee29e80e482472d4c07280391bde1974316940d0442578434a81fb02460cbc12595df053637a415b81dd22b50ade07286e70b26165c64693f118f50a6e12597272f9a0eac2329879040e0afc17782f30d0a035c1a041fb81ca00e46f780950c5a1cec1bc82b7055a37a421b8c751aa60e1411085ed0dee22dc18895631cf259740a387fd0ff20fd434181cb23ea3b0c1a38e0324d2130c024850309ea250c551412399e6039401c8def0bda048c37b809503f6403c3c899311bce31d46f68deb098e163c6a98385062242120fdcaa101ca08849d1829b03f6264c6f341fb9bd60394bbf81fa853731d42bd857d1bda50a40e990171aa507ee26381fb191a03dc19687f91d8635920fdc1d30d3637a4aaf80f718a102560728039012a50346f78b530b362ebc04a8def281a2d4c32e921f135d06d6072870706c60a6c2d68cf72239036e11686f70756092c187838703f661e4b93820717b61a1c34280db036907ee1c3830f0dee17b437094df2f9a239c47488ed0466089c30987fb11762024451882b0c7a248406b9475076e0f7c28381a303f50c8e3708735100622b447388070dee17b4ae3966f12420e1ca3a95f3259a2d4406b86870d0a14140da42e78072039204ac0951bea0b5e07280390645025604a8c7481ab17b41c683170dee092c32e8355066a201c40588db114a140c32040958e66039404a80391bde105c5a94095812a039406a82d7199a0b9cbbf94d885cf33e407242d781ca00e46f7831116a61ccc030822d2aa5035607280391bde1ccc5e9831116a62bbcaa98060812b0b5c06a8b5301ca00e46f782e70762025420042e7987603942b686e718ca1cf41bb8a5518fa15e455c8c7681ab039401c8def16a6579444e88030cba0a1cc36823d199a1c1c1738d3f251e0352173d5e5113a200cbc6830d01ca1004201837d048e3b6216bcb5301ca0b5c01c8dee85af1cccaf28417112620141aa8c50825b3e7c0e5812c8013146400440e581ca3842096c385073d03966f982d701ea23143fd80e518ea2d4cc368d5281cb37cc16b80f5119e20ac03c80cb048603945d78c8d190a295416e8c6520623142072c0791be60b5c07a88c50ff603440729447044204b2072c0790486032c6f982d701ea23143fd85f905ba189c11092f71bd234fc072845b14fe35642c9857727c90b5e6f98cf3288e088463a99df16a62fd4ae4415f8af2057a122cc8d05ae2b6a11aca8b044b07cc97b40a181421a44a7d8328828314840a0410b81ea231406886df021507c64578bfa821722b408591dd0b225bb20e2c5f50be608d40ae418f82860012085c6df115a08948ee410181ea23143fd80d105cd028636486d10e16042c0c780a1075a0404ae681fd020e032c6378c471952317428a947d2041040608580cb075a041c08580430da21b2434899330cf2071425c94ff047a040403480f108f21cf40148f0a838b1b44c998275021602841d6810700865c3c3858c7923ba0f4c65e94cd187906a6c838d910f824082050c0a1031e042c02187032c3a1c2c38486ed0e7e01e40d485210a2a007c71d87290ae2131c0f881c50cb20d245fe41c58a2a306c68e974f2b8e0c3c597972111aa17cc2fa863101f203cc40281c483e302840c781a90a2a01e4083810b0e161b2414395cd03fa2b3c6e08d1d1afe03dc3cd41a980f20284085870b0dda1b240d495cd03fa03c41108ff32a4106a603c80a10e1606a40f896931a0907c6385810b008602840d496932f8a07c20d4c6d10d2219e4c9980790142063c08580430e161c2437686c9044201a439e8245044203c423780430e2e231443c81a91c860f8c2c492ab21865c2467641a98e2e230c118967b2eaa5f1430681a917fa149c5ff4245a9f215c4ba841f19f0e5a4cb42418f8216032c08580430e061c2c384818f1cb25c746508d171cfe0eac5bd418f9c5a1c2c37681f10e2e231408580430e121b240fe818f0b06480c19196f30cca0914457970f154a1ad2122c8f1182507c6385810b0d9209140fe85832406063c5f8832303e231e2122cda9031f0e04085c3a9075a041c0c7870b1b56042c03c8d130da264cc13a90211ae9063e38583ad02160ea41f3818f00f2041c262870b2d2e34746e582452d250f9e38581070da264cc03c827507a7311c637902118b9063e1b983a9075a1c2c085818f0dda0f4c38b88c50ff601e472182452a410f6e07896a914ed091611080f10e161b44c9982750e061b24aa2837907b62f74114824487b7408468243d38e16041cbf2870b020e1b243fd885f09ce03dc03c8dd1153615fc90188e32a41063e03c84c7020e1bb438b88c510be21e42738e4b1b661b441e98ca90d22063a1e9c4c701ee1c2c36886910cf211bc2a7854923ce162468e858d267e4aac18797fc875b02843818c92814301e405087031ca90286050870316da1c0c3848e5907560eb42628e30875b1c0c71e43ab96221cb420b40a18e0602821d4c70304235864108400d931200346c38ff0874b476c8f08547219d041e03c81068747578403b43a1976e116a1b4d2f72d2633621a9d4850a6a0da49f7411b82360bf21a8c6610cd62fe21a5c72724c10ac65808e3b051f0a8c8a54157874e0004c3e403980720a3c1b297732f5e055c38f428f8072) (q (ReplayFast.packedGroup 6 0x65e419f813d06be048c5a740ab8082078c035806d81de002c0528737027a04c43b3980d1d7101ae005846101090106052804100d5011e79f8f7f0d961b243738f6d0ca6011a035c14300d901062878029014a008439b86e90e721b9c09b8ee51dd238041358b9f0c2a3bb4bcd80aa8017008439c99d72cd24e1c05281370286010401680290e6e1ce437386eb033a01ac00580dd1e263b3c79681692932078a06ec0290dd21b9c3a1400b80423b947748295001501ae01686e70dd630544988ef30a263072020c13d014900a6052813d0052128c37580a100421ce4020817d00d667d2020c029008203bc06e80eb014a016409884a30d921b3c9e8835d01ce0ba405681c1331203c2091c0211ec23d341d98f1a81d7016405281310286008439c86e721b267ac25540dd808200a42c486eb01421a0c374802d01ba03ac6a7868f181d03ae020802d01ba02940a18f7e81bb146c0f14041814a1cdc39c8041005a050c09b8ef30a42380437486eb0cca197c3478e7c8083029409b80410052008439c86e70262016406e809901a24f441e890d881bb029409b87370e723802020c46b010900a605280dd0052050c37580a10dd21b9c09b8ef304b203940208c9a80db04dc779402980521cdc39c80ef033a4e1c052814300521cdc39c80ef032e0374042843d01de1ba4375846108ce04d406880d9297652847848f831e363df47b385092efa122c036402981ba02940148137010a11ac23080eb024604d67c08f7f1ee613f40f14123814a04dc37580a10d06008437487390dce03440fe81312942340c86c96091cd503ae39b86e90e721b9c3758ef304fa3802020d643185500a606e86eb0142029439b86e9005a050407581431efa3ddc09195fd1ece38ac64680411c42106487880291de60e6407b830a82471bac0a086e91eee57f42268e2b07f20912075c0c9092e130206ec0a50e6e050c2f140a58042037407580a5023711ac35840eb9eba0374373802d0dd603ac7a98449023503ae06e86e7005a1bac0758f51089e046e2a08f5881d71ba437592dc81bb1ba437386eb010a12e40168f5d08263d4434783c0818f008435540a58dd63d643738210810b0084358406b8e721b9ca8280f113cd011e31b8e588043008406380470dd21b9c0524021808e031c06e864b00423dcc77a821300d6505404240dd808e1b2c36480dd2f12007490940dd818e011ca6b8f730d4e01aa063c047005a1ba437380dd16b2031c8e1805b1ed2007421b8f730882368a06ec0470d963f1cb81406b805a1ba43758f7b087e3f4a023c0470043019c00b806b0042549cc5a823f06be005c035802100ce549cc5a86e92a3e01dc06e40e5a9424f6a055c6e90dce1bac0bb97471d7208b4a508e9a808f031c02380ab0dd21b2c36486e701ca03ac159823d0e86081c79482b7152e194c08d40eb808e03aa08dc6e71cb266ac86d40eb856604d2023c0c7008e034410980e5a82a1b2cc57855a808f031c05580470a7666ea023c6eb01423e9437480d929421c5c46287fb008e32346968b952f020acc6124047808e0fd437580a11f4a1ba406c94a10e2e23143fd83730d961b2436786cd01ca03ac25292410b1207ec653849102462e0c6548d1d290e5e045678c1b117e046c0da41238dd602847d286e901b2528438b88c510be0dcc0919a0481d71bac05087370d961ce423680eb02863c547ab85c3315e3d6c1058251078e0f3ca0a412381de1bac0508fa50dd20364a508717119e20ac466888d118a20443fd83730e6e1ce425292410ba2164c0e58ba1198a340c69b819d2f02676c6cc8c312d6a01dc6dc40e58dd61ba406c94a106e602847d28122808f1bac0508fa50dd20364a508717118a217c1b980e5008e048e7318e810246164c9ff40478dd61ba406c94a101423e9438b88c510be039440883730e721b3402395c309d632a474e8d1d1d1203bc07b8acf03be3834c898d7e82471bac05086e901b2398c74096dd2001039637583730dd238acaaa8e9081571b2cc5780e5282a02ac7b540e58e6e55b439b86e90d921b9c36681230566081c923823d0e860adc0f28f13152e2ab479080e532ea0b7ca748f2b0116170c79742b78e720d7c06e830305fa0e5c0f283ce84270d7c7ae41238dd20acc34f40aba82a02ac091420b8d966782103c0a9013e57520fdc6e90dce180406c8e5081bb1ba4373823d01b906d615994150dce0d9c37486eb047a3c8c47180e30142604c07083871e9d04d637486e70f85048e9ba903481cb1ba4159823d0dce1a9c34f8e590e863c8479886351e65037e0e58e048147471c97f965c805b00b413880e4813722b439a88e7037500b60168df0812b18b41e6402d85ce337c072809501be048c04d802d1bda37ac072809504421b9c337991b1bce50a463a80a31bd100b62a1802c82470c141ba97710dce3ee2016cc7501ca00e46f7809b01be1a5404a830506ea2d4c11085ed0dc21bdca068d53138e0a0c109831125ee2d5c01687ff0ff209d444c8765240a082c09a40df8136048c6cf409b81be02546cf80e500725a0c1ba83050135037e5a980df18ea37a407280391bde5034116820701ca4a0467940df9bd2039401c8def0cba025416b86e7281a31d4116820701be0de4aa281b519e5037e0fd82b70762039406f836320660e9c89240df8762) (ReplayFast.packedGroup 6 0x3754bbf8ce70a7a1cc4ccc8e49272a2d1c6e980d51b8d02ae055804b1c8d02ae01c806d0a7a5dfc398811b015631646218cb3272a2d9465a80d5194902ae036853d01564e5472240ab82362d94036977f0e5a0464055890b15aa036c53941198e5a335408c8d888237666472440ab80da5dfc68086f7070a0c440554119845a0a6a055d1d304960afc0b18bda80df0fe4016404b956602ac0688c8b00de03c4110804b1c5102ae03680cb015501be036806f03fa03d406888c501e2088464580ff8ff6225432a832701de1b0c34b8cc281cf233c41588c5102262049938759307d01be03680e700da032c05580f5118a1fec03680f104424bdc03740e7819632ca04ac0391ba101b604a806d3332039c6218e4901ba323452e8efd1949039e04a803900da32ccccc8e4914be323438389932c0249b464c8cb5194a29b4016406d812a01b401c8e4280db0254a5180953332392439386e501ba03fc3ff87f910061fec44c91f5100a208c036873508a60dcc244830f2be648f426d85370616092c07393951d4d01b607f87fb10461fe440291f5012a6664724872701ba1a04680830f070e1becaf9966f28ea48f41db83b50672123c0d882d5016e01b40a280db0d1103fe68080953332392406e938514662e2c5bf8eca81d70c8c04d40e7b332392439386e5211a5cbcb4c853716464e540308d26812b025406ec0111b5d02567208d63012a297465b81d301ba02ac07a80d1119a233c7cf888d1056392400f852328b1037603c8e491f3e0f2c0688c42812b02541108e4725ee1fec4118803119e1fe48fa80f5015601e4724888731021704946409581e2037497b87fb10460c4456c81d320621ff4724837d06fe0254a1f40dd81e206ac56c80dd00f2392206ec1d30ab23a32055c011008e07f469240958e1634a2008c0ab00223902037c0cb1b110046645806f012a391c00881071c92032c06e80f5118a1fec10a953f1b1101be64580951c8e039c0788221020e3924377801101a21f1c03740e78156323400880951c8e041c72480d11aca07ccc1640bd86fa1a0c76340ab812a391c0838e492fa602ac00880951c8e041c7248edd06fa55c2055c0951c8e02ac80d827701e102ae2dc80951c8e041c72480ab017a03766108bd9018f3e6c57c40bd8b72004404a8e4701ea233444688c51022041c72480d1042a441c6c48ad51d1208e41889663305a1464b18816305220dc2055cbb5032232ca04ad5570021021e34190968023021c645801103fa349421d83452af5021e04380118022391a043c2dd01e2273c13b4011aee214f4bd7802d2ee60d940438095194a32641b98039120e32cc65a999907f2147400840958072021c04a80ab1d1234949fd8ad481575dcc01c8e6c812b5dcc1b983652f5e00b40558d0f3332392439389071cde196c2238c0d06ea02545b940ab810e6664724977306e60d94bd7802d2ee2143c1fc80ab0d4a4644116830f164502ae565851d120e2b5a043d77306e65ebc0168c8d15a6348c71580871d0d029601c8d24810b08acc514073871a0c5c4098819118e2024476946106623a22035d305119e20ac9959811314d011e19781fd1b66011c078869129f60ca4c9b86d13155011e0358047065e07f407882210c5a3314a9b99de80d70cbc0fe80471cae0cbc023806b0f2e026419781fd1d8a1a4419499370da20bb4c998275212a365a035c43b065e011c0fe8cc5198225f4bf6404780d60e1c19781fd0e220214052807305da011c76580ab26821f42055d0291d6d011e035808500e60bb4355832f03fa0e1c0358085014a011cb97807305da1c443478b5926823ada023c3870dea2084bd9804680e71bd4c08954f00e61a0c023c32f070e02940fe871101562d64b63804681570cbc5fa8825118e47bc39f832f03fa1c447ec96c71ca20394931820f01e102960fe8ae117ea2a7476b8ada810b01ac1c386f50e2a2324abf88c3119e201441583b50596123c1c38a09034e02dc344806d903e22140b981b300a20cca035c387065e01ac04282ed00da2aa2042c32f00d60e1c37a876900db18b43888b592d8e1a0c32f802d070e1bd4aa682ed268101ae37a81fd00da19840358a3680e30c3c1c386f517b60cd470585c10eda5dd2036c1fd0dea1c5446288cf0ff620ac036972f07b62982036c6f50e2a233c41588c3100a232c452838711921a14abf8a0b15b628241da81cd036e4b245ca824b30520ccc36183192b561902035c3870cc203c4110806b0b6640bc5048823104a20843d587fb101247d4b6887450c6a1a1c3428bdb0666641c18c84ff03622e5428f858f030a04643ca87a1029e3a7c0b7807101fd01ae2d9967e808f3adc77e8e988083382c6a288070d060bd2014c6ef2a9a471c84a954f091e08143ef4021a47e3d942e8400b818e002c01080a50e7204dc0a181310e6e38047bf8f0d1e763e02005c0a500821ba400586c9004204f40a187370bc6039c01486cb0dce1bac04284610ca6011c72c80e50cba5d1a010c0a50e720104374823d007e506409b8021058204c405e951f027a039c00586c90d9e4f441ae80ea8083002c010811b0082002c01486e90dce1bac03580ab00da11747988f6909c2678c650406d808202ac03681e281573dfc035c029014a008437487390dce01ac0558f4d1e5a011c13587430572))))) (q (q (q (ReplayFast.packedGroup 6 0x518459240958a36347203dc531207a330a039c42b0515010634f807300f600b404a804101e2088405285231a5a007ccef40a581e20884083807b014a5a4c69b40a581e2088403d9461118a1feca90409b80f634b456d95851c55010603d809b005a02541d180a502820102052c1ed0b5e5712020c09528c2230c8fa807b0082392a04ac00b17e6025204dc1071cad025603d8ab700160dd439e806904421f1c039807b0e2200b404a8d130fa2677a04ac5211ec501ce03d8c8e8083002c1bb83050d7a55140074027a88e4ddc0649022803f1c44016866b01a2197c5fa8b9701962d62008d3e308ce1ac2007c00f008236ba007c00f00220bec0398373001e007c0168e411c5200e4721999907f2392471a83650a3a009a039c00f2faa0042013c9071c89007e013800f2f5e0254039804118da0104673843d003e1c9c00780110a7e49b49ca8b470da6374cbe5884716210256217800e80e7010400797af1ba10106645800f00826664724872700e6025404d80970d02255c13880aa81370254039800f00826664724801102c2103403697cd2e4e5f3cc3c80b70b7a069c24782cb009e075a04ac09b0ada025204dc041001e66647248073012e026c39389d501b62d9204dc00f04e2391204bc7270dca03aa04ac00f083a0042039c00f29463402036c30f070e1ff2035c38507d5010672180278072003e0058011001e39240508079201e009c020896f1a4901066458041001e007c723865f00223924050900f06922ffa020c011001e392472380a1201e007c020866507de308c1a48cb48083009c008800f1c92391c050900f00f201b46598dd11a4a308475680f5101a2314467837d0ff6204441583b5296e3622013c00f1c9201e4a7d802700825fb47564041804e00440078e491c8e0284807801f0cca0fbc06299df1969009e008800f1c92391c050832f003e197c0138e8b01b1009e008800f1c92391c050806d0dea403c26d807902c232cc6e88c211b120c44cef837f2a3a561c11787c928aa034c013400f9c8e003c0358041050e61d46928d8900e63ab4cd08b8c80e7391c035806d001e010414398751a4a362418b8dd1070e3f6413a807306d501c618783872862171428f96592a3259fc8fb963301e6075424783408083002c0358e4700da003c00880712b9a01046e88d251d4a0e1c04d4041808201c4036800f002217e4bac964106ce03a466a8b37069e362c00140418016391c00880712b9a01ac04a83850082025c752809ba8623a2204bc0951c8e003c58780e91886023c65a409580d6391c036800f1ba2339c5a380e93342374a038c06b30ea3082020c3851c8e1bbc0088041305a59943b48221186d0106036800f0e7e0e9c02080711c8e1984591806d001e1cfc1d3804100e2391c330806b00222e341889759083e09d4409983e80e3002c0358e4700da003c0088c231d5a349cae6834d1d4e0d9c5c7807104d2575a020c385062201ac723800f0c5a3f6413a983f30662064408822111da208ca23928d1cf64c9cc408d25091e069c0e3804080d7002c723800f00220364ae6806b17b2031c5da406b9c8e01b40078095012e310c636809b0cce0bc4115805500d5026e5878097801602540078e470c1201b400880d92b9a605c377834904625bc433280a3005a2a746e940959c8e01b4007801101b2160c66a8d4718b25b94b69850f0095003e72380f5119e20ac46191f511962294462881101a20cbc377806d0022058404b809b17ca255c5ec8f9f264e020c94681a7059602dc247809502e21f5c3d0800f04120534c5d409b9c8e03d404b9875013602944628727042a5c3cb8f40a5814a025c0368e47019a2f9410a8c6c819b391c00880a507de025c37780cd12ae2f6461181f5176903367238011014a3a2c0c840a58e7e029404b8e47013603d2052c27b0021026e46287fb00da30846e88d89196661b497b831101cd025e6b18e4701ea233c41588c323ea232c45288c510221fec068832f0dde00440b080971f3e4c9c041928d016e069c17682cb091e025413a91ad04424bdc645409780da36ba04ac385307e0dbc361831d063605343d392c3110a056404b868900a61902043d305119e20ac46191f5118a2044c6296651f3e4a349938083035a0b4405b848f0fad01b60438e4700da01ec2ea8010810f391c36c806d9c86511c16e989c80ab4c1446288110786021caa5404b870e1fe43fd91f51046522caf9401180da032c06e804b01363abc5c68cb32efe14f405293951d5a0044724801f00aa0334610401180da032c025809b1d5e5dfc052853d272a3ab437f8b8d049632cc18786e515aa03740088095070e0afc2c08bdb02d62f2a04dcc8b00da0374008804b01362e44bbf853d33322c8c9ca8e4904e62e3cadc832281370044025822d0136035472c84170bda19746948119003e1c9cbb1922881ab01b406a8119153a00b208cc09b00962814008806d0cd2046412b97052ec626ba08cc66900962b646e283fd1ce1035604d822d009634a4502801101aa4abcbf68e4881ab012cbb1409b8dc20374008806d2efe14f4ccc93951c921c9c06a8d2715ae296c04d40d5b3323924393806d2efe004420b865d1dd626ba055cc2301b62be204accb315aa34947368ead01ee092c15f4011809600440558dd51a8e0254008806d0096) (q (ReplayFast.packedGroup 6 0x2a02010c0af18ce154c09a8a94802b03d44628069044206d43fd801530e6319a00ac069044203d446280a10ff661bc034808906e61824010951f002900860348221011203d4467882b118a1fec22d851f0202314c8188a56802b1bbc06880f5118a225411088cf10562334446887910be1fec057837908b6147c05a81b301064bdc19399e90caa268c186831506260fec1fb80ef002a060442d92c3004252240e5800f0afe04840ef819d0bee33a41579528810703d4467882b18a644047e19327010662042e3800e811301a411080f5118a1fec0b24069836a03d4462885f014202240168145001e0e0c6d58069028238ac71991011abd01a60da80f5118a217c044802d028a003c1c18dab014202bc078837910221fec0688069190e38cc0968d5e811303c4d048088837720746444089828a028421e80f5118a1fec0078089192a2dbcab18d6c811303d40da88cf1056233444688c501a206ec6af8c53166235946a0902524ae0fa405a8088837706d40dd8c87191a319c28f9100837706d407a88c50ff64bdc7cd831101ce2d0a0a2c0af01e20de40a241b580ee03d446287fb044206d40b2c165190d06d611080af01a203d446281b5060a0dd43fd88950142046440d856d036e52c40dd896b192a0d7c47d8c8d001232220ddc0f5118a217c3fd92f708a24dbc54041b79ad24bdc64841b5815e0dd407a88c510be1fec44a80d100ee088408c856d036e18740da86c12ff106de55292f71cd106d6cf48c8683670fe419b419181ea233c41593272daa020a0c3ca6718c6647c657409381ee024c520815d82b2003a057c6d9015d05562b1800e8247574400740af836a048ca7d80ae824706cc0c88bd5036606445f081b7030e03d446191f5037607340c886df177e32f464685bb115902be0d98191030e03d4467882b01a206ec408889501421a44385815502ba0fbc268950f1a7a0874091837d27c265d4c9980af0bd6181c26b83f50c3a2f8c5ea8bb1045a0ed48fc93b28367061c07a80d10376071c0d988af17c62f540e6c7fb06224bdcab180e71811071e021815c830f18240c341bb8c12231407a81878082682406c411f8b06046425c835b0a5a4f2caf49323030e5214aec811f0dae4d5433c41b783222f8a0d9cc6718a632541c29a09005a19940d98b0a836b1824131408981124de20d9d305119e20ac6fc8bb083630cbc6ee93ba829f3a2c0d8800f0e52063429a86df2bce1efc0a794f08363161429a819b05064df4a83414f801e0634474887b28a6191426186d30dae132c0a797228067028401941ada1fa507480841ab8a725dc20d4c22100ee3954649822d16d9065e289802c82fb03bc0be4185830a4724bb5416d82c205b2012c025109d061639982992c9e1eb43d8924910520cb414b83ba82fb34e497c81470ff21dbc2b241778dca23520b8c377023105be07b8d3882db48840a2416b977e2c5c6268c730fa6331a0b4c0790509002e005920282c7002c541415d801625ba0acc00b3235053e0058a42829b002c9f841458016551209ac00b2b9904a600583be8247002c10d411b8016489208cc00b0e7903ae1d382b10c8e14ac5e7858b22b9037666483111b39031e07a88c50ff6031ca2382210739031e05087112e8e30ac39780e4815714ac0944027804e01060558041005a025406380cd80160332063c665018e03ac290866501ba5942075c0a1187e3464bbd8bc8818f031c33286f50e2a233c41588c323ea23144088895014203ac1fc910d0c4204645d88d9118a5046645781bb181103ae0f88c86818f199437a8715118620148fa88cf0142335cb798cbd0a42031a06ecc3d115e2f1a066c0cd03f903569938289307d010604a80d903fa0354c42804080ab56f40ae4041805a02540208dab07f2148406c80d5008603743328713118a33846dc88951b5a0a7c39993b91b6a01546a040dd8dde1bd467840d5805a02543328041001e02ac0508dab0a420e0c43288cd213a533c67840cdab9a0362055c09501b23a2c0fe4095808236cc68280cd0dea01040238095015604242418717118a2044ba285a92bd63c1c6b3837f2d021d241b64095805a025468280d5198a30c424686f5014a5a4cabb88c51186233c01a82291022201441581a91b31035668280d501ba120c05288c3119e47d440280c681bb0e1c06dcc8d286232a206acd05019b01040238e8b01550256020802d019a011c53b8c471a6e33640fc809528c1033680780ab808200b4055804714ee311cb458d12815736cc0b080a1015625e46238cc5193a0e1c29096e32c4258cc73588c3119e069c24791f51056604405b82cb03ae5d8465440c7aaee5a4c01a830f0dea0ce441587272cfe47dc1c396332a3206ecc08923d091e0b2c0d38639049a02dc0b681bf253502ae00580ab02c20284038850f0a4205046898e81182235d42c181ef018e2ecc39e40c78b061fec408952123d60a24cb285e280e302845e880a5118a230c46787fb1022201441595212d2200d419280711a6e285466c4071876e0ed405b80a10dea0f94705833903460b1c13281a91aea366403891f72c66031624781d681570284143837917a202ac05288c51186233c3fd881123ea20144159521076a088417682b904ea4ecc66c89b11b321bd40dd8e0b2c66497c12781ea8157002cae68140814b) (ReplayFast.packedGroup 6 0xf2475b40d98012033405288c50ff603c41108369011d033602e808f0022002407a88c5119a1fec43c888d019a1f1c06c80f104424bdc196845b0cde35fc28c842b001d036604780090469033607a88c50ff6002402e808f0e22033454581a925ed033607a88c510be1fec00480cd044a35d2066c0091b7663d46bf405d819a036407a88c510be023c004805d01be2a2c6dd8d7e81bf03d402e88c50ff6023c00492f931ea340c0738a9a81b3033407a88c50ff6002404780d901be08946a540df81ea23143fd808f0022037c07381f91aca160407882210d2a0cb40778119055a0d4cc7786d70b55039e07a88c50ff603440478011050e0084004891115164bdc111808681bf230c8fa8009063e2334446800903f215dc0e994791afd03660478009044a3662066c009008e023c6758a771a6e02bc0fc8cd8815f01c40108009220a34d2049c1ad2111023e0048c8f00220b740658c8d011e024c057900105d6315a05ac00106fa3784057c68301f5024e04780d1012601c466386f118e6032c6468a6703a651541be857727c60fd407a88c510f2217c0c38caf001e1464aaa93e5194616240008f8e812701e40088107011e03d4467882b119a22340048a6118de32a43f682171919023e0048093011e311c6628107008d023e049807101e2577c0088021015e01e46268cc7011e0b7463940af80e200843888c6309b2041c0dc4093815e01c462480110042024c05a8a6301960b7407d8c8d18e21a0c80c40b5a20a66844678a4f1056032c16e8c8d206230e2049c011015e01c407895df00421c4426c8092815f01c401080091982311ccd08c5c8127000c16e8366811b01c40108c3f18aa668464f401184c6511c00885f9011a01e40a5987b26720004c9c837d0d06232464a408d802201c4010866119210046008826280672b3c07b8e62802300840198229203601c4078827700220634b95802d004e4ce407a9939118a1a0c3fd92f7064e1b0c0db8f751ac1004607880cb004200cc114801101ea23143fd92f7204a0402008d01b04ee61f42fc8071284e01e438880270e1e1894000840702ae046c2ab81290021020eb6892f702f100ce07882210066041c2fc87110196020c04680270c4a0fd4207987b00024ce41be99390d06024c3fc91f51cf627f452686a5182d024eb6892f71781023608385f901ea23143fd92f7065a116c16c809317ad020e0788071004206341a8808c806701c401080cb015e03443308351031a304c52480830066521a057c0f1019602bc0468372815f032c078822100e201e4ba188c50ff6217c19386c5011a02bc03c85f90e2218941fa840f30f64ce4000993906fa1a0c46489fd09ca305a057d7a701e10236a13901b031a009cc4e8d1b2e564ce43f8800106860012041cbcd14922fa46138c13070e5892038c00901d2020c04a8a9d01d20024041809500e202340788ecd1d750236046825480e30234074823d01d2002404680830e22039403b80f102c23f6413a83d300e236ca046c81b1d761a3c0748009011a020c5e889ef012a17fc983867b0cf209d4cbc8477015e194454e80b5008e041408994a1014a231440880cd28622a4c6cc40cd9b5a47ac6bf40b580120a4c69b40af8bfe020c33d99790c9d023604185a480bb00247408dab193a01745614089909a03dc510408399763f64041870d02321a3c07484310d5615fc72f80f081070ab41bc80f080e7394cb91406988d2467a02ec1f91ae9010600487331cae359c2dd8db2804300245b48b0b0042009c07a88c50ff60a84598402180ba2c2c020818d0142008403480d1288e08844438dfc80d31c6446287fb054100865858021144e384c599405d8042148c016818d0042147c5b04041804216e40208259288e0884585805d0e3223143fd92f716610176a2382210082028458580d1033203ec347979d2acd0106357944704422c2c388802701ea23143fd92f7124a05a2010c02100122da2010c0cb16cd005603c817e80130054057900f03fa03c411080f5118a23344468879002a02bc0108009008219bc007805d18a62a046b68d612d2a19542cb87c71432359428c807280bb003c0fe80f5118a21e40348c951912295cafd8902808303c411080d12a9236e2010c009002a02bc0838c67201e01a46a040098042002400a8041015d00860048021002a02bc06c8d611aca403c28c82cd1501002601080091ad90086010805d00d307f4078827901e90176057900f002900860048021002a02bc64a80418fda403c0fe40218012005405780d901ea2334467888d105632546468c89042e403c52b40098042005498288c3119e47d44158009251a1624020805d0376323202ec0df310101069828f9b0622039cc16400980424c144628015015e002409a80f118a6088407f400998a6359401080151ac2146498288cd111a164c2e68a8107de35a402e943107160e2406c832f1346231444a85cf02ce4ab402083f5221a4814cf487332b1a0a7400440419aca008400a80af1ac2146498288cd111a164c2e68a81134e066caf54021802a182404c80d1008228d406c4015815e0334044801500d2028405781350042020c64a402181ea23140da8069044203440468895002a008446191f51022020c62983610322187425c8aa68107034407a88c5044202343fd855325ee))) (q (ReplayFast.packedGroup 6 0xa040d980a912760c140ca812f072e05b400782dd001204240ce84c7075604320cac1a9032906ce49d889a835300fc0d441ad81ee03ea0d4c045055e0b74768404580b20dd418282dd057a0ae4022919702da16d20cec077021e0b7400486e106ea24ec337900f233a003c08380fb020213240ce91b901760cec050419d801e1ca416e8009021a2c441a2818683371bdc8fe83dd11cd06160e981848013002472a416d801205b206ec00901b90666004975c824b002409240c38012030a0c8c0091261061e0048e58830300243a1417f80122f9a0bcc0091b2505d6004976282cf002470e416580124c420acc00924f5055e004924c829f0024910414b80122d7a0a2c0092e7505060049402825b00244f341298012287a090c0091ccd047e0048d1e823700246c1411980123a52089c0091959043e0048e30821b0024684410b8012301a084c0091925041e0048e3c820b00246db41018012393a07fc009147503ee0048aba81eb002456e40f18012292a073c00918c103960048c4a81bf002465040db8012345a06cc009173103460048ba6819b002460a40c7801230a2062c00917d502fe0048c34817b002469840bb8012397205ac0091b3902be0048ea28157002476040a580123a12050c0091ad5026e0048bde812b00246bc408f80123322046c009151d021e0048b3c80fb0024574407780122db2039c009183901c60048b8680d300245de404980122992023c009162901060048ad0805300245bd402780122b1a012c65b0059008686491bd0a8e46ca00fc4d1001d005605b82cb0189004603685c12f9d00260088047002a0024013801f0042328c62a808d01ea230c8fa813505ba3234634881d192d00860048011008e1c4413d401f80120044023871104f6007c004944704420084c1680bf003e011c03880212e8623143fd8009288e0884c1680272da2334405a8d6f0f0651b2010c009002a0084068866105ba009200fc027001200540089447046e0884023807100421c4401492f71006233c00f91f12e864414020802c803f009c00480150022511c11b804700e20084ba19105003e010644b8e82805309ec6bd40278012032c01380f5118a217c3fd8015001217e400894470442406c023871108b6147c1218625064240dc1fa95c30242003a013c009002a0b740138021004a19840238015001217e400894470e220d9cbac8275044204d431280ab0a3e01a2012c015001217e40388011288e083438883670006011cbac82a7074e00845e7916704d2461a004c011002a0de4004893b060a056403b83a3050616d45ab807d00920a041dc81e104b50026039807100420024012800f005201042c7808701a21984a328d3508ca3302043c025001e00a40398041001236cc004963d070a359a039c015026a0042020c015050e01c401080091d6e282c6b28dd7191a1984cd09665305a34b41028086805300240238e56804b00240238e570012359c0088015026a00246d980110afe00241c280db070a00841888025100e208c46280f5260202ba012c385002200541bc828700e2008400487fb10224bdc096826b01a219840148d34802b0104008823b002a011c00880f5118a1fec42f8025008217e431398750476032c31288b30cfe19ec00082210afe0dcc1fa868306fa3bfc6f084c318561394c224041808e0024010869f1cae359c6018c8f06f636ca012c011004a03d40398e8b0e220044023827b005a00242c2817102ea230c8fa88c50ff61b7c1d08041115a5c8c0478acd001d023e29188cf1056230c8fa80090d7a0bb46b393271b6501ce0088711008e09ec004802501ea23143fd8aaf021a047c00795e70216130c36b8073074100960088711008e09ec07a88c50ff6231c36f8025001e023c08f83a1054a25440088009029d023e01280110e22011c13d80d100123a2c2d684831ca2063c8f0402580221c44023827b0b0a54ac268808f021257ac1eb8025274a624cb77408f9d9a0042023c04700bb53ec9fb40478142009c08380110b525ce2008c04700f2026c04780f10442017404a802701ea23143fd92f7119a22344618869002200b402382373196406c19386c50812359417c82dd1b5a35442c983008137023c078822100ba025401380f5118a1fec97b88cd111a004402382373196406c03884091aca01e416e82f91a99025604a805d004d0256010805d005a19ac023808f01e2088407a88c50ff64bdc01680cb028209b202ec04701e208842fc808f0042032c0c6862506e60fd402e80950cc24414c1688c51aca1fec42f8083064e031c05a86c528da139434190011add025602e8047031a004407880cb00f201c4110808f012a0344063810f305a02ec6bb409585ba0b0a02ec047031a01e40659234808f011c07a88cf1056233444688c50ff6017404a8107011e0024078822108b64bdc6a58d7f042e2a2a023c09500ba041c0238071004200246758d1d14ee34d46969105119a233c446882b042d025602e80a10022002402185810136025429680f12a8216d204dc0110fda0176047807100420024066805d1d323474330843a80bb004402e837501360534078803f0b69026e008805d01b20334004808f0e2203945f680a5013623342c990012862223405e40d9819a0174047801100e2008400487c701e2088406c85191a5a) (q (ReplayFast.packedGroup 6 0x451a017d1bb0a024202011c0530c6e067c845850123c10066009801729461c94098800d04e2047400c91af23aa421c98b81148033032401c920d294609c408e800d00265ddc3928131026e494436984f3002e006402e809900460e9c5804023a4a21b4c27993d1235646942ce904680331a9c02e80190046026401993d11c7209a48a24023a35e475484380fd0229005e01c920d294609c408e97770e4a04dc92886d309e6005c00c81310d4e0034003805d31c6008c01e802e80a741a428484fd20cd00be211842500a61b4c279806322f642248ac904f20220b240d7824901a600bc05981bc80c71404841901509c2338a011c6d3095a13cc3768683004600f47b891d5209a421c27084ff2de655cc719403d8cba2f42019ce4d04d23afc8a94023a38a45341349172803312e401684211b36198c95991c4802f0034a51802280270034138811d2946005c00992510da20064019803c80af36b45c48387164100f602e83a716360a3c8c482608067001cc7192510da6483425c843d0e4a04dc279800d04e20474a51803900ba015c11e813d02620e9c01e865d17a200cc32180a7314209841518e2280670ac458082471b5a3a7468e8ca900660afa02bc725026e483492886d309e60034138811d000e528c01c805d047a04f40988193028e0e9c01e865d17a2015c4728b0080af36b46bf91d31a3900f61d3803d210241248d791bb235243bc2708140807b2f445e1852b19c6191c11580568033528c138801700261c9409b920d001a047492886d309e600e402e81a9005a01741d380188047017458d4013823a0324235814300b6106c009401796d6047400680072946483401c80c900ba005c25c802d00b64ddc29e803d26d6301401180190056377c69a83871d8900ae0168669137208ac894402380ba0e9a00cc1b7237646bc22091a8802f38ec002856d06e614dc1cd8724800b003400394a3241a00e4252805d000a00b4235926d2dfa1b4c09b84f314ea005c00c92431cb61c9c39a8803024e008c6468c272da634ba011c51111c1006611e805d004600642c9802b1b56238c02bc511225900ae393802b179a2eec58197ce80570214b8f87ce803305ac61981db1bc5001608e800d000e528c90680390192129402e843d00b64ddc00d803d04be00140a18e0f14ea005c33480230a2e0064070912c8047323461381db1bb1006628b84590c2e44b200bc03900ba377c69a8ec5070e056a002c43d000a0064001400d800e528c90680c9094a0174bb8846b028614dc016805b26ee4e1c29e890706e6006c08e825f031e000c00680131c76005c00cd2b104ce110c88c401796762e945cb8b29071a0b8a006c50f0072129402e86830d4e6194b0d800d0022196c57e40119c762e945608b96800f001c1ac81432ee1001e00b846b0e4a04dc90692510da613cca5193953356118425a84b900ba0e9c1438039027a04c400380230d2a0fcc008802b0d560ac4075935b0032003c0e481532ba500ae35386750139004600b8461241a11ac928800707e612e402e84770b59001e00b846b0e4a04c409e925100ae12e490686d3095a04dc27986ed29464e54cd58461096a01741d382870072129403186ab00221fdc00c873b06f2001c2c492710382022c7e48675013a0884558802b24d22b245338a3d15ca2b9c53e84c5075500ae47388eb0ff6223406780830b96144452c40078d561a0c92886ed00ba2c046d68021000e2e2451890191669001e00381d3156100866d6803900ba32345c08e911aca3a5c11680a28023018c3558683002e11ac3928131027a015c0648137241a494436984f30da21b54a5193953356118425a84b900ba0e9c01c80672ba653bc20e99313056060c00785ad31ca072401580ad04fe087c110809300422c046d68e3b02a21974748865d00ca3a7468e80111951024e295864719c62c6c5e78bd10a2219741d24063802e11ac3928131027a015c064813708c212e402e94a3074e483417f86a700c6019cae982b505564f4c25e841d326211543af4063a4a21b4c27986d5272a66ac02e83a7050e00e400c82b10b5a67dc03180ed260e00aa00cc52b0c8e338c58d8bcf17a2144432e904f0362024a00bd4a3241a00e4064805d00b64ddc9c380170032007401e920703660bfc3538ef5036a383c0b141b58ca20e9c0c78143036a46545e741639dea19441d380c90e4a06a409e8131005a06dc8dd91a9209213848d7865105624dcc0b1802d26d2370c55f41b7a34e113c71241b5805a063c0a18d8522fd06ce35597e105760b9424b80ad03ba5ee429e8a1c835300b4323869919c6568c5e8419d868e041a0cac1090072323a0b6c105007236ca0adcd35185a377c1378cc081230fe427b4079814201dc913810880bb017403c4081991a35945db89dc80f366640408187021201dc086815b01220d9c022810b2f021ffc44c95e500f200220adc081043104be0848231021502a64cb808e813b0aec8d695d2808b0dd404e814d001e04d402c8045005a0b74004893b060a10b4c8296af096e12fc0b3841305ca02b40f483d102b6179433a868f030e196c865409d860a1ac4022809d06ea0c141ac95c1059e64dc1af86ba80b316dc1ba8da5060a1ac402c900f008a0dd4bb497b906120eba02cd347008a07dcc43404580ee206c0c38059008a) (ReplayFast.packedGroup 6 0x32c004805d0016558c06881050196002400595630e5616e4003961d00560e140218011115a05dc46b873510464b8443298c5028e003c07b80690081003e27483e109861adc03397d9001d010e065800925ee08c409a810a80830c44415881931024c9cc62983f016e068416282f70fe60762005c10501960024003805d005602d402080770016026c1188043064e2274a4b40438fd620ac06581610e4e00242dc82312d9602cc07c81a505e2021a020c0070056057c0464007820a043c0038108804f2e8c021400780ba001c015802706f201041b98165017601ac050404181960024d04806e804f001c1fa961d0056009c9f1800900de682401583730101009e02e81650aea22b447383f5004e265c4ee80dd007b012408d4027844218ac0c0400787ea587402e802b0022009c087812101de00f4003804100fa39840c2822901fd01f639386bf01ea034403e851106550106008961d00ba00ac0758727115a239c020400780ba02fc0c880072abe01ca034c05d00fa02340a1831101a901060088145008201f4024d761008500f602e808f009201a439399ef03a600f2090c0270212032c0c08011003304bc01580191cc103d639380ae81df323402e80ab0e4e03d4063802b19ea4b9c00482210c55009e008961d00ba00ac084816501de029404a8189004d03be02e81652c3a0424008802b01de1efc43080fd014652bc08d40fd80560044084951300ba0594084801100560482077c05d02ca58740848011005603f4077812181d603dc1c2814f07d503f602e8165002200ac0518d650f7e032c9248009065a08b4043405384963512015c02b02ae17e402e80bb02160424029823b0c4e0284082822102a1014e0158157019604040878109025e0504050402b8142014c0b0828700ba1cb401580fd288e002408780bb070a042409785530242405c2d18823044e08b40e887d9264d03f6015805300ba1cb411080fd0012043c05d810902430e1418883270aa660cc3fc88e704ea3f64455819d030d03f6110802b00a6058402e80450e66032c9f1810907ea0c4419388010ff62194411812101fa02948188e2a81fb03dc07e405381f6014c03cc0790015014e02280a100ba02ec0878053021204140808385026a052407d40538212163c39987310622054c004810500a6041a0a9c153070a04120a9c4c70e62066c0748186829305240b74151b0660a348e341218232046c0208121015e0b4c6d6414d89ce54b4240414581ee06120a1d2f701460cb208fd721023d0506c978106827703340528567005104be0d6810e81d703ac0524127810657b2051c08d01ee025203bc05d024e041405d810900ee02841c280790b0a043c263858302021cc40cd81872ade088405186f9020d049e2b680790e521614b0e87351056235497081090142041400b856d13ba0c4439d983f264e01ac144810a80ef160c03c800900ba042403b81010142041405d80ad2ac660cc1c287f904ea47d47ec91fd030d047603b8109014202b44ee4115821204bc1934103893a46c207ec4c509d103c60088e6081df0044a8940eb811e03dc03e406581d606ac032810f01d603bc0d580f7021103be07180eb035603ea076c17b0ee103ae03280e303fe030c0658045001206040c8823d0d02021420981670c42445c44e835f10060494b6881088187030c07f40e38b0605c2032c0ef00ba369c1c998ef00ca157a067c0111cc20422064c1e71c0902e603a815481671b8423140ad801208b408440a7803e01d4278409d813a00940458b26813b2ca40428d34813311945ce40938b2601ec2e6403d904600f2016c4570059024621f802c8117198c01640858cd200b2041c421005901ee28b802c801f159400740798afe003a03ac57d001d019e2bd800e80cb160403d40638dfe497a017c4db005d015e01c816880a714441c840438aea02e201ed329008d00be00883730ae20ddc017403380ba090a017c14d001d00ae0228104804701fc03b40198e4e005e02e80ba802305d40ac84d1028a63bc00880170e1a05640ba952b0205005e0848017020e1be40ac817509a205142b6810d01420e340be8a02802300440c34017828a05d402180ba8023051439980cb00f20022006c89f0659001e07881d30189001613894a3241a017400986830d4e5ddc00b8e3b0022494439286d3026e13cc5b5800706e60012003c0392946001c138800d00261a0c00b805d01921a9cbbb801124a21c9409b920d0da613cc5b584b926ee30140158ddf1a6a01d4762401181921294287846b028614dc29e937720a20dcc008401784e2528c00997770d4e1a0c0648039094a017400b850f08d6050c29b818f0a7a00b49bb90510cb60dcc00c8ba115822e5200bc2712946004cbbb86a701920474003920d0072494439286d3026e13cc00b802f087a0064011937722f247548e2904d22aa44ac2709502805f00346d68725026e483492886d309e61bb43418007294600e402e802d097212b40178bfd00663a743e98d2080671c9c03a859b1a3900be70f8b8900ae04ec89040238e4a04dc21e801926ee008c017824b15ee2dc45c18091161900be8ac8441229d008e0718d0d207244a4270912c8033198c32d8b82802f528c0648725026209c4009977700ba005c00c8421005a12e401199f727a200bc31b90630a02)))) (q (q (ReplayFast.packedGroup 6 0x60040088ca319c60004c008d190052018cc058e828053000440387fb270a00e47164011990e000471380290066008c01c8019000236ac232859700ce162418783870df214f42f085e3094a072c5048bdb00222094410824b101221141548e7d28ea6014284802c806700a47138b61003200046d58465270a165c033853d009500a667e8027a9460002011c00100722dda00cc00106ca01045b18001008200640ff83732f5e008402e8027007600a45bc8b7d0e4e00e40118b7715ea00942234029800200ec020801903fe0dccbd78029008600e40194043800200ec022870100825ebc010805d0052009cbb8850f10ba219c4348803323a28f451c85930106142a01dc001008a010400c81ff06e6009cbb8850f0076010a022c001008200640ff83732ee2143c0228047007638ac262814c808f000402280412f5e008402e8029004e5dc42878019008e2c7c5958b29144a14342c98083249658b2023d557000100ce00080272ee2143c01940458002010400c97af0052009cbb8850f14622dc459a825300de001c5c14043add238aa020c001007200040ff97af004200a401380190086555c1ac80450082022c04e8e3b15c239f49fd8eb6808b000401381ff00321284294802700320222021c0012f5e009c042822d00830d6411e911e807b01bc1f8403b80ca00a401380192a4500ceaaa962d00de28da002c005000100be37b86f91c7500ae209877d231500a6000837703da12c4aab802900ba5dc49c38139022e1dca014d7af0001009e00097af000200e45858019190e00041b2890700ba00ac00c81ff191a0dccbb8850f00523224000805d03fe323400c837306ca5dc4287955510c622640138c9500462ec2015c019154e323a014cca919823314a858593024d009e042891880470004bb8850f2ab60b840e5837d29590086483800080335dcc00040118df60c3c1c3806d04ce2f6a004c00100ea16048ab8a1b24a21c1c38286ed0da61c94bb880390012001409e81311faa0e9c0084017a72a0002008c011007643a458d8bd10cba2f3a008c00100ba5dc42958b010041002e39280008013000478784f2800f00e4000c009019604b40048007031a00240038057288e00440748221030e000407d80170e7e042400581190032046c0e998268017005c084808300461fec22d832700f6074c2c986c5001635ca011c017000e222447380931aca0e14b0b81470045006605783850235002e1c286f91aca01ec44580928013002c004900f000d0026050801702120024013801880030004082402784620004082800725ee1fe48fa8311070a585c66e814700e2008e37c92690b12165c09140198002002c084805d0012001c062809b00e602fc00c8e8b018d0066188881d11ce1fec08a400b8002041407d81090142017405d800702220e1447681070df2207494c9269020201d42c485310246032466d400180ba0004005801900220472005d417000d0006000800700b263fc0268033002205940058019800e016400098a502ad000602280008017008c08440018002511c00540018016001c02e93e3081600cc20885fb0196509c99c987b32721a4c000810304a25384091400f803e02e2005c187000e505c0088059030200242f681570016197402389dd010d002e003805902ae505c008805d02ca48a40044007803201740078165000e0dcc005804500560d7c011c10b0046043200cc007001600641af80e48033003c00c80e7191a001c02e808f2c3a00ac60f815c8033001c005802706be003c1b98007008a01740158019005e00a406f813b01b500be07a811f022500a6a57851110ce501440187270d7e023c05f978d01a100660078007008a017406c80ab018e006405e4027800e0114005805d032203ac1af812501860066393800f06e600ac03f8108801f003c0718006801f032c00380450302019402e81650056033a005c027001e042400582210031009e007810900160884003804500ba00ac1bb823d284e05940f683cf07aa030402f9266801f002c003804509520dca005c05d001e023c0138c8d01be0dcc01580e70016044a007c027001e00a41148007008a031c02e80bf06e65874015807303320d2a014c02f1e4a009c1b9802b00523982017c02706e65874003805d00560ddc4ee80b51aca046c0bc8b7480530dcc01589dd0145009e087800f0212032c056802b019600240038065065a1ffc44c8061030e2a74017808500de22c2007c047000e011402e80d10e4e00ac00780cb00ca060407180f0801f00a403884c5000e017406887272c3a00ac1b980d92e8e316c5ba83770185002e3718026800f0424082800b007a003c003961d00560dcc39588d525c22cfc411831100ba277402080a501aa0332020c37300562774b0e872b11ae219446a92e1167e208c188805d00825554288819901aa02aa020c0af01aa01ca01ec10500160dccb0e805d0056059401e8094801f041400583732c3a00ac087800f00ba059401ec8ad11ce02d401e8d64801f00ac082800b06e601740b28311001e0de4020812901520fac110837d029605fc05698d30066189cab7832105b60d5c81b4041870a31fa007c10f01fa0412005c10f02120414003961d0056002c3ff87f9100622648fa92e10142032c004872b0e6a004409a8017021608c41b0861e8017) (q (ReplayFast.packedGroup 5 0x3c1d597e6809300047a39808808b2c2c0ca805d192a009c000804500ea30f4b3788e9114618fc648403f80120044564403d810a00f201cc20300a900b611680012f99002e589803915fe1a0411896d3012e01b4be7856d0b7a002c5cb402980e634d2000c68300021aa2004c02d00120184369802909e100ce1e296d0801f01bc01285ed032e13141de87331771000e00d84c9098a013402c80a7001e000c01991d509f6421a019c50709f24222001c12b000500a609b8002804317b41c3830f0df608cc11882270dca0084aa795f3066a424c842902f11ce093c0d180b70ff624840df9990804317b41c3802900420ed2014c30f0df61b943938823104a22ec40494750a0a28c2010c387061e1bec3728a2725fe59bc6a2980711ce093c0d387fb1022236c2a2833d01ae248200ac04914ae0c3c516801500da5f3cb6898792f9a5c9c0e781d50b2a1fe402782cb02e6201440f98290d11007652b8a2d045a2ada00ac06d2f9e61e4be69727034e013c00a400b8052012a002c06f1cad000e0138021001600b4019800708260014001805d00ee016c00e8437007e01c203bc003013e4a9c21c807180e245f4048917e80e301dc0388d0a803300445624013803205b2000c013000101de00c81b080eb09c4000407383860002038c0191bb901aeb6c800080d300645e8406780322f3a032d26d00010186928800080bf1c1400040598a66000202bc01919c1014600c8b4a809b00646d5404980322a52023c0191685011600c8c66808700646da4041803228a201fc019074d00ee00c8b48807300645a64037ad760002019c53f000100c60088ac2803f0044537401b803236b2001c0012dfa006c001809f26ed000e00080390002007c00180510036002c29b94950d2a08f48c58433050e463c1ec813302724e1c09f803f20ea41047fc90e50482034c01b941b040203b200fc0010036241c00094a32bbd006e00080392236006c00f402b80ba2dba00fc001001614dc0998139270e04fc83a904121ca034c3ee802b23163fe47e684e33285006e88d800b050e006c8b493871ff2477c15d8133027204fc83a904121ca5074ad2832f0ef265e43b18003058e4cc200dc01b270e3fe200dc001050e446c0058031120e0c1c17f8133027204fc8e1805b20ea4104872918b00360074069941b04ba10dc3b88003231e0f640c5400f800201d400f84ef080a4e542a59975001d00b629b8000805314f400040119c4e009c00880291c5600646d58efd03a61564668402980ba000400c8dab002238ac0e980271a32328c1878b7d007238b41168ce30ff90046000980100222df40008019004e) (ReplayFast.packedGroup 4 0x640228b6f14722ca407b838e801b000c03a8042800700340018012801b001c006400f80ba2b92006c027008a0034001801b0002003c682401b8006017472b400d8036000c022800d0056001c0108027164d0086003893700a20004143966f2f9a239c3fd991d124228dc01a80f300f2071426380488037009c00d802b00060114003805d01c234dcb6887f9100a01a4031401b8006006c0038b688037001c00d8003004e341200dc00100060114187824b3216004a007c30f070e014a006c0090046000e0048003009a003400080450dee003c116965d1abd003e004800316c10036001800900ba38ca001c02700ba000c68580010dee0114006822d0006015cb2e8cce801b000c0138b1c80070114001802b0bda197411680330756092c116865d061e137ccf94003808a0004001865d045a0eac31f804f09be0032001c001001e17b4022800300420094262801b2f9a0e3c30984dd012d009600087270dfe0c3c37283951176012402088e7003668247ce803a80431854be68046800717b401080b10005008602480468007000426384c500062bdc01097cc801f17b4022802500de13dc007804b0002013c00d8af700925f342638021871e01e407b8020809f0fa4450863e809701bc01285ed00ba2dbc1168032801f1bfc022830f098a))) (q (ReplayFast.packedGroup 3 0x2e7400c830f2f0e5f34132990a800b009c0008005008a00340378009005a000c68340098e4e009c0228003165224f4187838f0df65e1cb3797cd3216002c07c80f3058e239c03c80390ae2131c2f788d2800b01140068003000a01740138011001e002400f80f7007a004a00fc003008a28e453c802d15cd00260049578803b002468a401b801239f200bc00916f100560048e82802300240138011007e005400f400f804e2fd2002c009006200340228027001e017400c991d002e1fe400291f5000259ba00cc0030051005e0018045061e0e548c884c50a1e005c71d400f804e29dc0078015803a0052009c0090006) (q (ReplayFast.packedGroup 2 0x34002800700ca017c5b54007800a01140138007005a019402f8d06800f009c00780070031003e0068005006e000c0038e3b0b2602640224009800e0022005c05d1cb5002675b802d1a5d00160038075008a003400180050036017400a8027002e00b400e400580ba000c72d8027008a00340018001000a) (ReplayFast.packedGroup 1 0xd000a00dc0018005000e017472d802f097201ac00086b105da019caa64007800e011402e8e5b172e009c0044007800a00dc001800b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38564 : (runProg 6 (evenMask 217) (s38564,get4 s38564 0) p38564).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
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
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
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
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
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
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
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
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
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
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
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
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [57] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h38 h64 h68 h76 h84 h90 h93 h102 h107 h116 h117 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s38564 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3569,Z7009,(R u1 Z3 1)⟩,⟨Z811,Z4623,Z811,Z811⟩,⟨Z1736,(R (R Z5261 u38 38) u102 102),Z1736,Z1736⟩,⟨(R u121 Z2547 121),Z5671,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R Z295 u102 102),Z3752,(R Z7263 u116 116),(R Z295 u102 102)⟩,⟨(R u117 Z1053 117),(R (R (R Z4968 u38 38) u93 93) u102 102),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1986 7),(R Z5358 u90 90),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2790 62),Z5778,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4079 u38 38) u102 102),Z7489,(R u76 Z467 76)⟩,⟨(R u120 Z1217 120),(R Z5071 u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2198,(R (R Z5456 u38 38) u102 102),Z2198,Z2198⟩,⟨(R u57 Z3034 57),(R Z6194 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z686,(R Z4311 u90 90),(R Z7736 u28 28),Z686⟩,⟨Z1555,(R (R Z5158 u84 84) u107 107),Z1555,Z1555⟩,⟨(R u126 Z2386 126),(R (R Z5554 u93 93) u107 107),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3385,(R Z6702 u116 116),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3614,Z7061,(R u65 Z29 65)⟩,⟨Z864,(R Z4904 u84 84),Z864,Z864⟩,⟨Z1773,Z5286,Z1773,Z1773⟩,⟨Z2586,Z5700,Z2586,Z2586⟩⟩,⟨⟨(R u71 Z324 71),Z3786,Z7311,(R u71 Z324 71)⟩,⟨(R Z1100 u30 30),(R (R Z4991 u38 38) u102 102),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u71 Z2022 71),(R Z5380 u90 90),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u117 Z2863 117),(R Z5810 u107 107),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4132 u84 84),Z7531,(R u76 Z522 76)⟩,⟨(R u121 Z1277 121),(R (R Z5093 u84 84) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2256,(R Z5480 u107 107),Z2256,Z2256⟩,⟨(R Z3120 u128 128),Z6350,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4375 u93 93),(R (R Z7766 u28 28) u116 116),(R u7 Z707 7)⟩,⟨Z1597,(R Z5182 u84 84),Z1597,Z1597⟩,⟨Z2430,(R Z5589 u107 107),Z2430,Z2430⟩,⟨Z3443,Z6898,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3649,(R Z7132 u28 28),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4923 u93 93),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1820,(R (R Z5318 u90 90) u107 107),Z1820,Z1820⟩,⟨Z2637,(R (R Z5725 u38 38) u102 102),Z2637,Z2637⟩⟩,⟨⟨(R u71 Z363 71),Z3854,(R Z7358 u28 28),(R u71 Z363 71)⟩,⟨(R Z1128 u118 118),Z5014,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z2078 u102 102),(R Z5403 u90 90),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u57 Z2945 57),Z5852,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4183 u84 84),(R (R Z7595 u28 28) u116 116),(R u76 Z591 76)⟩,⟨Z1373,(R Z5115 u84 84),Z1373,Z1373⟩,⟨(R Z2289 u107 107),(R (R (R Z5510 u38 38) u93 93) u102 102),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3231,Z6438,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z746 71),Z4439,Z7798,(R u71 Z746 71)⟩,⟨Z1637,(R Z5208 u93 93),Z1637,Z1637⟩,⟨Z2461,Z5611,Z2461,Z2461⟩,⟨Z3491,Z6929,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3710,(R Z7217 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z968 u67 67) u84 84),(R Z4946 u90 90),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u68 Z1851 68),(R (R Z5338 u90 90) u93 93),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2675,(R Z5754 u107 107),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z422 65),Z3879,Z7414,(R u65 Z422 65)⟩,⟨(R u71 Z1167 71),Z5042,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2151,(R (R Z5432 u38 38) u102 102),Z2151,Z2151⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6106,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z652,Z4251,(R Z7643 u28 28),Z652⟩,⟨Z1427,(R (R (R Z5138 u38 38) u84 84) u102 102),Z1427,Z1427⟩,⟨Z2339,(R (R (R (R Z5533 u38 38) u93 93) u102 102) u107 107),Z2339,Z2339⟩,⟨Z3325,Z6586,Z3325,Z3325⟩⟩,⟨⟨Z787,(R (R Z4535 u38 38) u102 102),(R Z7849 u116 116),Z787⟩,⟨(R u65 Z1689 65),(R Z5234 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2501 u128 128),Z5642,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3527,(R Z6969 u116 116),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3575,Z7018,(R u1 Z12 1)⟩,⟨(R u1 Z828 1),Z4648,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1746,(R (R Z5267 u38 38) u102 102),Z1746,Z1746⟩,⟨Z2560,(R Z5675 u107 107),Z2560,Z2560⟩⟩,⟨⟨(R u7 Z305 7),Z3759,(R Z7288 u116 116),(R u7 Z305 7)⟩,⟨Z1077,(R Z4972 u93 93),Z1077,Z1077⟩,⟨(R u7 Z1993 7),(R (R (R (R Z5364 u38 38) u90 90) u102 102) u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z5790 u107 107),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4087 u107 107),(R Z7502 u28 28),(R u76 Z479 76)⟩,⟨(R u120 Z1228 120),(R (R Z5076 u84 84) u90 90),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2207,(R (R Z5462 u38 38) u102 102),Z2207,Z2207⟩,⟨(R u121 Z3055 121),Z6218,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z691,(R (R Z4328 u38 38) u102 102),(R Z7741 u28 28),Z691⟩,⟨Z1562,(R (R Z5164 u84 84) u107 107),Z1562,Z1562⟩,⟨Z2401,(R Z5560 u93 93),Z2401,Z2401⟩,⟨Z3412,Z6886,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3618,Z7070,(R u65 Z33 65)⟩,⟨Z875,(R Z4908 u84 84),Z875,Z875⟩,⟨Z1788,Z5296,Z1788,Z1788⟩,⟨(R Z2611 u118 118),(R (R Z5709 u38 38) u102 102),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u71 Z331 71),Z3799,(R Z7322 u28 28),(R u71 Z331 71)⟩,⟨Z1104,Z4996,Z1104,Z1104⟩,⟨(R Z2052 u38 38),(R (R Z5384 u90 90) u107 107),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),Z5821,(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u76 (R u68 Z574 68) 76),(R (R (R Z4147 u38 38) u84 84) u102 102),(R Z7544 u116 116),(R u76 (R u68 Z574 68) 76)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5097 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2267 u12 12),Z5486,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6374,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4383 u93 93),(R Z7774 u116 116),(R u7 Z716 7)⟩,⟨(R Z1602 u93 93),(R Z5193 u90 90),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2441,Z5597,Z2441,Z2441⟩,⟨Z3451,Z6917,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3661,(R Z7143 u116 116),(R u65 Z69 65)⟩,⟨Z921,Z4932,Z921,Z921⟩,⟨Z1826,(R Z5322 u90 90),Z1826,Z1826⟩,⟨Z2657,(R (R Z5731 u38 38) u102 102),Z2657,Z2657⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),Z3861,(R Z7368 u116 116),(R u71 (R u68 Z367 68) 71)⟩,⟨(R u7 Z1137 7),Z5020,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2095 57),(R Z5417 u90 90),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2949 121),Z6034,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z609,Z4195,(R Z7603 u116 116),Z609⟩,⟨Z1378,(R Z5120 u84 84),Z1378,Z1378⟩,⟨Z2316,(R Z5514 u93 93),Z2316,Z2316⟩,⟨(R Z3235 u64 64),Z6478,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z754,(R (R Z4472 u38 38) u102 102),Z7808,Z754⟩,⟨Z1646,Z5212,Z1646,Z1646⟩,⟨Z2472,(R Z5618 u107 107),Z2472,Z2472⟩,⟨Z3503,Z6937,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3716,Z7224,(R u71 (R u65 Z231 65) 71)⟩,⟨Z977,(R Z4952 u93 93),Z977,Z977⟩,⟨(R u68 Z1859 68),(R Z5342 u90 90),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2682,(R Z5760 u107 107),Z2682,Z2682⟩⟩,⟨⟨(R u65 Z430 65),Z3883,Z7456,(R u65 Z430 65)⟩,⟨(R u71 Z1174 71),Z5056,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2161,Z5436,Z2161,Z2161⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6126,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z663,(R Z4267 u90 90),(R Z7692 u28 28),Z663⟩,⟨Z1461,(R (R (R Z5142 u38 38) u84 84) u102 102),Z1461,Z1461⟩,⟨(R Z2346 u125 125),(R (R (R Z5537 u38 38) u93 93) u102 102),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3333,(R Z6622 u116 116),Z3333,Z3333⟩⟩,⟨⟨Z794,(R (R Z4549 u38 38) u102 102),Z794,Z794⟩,⟨(R u65 Z1698 65),Z5242,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2506 u128 128),(R (R (R Z5654 u38 38) u102 102) u107 107),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3533,Z6976,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3591,(R Z7032 u116 116),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),Z4671,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1758,Z5271,Z1758,Z1758⟩,⟨Z2572,Z5682,Z2572,Z2572⟩⟩,⟨⟨(R u7 Z310 7),Z3764,(R Z7297 u28 28),(R u7 Z310 7)⟩,⟨Z1083,(R Z4978 u93 93),Z1083,Z1083⟩,⟨(R u71 Z2007 71),(R (R (R Z5368 u38 38) u90 90) u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u120 (R u117 Z2853 117) 120),(R Z5796 u107 107),(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨Z493,Z4097,Z7513,Z493⟩,⟨(R u57 Z1242 57),(R (R Z5081 u84 84) u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2243,Z5466,Z2243,Z2243⟩,⟨Z3071,(R Z6254 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z696,Z4339,(R Z7750 u28 28),Z696⟩,⟨Z1571,(R Z5170 u84 84),Z1571,Z1571⟩,⟨Z2406,(R Z5567 u93 93),Z2406,Z2406⟩,⟨Z3420,Z6890,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3633,Z7075,(R u1 Z41 1)⟩,⟨Z882,(R (R Z4912 u84 84) u107 107),Z882,Z882⟩,⟨Z1797,Z5302,Z1797,Z1797⟩,⟨Z2617,(R (R Z5715 u38 38) u102 102),Z2617,Z2617⟩⟩,⟨⟨(R u7 Z336 7),Z3823,Z7336,(R u7 Z336 7)⟩,⟨Z1113,(R (R (R Z5003 u38 38) u102 102) u107 107),Z1113,Z1113⟩,⟨(R (R Z2056 u38 38) u56 56),(R Z5390 u90 90),(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),Z5827,(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u76 (R u68 Z580 68) 76),(R (R Z4156 u84 84) u107 107),(R Z7578 u28 28),(R u76 (R u68 Z580 68) 76)⟩,⟨Z1358,(R (R (R (R Z5104 u38 38) u84 84) u93 93) u102 102),Z1358,Z1358⟩,⟨(R u76 Z2281 76),Z5492,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u62 Z3188 62),(R Z6394 u116 116),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4397 u93 93),Z7781,(R u7 Z723 7)⟩,⟨Z1606,(R (R (R Z5197 u38 38) u90 90) u102 102),Z1606,Z1606⟩,⟨(R Z2450 u107 107),(R (R Z5601 u38 38) u102 102),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3456,Z6921,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3689,(R Z7172 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z938,(R (R Z4938 u90 90) u93 93),Z938,Z938⟩,⟨Z1835,(R (R Z5328 u90 90) u93 93),Z1835,Z1835⟩,⟨(R Z2662 u116 116),(R (R Z5737 u38 38) u102 102),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z387,Z3866,Z7399,Z387⟩,⟨(R u7 Z1145 7),(R Z5027 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2115 121),(R Z5421 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2955 121),Z6050,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z626,(R (R Z4212 u38 38) u102 102),Z7614,Z626⟩,⟨Z1387,(R Z5126 u84 84),Z1387,Z1387⟩,⟨Z2321,(R Z5520 u93 93),Z2321,Z2321⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z6538 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z772,(R (R (R Z4519 u38 38) u102 102) u107 107),Z7823,Z772⟩,⟨(R Z1656 u128 128),(R Z5222 u93 93),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2480 u64 64),Z5626,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3512,Z6947,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z258,Z3727,(R Z7248 u28 28),Z258⟩,⟨(R (R Z995 u4 4) u28 28),(R Z4957 u107 107),(R (R Z995 u4 4) u28 28),(R (R Z995 u4 4) u28 28)⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z5347 u90 90),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u117 Z2757 117),Z5766,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z446,(R Z4052 u84 84),Z7461,Z446⟩,⟨Z1193,(R Z5061 u84 84),Z1193,Z1193⟩,⟨Z2185,Z5442,Z2185,Z2185⟩,⟨(R u57 Z3020 57),Z6150,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z676 u30 30),(R Z4275 u90 90),Z7704,(R Z676 u30 30)⟩,⟨(R Z1472 u30 30),(R (R Z5148 u84 84) u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 Z2354 62),(R Z5543 u93 93),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3372,(R Z6645 u116 116),Z3372,Z3372⟩⟩,⟨⟨Z798,Z4559,Z798,Z798⟩,⟨(R u65 Z1704 65),Z5248,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2516 57),(R (R Z5658 u38 38) u102 102),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3547,(R Z6982 u28 28),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3596,Z7056,(R u65 Z21 65)⟩,⟨(R u65 Z853 65),Z4688,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1762,(R Z5278 u107 107),Z1762,Z1762⟩,⟨Z2581,Z5692,Z2581,Z2581⟩⟩,⟨⟨(R u71 Z318 71),Z3780,Z7303,(R u71 Z318 71)⟩,⟨Z1092,(R Z4982 u107 107),Z1092,Z1092⟩,⟨(R u71 Z2016 71),(R Z5374 u90 90),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u120 Z2857 120),(R Z5802 u107 107),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R Z515 u12 12),Z4120,(R Z7524 u28 28),(R Z515 u12 12)⟩,⟨(R u57 Z1251 57),(R (R Z5088 u84 84) u93 93),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2248,Z5472,Z2248,Z2248⟩,⟨(R (R Z3097 u28 28) u64 64),Z6330,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z702,Z4347,(R (R Z7757 u28 28) u116 116),Z702⟩,⟨Z1585,(R Z5176 u84 84),Z1585,Z1585⟩,⟨Z2423,(R Z5576 u93 93),Z2423,Z2423⟩,⟨Z3427,Z6894,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3642,(R Z7093 u116 116),(R u1 Z45 1)⟩,⟨Z909,(R Z4916 u84 84),Z909,Z909⟩,⟨(R (R Z1816 u67 67) u107 107),(R Z5314 u90 90),(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨Z2626,(R (R (R Z5719 u38 38) u102 102) u107 107),Z2626,Z2626⟩⟩,⟨⟨(R u7 Z343 7),Z3833,Z7340,(R u7 Z343 7)⟩,⟨(R Z1124 u118 118),(R (R Z5007 u38 38) u102 102),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u120 Z2073 120),(R Z5396 u90 90),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u57 Z2941 57),Z5841,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 (R u68 Z587 68) 76),(R Z4167 u84 84),(R Z7591 u28 28),(R u76 (R u68 Z587 68) 76)⟩,⟨(R Z1365 u28 28),(R (R Z5109 u84 84) u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2285,Z5501,Z2285,Z2285⟩,⟨(R u126 Z3206 126),(R Z6411 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4425 u38 38) u102 102),Z7791,(R u71 Z739 71)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5202 u90 90),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2454,(R (R Z5607 u38 38) u102 102),Z2454,Z2454⟩,⟨Z3471,Z6925,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z185 68) 76),Z3694,(R Z7200 u116 116),(R u76 (R u68 Z185 68) 76)⟩,⟨Z958,(R Z4942 u90 90),Z958,Z958⟩,⟨Z1845,(R (R Z5332 u90 90) u93 93),Z1845,Z1845⟩,⟨Z2668,(R (R Z5745 u38 38) u102 102),Z2668,Z2668⟩⟩,⟨⟨(R u1 Z398 1),Z3875,Z7404,(R u1 Z398 1)⟩,⟨(R u71 Z1158 71),Z5034,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2128 121),(R Z5425 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2962 121),Z6086,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z647,Z4223,(R Z7628 u116 116),Z647⟩,⟨Z1391,(R Z5132 u84 84),Z1391,Z1391⟩,⟨Z2330,(R Z5525 u93 93),Z2330,Z2330⟩,⟨Z3319,(R Z6554 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4524 u38 38) u102 102),Z7831,(R Z780 u12 12)⟩,⟨(R u1 Z1663 1),(R Z5227 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2487,Z5633,Z2487,Z2487⟩,⟨Z3521,(R Z6957 u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3735,(R (R Z7255 u28 28) u116 116),(R Z272 u38 38)⟩,⟨Z1044,Z4961,Z1044,Z1044⟩,⟨(R Z1919 u102 102),(R (R Z5354 u90 90) u107 107),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z5772,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨Z460,Z4063,(R Z7472 u116 116),Z460⟩,⟨(R Z1206 u56 56),(R Z5065 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2191,Z5447,Z2191,Z2191⟩,⟨(R u57 Z3030 57),Z6166,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z680,(R Z4289 u90 90),(R Z7716 u116 116),Z680⟩,⟨(R u126 Z1546 126),(R Z5152 u84 84),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 Z2367 62),(R Z5549 u93 93),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3378,Z6678,Z3378,Z3378⟩⟩,⟨⟨(R u76 Z802 76),(R Z4592 u107 107),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1726,Z5253,Z1726,Z1726⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5665,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3563,(R Z6996 u28 28),Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3570,Z7012,(R u1 Z5 1)⟩,⟨(R u1 Z814 1),Z4624,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1738 u38 38),(R (R Z5262 u38 38) u102 102),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R u121 Z2548 121),(R Z5672 u107 107),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R Z296 u102 102),Z3754,(R Z7270 u116 116),(R Z296 u102 102)⟩,⟨(R u117 Z1056 117),(R Z4969 u93 93),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1987 7),(R Z5361 u90 90),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2825,Z5782,Z2825,Z2825⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4080 u38 38) u102 102),(R Z7491 u28 28),(R u76 Z470 76)⟩,⟨Z1222,(R Z5072 u84 84),Z1222,Z1222⟩,⟨Z2200,(R (R Z5457 u38 38) u102 102),Z2200,Z2200⟩,⟨(R u121 Z3045 121),Z6202,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z687,(R Z4315 u93 93),(R Z7737 u28 28),Z687⟩,⟨Z1556,(R (R Z5159 u84 84) u107 107),Z1556,Z1556⟩,⟨(R u126 Z2390 126),(R (R Z5557 u93 93) u107 107),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3386,(R Z6710 u116 116),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3615,Z7064,(R u65 Z30 65)⟩,⟨Z866,(R (R Z4905 u84 84) u90 90),Z866,Z866⟩,⟨Z1779,Z5287,Z1779,Z1779⟩,⟨Z2596,Z5701,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z325 71),Z3787,Z7316,(R u71 Z325 71)⟩,⟨(R Z1101 u30 30),Z4992,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2023 71),(R Z5381 u90 90),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u117 Z2865 117),(R Z5816 u107 107),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4135 u84 84) u93 93),Z7535,(R u76 Z525 76)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5094 u84 84),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2259,Z5481,Z2259,Z2259⟩,⟨(R Z3121 u116 116),(R Z6362 u28 28),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4377 u38 38) u93 93) u102 102),(R (R Z7768 u28 28) u116 116),(R u7 Z710 7)⟩,⟨Z1598,(R Z5185 u84 84),Z1598,Z1598⟩,⟨Z2431,Z5590,Z2431,Z2431⟩,⟨Z3445,(R Z6899 u116 116),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3651,(R (R Z7135 u28 28) u116 116),(R u65 Z66 65)⟩,⟨(R Z915 u90 90),Z4925,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1821,(R Z5319 u90 90),Z1821,Z1821⟩,⟨Z2651,(R (R Z5726 u38 38) u102 102),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z364 71),Z3858,(R Z7359 u28 28),(R u71 Z364 71)⟩,⟨Z1129,Z5015,Z1129,Z1129⟩,⟨Z2083,(R Z5406 u90 90),Z2083,Z2083⟩,⟨(R u57 Z2946 57),Z5855,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 (R u68 Z592 68) 76),(R Z4184 u84 84),(R Z7596 u28 28),(R u76 (R u68 Z592 68) 76)⟩,⟨Z1374,(R (R (R Z5116 u38 38) u84 84) u102 102),Z1374,Z1374⟩,⟨Z2295,(R Z5511 u93 93),Z2295,Z2295⟩,⟨(R Z3232 u64 64),(R Z6442 u116 116),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z748 71),Z4443,Z7799,(R u71 Z748 71)⟩,⟨Z1638,Z5209,Z1638,Z1638⟩,⟨Z2463,Z5615,Z2463,Z2463⟩,⟨Z3495,Z6932,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3712,Z7218,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z969 u67 67),(R Z4947 u90 90),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u68 Z1853 68),(R (R Z5339 u90 90) u93 93),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2676,(R Z5755 u107 107),Z2676,Z2676⟩⟩,⟨⟨(R u65 Z424 65),Z3880,Z7435,(R u65 Z424 65)⟩,⟨(R u71 Z1169 71),Z5045,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2154,Z5433,Z2154,Z2154⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6110,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z653,(R Z4255 u90 90),(R Z7648 u28 28),Z653⟩,⟨(R u76 Z1430 76),(R (R (R (R Z5139 u38 38) u84 84) u102 102) u107 107),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2342 u125 125),(R (R (R Z5534 u38 38) u93 93) u102 102),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3326,Z6602,Z3326,Z3326⟩⟩,⟨⟨Z788,(R (R Z4536 u38 38) u102 102),(R Z7852 u116 116),Z788⟩,⟨(R u65 Z1692 65),(R (R Z5236 u38 38) u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2503 u128 128),Z5646,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3528,(R Z6972 u28 28),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3577,(R Z7020 u116 116),(R u1 Z13 1)⟩,⟨Z833,Z4649,Z833,Z833⟩,⟨Z1752,(R Z5268 u107 107),Z1752,Z1752⟩,⟨Z2566,(R Z5678 u107 107),Z2566,Z2566⟩⟩,⟨⟨(R u7 Z306 7),Z3760,(R Z7290 u116 116),(R u7 Z306 7)⟩,⟨Z1079,(R Z4973 u93 93),Z1079,Z1079⟩,⟨(R u7 Z1995 7),(R (R (R Z5365 u38 38) u90 90) u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2850 u56 56),(R Z5791 u107 107),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u76 Z481 76),Z4089,Z7503,(R u76 Z481 76)⟩,⟨(R Z1229 u84 84),(R (R (R (R Z5077 u38 38) u84 84) u90 90) u102 102),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2210,(R (R Z5463 u38 38) u102 102),Z2210,Z2210⟩,⟨(R u121 Z3057 121),Z6222,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z692,Z4331,(R Z7743 u28 28),Z692⟩,⟨Z1563,(R Z5165 u84 84),Z1563,Z1563⟩,⟨Z2402,(R Z5561 u93 93),Z2402,Z2402⟩,⟨Z3413,Z6887,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3619,(R Z7072 u28 28),(R (R u65 Z34 65) u67 67)⟩,⟨Z877,(R Z4909 u84 84),Z877,Z877⟩,⟨Z1789,Z5297,Z1789,Z1789⟩,⟨(R (R Z2612 u116 116) u118 118),(R (R Z5710 u38 38) u102 102),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z332 71),Z3800,Z7332,(R u71 Z332 71)⟩,⟨Z1105,Z5000,Z1105,Z1105⟩,⟨(R (R Z2053 u38 38) u56 56),(R (R Z5385 u90 90) u107 107),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),Z5822,(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u76 Z575 76),(R (R (R Z4148 u38 38) u84 84) u102 102),(R Z7550 u116 116),(R u76 Z575 76)⟩,⟨(R Z1312 u28 28),(R Z5101 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2268 u12 12),Z5487,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6382,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4387 u93 93) u107 107),Z7778,(R u7 Z719 7)⟩,⟨(R Z1603 u93 93),(R (R Z5194 u90 90) u93 93),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2443,(R (R Z5598 u38 38) u102 102),Z2443,Z2443⟩,⟨Z3452,Z6918,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3663,(R Z7150 u116 116),(R u65 Z70 65)⟩,⟨Z926,Z4935,Z926,Z926⟩,⟨Z1829,(R Z5325 u90 90),Z1829,Z1829⟩,⟨Z2658,(R (R Z5732 u38 38) u102 102),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z368 71),Z3862,(R Z7375 u116 116),(R u71 Z368 71)⟩,⟨(R u7 Z1139 7),(R Z5021 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2097 57),(R Z5418 u93 93),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2951 121),Z6038,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z620,(R Z4199 u93 93),Z7604,Z620⟩,⟨Z1384,(R Z5121 u84 84),Z1384,Z1384⟩,⟨Z2318,(R Z5515 u93 93),Z2318,Z2318⟩,⟨Z3257,(R Z6486 u116 116),Z3257,Z3257⟩⟩,⟨⟨Z758,Z4511,(R Z7810 u116 116),Z758⟩,⟨Z1649,Z5216,Z1649,Z1649⟩,⟨(R Z2475 u64 64),(R Z5619 u107 107),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3505,Z6938,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3719,Z7239,(R u71 (R u65 Z232 65) 71)⟩,⟨Z983,Z4953,Z983,Z983⟩,⟨(R u68 Z1862 68),(R (R Z5343 u90 90) u107 107),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2686,Z5761,Z2686,Z2686⟩⟩,⟨⟨(R u65 Z431 65),Z3885,Z7457,(R u65 Z431 65)⟩,⟨(R u71 Z1175 71),(R Z5058 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2162,Z5437,Z2162,Z2162⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6130 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z665,(R (R (R Z4269 u38 38) u90 90) u102 102),(R (R Z7695 u28 28) u116 116),Z665⟩,⟨(R Z1469 u30 30),(R (R (R Z5143 u38 38) u84 84) u102 102),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2347 u125 125),(R (R (R Z5540 u38 38) u93 93) u102 102),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3337,Z6634,Z3337,Z3337⟩⟩,⟨⟨(R u76 Z795 76),(R (R Z4551 u38 38) u102 102),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u65 Z1700 65),Z5245,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2507,(R (R Z5655 u38 38) u102 102),Z2507,Z2507⟩,⟨Z3534,Z6978,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3593,(R Z7036 u116 116),(R u1 Z17 1)⟩,⟨(R u65 Z847 65),Z4672,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1759 u102 102),Z5272,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2573,Z5686,Z2573,Z2573⟩⟩,⟨⟨(R u7 Z315 7),Z3775,Z7298,(R u7 Z315 7)⟩,⟨Z1086,Z4979,Z1086,Z1086⟩,⟨(R u71 Z2010 71),(R (R (R Z5371 u38 38) u90 90) u102 102),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u120 (R u117 Z2854 117) 120),(R Z5797 u107 107),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨Z509,Z4099,Z7518,Z509⟩,⟨(R u57 Z1244 57),(R (R Z5083 u84 84) u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2244,Z5467,Z2244,Z2244⟩,⟨(R Z3092 u64 64),Z6294,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z699,Z4340,(R (R Z7752 u28 28) u116 116),Z699⟩,⟨Z1574,(R Z5171 u84 84),Z1574,Z1574⟩,⟨Z2407,(R Z5570 u93 93),Z2407,Z2407⟩,⟨Z3422,(R Z6891 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3635,Z7078,(R u1 Z42 1)⟩,⟨Z884,(R Z4913 u84 84),Z884,Z884⟩,⟨(R (R Z1813 u67 67) u107 107),Z5306,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨Z2619,(R (R Z5716 u38 38) u102 102),Z2619,Z2619⟩⟩,⟨⟨(R u7 Z337 7),Z3824,Z7337,(R u7 Z337 7)⟩,⟨Z1114,(R (R Z5004 u38 38) u102 102),Z1114,Z1114⟩,⟨Z2061,(R Z5391 u90 90),Z2061,Z2061⟩,⟨(R u57 Z2938 57),Z5831,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u76 (R u68 Z581 68) 76),(R Z4159 u84 84),(R Z7588 u28 28),(R u76 (R u68 Z581 68) 76)⟩,⟨(R Z1362 u28 28),(R (R Z5105 u84 84) u93 93),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2282,Z5493,Z2282,Z2282⟩,⟨(R u62 Z3191 62),Z6398,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4399 u93 93),(R Z7785 u116 116),(R u7 Z725 7)⟩,⟨Z1614,(R Z5198 u90 90),Z1614,Z1614⟩,⟨Z2451,(R (R Z5602 u38 38) u102 102),Z2451,Z2451⟩,⟨Z3458,(R Z6922 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3690,Z7174,(R u7 (R u1 Z101 1) 7)⟩,⟨Z940,(R Z4939 u90 90),Z940,Z940⟩,⟨Z1839,(R (R (R (R Z5329 u38 38) u90 90) u93 93) u102 102),Z1839,Z1839⟩,⟨(R Z2663 u116 116),(R (R Z5738 u38 38) u102 102),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u1 Z389 1),Z3868,(R Z7401 u28 28),(R u1 Z389 1)⟩,⟨(R u7 Z1146 7),Z5029,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2117 121),(R (R Z5422 u93 93) u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2956 121),(R Z6062 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z629,Z4215,Z7615,Z629⟩,⟨Z1388,(R (R (R Z5127 u38 38) u84 84) u102 102),Z1388,Z1388⟩,⟨Z2323,(R (R (R Z5521 u38 38) u93 93) u102 102),Z2323,Z2323⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z6542 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z774,(R (R (R Z4520 u38 38) u102 102) u107 107),(R Z7825 u116 116),Z774⟩,⟨(R Z1657 u128 128),(R Z5223 u93 93),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2481,Z5627,Z2481,Z2481⟩,⟨Z3515,Z6948,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z268,Z3729,(R Z7249 u28 28),Z268⟩,⟨(R (R Z996 u4 4) u28 28),Z4958,(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨(R Z1897 u53 53),(R Z5351 u90 90),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2758 117),Z5767,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z450,Z4055,Z7464,Z450⟩,⟨Z1199,(R (R (R Z5062 u38 38) u84 84) u102 102),Z1199,Z1199⟩,⟨Z2186,(R (R Z5443 u38 38) u102 102),Z2186,Z2186⟩,⟨(R u57 Z3021 57),Z6154,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4279 u90 90) u107 107),Z7705,(R Z677 u30 30)⟩,⟨Z1473,(R Z5149 u84 84),Z1473,Z1473⟩,⟨(R u62 Z2358 62),(R Z5544 u93 93),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3373,(R Z6646 u116 116),Z3373,Z3373⟩⟩,⟨⟨Z799,Z4567,Z799,Z799⟩,⟨Z1706,(R Z5249 u107 107),Z1706,Z1706⟩,⟨(R u57 Z2521 57),(R (R Z5661 u38 38) u102 102),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3548,Z6983,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3609,(R Z7058 u28 28),(R u65 Z22 65)⟩,⟨(R u65 Z854 65),Z4692,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1763 u102 102),(R Z5279 u107 107),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2582,Z5693,Z2582,Z2582⟩⟩,⟨⟨(R u71 Z320 71),Z3782,Z7307,(R u71 Z320 71)⟩,⟨Z1095,Z4985,Z1095,Z1095⟩,⟨(R u71 Z2018 71),(R Z5375 u90 90),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u120 Z2859 120),(R Z5805 u107 107),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4123 u84 84),(R Z7526 u28 28),(R Z518 u12 12)⟩,⟨(R u57 Z1253 57),(R Z5089 u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2250,(R Z5474 u107 107),Z2250,Z2250⟩,⟨Z3107,Z6334,Z3107,Z3107⟩⟩,⟨⟨Z703,Z4348,(R (R Z7761 u28 28) u116 116),Z703⟩,⟨Z1586,(R Z5177 u84 84),Z1586,Z1586⟩,⟨Z2426,(R Z5580 u93 93),Z2426,Z2426⟩,⟨Z3428,Z6895,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3644,(R Z7097 u28 28),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4919 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z5315 u90 90),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨Z2632,(R (R (R Z5720 u38 38) u102 102) u107 107),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z344 7),Z3835,Z7342,(R u7 Z344 7)⟩,⟨(R Z1125 u118 118),(R (R Z5010 u38 38) u102 102),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2074,(R Z5397 u90 90),Z2074,Z2074⟩,⟨(R u57 Z2942 57),Z5842,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4168 u84 84),(R Z7592 u28 28),(R u76 Z588 76)⟩,⟨(R Z1366 u28 28),(R (R Z5110 u84 84) u93 93),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u76 Z2286 76),Z5502,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u126 Z3209 126),Z6418,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4427 u38 38) u102 102),(R Z7792 u116 116),(R u71 Z740 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5203 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2455,(R Z5608 u107 107),Z2455,Z2455⟩,⟨Z3472,Z6926,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z3696,Z7203,(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R (R Z964 u67 67) u84 84),(R (R Z4943 u90 90) u107 107),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1846,(R (R Z5333 u90 90) u93 93),Z1846,Z1846⟩,⟨Z2669,(R (R Z5746 u38 38) u102 102),Z2669,Z2669⟩⟩,⟨⟨(R u1 Z402 1),Z3876,Z7407,(R u1 Z402 1)⟩,⟨(R u71 Z1161 71),Z5036,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2136,(R Z5426 u93 93),Z2136,Z2136⟩,⟨(R u121 Z2963 121),Z6090,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z649 u93 93),Z4227,(R Z7630 u116 116),(R Z649 u93 93)⟩,⟨Z1392,(R Z5133 u84 84),Z1392,Z1392⟩,⟨Z2332,(R Z5526 u93 93),Z2332,Z2332⟩,⟨Z3321,(R Z6558 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4527 u38 38) u102 102),(R Z7838 u116 116),(R Z783 u12 12)⟩,⟨(R u1 Z1666 1),(R Z5228 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2489,Z5636,Z2489,Z2489⟩,⟨Z3522,Z6959,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z287,Z3737,Z7258,Z287⟩,⟨(R Z1046 u53 53),Z4964,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1977,(R Z5355 u90 90),Z1977,Z1977⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z5773,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z461 u12 12),Z4064,(R Z7481 u116 116),(R Z461 u12 12)⟩,⟨(R Z1207 u56 56),(R Z5066 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2193,Z5453,Z2193,Z2193⟩,⟨(R u57 Z3031 57),Z6174,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z683,(R Z4291 u90 90),(R Z7728 u116 116),Z683⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5155 u84 84),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u126 Z2377 126),(R Z5550 u93 93),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3380,(R Z6682 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u76 Z803 76),(R Z4595 u107 107),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1732,(R (R Z5258 u38 38) u102 102),Z1732,Z1732⟩,⟨(R u121 Z2541 121),Z5666,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3564,(R (R Z6999 u28 28) u116 116),Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3572,(R Z7014 u116 116),(R u1 Z7 1)⟩,⟨(R u1 Z817 1),Z4644,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1740,(R (R Z5263 u38 38) u102 102),Z1740,Z1740⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5673 u107 107),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u7 Z302 7),Z3756,Z7274,(R u7 Z302 7)⟩,⟨(R Z1070 u93 93),(R (R Z4970 u93 93) u107 107),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1990 7),(R Z5362 u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2842,Z5788,Z2842,Z2842⟩⟩,⟨⟨Z473,Z4083,Z7497,Z473⟩,⟨(R u120 Z1223 120),(R (R Z5073 u84 84) u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2202,(R (R Z5458 u38 38) u102 102),Z2202,Z2202⟩,⟨(R u121 Z3046 121),Z6206,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z689,Z4319,(R Z7738 u28 28),Z689⟩,⟨Z1557,(R (R Z5160 u84 84) u107 107),Z1557,Z1557⟩,⟨(R u126 Z2393 126),(R (R Z5558 u93 93) u107 107),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3388,Z6884,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3616,Z7068,(R u65 Z31 65)⟩,⟨Z868,(R Z4906 u84 84),Z868,Z868⟩,⟨Z1782,Z5292,Z1782,Z1782⟩,⟨(R (R Z2607 u116 116) u118 118),Z5707,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z326 71),Z3789,(R Z7318 u116 116),(R u71 Z326 71)⟩,⟨(R Z1102 u30 30),Z4994,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2030,(R (R Z5382 u90 90) u107 107),Z2030,Z2030⟩,⟨(R u117 Z2866 117),Z5817,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R (R Z4136 u84 84) u93 93),(R Z7537 u116 116),(R (R Z545 u67 67) u107 107)⟩,⟨Z1296,(R Z5095 u84 84),Z1296,Z1296⟩,⟨(R Z2264 u12 12),Z5482,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6363 u28 28),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4379 u38 38) u93 93) u102 102),Z7769,(R u7 Z713 7)⟩,⟨(R Z1600 u93 93),(R Z5186 u84 84),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2435,Z5592,Z2435,Z2435⟩,⟨Z3446,Z6900,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3654,Z7137,(R u65 Z67 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4926 u38 38) u102 102),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1823,(R Z5320 u90 90),Z1823,Z1823⟩,⟨Z2652,(R (R Z5727 u38 38) u102 102),Z2652,Z2652⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),Z3859,(R (R Z7360 u28 28) u116 116),(R u71 (R u68 Z365 68) 71)⟩,⟨(R u7 Z1132 7),Z5016,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2086 57),(R Z5407 u90 90),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2947 57),Z5856,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4187 u84 84),Z7598,(R u76 Z595 76)⟩,⟨Z1375,(R (R Z5118 u84 84) u107 107),Z1375,Z1375⟩,⟨Z2308,(R (R Z5512 u93 93) u107 107),Z2308,Z2308⟩,⟨(R Z3233 u64 64),Z6446,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z749 71),Z4467,(R Z7801 u116 116),(R u71 Z749 71)⟩,⟨Z1640,Z5210,Z1640,Z1640⟩,⟨Z2467,Z5616,Z2467,Z2467⟩,⟨Z3500,Z6934,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3713,Z7220,(R u7 (R u1 Z207 1) 7)⟩,⟨Z971,(R Z4950 u90 90),Z971,Z971⟩,⟨Z1855,(R Z5340 u90 90),Z1855,Z1855⟩,⟨Z2680,(R Z5756 u107 107),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z427 65),Z3881,(R Z7448 u28 28),(R u65 Z427 65)⟩,⟨(R u71 Z1171 71),Z5046,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2157,(R Z5434 u107 107),Z2157,Z2157⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6114,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z654,(R (R Z4259 u90 90) u93 93),(R (R Z7650 u28 28) u116 116),Z654⟩,⟨(R u76 Z1439 76),(R (R (R Z5140 u38 38) u84 84) u102 102),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2344 u125 125),(R (R (R Z5535 u38 38) u93 93) u102 102),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3327,Z6610,Z3327,Z3327⟩⟩,⟨⟨(R u76 Z790 76),(R (R Z4547 u38 38) u102 102),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1694 65),Z5239,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2504 u128 128),Z5652,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3530,Z6973,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3579,Z7021,(R u1 Z14 1)⟩,⟨(R u65 Z840 65),Z4651,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1753,Z5269,Z1753,Z1753⟩,⟨Z2567,(R Z5679 u107 107),Z2567,Z2567⟩⟩,⟨⟨(R u7 Z308 7),Z3762,Z7293,(R u7 Z308 7)⟩,⟨Z1080,(R Z4974 u93 93),Z1080,Z1080⟩,⟨(R u7 Z1996 7),(R (R (R Z5366 u38 38) u90 90) u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2851 u53 53),(R Z5794 u107 107),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z484,Z4091,(R Z7510 u116 116),Z484⟩,⟨Z1235,(R (R (R Z5079 u84 84) u90 90) u107 107),Z1235,Z1235⟩,⟨Z2212,(R Z5464 u107 107),Z2212,Z2212⟩,⟨(R u121 Z3059 121),(R Z6226 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z693,Z4332,(R (R Z7746 u28 28) u116 116),Z693⟩,⟨Z1566,(R Z5166 u84 84),Z1566,Z1566⟩,⟨Z2403,(R Z5565 u93 93),Z2403,Z2403⟩,⟨Z3415,Z6888,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z35,Z3620,Z7073,Z35⟩,⟨Z879,(R (R (R Z4910 u38 38) u84 84) u102 102),Z879,Z879⟩,⟨Z1790,Z5298,Z1790,Z1790⟩,⟨Z2613,(R (R Z5711 u38 38) u102 102),Z2613,Z2613⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z3818,(R Z7333 u28 28),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1107,Z5001,Z1107,Z1107⟩,⟨(R (R Z2054 u38 38) u56 56),(R (R Z5388 u90 90) u107 107),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),Z5823,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u76 (R u68 Z577 68) 76),(R Z4151 u84 84),(R Z7562 u116 116),(R u76 (R u68 Z577 68) 76)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5102 u84 84) u93 93),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2279,Z5488,Z2279,Z2279⟩,⟨(R u62 Z3181 62),Z6386,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4391 u93 93),Z7779,(R u7 Z720 7)⟩,⟨Z1604,(R Z5195 u90 90),Z1604,Z1604⟩,⟨(R Z2448 u107 107),(R (R (R Z5599 u38 38) u102 102) u107 107),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3454,Z6919,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3665,(R Z7156 u116 116),(R u65 Z71 65)⟩,⟨Z932,Z4936,Z932,Z932⟩,⟨Z1830,(R Z5326 u90 90),Z1830,Z1830⟩,⟨(R Z2660 u116 116),(R (R Z5733 u38 38) u102 102),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z369 71),Z3863,Z7379,(R u71 Z369 71)⟩,⟨(R u7 Z1141 7),(R Z5022 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2100 57),(R Z5419 u93 93),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2952 121),Z6042,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z621,Z4203,Z7605,Z621⟩,⟨Z1385,(R Z5122 u84 84),Z1385,Z1385⟩,⟨Z2319,(R Z5516 u93 93),Z2319,Z2319⟩,⟨(R (R Z3258 u125 125) u128 128),Z6518,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z761,(R (R Z4515 u38 38) u102 102),(R Z7813 u116 116),Z761⟩,⟨(R Z1654 u128 128),Z5217,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2477 u64 64),(R Z5620 u107 107),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3506,Z6939,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3722,Z7241,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z992 u28 28),(R (R Z4955 u38 38) u102 102),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z1865 u116 116),(R Z5344 u90 90),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R Z2687 u56 56),Z5762,(R Z2687 u56 56),(R Z2687 u56 56)⟩⟩,⟨⟨Z436,Z3886,Z7458,Z436⟩,⟨Z1182,(R (R Z5059 u84 84) u93 93),Z1182,Z1182⟩,⟨Z2164,Z5438,Z2164,Z2164⟩,⟨Z3018,Z6138,Z3018,Z3018⟩⟩,⟨⟨(R Z673 u30 30),(R (R (R Z4271 u38 38) u90 90) u102 102),Z7698,(R Z673 u30 30)⟩,⟨(R Z1470 u30 30),(R (R (R Z5146 u38 38) u84 84) u102 102),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2348,(R (R (R Z5541 u38 38) u93 93) u102 102),Z2348,Z2348⟩,⟨Z3339,Z6638,Z3339,Z3339⟩⟩,⟨⟨(R u76 Z796 76),(R Z4555 u107 107),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u65 Z1701 65),Z5246,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2509 57),(R (R Z5656 u38 38) u102 102),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3545,Z6979,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3594,(R Z7051 u116 116),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),Z4676,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1760 u102 102),Z5275,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2576,Z5688,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z316 7),Z3776,Z7299,(R u7 Z316 7)⟩,⟨Z1088,(R (R Z4980 u38 38) u102 102),Z1088,Z1088⟩,⟨(R u71 Z2012 71),(R (R (R Z5372 u38 38) u90 90) u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u120 (R u117 Z2855 117) 120),(R Z5800 u107 107),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨Z512,Z4115,(R Z7522 u28 28),Z512⟩,⟨(R u57 Z1245 57),(R (R Z5086 u84 84) u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2245,Z5468,Z2245,Z2245⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6310 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z700,Z4343,(R Z7753 u28 28),Z700⟩,⟨Z1579,(R Z5172 u84 84),Z1579,Z1579⟩,⟨Z2409,(R Z5571 u93 93),Z2409,Z2409⟩,⟨Z3424,Z6892,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3637,Z7084,(R u1 Z43 1)⟩,⟨Z887,(R Z4914 u84 84),Z887,Z887⟩,⟨(R Z1814 u67 67),Z5312,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2620,(R (R (R Z5717 u38 38) u102 102) u107 107),Z2620,Z2620⟩⟩,⟨⟨(R u7 Z338 7),Z3825,Z7338,(R u7 Z338 7)⟩,⟨Z1116,(R (R Z5005 u38 38) u102 102),Z1116,Z1116⟩,⟨(R u120 Z2062 120),(R Z5392 u90 90),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z2939 57),Z5837,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 (R u68 Z583 68) 76),(R Z4163 u84 84),(R Z7589 u28 28),(R u76 (R u68 Z583 68) 76)⟩,⟨(R Z1363 u28 28),(R (R (R Z5106 u84 84) u93 93) u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u76 Z2283 76),Z5494,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6409 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4415 u93 93),Z7787,(R u71 Z733 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5200 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2452 u107 107),(R (R Z5603 u38 38) u102 102),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3469,Z6923,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),Z3691,Z7176,(R u76 (R u68 Z178 68) 76)⟩,⟨Z942,(R Z4940 u90 90),Z942,Z942⟩,⟨(R Z1842 u4 4),(R (R Z5330 u90 90) u93 93),(R Z1842 u4 4),(R Z1842 u4 4)⟩,⟨(R Z2664 u116 116),(R (R Z5741 u38 38) u102 102),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u1 Z392 1),Z3873,Z7402,(R u1 Z392 1)⟩,⟨(R u7 Z1148 7),Z5030,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2119 121),(R Z5423 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2957 121),Z6074,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z632,(R Z4219 u107 107),(R Z7616 u116 116),Z632⟩,⟨Z1389,(R Z5128 u84 84),Z1389,Z1389⟩,⟨Z2325,(R (R Z5523 u93 93) u107 107),Z2325,Z2325⟩,⟨Z3317,(R Z6546 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z778,(R (R Z4521 u38 38) u102 102),(R Z7828 u116 116),Z778⟩,⟨(R Z1658 u128 128),(R (R (R Z5224 u38 38) u93 93) u102 102),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2482,Z5630,Z2482,Z2482⟩,⟨Z3517,(R Z6949 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z269 u38 38),Z3732,(R Z7252 u28 28),(R Z269 u38 38)⟩,⟨Z1023,Z4959,Z1023,Z1023⟩,⟨(R u117 Z1911 117),(R (R (R Z5352 u38 38) u90 90) u102 102),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2761 117),Z5768,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z457,(R Z4059 u90 90),(R Z7466 u116 116),Z457⟩,⟨Z1203,(R Z5063 u84 84),Z1203,Z1203⟩,⟨Z2187,(R Z5445 u107 107),Z2187,Z2187⟩,⟨(R u57 Z3022 57),Z6158,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z678 u30 30),(R Z4283 u90 90),Z7714,(R Z678 u30 30)⟩,⟨(R u126 Z1541 126),(R Z5150 u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 Z2360 62),(R Z5545 u93 93),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3375,Z6650,Z3375,Z3375⟩⟩,⟨⟨Z800,Z4583,Z800,Z800⟩,⟨Z1712,Z5250,Z1712,Z1712⟩,⟨(R u57 Z2522 57),(R (R Z5662 u38 38) u102 102),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3550,(R Z6992 u28 28),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3611,Z7059,(R u65 Z23 65)⟩,⟨(R u65 Z856 65),Z4704,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1764 u102 102),(R Z5283 u107 107),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2584,Z5696,Z2584,Z2584⟩⟩,⟨⟨(R u71 Z321 71),Z3783,Z7308,(R u71 Z321 71)⟩,⟨(R Z1097 u30 30),Z4986,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2019 71),(R Z5376 u90 90),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u120 Z2860 120),(R Z5806 u107 107),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨Z519,(R (R Z4127 u84 84) u90 90),(R Z7528 u28 28),Z519⟩,⟨(R u57 Z1254 57),(R (R (R Z5091 u38 38) u84 84) u102 102),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2253,(R Z5475 u107 107),Z2253,Z2253⟩,⟨(R (R Z3118 u116 116) u128 128),Z6338,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z704,Z4367,(R Z7763 u28 28),Z704⟩,⟨Z1588,(R Z5178 u84 84),Z1588,Z1588⟩,⟨Z2427,(R Z5586 u93 93),Z2427,Z2427⟩,⟨Z3430,Z6896,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3645,Z7098,(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4920 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1818,(R (R (R Z5316 u38 38) u90 90) u102 102),Z1818,Z1818⟩,⟨Z2634,(R (R (R Z5723 u38 38) u102 102) u107 107),Z2634,Z2634⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),Z3837,(R Z7353 u28 28),(R u71 (R u68 Z361 68) 71)⟩,⟨(R Z1126 u118 118),(R (R Z5011 u38 38) u102 102),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u120 Z2075 120),(R Z5398 u90 90),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u57 Z2943 57),Z5845,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u76 (R u68 Z589 68) 76),(R Z4169 u84 84),(R Z7593 u28 28),(R u76 (R u68 Z589 68) 76)⟩,⟨Z1369,(R (R Z5113 u84 84) u93 93),Z1369,Z1369⟩,⟨(R u76 Z2287 76),Z5508,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z6422,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z742 71),Z4431,(R Z7794 u116 116),(R u71 Z742 71)⟩,⟨Z1633,(R Z5206 u90 90),Z1633,Z1633⟩,⟨Z2458,Z5609,Z2458,Z2458⟩,⟨Z3475,Z6927,Z3475,Z3475⟩⟩⟩,⟨⟨⟨Z194,Z3707,(R Z7205 u28 28),Z194⟩,⟨(R (R Z966 u67 67) u84 84),(R Z4944 u90 90),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u68 Z1848 68),(R (R Z5334 u90 90) u93 93),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2670,(R (R Z5752 u38 38) u102 102),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z418 65),Z3877,(R Z7409 u116 116),(R u65 Z418 65)⟩,⟨(R u71 Z1163 71),Z5040,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2143,(R Z5429 u93 93),Z2143,Z2143⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6094 u116 116),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z650 u93 93),Z4231,Z7631,(R Z650 u93 93)⟩,⟨Z1393,(R Z5136 u84 84),Z1393,Z1393⟩,⟨Z2334,(R Z5531 u93 93),Z2334,Z2334⟩,⟨Z3323,(R (R Z6562 u28 28) u116 116),Z3323,Z3323⟩⟩,⟨⟨(R Z784 u12 12),(R (R Z4528 u38 38) u102 102),(R Z7844 u116 116),(R Z784 u12 12)⟩,⟨(R u1 Z1672 1),(R Z5229 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2491,Z5637,Z2491,Z2491⟩,⟨Z3524,(R Z6961 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z290,Z3739,Z7261,Z290⟩,⟨(R Z1049 u53 53),Z4965,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1981 7),(R Z5356 u90 90),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z5774,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4067 u93 93),(R Z7484 u116 116),(R Z462 u12 12)⟩,⟨Z1210,(R Z5067 u84 84),Z1210,Z1210⟩,⟨Z2194,(R (R Z5454 u38 38) u102 102),Z2194,Z2194⟩,⟨(R u57 Z3032 57),Z6178,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z684,(R Z4292 u90 90),(R Z7733 u28 28),Z684⟩,⟨Z1553,(R Z5156 u84 84),Z1553,Z1553⟩,⟨(R u126 Z2380 126),(R (R Z5552 u93 93) u107 107),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3382,Z6690,Z3382,Z3382⟩⟩,⟨⟨Z804,(R Z4600 u107 107),Z804,Z804⟩,⟨(R Z1734 u38 38),(R (R (R Z5259 u38 38) u102 102) u107 107),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 Z2542 121),Z5667,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3566,Z7003,Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3574,Z7016,(R u1 Z9 1)⟩,⟨(R u1 Z823 1),Z4647,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1741,(R (R Z5266 u38 38) u102 102),Z1741,Z1741⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5674 u107 107),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3757,(R Z7276 u116 116),(R u7 Z304 7)⟩,⟨Z1076,(R Z4971 u93 93),Z1076,Z1076⟩,⟨(R u7 Z1992 7),(R (R (R Z5363 u38 38) u90 90) u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2843,(R Z5789 u107 107),Z2843,Z2843⟩⟩,⟨⟨(R u76 Z477 76),Z4084,Z7501,(R u76 Z477 76)⟩,⟨(R u120 Z1224 120),(R (R Z5075 u84 84) u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2204,(R (R Z5459 u38 38) u102 102),Z2204,Z2204⟩,⟨(R u121 Z3048 121),Z6214,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z690,(R (R Z4327 u38 38) u102 102),(R (R Z7739 u28 28) u116 116),Z690⟩,⟨Z1560,(R (R Z5163 u84 84) u107 107),Z1560,Z1560⟩,⟨(R Z2396 u102 102),(R Z5559 u93 93),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3390,Z6885,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3617,Z7069,(R u65 Z32 65)⟩,⟨Z873,(R (R Z4907 u84 84) u93 93),Z873,Z873⟩,⟨Z1787,Z5293,Z1787,Z1787⟩,⟨(R (R Z2608 u116 116) u118 118),(R (R (R Z5708 u38 38) u102 102) u107 107),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z330 71),Z3795,Z7320,(R u71 Z330 71)⟩,⟨Z1103,Z4995,Z1103,Z1103⟩,⟨Z2035,(R (R Z5383 u90 90) u107 107),Z2035,Z2035⟩,⟨(R u120 Z2914 120),Z5818,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4139 u84 84),Z7538,(R u76 Z573 76)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5096 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2266 u12 12),Z5483,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6370,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4380 u38 38) u93 93) u102 102),Z7772,(R u7 Z714 7)⟩,⟨(R Z1601 u93 93),(R Z5192 u84 84),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2437,Z5593,Z2437,Z2437⟩,⟨Z3447,Z6901,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3656,Z7138,(R u65 Z68 65)⟩,⟨Z917,Z4931,Z917,Z917⟩,⟨Z1824,(R Z5321 u90 90),Z1824,Z1824⟩,⟨Z2656,(R (R Z5730 u38 38) u102 102),Z2656,Z2656⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),Z3860,Z7364,(R u71 (R u68 Z366 68) 71)⟩,⟨(R u7 Z1135 7),Z5019,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2089 57),(R Z5411 u90 90),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2948 57),Z6030,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z599,(R Z4191 u90 90),Z7601,Z599⟩,⟨Z1376,(R Z5119 u84 84),Z1376,Z1376⟩,⟨Z2310,(R Z5513 u93 93),Z2310,Z2310⟩,⟨(R Z3234 u64 64),(R Z6454 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4469 u38 38) u102 102),(R Z7806 u116 116),(R u71 Z751 71)⟩,⟨Z1643,(R (R Z5211 u38 38) u102 102),Z1643,Z1643⟩,⟨Z2469,(R Z5617 u107 107),Z2469,Z2469⟩,⟨Z3501,(R Z6936 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3715,Z7223,(R u71 (R u65 Z221 65) 71)⟩,⟨Z974,(R Z4951 u90 90),Z974,Z974⟩,⟨(R u68 Z1857 68),(R (R (R Z5341 u38 38) u90 90) u102 102),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2681,(R Z5759 u107 107),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z428 65),Z3882,(R (R Z7451 u28 28) u116 116),(R u65 Z428 65)⟩,⟨(R u71 Z1172 71),Z5050,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2159,Z5435,Z2159,Z2159⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6118,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z657,(R Z4263 u90 90),(R Z7688 u28 28),Z657⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5141 u38 38) u84 84) u102 102),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2345 u125 125),(R (R (R Z5536 u38 38) u93 93) u102 102),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3328,Z6614,Z3328,Z3328⟩⟩,⟨⟨(R u76 Z791 76),(R (R Z4548 u38 38) u102 102),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u65 Z1695 65),Z5241,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2505 u128 128),(R (R Z5653 u38 38) u102 102),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3531,Z6975,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3589,(R Z7025 u116 116),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),Z4667,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1754,Z5270,Z1754,Z1754⟩,⟨Z2570,Z5680,Z2570,Z2570⟩⟩,⟨⟨(R u7 Z309 7),Z3763,Z7295,(R u7 Z309 7)⟩,⟨Z1082,(R Z4977 u93 93),Z1082,Z1082⟩,⟨(R u7 Z1997 7),(R (R (R Z5367 u38 38) u90 90) u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z5795 u107 107),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R Z491 u90 90),Z4095,(R Z7512 u28 28),(R Z491 u90 90)⟩,⟨(R u57 Z1239 57),(R (R Z5080 u84 84) u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2242,Z5465,Z2242,Z2242⟩,⟨(R Z3069 u107 107),Z6234,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z695,(R Z4336 u107 107),(R Z7749 u28 28),Z695⟩,⟨Z1569,(R Z5167 u84 84),Z1569,Z1569⟩,⟨Z2404,(R Z5566 u93 93),Z2404,Z2404⟩,⟨Z3417,Z6889,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3632,Z7074,(R u1 Z40 1)⟩,⟨Z881,(R Z4911 u84 84),Z881,Z881⟩,⟨Z1791,Z5301,Z1791,Z1791⟩,⟨Z2614,(R (R Z5712 u38 38) u102 102),Z2614,Z2614⟩⟩,⟨⟨Z334,Z3821,Z7334,Z334⟩,⟨Z1108,(R (R Z5002 u38 38) u102 102),Z1108,Z1108⟩,⟨(R Z2055 u56 56),(R (R Z5389 u90 90) u107 107),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),Z5826,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z4155 u84 84) u107 107),(R Z7568 u28 28),(R u76 Z578 76)⟩,⟨Z1341,(R (R Z5103 u84 84) u93 93),Z1341,Z1341⟩,⟨Z2280,Z5489,Z2280,Z2280⟩,⟨(R u62 Z3182 62),Z6390,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4396 u93 93),(R Z7780 u116 116),(R u7 Z722 7)⟩,⟨(R Z1605 u93 93),(R Z5196 u90 90),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R Z2449 u107 107),(R (R Z5600 u38 38) u102 102),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3455,Z6920,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3670,(R Z7168 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z935,(R Z4937 u90 90),Z935,Z935⟩,⟨Z1832,(R (R Z5327 u90 90) u93 93),Z1832,Z1832⟩,⟨(R Z2661 u116 116),(R (R Z5736 u38 38) u102 102),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z370 71),Z3864,(R Z7393 u116 116),(R u71 Z370 71)⟩,⟨(R u7 Z1143 7),(R Z5023 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2102 57),(R (R (R Z5420 u38 38) u93 93) u102 102),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2953 121),Z6046,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z625,(R (R Z4209 u38 38) u102 102),(R Z7610 u116 116),Z625⟩,⟨Z1386,(R Z5125 u84 84),Z1386,Z1386⟩,⟨Z2320,(R Z5519 u93 93),Z2320,Z2320⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z6534 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z768,(R (R Z4516 u38 38) u102 102),(R Z7815 u116 116),Z768⟩,⟨(R Z1655 u128 128),Z5221,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2479 u64 64),(R Z5624 u107 107),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3509,Z6942,Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z247,Z3725,Z7245,Z247⟩,⟨(R (R Z994 u4 4) u28 28),Z4956,(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨Z1871,(R Z5346 u90 90),Z1871,Z1871⟩,⟨(R Z2689 u56 56),Z5763,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨Z440,(R Z4051 u84 84),(R Z7459 u116 116),Z440⟩,⟨Z1187,(R Z5060 u84 84),Z1187,Z1187⟩,⟨Z2183,Z5441,Z2183,Z2183⟩,⟨(R u57 Z3019 57),Z6142,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z675 u30 30),(R (R (R Z4272 u38 38) u90 90) u102 102),Z7701,(R Z675 u30 30)⟩,⟨(R Z1471 u30 30),(R (R (R Z5147 u38 38) u84 84) u102 102),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u62 Z2351 62),(R (R Z5542 u93 93) u107 107),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3341,Z6642,Z3341,Z3341⟩⟩,⟨⟨(R u76 Z797 76),(R Z4556 u107 107),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u65 Z1703 65),(R (R Z5247 u38 38) u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2515 57),(R (R Z5657 u38 38) u102 102),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3546,(R Z6980 u116 116),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3595,Z7055,(R u65 Z20 65)⟩,⟨(R u65 Z851 65),Z4687,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1761 u102 102),Z5276,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2579,Z5691,Z2579,Z2579⟩⟩,⟨⟨(R u7 Z317 7),Z3778,Z7300,(R u7 Z317 7)⟩,⟨Z1089,Z4981,Z1089,Z1089⟩,⟨(R u71 Z2013 71),(R (R Z5373 u90 90) u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u120 Z2856 120),(R Z5801 u107 107),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R Z514 u12 12),Z4119,(R Z7523 u28 28),(R Z514 u12 12)⟩,⟨(R u57 Z1248 57),(R (R Z5087 u84 84) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2247,Z5471,Z2247,Z2247⟩,⟨(R (R Z3094 u28 28) u64 64),Z6322,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z701,Z4344,(R Z7755 u28 28),Z701⟩,⟨Z1584,(R Z5173 u84 84),Z1584,Z1584⟩,⟨Z2413,(R Z5572 u93 93),Z2413,Z2413⟩,⟨Z3425,Z6893,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3641,Z7086,(R u1 Z44 1)⟩,⟨Z897,(R Z4915 u84 84),Z897,Z897⟩,⟨(R (R Z1815 u67 67) u107 107),(R (R Z5313 u90 90) u93 93),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨Z2623,(R (R (R Z5718 u38 38) u102 102) u107 107),Z2623,Z2623⟩⟩,⟨⟨(R u7 Z342 7),Z3830,Z7339,(R u7 Z342 7)⟩,⟨Z1119,(R (R Z5006 u38 38) u102 102),Z1119,Z1119⟩,⟨(R u120 Z2064 120),(R Z5395 u90 90),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z2940 57),Z5838,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 (R u68 Z586 68) 76),(R Z4165 u84 84),(R Z7590 u28 28),(R u76 (R u68 Z586 68) 76)⟩,⟨(R Z1364 u28 28),(R (R Z5107 u84 84) u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u76 Z2284 76),Z5498,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u126 Z3205 126),(R Z6410 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4419 u93 93),Z7788,(R u71 Z736 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5201 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2453 u107 107),(R (R Z5606 u38 38) u102 102),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3470,Z6924,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),Z3692,(R Z7178 u28 28),(R u76 (R u68 Z182 68) 76)⟩,⟨Z943,(R (R (R Z4941 u38 38) u90 90) u102 102),Z943,Z943⟩,⟨(R Z1843 u4 4),(R (R (R Z5331 u90 90) u93 93) u107 107),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2665,(R (R Z5742 u38 38) u102 102),Z2665,Z2665⟩⟩,⟨⟨(R u1 Z396 1),Z3874,Z7403,(R u1 Z396 1)⟩,⟨(R u7 Z1149 7),Z5031,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2126 121),(R Z5424 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2961 121),Z6082,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z646 u93 93),Z4221,Z7627,(R Z646 u93 93)⟩,⟨Z1390,(R (R Z5129 u84 84) u107 107),Z1390,Z1390⟩,⟨Z2326,(R Z5524 u93 93),Z2326,Z2326⟩,⟨Z3318,(R Z6550 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4523 u38 38) u102 102),(R Z7830 u116 116),(R Z779 u12 12)⟩,⟨Z1659,(R Z5225 u93 93),Z1659,Z1659⟩,⟨Z2485,Z5632,Z2485,Z2485⟩,⟨Z3519,Z6950,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z270 u38 38),Z3733,(R Z7253 u28 28),(R Z270 u38 38)⟩,⟨Z1025,Z4960,Z1025,Z1025⟩,⟨(R u117 Z1914 117),(R Z5353 u90 90),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2764 117),Z5769,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z459,(R Z4060 u90 90),Z7470,Z459⟩,⟨(R Z1205 u56 56),(R (R Z5064 u84 84) u107 107),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2188,Z5446,Z2188,Z2188⟩,⟨(R u57 Z3029 57),(R Z6162 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z679,(R Z4284 u90 90),Z7715,Z679⟩,⟨(R u126 Z1542 126),(R Z5151 u84 84),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 Z2364 62),(R Z5546 u93 93),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3376,Z6674,Z3376,Z3376⟩⟩,⟨⟨(R u76 Z801 76),Z4587,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1720,Z5251,Z1720,Z1720⟩,⟨(R u121 Z2535 121),(R Z5663 u107 107),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3551,(R Z6995 u28 28),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3613,Z7060,(R u65 Z28 65)⟩,⟨Z859,Z4732,Z859,Z859⟩,⟨Z1765,(R Z5284 u107 107),Z1765,Z1765⟩,⟨Z2585,Z5697,Z2585,Z2585⟩⟩,⟨⟨(R u71 Z322 71),Z3784,Z7309,(R u71 Z322 71)⟩,⟨(R Z1098 u30 30),Z4990,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2021 71),(R Z5377 u90 90),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u117 Z2862 117),(R Z5809 u107 107),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4131 u84 84),(R (R Z7529 u28 28) u116 116),(R u76 Z520 76)⟩,⟨(R u121 Z1276 121),(R Z5092 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2254,(R Z5479 u107 107),Z2254,Z2254⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6342 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z705,(R Z4371 u93 93),(R (R Z7764 u28 28) u116 116),Z705⟩,⟨Z1589,(R Z5181 u84 84),Z1589,Z1589⟩,⟨Z2429,(R (R Z5587 u38 38) u102 102),Z2429,Z2429⟩,⟨Z3441,Z6897,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3647,(R Z7128 u28 28),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z913 u84 84),(R Z4921 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1819,(R Z5317 u90 90),Z1819,Z1819⟩,⟨Z2635,(R (R (R Z5724 u38 38) u102 102) u107 107),Z2635,Z2635⟩⟩,⟨⟨(R u71 Z362 71),Z3840,(R Z7356 u28 28),(R u71 Z362 71)⟩,⟨(R Z1127 u118 118),(R Z5012 u107 107),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u120 Z2076 120),(R Z5401 u90 90),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 Z2944 57),Z5846,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u76 (R u68 Z590 68) 76),(R Z4172 u84 84),(R Z7594 u28 28),(R u76 (R u68 Z590 68) 76)⟩,⟨Z1372,(R (R Z5114 u84 84) u93 93),Z1372,Z1372⟩,⟨(R u76 Z2288 76),(R Z5509 u93 93),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3211,Z6434,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z745 71),(R Z4435 u107 107),(R Z7796 u116 116),(R u71 Z745 71)⟩,⟨Z1634,(R Z5207 u90 90),Z1634,Z1634⟩,⟨Z2459,Z5610,Z2459,Z2459⟩,⟨Z3477,Z6928,Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3708,Z7211,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z967 u67 67) u84 84),(R Z4945 u90 90),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1849,(R (R Z5335 u90 90) u93 93),Z1849,Z1849⟩,⟨Z2674,(R Z5753 u107 107),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z421 65),Z3878,(R Z7413 u28 28),(R u65 Z421 65)⟩,⟨(R u71 Z1165 71),Z5041,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2145,Z5431,Z2145,Z2145⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6102,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z651 u93 93),Z4247,(R Z7633 u28 28),(R Z651 u93 93)⟩,⟨(R u76 Z1426 76),(R Z5137 u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2336,(R (R (R Z5532 u38 38) u93 93) u102 102),Z2336,Z2336⟩,⟨Z3324,(R Z6566 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z785 76),(R (R Z4532 u38 38) u102 102),(R Z7846 u116 116),(R u76 Z785 76)⟩,⟨(R u1 Z1674 1),(R Z5233 u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2498,Z5638,Z2498,Z2498⟩,⟨Z3525,Z6965,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z294,Z3741,Z7262,Z294⟩,⟨Z1050,(R Z4967 u93 93),Z1050,Z1050⟩,⟨(R u7 Z1984 7),(R Z5357 u90 90),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z5777,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z464 u12 12),Z4071,(R Z7486 u116 116),(R Z464 u12 12)⟩,⟨(R u120 Z1212 120),(R Z5068 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2196,(R (R (R Z5455 u38 38) u102 102) u107 107),Z2196,Z2196⟩,⟨(R u57 Z3033 57),Z6182,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z685,(R Z4307 u90 90),(R Z7734 u28 28),Z685⟩,⟨Z1554,(R (R Z5157 u84 84) u107 107),Z1554,Z1554⟩,⟨(R u126 Z2384 126),(R (R Z5553 u93 93) u107 107),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3384,(R Z6694 u116 116),Z3384,Z3384⟩⟩,⟨⟨Z808,(R Z4619 u107 107),Z808,Z808⟩,⟨(R Z1735 u38 38),(R (R Z5260 u38 38) u102 102),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5670,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3568,(R Z7007 u116 116),Z3568,Z3568⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38564 ok38564)
