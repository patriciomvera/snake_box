import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s17294 : Store4 := (node (node (node (node (node (node (lf 1161964990027153412) (lf 999889286357303332) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 105564995960976) (lf 14832803997) (lf 3162443)) (node (node (lf 11879456905) (lf 7674566187574735667212) (lf 11879456905) (lf 11879456905)) (lf 175926223028272) (lf 61029942616135) (lf 7822239228152575868956)) (node (node (lf 8117414157133615939732) (lf 882806693175001126) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 13893214411) (lf 17114718383) (lf 123158993305676)) (node (lf 100617059360931) (lf 1745107) (lf 1810621) (lf 126457528238156))) (node (node (node (lf 13221568645) (lf 104465953783870) (lf 13221568645) (lf 13221568645)) (lf 101717107859607) (lf 17114587355) (lf 3342687)) (node (node (lf 14161240211) (lf 828750302298767380) (lf 14161240211) (lf 14161240211)) (lf 9445602264933595545760) (lf 135805726941351) (lf 8265096193911231774748)) (node (node (lf 12819095707) (lf 936856486981271620) (lf 12819095707) (lf 12819095707)) (lf 100344237589254090412032012) (lf 2023635) (lf 139652607492186)) (node (lf 11745452195) (lf 14295802005) (lf 17249018081) (lf 139654620758136))) (node (node (node (lf 9887652997286160605188) (lf 1044943974328762438) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 136352328261814) (lf 15101206689) (lf 3408249)) (node (node (lf 2214780949) (lf 6051252716781923729434) (lf 2214780949) (lf 2214780949)) (lf 5704884293) (lf 8121032805) (lf 116559775957036)) (node (lf 123708011454623) (lf 8707854107422429315212) (lf 8523800679) (lf 105565330604086)) (node (lf 6936768500368374268044) (lf 2040033) (lf 3211535) (lf 720657313366802452))) (node (node (node (lf 1433759) (lf 7231790286609372577804) (lf 1433759) (lf 1433759)) (lf 8523358271) (lf 107598678076773038304280644) (lf 3408255)) (node (node (lf 18143888236557) (lf 936849888300892192) (lf 18143888236557) (lf 18143888236557)) (lf 1630279) (lf 130857051963562) (lf 119858981978166)) (node (lf 12013854883) (lf 14966972619) (lf 206716307161204) (lf 116561118134336)) (node (lf 16040468655) (lf 6241869901) (lf 3424567) (lf 936833394015862810)))) (node (node (node (node (lf 1335443) (lf 891803994811842598) (lf 1335443) (lf 1335443)) (lf 12282388643) (lf 53332690034767) (lf 3490125)) (node (node (lf 14027202705) (lf 828755799320117260) (lf 14027202705) (lf 14027202705)) (lf 106115691389105) (lf 131407277777123) (lf 7822284264148849655836)) (node (node (lf 2214846487) (lf 999900283486847014) (lf 2214846487) (lf 2214846487)) (lf 14698537163) (lf 974965) (lf 139651667968076)) (node (lf 126455515504802) (lf 1794259) (lf 1720444884563640414) (lf 123159530176596))) (node (node (node (lf 11074183301) (lf 114361558433872) (lf 11074183301) (lf 11074183301)) (lf 100617327796375) (lf 17114587343) (lf 3490145)) (node (node (lf 5704491029) (lf 828753600833699860) (lf 5704491029) (lf 5704491029)) (lf 4765294659) (lf 9076870068535266394278) (lf 119857237147676)) (node (lf 14966841503) (lf 121510062301387) (lf 1728691) (lf 136354475212896)) (node (lf 26941055131661) (lf 1728663) (lf 3195139) (lf 104465953628222))) (node (node (node (lf 112710479126669) (lf 999913475613114448) (lf 112710479126669) (lf 112710479126669)) (lf 4228210715) (lf 6913040483) (lf 3506553)) (node (node (lf 6107144219) (lf 7674566195271317061658) (lf 6107144219) (lf 6107144219)) (lf 117111747289283) (lf 136904835916005) (lf 7084369473998944649260)) (node (lf 123708011454609) (lf 6376005711) (lf 16712130791) (lf 9371864823832450269238)) (node (lf 8707709974640019669132) (lf 12765570287955625001034) (lf 3326223) (lf 101165002981396))) (node (node (node (lf 1187857) (lf 8191020978444014092300) (lf 1187857) (lf 1187857)) (lf 140200686117047) (lf 128108474425541) (lf 100066027552796)) (node (node (lf 10478164982626875817996) (lf 828759099465662500) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 126457663250626) (lf 7315497005) (lf 1490998)) (node (lf 1351717) (lf 1712209) (lf 17249018041) (lf 123158187999296)) (node (lf 12819226791) (lf 6510321693) (lf 3440955) (lf 792721504474628128)))) (node (node (node (node (lf 1409392645) (lf 1071947979906990118) (lf 1409392645) (lf 1409392645)) (lf 34638307581975) (lf 15101321435) (lf 3424597)) (node (node (lf 10134659219) (lf 909828289194442764) (lf 10134659219) (lf 10134659219)) (lf 106115557171377) (lf 131407277777095) (lf 8486367050803601473564)) (node (node (lf 4228112407) (lf 828759099868315690) (lf 4228112407) (lf 4228112407)) (lf 44535388921925) (lf 811091) (lf 126458065109076)) (node (lf 3288653861) (lf 14698569875) (lf 140204310388959) (lf 126458467762266))) (node (node (node (lf 9664798852) (lf 1044939576282251326) (lf 9664798852) (lf 9664798852)) (lf 9076653869361651925158) (lf 53332689952801) (lf 3424613)) (node (node (lf 116558702747794) (lf 882806691967041556) (lf 116558702747794) (lf 116558702747794)) (lf 13624713411) (lf 9076870067985174806694) (lf 9371954881531346681884)) (node (lf 4362346525) (lf 112713566560397) (lf 958549) (lf 139653278580836)) (node (lf 11068262641749675245580) (lf 2023623) (lf 3449251) (lf 720652915320291340))) (node (node (node (lf 112711552966797) (lf 5534689831825006821388) (lf 112711552966797) (lf 112711552966797)) (lf 172626681348122) (lf 15369789603) (lf 3391869)) (node (node (lf 120407194820755) (lf 828752502127362080) (lf 120407194820755) (lf 120407194820755)) (lf 117111747289221) (lf 16644907238) (lf 116559775957036)) (node (lf 1008911880453062800) (lf 6375989319) (lf 2089207) (lf 9371927874227233570870)) (node (lf 3288719399) (lf 999920078253867210) (lf 3490073) (lf 747680010642702358))) (node (node (node (lf 3288604689) (lf 6051225687487578062860) (lf 3288604689) (lf 3288604689)) (lf 140200551833759) (lf 128108474179749) (lf 119857237147676)) (node (node (lf 86322065875085) (lf 936849888569327652) (lf 86322065875085) (lf 86322065875085)) (lf 7047094341) (lf 15906676941) (lf 119859653066816)) (node (lf 94569074278532) (lf 123709085556881) (lf 208914994790492) (lf 136352327729216)) (node (lf 4362477615) (lf 15101305051) (lf 3408193) (lf 891800696276959264)))) (node (node (node (node (lf 4630814725) (lf 855780695350951984) (lf 4630814725) (lf 4630814725)) (lf 101717107957927) (lf 15101321375) (lf 3391835)) (node (node (lf 10403111059) (lf 828747003763834900) (lf 10403111059) (lf 10403111059)) (lf 141300197695665) (lf 128108608413863) (lf 8265060165114212745244)) (node (node (lf 10805829783) (lf 1044936280431722544) (lf 10805829783) (lf 10805829783)) (lf 59928820162629) (lf 2007267) (lf 123159932829786)) (node (lf 162734700625958) (lf 12544308438262509764628) (lf 1148553160883421374) (lf 139653010145376))) (node (node (node (lf 1179785) (lf 936856483760046148) (lf 1179785) (lf 1179785)) (lf 9076653868811560468630) (lf 15101321425) (lf 3482023)) (node (node (lf 1252030385236402194) (lf 8560172037099036901396) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 15235342531) (lf 7047274597) (lf 136349911810076)) (node (lf 6510092321) (lf 8707854109071898132676) (lf 2023543) (lf 139654620758136)) (node (lf 95119232770189) (lf 14161600663) (lf 3195149) (lf 792710509358350348))) (node (node (node (lf 1216014783430770704) (lf 6272559594774731063308) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 105565801250972) (lf 1859779) (lf 3506557)) (node (node (lf 119857237680274) (lf 8560036935707285307424) (lf 119857237680274) (lf 119857237680274)) (lf 954875284410613892) (lf 130857723248842) (lf 139649520484396)) (node (lf 11476967587) (lf 14027448519) (lf 2023607) (lf 9371981917422762115126)) (node (lf 7449600047) (lf 999919527894007962) (lf 3457321) (lf 1044917586049695766))) (node (node (node (lf 10805715085) (lf 8559982881516640485388) (lf 10805715085) (lf 10805715085)) (lf 1144019871287591070) (lf 9003056068993060733092) (lf 1277980)) (node (node (lf 103914386137229) (lf 8560226089090658467876) (lf 103914386137229) (lf 103914386137229)) (lf 1663051) (lf 17114718439) (lf 136352327729216)) (node (lf 1026915284114751620) (lf 123159329751184) (lf 2105533) (lf 123158993305676)) (node (lf 106114751766673) (lf 15101305045) (lf 3211591) (lf 765702105733611556))))) (node (node (node (node (node (lf 1204357) (lf 1044925282631090212) (lf 1204357) (lf 1204357)) (lf 105564995944592) (lf 14832738461) (lf 3195211)) (node (node (lf 14026940553) (lf 8560009903114404757516) (lf 14026940553) (lf 14026940553)) (lf 175926223028256) (lf 61029942616103) (lf 8043600157037493141532)) (node (node (lf 8117414157133615939724) (lf 891813892429758502) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 120410282221763) (lf 140203773452495) (lf 125358016593996)) (node (lf 127005875298467) (lf 14698586323) (lf 1153055660864929980) (lf 139651667968076))) (node (node (node (lf 10000375941) (lf 107764488667204) (lf 10000375941) (lf 10000375941)) (lf 135802102669479) (lf 14967070879) (lf 3375457)) (node (node (lf 7748434236364146507923) (lf 7010483405318030360596) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 9445602264933595480224) (lf 131407143297191) (lf 116558702215196)) (node (node (lf 14966579355) (lf 936857586492899398) (lf 14966579355) (lf 14966579355)) (lf 100344827939107644646129676) (lf 2023603) (lf 125359358771296)) (node (lf 95669055742114) (lf 9003002017000365523092) (lf 17249018049) (lf 1103463281961631756))) (node (node (node (lf 9887797112474236461060) (lf 1071965572093034566) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 16644513974) (lf 141302345375905) (lf 3424633)) (node (node (lf 18790744086) (lf 828750302701420570) (lf 18790744086) (lf 18790744086)) (lf 6778626117) (lf 8121032805) (lf 123156845821996)) (node (lf 106113677893777) (lf 8707854109071898083468) (lf 8523800631) (lf 9150449851752004452406)) (node (lf 8707709976289488486564) (lf 16644833492) (lf 3244303) (lf 738671711876317204))) (node (node (node (lf 1695903) (lf 7305577262904345001996) (lf 1695903) (lf 1695903)) (lf 69823350956087) (lf 107598678076773038304280612) (lf 3441023)) (node (node (lf 15944730714125) (lf 8560226086891635212320) (lf 15944730714125) (lf 15944730714125)) (lf 1468229558850871362) (lf 1941613) (lf 123157516910646)) (node (lf 15235080355) (lf 16040714443) (lf 206716307144808) (lf 9371900858127027437632)) (node (lf 11745452199) (lf 6241869853) (lf 3522871) (lf 1044919785072951322)))) (node (node (node (node (lf 1597587) (lf 936839991085629478) (lf 1597587) (lf 1597587)) (lf 12282388627) (lf 69825498701915) (lf 3342673)) (node (node (lf 1204243) (lf 828759097855049740) (lf 1204243) (lf 1204243)) (lf 106115691389089) (lf 128108608643271) (lf 8043645193033766928412)) (node (node (lf 4228128799) (lf 1044936279760633894) (lf 4228128799) (lf 4228128799)) (lf 14698504387) (lf 974947) (lf 119860995244116)) (node (lf 126456052375714) (lf 1728707) (lf 1720444884563640382) (lf 126458065109076))) (node (node (node (lf 13221666949) (lf 122058139828318) (lf 13221666949) (lf 13221666949)) (lf 105015642742935) (lf 17114587295) (lf 3514795)) (node (node (lf 117108525670547) (lf 7674593213570546450452) (lf 117108525670547) (lf 117108525670547)) (lf 5033730115) (lf 8781695141208057757862) (lf 8486511165991677591580)) (node (lf 8191210140627843104918) (lf 130306155323595) (lf 1108019663920054450) (lf 139653010145376)) (node (lf 24741897609229) (lf 1827015) (lf 3252619) (lf 134705745166440))) (node (node (node (lf 112711552868493) (lf 1044949471886901328) (lf 112711552868493) (lf 112711552868493)) (lf 172627486720042) (lf 15504023779) (lf 3539321)) (node (node (lf 6107160603) (lf 8560009910810986151962) (lf 6107160603) (lf 6107160603)) (lf 125907840311491) (lf 136355080093924) (lf 9371765739143089799212)) (node (lf 1008894837821505680) (lf 7449747535) (lf 2040055) (lf 116560447045686)) (node (lf 8707709976289488437388) (lf 12765570287955625000986) (lf 3211543) (lf 855765302188163092))) (node (node (node (lf 2214731789) (lf 8559955859918876213260) (lf 2214731789) (lf 2214731789)) (lf 140200686117039) (lf 128108474425509) (lf 105563585773596)) (node (node (lf 88521223397517) (lf 7674638258362913259556) (lf 88521223397517) (lf 88521223397517)) (lf 5436399685) (lf 1941733) (lf 139650191573046)) (node (lf 6778363941) (lf 6510223437) (lf 16712016057) (lf 9371954901322555981888)) (node (lf 16040452263) (lf 6241820749) (lf 3506491) (lf 101165808287776)))) (node (node (node (node (lf 2483134469) (lf 792727002032767018) (lf 2483134469) (lf 2483134469)) (lf 11437512784544503578662) (lf 140202833862875) (lf 3490133)) (node (node (lf 10403094675) (lf 936849886958714892) (lf 10403094675) (lf 10403094675)) (lf 106115557171361) (lf 131407277777063) (lf 105563585773596)) (node (node (lf 6375596055) (lf 882806693846089776) (lf 6375596055) (lf 6375596055)) (lf 44535388921869) (lf 679987) (lf 1736788)) (node (lf 7046750245) (lf 1744981) (lf 1153061708850118878) (lf 139652607492186))) (node (node (node (lf 9664798852) (lf 1071961174046523454) (lf 9664798852) (lf 9664798852)) (lf 9076653869361651925142) (lf 1585320401457348688) (lf 3457381)) (node (node (lf 116558232961156) (lf 891813891221798932) (lf 116558232961156) (lf 116558232961156)) (lf 14161584323) (lf 1908841) (lf 125354795368476)) (node (lf 6509830173) (lf 121510062301381) (lf 2040053) (lf 1884262)) (node (lf 97318390292645) (lf 1630359) (lf 3514795) (lf 738667313829806092))) (node (node (node (lf 774704907479523460) (lf 5903624713299868942348) (lf 774704907479523460) (lf 774704907479523460)) (lf 12953559213) (lf 1892579) (lf 3416479)) (node (node (lf 86871888846994) (lf 8560027928508030550048) (lf 86871888846994) (lf 86871888846994)) (lf 125907840311429) (lf 16644907236) (lf 123156845821996)) (node (lf 2617548835) (lf 7449731143) (lf 17114783927) (lf 123157516910646)) (node (lf 4228259887) (lf 999920078253867162) (lf 3522841) (lf 792716006916489238))) (node (node (node (lf 5436088337) (lf 828747003226963980) (lf 5436088337) (lf 5436088337)) (lf 864796144030826654) (lf 130307497435301) (lf 123155772080156)) (node (node (lf 88521223348365) (lf 1044936279626416164) (lf 88521223348365) (lf 88521223348365)) (lf 1477237857751449668) (lf 15906676909) (lf 123158187999296)) (node (lf 125355869642914) (lf 123159329751244) (lf 2105589) (lf 8265096220299510841420)) (node (lf 4362477613) (lf 14832853205) (lf 3440961) (lf 936836692550746144)))) (node (node (node (node (lf 9463472261) (lf 936845488643768368) (lf 9463472261) (lf 9463472261)) (lf 101717107957911) (lf 140202833862863) (lf 3440987)) (node (node (lf 12013723795) (lf 7010456383720266088468) (lf 12013723795) (lf 12013723795)) (lf 141300197695649) (lf 131407143526599) (lf 9150503880653881835548)) (node (node (lf 12819112095) (lf 8560226095687728234544) (lf 12819112095) (lf 12819112095)) (lf 44535388872717) (lf 2007251) (lf 125358956118106)) (node (lf 1400875) (lf 14295916741) (lf 17249067257) (lf 126459138850916))) (node (node (node (lf 9664798852) (lf 999906878543347780) (lf 9664798852) (lf 9664798852)) (lf 136902151184567) (lf 123710025113761) (lf 3391859)) (node (node (lf 12282159251) (lf 828753600967917590) (lf 12282159251) (lf 12282159251)) (lf 14161633475) (lf 8121032807) (lf 139648446742556)) (node (lf 53330676293649) (lf 8117504253868195217548) (lf 8523817079) (lf 7527136373262611120182)) (node (lf 103915460059277) (lf 1108007568218308758) (lf 3244301) (lf 101164466110476))) (node (node (node (lf 1302673) (lf 6493920523659648335884) (lf 1302673) (lf 1302673)) (lf 1564735) (lf 1859747) (lf 3539325)) (node (node (lf 119857371898002) (lf 8560081971703559094304) (lf 119857371898002) (lf 119857371898002)) (lf 1026932878448541828) (lf 130857723248810) (lf 105565330604086)) (node (lf 12013838499) (lf 14966989007) (lf 2039929) (lf 8043699256020504772672)) (node (lf 11879702699) (lf 1810525) (lf 3391789) (lf 720660611901685786))) (node (node (node (lf 11879456909) (lf 6051252709085342334988) (lf 11879456909) (lf 11879456909)) (lf 1144019320927797406) (lf 9003074083391570215076) (lf 136349911810076)) (node (node (lf 121506572181645) (lf 828759099599880230) (lf 121506572181645) (lf 121506572181645)) (lf 1486230763086635074) (lf 16040911055) (lf 139650862661696)) (node (lf 125355869642884) (lf 123159329734800) (lf 2007229) (lf 9150593979034708475980)) (node (lf 864788446912544912) (lf 15101305037) (lf 3227975) (lf 792723703497883684))))) (node (node (node (node (node (lf 1335429) (lf 792724803009511462) (lf 1335429) (lf 1335429)) (lf 1466419) (lf 8265136760400524181660) (lf 3391821)) (node (node (lf 11879587985) (lf 828752500785184780) (lf 11879587985) (lf 11879587985)) (lf 175926222913568) (lf 57731273252903) (lf 100066027552796)) (node (node (lf 8117414155484147122316) (lf 909828290939273254) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 13758980291) (lf 140203773452463) (lf 1671244)) (node (lf 127005875364007) (lf 14295916739) (lf 2089087) (lf 8265123246295321624660))) (node (node (node (lf 11074117765) (lf 108864000294982) (lf 11074117765) (lf 11074117765)) (lf 105015642841255) (lf 140202699612367) (lf 3408225)) (node (node (lf 1220629) (lf 7674566191972782178324) (lf 1220629) (lf 1220629)) (lf 9445602263833815416992) (lf 135805189808295) (lf 9371900838335818137628)) (node (node (lf 12819095703) (lf 1044943977549987910) (lf 12819095703) (lf 12819095703)) (lf 100344827939109294114897932) (lf 1859795) (lf 126458870415456)) (node (lf 1417261) (lf 1827027) (lf 17248821441) (lf 134702523645972))) (node (node (node (lf 9887797121270329483268) (lf 936859782294929482) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 136352328261814) (lf 9445746397716005126304) (lf 3449251)) (node (node (lf 18790744084) (lf 7010483408616565243930) (lf 18790744084) (lf 18790744084)) (lf 6778691653) (lf 860261) (lf 1409068)) (node (lf 123705863938193) (lf 5436465227) (lf 7986798647) (lf 8043699250522946633782)) (node (lf 8707655931444491223180) (lf 1794139) (lf 3260687) (lf 747678911131074580))) (node (node (node (lf 1695919) (lf 7453151215494289850380) (lf 1695919) (lf 1695919)) (lf 8523341879) (lf 107598678058756990325784612) (lf 3506559)) (node (node (lf 18143888187405) (lf 828753601907441700) (lf 18143888187405) (lf 18143888187405)) (lf 13893165251) (lf 7315693645) (lf 125356540198966)) (node (lf 12013887651) (lf 16040714439) (lf 16712130793) (lf 9371927879724791709760)) (node (lf 12819226795) (lf 6510321749) (lf 3359035) (lf 738678308946083872)))) (node (node (node (node (lf 1597603) (lf 999890385868931110) (lf 1597603) (lf 1597603)) (lf 100067571941522) (lf 12913153249393756454942) (lf 3375445)) (node (node (lf 1543675923) (lf 855785093665898508) (lf 1543675923) (lf 1543675923)) (lf 141300197744825) (lf 128108608643239) (lf 8265006121918684200988)) (node (node (lf 6375612447) (lf 1071957877524906022) (lf 6375612447) (lf 6375612447)) (lf 981897982156300482) (lf 974931) (lf 123159530176596)) (node (lf 126456052433063) (lf 1728659) (lf 1720444884563509310) (lf 139652204838996))) (node (node (node (lf 13221798021) (lf 127555697967208) (lf 13221798021) (lf 13221798021)) (lf 135802505322647) (lf 1843297) (lf 3539297)) (node (node (lf 117108525670533) (lf 828759098391920660) (lf 117108525670533) (lf 117108525670533)) (lf 5033746499) (lf 9076843046387410583718) (lf 123155772080156)) (node (lf 1318945) (lf 114912724082829) (lf 991349) (lf 1867876)) (node (lf 26941055082509) (lf 2023647) (lf 3318163) (lf 666609719791747084))) (node (node (node (lf 95118293049477) (lf 1044957168468295774) (lf 95118293049477) (lf 95118293049477)) (lf 172627486720026) (lf 1876195) (lf 3187075)) (node (node (lf 120407194837147) (lf 6125057710773940551712) (lf 120407194837147) (lf 120407194837147)) (lf 125908377182403) (lf 136355080093924) (lf 9371810775139363586092)) (node (lf 1008911880453079196) (lf 5302214727) (lf 16712130743) (lf 9371900852629469298742)) (node (lf 1433647) (lf 12765561280206010400794) (lf 3227927) (lf 936830095480979476))) (node (node (node (lf 3288473613) (lf 8781316788803793485836) (lf 3288473613) (lf 3288473613)) (lf 140200686117023) (lf 125909316706469) (lf 112160655638556)) (node (node (lf 103914654638235) (lf 882806693040783396) (lf 103914654638235) (lf 103914654638235)) (lf 7047012421) (lf 1941709) (lf 112163071557696)) (node (lf 125905692565667) (lf 12396644407632502292496) (lf 9445854497302812360888) (lf 126456722931776)) (node (lf 16040583343) (lf 6241820701) (lf 3522875) (lf 855771899257929760)))) (node (node (node (node (lf 4630618117) (lf 101166479376426) (lf 4630618117) (lf 4630618117)) (lf 11437512784544503578646) (lf 123710025195679) (lf 3539285)) (node (node (lf 12013707411) (lf 8560226075896518934540) (lf 12013707411) (lf 12013707411)) (lf 106115557105825) (lf 135805324288199) (lf 9371810766343270563868)) (node (node (lf 6375858207) (lf 891813893100847152) (lf 6375858207) (lf 6375858207)) (lf 59928551710789) (lf 13651122103079349665842) (lf 136353669906516)) (node (lf 7046832167) (lf 12544308438262509879364) (lf 1153061708850118846) (lf 126458870415456))) (node (node (node (lf 9664798852) (lf 891820487486259268) (lf 9664798852) (lf 9664798852)) (lf 9076626847213796245654) (lf 1585320401457348640) (lf 3506533)) (node (node (lf 954848892909928580) (lf 936849887495585812) (lf 954848892909928580) (lf 954848892909928580)) (lf 15235326147) (lf 66527500755045) (lf 9371972895929856196636)) (node (lf 53330676293661) (lf 114912724033677) (lf 2007269) (lf 2031736)) (node (lf 97318390292621) (lf 2023575) (lf 3547567) (lf 747674513084563468))) (node (node (node (lf 918820095555379332) (lf 6051198665889813790732) (lf 918820095555379332) (lf 918820095555379332)) (lf 12953559197) (lf 15504007363) (lf 3441021)) (node (node (lf 981871590655615122) (lf 6494001599448057430048) (lf 981871590655615122) (lf 981871590655615122)) (lf 125908377182341) (lf 16040878283) (lf 125355869110316)) (node (lf 2885984291) (lf 7449862223) (lf 2023655) (lf 9371954895824997842998)) (node (lf 7449485359) (lf 999920078253801626) (lf 3391773) (lf 101165137199126))) (node (node (node (lf 5436219409) (lf 7010456379322219577356) (lf 5436219409) (lf 5436219409)) (lf 1144019871287656622) (lf 9003074085041039229124) (lf 125354795368476)) (node (node (lf 103914654638221) (lf 8560172045895129923620) (lf 103914654638221) (lf 103914654638221)) (lf 180325276237892) (lf 15906480301) (lf 125357211287616)) (node (lf 1026915284114751620) (lf 114912791199888) (lf 2105581) (lf 116561923440716)) (node (lf 11215908654132681342992) (lf 14832853197) (lf 3522881) (lf 1044923083607834656)))) (node (node (node (node (lf 10000343173) (lf 1044931879700856880) (lf 10000343173) (lf 10000343173)) (lf 105015777091751) (lf 140202833862815) (lf 3490139)) (node (node (lf 14161207443) (lf 7674539170375017906196) (lf 14161207443) (lf 14161207443)) (lf 141300197630113) (lf 131407143526567) (lf 9371864809538799108124)) (node (node (lf 14966595743) (lf 891820490707484740) (lf 14966595743) (lf 14966595743)) (lf 59928820162573) (lf 2007219) (lf 1785946)) (node (lf 11745468587) (lf 117112149942421) (lf 17249067233) (lf 136354743648356))) (node (node (node (lf 1155085) (lf 1044942874817134660) (lf 1155085) (lf 1155085)) (lf 12886417590) (lf 15101304993) (lf 3252619)) (node (node (lf 12282224791) (lf 855785094336987158) (lf 12282224791) (lf 12282224791)) (lf 8338874188302428700867) (lf 8121032807) (lf 100067101294636)) (node (lf 106113677910173) (lf 8707800064226900869260) (lf 8121147495) (lf 7822284278442500816950)) (node (lf 130304007577765) (lf 1843413) (lf 3326221) (lf 1044912088491556876))) (node (node (node (lf 1433745) (lf 828743704692031500) (lf 1433745) (lf 1433745)) (lf 4362592311) (lf 1876069) (lf 3359103)) (node (node (lf 1286173) (lf 855785095008075808) (lf 1286173) (lf 1286173)) (lf 1026937276495052932) (lf 130857723052202) (lf 112162400469046)) (node (lf 15235063971) (lf 16040730831) (lf 1693419988264583272) (lf 9371864829330008408128)) (node (lf 11879702695) (lf 6510321755) (lf 3309873) (lf 101165405634586))) (node (node (node (lf 14026940557) (lf 828750301761896460) (lf 14026940557) (lf 14026940557)) (lf 1581121) (lf 9003074085041038983332) (lf 139648446742556)) (node (node (lf 6936696433977169445004) (lf 7674638259462424887334) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1486237360290619458) (lf 16040911023) (lf 116561923440716)) (node (lf 1368103) (lf 1728595) (lf 1941725) (lf 9371954907919625748556)) (node (lf 105564995961004) (lf 15101304989) (lf 3424585) (lf 101166076723236))))) (node (node (node (node (node (lf 1597573) (lf 101166210940966) (lf 1597573) (lf 1597573)) (lf 450611) (lf 1826911) (lf 3457357)) (node (node (lf 14027071633) (lf 828753600296828940) (lf 14027071633) (lf 14027071633)) (lf 106115691421881) (lf 61029808136231) (lf 7527136358968959959068)) (node (node (lf 8117414157133615890572) (lf 936849888703545382) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 14698520779) (lf 1144045712428351662) (lf 136353133035596)) (node (lf 100067236438178) (lf 14295916691) (lf 69826438225983) (lf 119860995244116))) (node (node (node (lf 13221601413) (lf 111063023550538) (lf 13221601413) (lf 13221601413)) (lf 105015642841239) (lf 140202699612319) (lf 3440993)) (node (node (lf 1946329093) (lf 828752501322055700) (lf 1946329093) (lf 1946329093)) (lf 1597507) (lf 9076870068535266394310) (lf 8265123215508996046876)) (node (node (lf 14966579351) (lf 999913478834339920) (lf 14966579351) (lf 14966579351)) (lf 114912724082885) (lf 1859763) (lf 1835104)) (node (lf 26941055131685) (lf 1728711) (lf 1157564758855778496) (lf 134702523793446))) (node (node (node (lf 95118293082253) (lf 1044946173352017994) (lf 95118293082253) (lf 95118293082253)) (lf 16644571321) (lf 1859683) (lf 3473785)) (node (node (lf 1269787) (lf 7453205266386399789082) (lf 1269787) (lf 1269787)) (lf 55531042086981) (lf 991337) (lf 139649520484396)) (node (lf 123708011454621) (lf 5436465223) (lf 17114800375) (lf 112162400469046)) (node (lf 8707709976289488486540) (lf 52232909840411) (lf 3293455) (lf 792714907404861460))) (node (node (node (lf 113261375897744) (lf 7674512144379207122956) (lf 113261375897744) (lf 113261375897744)) (lf 106115691372703) (lf 107598678076773038304034852) (lf 94568469331996)) (node (node (lf 10478164982626875818004) (lf 828755800930730020) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 15503777987) (lf 7315693613) (lf 126456051843126)) (node (lf 15235113123) (lf 16040845519) (lf 17249018089) (lf 8486511185782886891584)) (node (lf 16040452267) (lf 6510321741) (lf 3391803) (lf 747685508200841248)))) (node (node (node (node (lf 106663500726404) (lf 1044926382142717990) (lf 106663500726404) (lf 106663500726404)) (lf 1499191) (lf 12913288357382577569822) (lf 3391829)) (node (node (lf 1812127763) (lf 882806691430170636) (lf 1812127763) (lf 1812127763)) (lf 106115691323553) (lf 135805726957799) (lf 8412580074508629049372)) (node (node (lf 2080595991) (lf 8560226090190170095654) (lf 2080595991) (lf 2080595991)) (lf 1679437) (lf 974899) (lf 125358553464916)) (node (lf 1035927981531652258) (lf 14698569923) (lf 141304358953199) (lf 123159932829786))) (node (node (node (lf 7231862348606289805445) (lf 130854232850542) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7010591510958326464662) (lf 53332690051105) (lf 3391845)) (node (node (lf 85771907383428) (lf 855785094202769428) (lf 85771907383428) (lf 85771907383428)) (lf 13356277955) (lf 9076870068535266164902) (lf 9150593952646429409308)) (node (lf 4362346527) (lf 130305886871749) (lf 958565) (lf 136354743648356)) (node (lf 59926672416781) (lf 1826967) (lf 3350935) (lf 693631317556019212))) (node (node (node (lf 112710479093893) (lf 1071984263790706792) (lf 112710479093893) (lf 112710479093893)) (lf 172627486654490) (lf 15369789635) (lf 3219847)) (node (node (lf 120407060603027) (lf 6493992592248802672672) (lf 120407060603027) (lf 120407060603027)) (lf 125908377247941) (lf 15638249700) (lf 112161729380396)) (node (lf 1008911880453079184) (lf 6375989323) (lf 17114783975) (lf 119858981978166)) (node (lf 3288719403) (lf 122610245001371) (lf 3424537) (lf 1044916486538067988))) (node (node (node (lf 5435957261) (lf 5903651734897633214476) (lf 5435957261) (lf 5435957261)) (lf 140200551833775) (lf 130307766132933) (lf 116558702215196)) (node (node (lf 121506840682651) (lf 891813892295540772) (lf 121506840682651) (lf 121506840682651)) (lf 7047094343) (lf 1941677) (lf 116561118134336)) (node (lf 125905692565637) (lf 123709085573325) (lf 893021) (lf 9371981922920320254016)) (node (lf 1450033) (lf 6241755165) (lf 3350935) (lf 882793497022201888)))) (node (node (node (node (lf 4630683653) (lf 101166882029616) (lf 4630683653) (lf 4630683653)) (lf 105015777091763) (lf 17114603743) (lf 3359067)) (node (node (lf 14161191059) (lf 6051225691885624573972) (lf 14161191059) (lf 14161191059)) (lf 106115288670369) (lf 135805324288167) (lf 7822338307344378200092)) (node (node (lf 10805829787) (lf 936849889374634032) (lf 10805829787) (lf 10805829787)) (lf 59928551710733) (lf 2023669) (lf 139652204838996)) (node (lf 7046832165) (lf 12544308438262509879316) (lf 1153061708849987774) (lf 136354475212896))) (node (node (node (lf 1122436) (lf 909834885995774020) (lf 1122436) (lf 1122436)) (lf 9076653869361651826838) (lf 1585320401323032608) (lf 3285391)) (node (node (lf 116558702747780) (lf 999900282278887444) (lf 116558702747780) (lf 116558702747780)) (lf 13624729795) (lf 7047274597) (lf 126454307012636)) (node (lf 4362346513) (lf 130305886822541) (lf 2007253) (lf 2080894)) (node (lf 103915460059301) (lf 14967005383) (lf 3178765) (lf 765688911594078220))) (node (node (node (lf 918828891648401540) (lf 6124985642184786214924) (lf 918828891648401540) (lf 918828891648401540)) (lf 12684992669) (lf 15504007331) (lf 3473789)) (node (node (lf 119857371906203) (lf 828753601639006240) (lf 119857371906203) (lf 119857371906203)) (lf 1026937276964839618) (lf 16040681643) (lf 126455380754476)) (node (lf 11208532131) (lf 14027448523) (lf 16577781943) (lf 126456051843126)) (node (lf 7449468967) (lf 990912328639266970) (lf 3440925) (lf 936831194992607254))) (node (node (node (lf 9731940489) (lf 7674539165976971395084) (lf 9731940489) (lf 9731940489)) (lf 1144019871287656606) (lf 9003074085041039229092) (lf 126454307012636)) (node (node (lf 121506840682637) (lf 8560181053094384680996) (lf 121506840682637) (lf 121506840682637)) (lf 180326886932548) (lf 1957999) (lf 1572928)) (node (lf 125355399856260) (lf 1008921229322190992) (lf 2105565) (lf 119860458373196)) (node (lf 106114751783085) (lf 14832853149) (lf 3547567) (lf 747687707224096804)))) (node (node (node (node (lf 11074084997) (lf 1071953477465129008) (lf 11074084997) (lf 11074084997)) (lf 105015777091735) (lf 14967070927) (lf 3277151)) (node (node (lf 12013756563) (lf 6051252713483388846100) (lf 12013756563) (lf 12013756563)) (lf 9445602264933595545776) (lf 127008828350631) (lf 8043735265026314502172)) (node (node (lf 10671579287) (lf 909834889216999492) (lf 10671579287) (lf 10671579287)) (lf 100344827939109294114947140) (lf 2023651) (lf 136354072559706)) (node (lf 11611234467) (lf 14832804037) (lf 17249067201) (lf 136354877866086))) (node (node (node (lf 42334217805837) (lf 936857583271673926) (lf 42334217805837) (lf 42334217805837)) (lf 136352328261814) (lf 123709890896033) (lf 3375481)) (node (node (lf 100066162565266) (lf 936849887629803542) (lf 100066162565266) (lf 100066162565266)) (lf 1613893) (lf 860263) (lf 105564659515436)) (node (lf 123705863954589) (lf 8707854109071898132620) (lf 8121147447) (lf 8486367065097252634678)) (node (lf 130304007577741) (lf 2040021) (lf 3162383) (lf 693635715602530324))) (node (node (node (lf 1695889) (lf 7010429357724455305228) (lf 1695889) (lf 1695889)) (lf 4362592303) (lf 59930162520133) (lf 3383707)) (node (node (lf 18143888236565) (lf 882806692772347936) (lf 18143888236565) (lf 18143888236565)) (lf 1026937276964839556) (lf 129757540335786) (lf 116560447045686)) (node (lf 11476983971) (lf 13893198023) (lf 1693419988264583272) (lf 8265096213702441074752)) (node (lf 12819243183) (lf 6241869909) (lf 3359031) (lf 882790198487318554))) (node (node (node (lf 10805715081) (lf 7010483400919983849484) (lf 10805715081) (lf 10805715081)) (lf 35738356162593) (lf 1892455) (lf 7527091322972686172188)) (node (node (lf 8117288054694580748428) (lf 855785095410728998) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 120410416455883) (lf 17114718415) (lf 119860458373196)) (node (lf 6912663591) (lf 6107603027) (lf 1941693) (lf 125358016593996)) (node (lf 97318457409680) (lf 14832804045) (lf 3457353) (lf 936838891574001700))))))
set_option maxRecDepth 524288 in
private def p17294 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x28c62018051020d28be39a8a2d89861cb2515c1df04f528a621a86658c521992513c5a30b05289629d8560816f024c06940b1816e000c05841b783ce06da511c07d06ed0b7e15b82e885af0b5c00382de9443009c1988a1f85620b6250ec6130cad286e20583dd08691446307862f08c214441ca424f84c2093a509c3f50a76113418383d11426136250cc2cf0745285e2ac83ba942b15641194a1389ee101c2c44a11859e11ea507c30700dd283620883d29417113426c4a0987ea0c1c1e84a078c220e5a502c53b12dd280e05683a294031144227800e93ff143c4b749fd872e0e5405282bf020e0d0c0968369086d27ee1c483d293df0f7c4f749f9932a0a0a09fc145027e019a4fbc12d088927d64c8896e93e704d407449f18c8625ba4f7c37f079927b62a8859893d701e403349e9800605c2419c3f507ad207e0138054903300a40bb41d9906620640ec881e93cf114c26c483383aa074c41949e587fa041a00dc01b00a9278e20f89e187120f424efc11f0132034a4eec4f50681276e040803a80df0e241f8841107a1005603780150636011232cc4eb0cb1276606980d701420f424ebc05b03fd275604481fe88730d6c21c40ff88b603fa4e9c4010b050a7615982d8852b0a7414a858293a30d6417449cf87420b724e6c0810071272e04482009393049403342918522160a4e3c5510b3a105c2cb49c589da137a4e1c44d08e927062cf8594825304a413949af83be04a44d749bf8a0e114c26f49bd805a0b6232dc2b305b908b611682270a55196622684de8ca7114c2564651800600da327c00d02ed0a3614685828c9b0abc16c443988720de2322c27303da164a0e2c5510b2507060e2857f038118e627685828c6f13bc0e346338ae217d414142b3856a0acc29546318b3a154420b8592846f007401b422f845e148c11b408f811e02e2232c52f08c90e662988398872f14c41cb45638a5a158a1cac5310729119e297846688c314bc23044638a5e118a2fec6450bf9178632285e08b9f19142e7462b8c8a18c2302c6530ca1180632986048bb7194c2ed45d58ca617522dfc64d0b7d17de32686008beb17dc2fa45ed8bee17b22e9c5f70ba518a631586288c3b18ac30e46138c56184a304c62b0c11181e31c86068bff18e42ff46218c7218ca2f7c5ef0c41187e31b861e8003193c00045718cb615c232bc6590ae1194632885708cab195c2b845a98caa15c2000c5a90001256e299895a92af00a44ab443b810e10ea23bc53508ed11d629a847488fb14d423e44798a6a11e223dc53508f50e8e29b83a28adb14cc2b649bb8b3a160a4dcc4f10b0503fe22c800e81fb03fc2c080fc936f021c1bc49b587120f5a4d9c07b0401171609189ae80b301642e286370c3e10324a3c01f128d26c62e2805882f7006c0bd49af81120d6c03349ad810200c600280308077008401d49ab83c208024d4c08f021e16aa4d3c5f90c07193c301422b845609ea4d2c1dd00cd268e02f806503fd268602f82008b93172402c463b80b601840ff45bf8b7e016228ac6530c7614524cfc05b00c208024cec06506f117762ee8058933700940dc899982b205c22e0c5c100b1263e296898e932f098414045e78ca6179a305c085040116f630585ef0b79265632185f28b5f16bc305499383ba061a2afc55f132315c432086530ca1176631c85d88ac314b41bf83df0ac1263e29d855e8c33194c30c46438c8a190a307c6530c1d24e625a89388cbf081c132824c8cbb197c32e8978931b0d74033498b82ae05c24c4c01f006d179632f85e48c7b021c220814e8bf700740a845b98c9e16e22eec5bf0c9a16da2d7c0590b5e17222e1c5c300b1173631e85fa8b8f0d5c03345ad8c7a17322d5c0590b8616ac2e680b883eb01642e381f50b5a17724c3c1e9046905ee03b80308123024405f417382e600140bd498580b6017413d49838a76162c4c0c9310ab92596003800d02e100ce0108032926b02040ff42778a7624d213ac27700c209d22f1c06304f116d62da85e282c305840b1852a8b67095420189648ac30e5c30985610b6619224bfc3e9026610d24bec049068525ee29e84bb0ab9039e06480e692f314ec2c6496792ce17922d8c6430b6217cc140497782ba003a4bac5430b1925ce09c82828bbf197c2ef49718866183c329862492df14b42b0496d8bae1846322861092d7151c2ca45d18b6617420bac02902e925a630e862b0bd5185e32f861692cf197c31f496582860124081493d8a3224f24b1c2550b0525860f281a292bf13b41fa830706712576219837b8c861914313437386e6017c1bd495b8b3615b24acc00300160b620dbc159036e068a4abc095015d110e15b844292ab167c4a9c2530b05254602f80630295253e174849589161254295494d8ae218c4322865482bb056c0ae852a92970fec19f415180fe00d20a6c15100b6053221dc43b12930d6c1bc4947810200d24a2c1e10a0d110e1af830c887f110c21f858292830ac44a04943855e0ba2019c083006525061938357061924fe20182570b05146e28d893d84aa100c2c1493b82be068a49cc52d0abe118c320862f8ca618ba49bc3dd079524d62af89338b1624c631f892f8cbe1972496c52d098e158a495c52d0a7e15821c3c385070e003a494c20704ba092a0c7c15f03c6063a2aec52d0ab9) (q (ReplayFast.packedGroup 6 0x12c20acc16702b211da573c0c90ce9035608f809901a92b96264844b15c12a0e2648a8295c715ac3f54ae18a92129a56fc38d0a5522b604c83ba914f149405d80a28c4722b44548191114d185e30b862295bb02a42b04adb800e05da56cc1f90395289e2998a2695af01840a74ad586f6158a32ec65d12dd2b4e4fc892a95a30b4c567c16f08f52b3629685310e292b2e169834295931814320898e958f152c2954ac583b60802561c6410ab92b062aa84d0916f22d44508431116d2afe2a385968ee304d43b84abd8a7627d24c8c9910ac52a2e29d853f0dd51d2e1fe874a94870ec45214a338a8628ca509c4ed142529d625a8a74950b01c4545401380262a120dbc57f036d287e1fa8a1e94e314dc5384a9980f62a62021c01100851efe20187be8c0f13bc303422b824a08aa55ac59f1569282e2758a0a92d7166c4b5493b83c624ea55dc36703ce019a536c14714d92ae626483ab094d2ade0ab8186956b09a430e41dd83ba0632559c009000605da4e0c55113812ac60ab818a955f149c256428b889a13ac23b424585160912556c42113f52aae2ce859695531fd43ec80c10f9d006e03b801a954f0e0c1e940b7824602da073c3e301cd260622b800e8b1314ec4c08588954b12441b24aa380fe00e2550c4ed08b20c1426c4a9f8cce05ac33a4a9d8aaa129a54dc1dd03112a660da802700a52a5e272846094eb14f42248a750ab90c861f38320952b100c0834a8b81ca2a2a549c3ff07452a461ef837f07292a3e2c4893112dd16c62d88562947f28fc21b4a8d8a4214a411c4a8b835a0102544c0f50b0501ae1fa833e808703940358042950f11d429283a294f70ffc1c083a2907f209441182eb105120d653d8835107e0bc44204a7b94f620f4175884a94f70bbc53d4a85835a0112541c44b08e92a06323856285230a6414845af8b5e0db253fc5290a460eea53ec4f90b2929561ef8a5494f70bb441c494b889611da257c94b101d12ae257851f095529de53a856294330e041ff8a1892f314ec2c447db860e13623dfc4f500a20d0a3d8c26112f11ebe3d787c10f5a03843df47af8f5e1ec407187da8f5f039406f87ae92b7151c4ad4a378a9a08ec52f4a318a9615b24fbc4f30b051fce06087d48faf1fcc3eb80c10f9927261fa86389297064440e47e984ae28c23c8c7e7032a1fa23c5c3f70b051e1e22584ac8eeb027c04a81008eaf008401b436586ca0ba2115c1e904551ade19886a385620c3230ec5530b29043e0b08186811f043c04740eb80f203ac0294611856200ac00742ff87ea0bfc4f145eb85aa00a423d450f82720c564fc8562844f271c31881ed082e167429e853f0a1a14b435182270eae09c44e484ff00ce0c5435b83fd027e0ef4222878b06e21dd43c087870dad0c564e3863103da14f44e4853f0eae09c427f8067044e1e44351825b082e1674287850d0a5a032412685e90bd617b4308861d0ae20f3427182f913ee0ef43c5831512961e024fbc53d0a1a0fe41fd878b062a1e024e4c4f90c61252e1b8844513d6252a18ac31507291e1e16084e911351dde0a4837108891dd6033813f00fa1d2e12b810313ca024c06d4227938e096c20b850f07e227ec063824d0bd2179c31585f1082e18c429e853f044e29f453c4227938e0fc420b89fb0242096c2ce853904fa089c51b46a38c62271c12d84170b3a14f429f850f07b60ef435189fb018e09342f485e70c5617c453d8a77044f089c4fb8282844f14e41c484170c6201bc11386a989f229aa113c63106c6271c0f6853d0a72142c11389c906e21354295853509f21e04534879a8d4707b42ce86a907c20f7c1f187750e961e2c35182710a0604fc536837100cd1aa60f6859d0e9e1e443c382710a060fb41f580670d521ddc1b8813f14d929f6462875694f718c44e38a7704d229e627c876c94ef18c43abc4f90ead29d6320862f08c129ce2a7859294e30e04537c5590a5529a62728a6892a716944a94a6d87fa1112462c55304d22312535c38907a2080c1dd4a698586130423041b7889a19640db84d8943f0c1c1a0465588ee11d40168a1e8c0f11340ce84da864b1954303832494cf15dc2ba8301067d299605589e494c70f7420583c8838f095c27a8051038d29862a48a5f8b4615b2444c1ad1111297651f843494b7184c1ca4a5988060cfa44cc8a11132038442e4a57913e038442a42778a5a099413b4a5586fe0e5a529c1330189294609987c0918b167c2cb41c18402070243fc4890a5521d6225852a90bf217c43a42158a7e085242fc85f1146038c43f487590ea231210ac21512de16d62da864a940f102c1e5487781ca037c43b49a7940e16a244dca1d0729157e296855e90eb226c072887490bf037c070885e8ae7078c0af8188869b15cc0b2c16502ce14aa17ec15703110ab61a682ad05c6269c17e41fb810a0a5c0fd4a4f8242034a526c085023a019a525c1db03fd06ce0ed81b3149305640d1465d8cba18fa523c31306222182122c24502360f040a74a4586ca164a521c3ab0572164c24d82e8948300a40594a3f8c52195a0f2c1e500cd28f60f481869477027c06d4a39805a003a51bc27304ea07b420b8a358b3a164a16fc1f904a613d402581c68063019402f80310311080e1af82de80af06fc03d805683fb080c02e81fc9467099449589310b19) (ReplayFast.packedGroup 6 0x14162a785050b29263601582d8810f021c4c6496d87c60dfc054839712da039a526c1e114992e66136826b00cd2e5e09a83e908692e56205897495b3011c56c4b9389b624ec2584b918406274419c4b8f817608d25aecb5516b92e362948a149717113c166847487b70fdc1ed4a1d87be28723e9c0c10fa51286250852a971309540a389e487b70f6c1eb89e30246019a5c3c55709592e16228816d08ed2e0e02e8ad69703045c06d4b7f820e040c0498a40966315645984b63882227ea3f9c7eb0fe61f221c2c2cd070a0e8a56fc55515bd244608d8b63029d239e2bc81069113244444488e696fb09841264b7b87ca10da5bcc25d0dd529be5aa8a6e968b033c5a24a6f871229ba0edc1db03c2136a5bbc05d03450dde02d837696eb00b423a4b358a4e056c59a4099823e026405f4b738242036a4f4c00913d12dc6158800e959314b456442bb889a0aea5b7c1e903112db6130828296d70c2c50540cd819a0f4a5b4c55716cf2d54295474384c21d0a3b9c3e70ee52d365a687fc96cb08d404e852a96c7017402d827896c30bbc4124b5f874a0eb40ae4b5d8ab22b7a5aac20916a92d6e10d852a96b30ed41d4852a96af0e241ed4b4d969a205a15dc2bb09b52d56105800e96a707ac0c449338a7624ca547c53b151d2d4609c8b4f87ce2d3a3a1c2650e852d3e1b58436969b06444034b4b8ab20e34105852a968f101c2c44b2d80a22962506c5590a5208c24f5c02b01651cf6132873c93bb02f450b478386d61e0a4b8c54d12e1025604a80970a5526ae02f8063029d25c610582308b172d3440b4415880627721edc3f707a10aee277844d07b611dc0b68475005a137c15882bb06c6095c29a841507ee2d3c2c185a712e2162a3bccb2d0ef125c61fb844d0a6a152427e852b001e02543ba809f020a0f4c08e89ea8b170aec29a84ef04ae113426f83db08ea11dc016816d082a0fdc2c185a705622d3c1b1850700c2003c067854b0a56025458b441585620d8c12b830d0d6e100c0e381e10402021400787e90126040a1edc4ef13560aec27782570a6a11c420a8a830b4e160c1ed83f70802100c2c5474b817a04aa20cca4101f9105622684ef09be0d8c28382bb09de13dc12b853503c210541fb8b46882b13bc0e38257096614d420a841907b610042c5c7370e3a1c9c3898705081625c220cc5670b0510565a987348577113427784df135605b40b78b51057611d4158836314190aee277844d09be0d8c4d58b51169605bc0b6858b0a0e124415d830b07fa095c09f800f082a033c02381028577155c18682bb083204fc03380470e9510561fe8067019a10540078b4587220f4a20cc419017a0eea2c5c4ef04ae0ff42c58b4496a71cdc37b826113052d4602881c7060e0784100805b028a1d2a4d5c2570392070c02389aa969713bc12b83fd0b16113426f836302da05bc5a58475056228361868b4f14192d360ca880696972d2c1858b4d169f0e440074b4d861628361fe800f019e28325a5c363089a14d4186800b05760834295848f09a12d261b58704968f160c2b385a6968b13f42684a9d89de0ff44a9432b8656160a4c0c555095112d625a87328f27091c11745bd8a761e4a1b6c5bd06d911562aa852b08aa260232ec53b0cb92a062938a9c8c4318845404b438852164a027c04f15292d061f28712945328a42c64b3f8e260b145484b3d80fe041a59dc1e712d52afe2cd896b06ce2afa59cc005001202ca575c2c715222bac23340238202040c01180b2966f07ac0874b3588ea00b40b84933926625ba55cc44b15710dde031837696670e2c57d4abd8a5a2af2598c38b0a5525c6160836b12e22a42597c02702091dce1b587728ef31de43c44b2d87ce0f9437e477987d61de2595c369080e10ca594c1eb030d2c9e203859692bb25744b74b25800a003416c46998a6a1a62503c37f140d2b2e20184f1009e2b2a591ca910e392c860f98280963f0f941cc4b1d810e25f2560cac10a552c6e25e8732932314b44c84b1987022bea58bc101020a01e40a74b1586822c4e03e8378962315d42ca4b0f82860a8a1e6c0c707992c3630285f1050918262cd860893eb0ffc02782d106851c664fa867307c61c624fac3dd07d219c23bdc52d13e91abe1b584328d371dec34d83e70d5d1dee1f783e90ef51e161f383e90d0d1df63c2877d07de1ac23c2c3e707d21a72350c6a10e020fbc33946a187ce0fa4336469f8d3e0f741f186a08d3f1e141f4869e961725744c74a5b89ce181231aca5b0c691a9e1f686a692fb100c4be4b09858a0e52353c3df07ca1a9a583c02d05b928761bf865692730b1c288489b889214f449c48758a7a1b9a3b9c139147d17ce2ab82348b9f17cc062c5cf01891a662ac88748caf14c444d46098a8e164a191c53d143900fe01f86570c120c8a34bc6990ee61a5c1f386a08ee70fa41f787728d330fac1f283ed0d3118ce09a8632960b07bc0e14b03818e27ea50ec4b50ab9253650e839888c725342314b0188962bfe2aa852a95fb0d5c1bc4afb8aa214aa501c3ff05a2280a57cc53b13e12bde1298a268e5f14b4297872e95eb04d4579c25d15a52bc62cd8abe95df048413c49fd8016001c05945a193fa158a2c5c5330b42160a131c54304c6162a4fec4030c821924307862913f92bb62cf859295d7184c31a4ae98a9e))) (q (q (ReplayFast.packedGroup 6 0x165a4a3c4eb15fd1456103851491cf1084436c389141121ae4028525175910be1308abd140a1974325842f10d317d45b6405387ce1aba012c44d100a13c457f8a1f004a06e4029486789262ea2281c54f0836140c2c945958b3e0a8414f8a4d0b29219606980d902460f42431c02b13fa0b720d4c03d03522222094c1e902511c4633b80a90e2119163228596901b2f544da480b896212b427b84b30b11185e21a861707911ade26f81c906c61ada3edc4ed0fb5200600681a303ce2a823f2c45b10091f1e43187c70fca200421887fe8f8f1f1c0c9880d0862202a431c84b0fea10c4426486185a22a4a3c7c50d07da269a2dec5bd044e1e3a42ec00b000e02ba42dc713015219e242cc4990405215e5a984da90ab02244a4403f89d200fa429c4f308f521462608466900b0c1c4e2405380a601f44af47ad89ea2cb23d1c5270a3e08c22f7c0b10fe505de03881768b93095415144d78aee239a252c50706c6137a0dac07b036a292a206c30109da279a1dcca4f12c2036c1fb8804864f055c0e642fb86ae0c9a0afc15f0f590ae60b08188806300d401887d282bf057c42c417783aa170a0afc7a302be21ac0bb805f06b2219c01d82f110c105de0af886b094a0bec42d8195032e215c42a801f02ae003c15782b902ed0bee0af886b05f602044d2894710ad057e0af886d0772218c5528007006d057e0af886307732ed4557886682bf21a45da886709ae0d2c1dc8851139a216c0af8aa310a604242e485ef086216bc187885d081a219242ecbb510ce1d5c52343b9877221623d1caaf10c50ee625282fb0f462abc431885d007202fc01b805f0772086c003894e95ff113423d43b5817e0ea41da8b5a8ca30abc552459189de072a252c6510f5912862c8852a893f127c252852a893b12742504a398b26147c26c440d88860f1420649478326065442a894710b5135e0398a3885f70bec3d6437588a6135c2544327864e0dd251cc85315461eb217dc05b00710aae1a282ab05f521665da8866839f126401882e8839b0acc51c415f839a073c0e881d510b2215c0af886c955f0bac3ab886082a3000c0a84869875621a244cc48705520d4c171487f891e21fa402c257008e041a3acc38117b91cfe3b788988d9b1cfc12e87588d97098439f43b187620e9c29546c98d961b2413286cc8d97098412e86ca8ff72d5450a46c18cce02a436040cd87ee03323fbc40306711f4e00382e8816b00ac05a47bd85620b723dcc82d100e064c3fe47b58f7a1ee40ca87b48fa3162c41647918ec61e4455487d3032a03043e847918f221fd23f3c7e50f8f064c3f347638f8e1d8c3e747c5813e034a3b1c1950f8912be25788050fee20143fd474d8e9a09743b14805895e065c0c988048fef06543fb4a57800a003416e49d187022bfa4b3c37f01520e5a49fc92b12ce24a2460c3fd1375227e3e181970f8d225e13489c690f713d449f463387d218ca421ca57112d204e43d88c101c6227a3dbc48510851ece3db88130f66069c3dc4813835206ac3fd47f98a462aba3dbc7b70ff206b4409433f8406274419f4be389e211d25dbc00b071e20cc5db83d08ebf1d7c1f48688959f13cc16a8ace97c3072403d8054838b10840e24bdf87d21812361c72302d61b0a327c02d0c9e0b725eec36507752f6e269898097b313bc22984da960b13e426d428184ba24a4140819b1609274e29b825713a52f5e4198bd5816e0f42288c51115852f4e29584b102c207a4112818697a300340c34bcf89e611da5e6c07f02950cf619e860896bb2d740074a4d86ce29325e5c5510856165a25ec2650a7e12f410985b5131d26be2a784f90951084e0bf8212895f12bc40149798afa15fc081479f8c1226bc4b5479b881625e2125c265040e092a3b7c76f0f361e7a5e4c4f108f9025e049809707a52f1e20083a2810f079c043476f81ca1e7a39fc76f04ca1cfa48ccbc711e624640c8890a978f2f1c0cb819311f52f1e474819511c92f162cf8b990b2d232e1618a9690e714c41f686048f3f21f406f88728f37038c46144b98f3612e23cec0e501c6232a3cdc4bd09861e6a25cc79d09721e7a111c18d0312088c0b04bc382ba20625e0c4fd0342136a5dfc25502052ef60b281a293b304844ec415f82be124c0c44bbb80b6018c1ba4bb9840e09325dbc12301a51f4e3e987c6976b020c01c4177803e05dc0b88bb389e611d2355c6ab02721a425d2c44b099211da0f1c15f03c6061a58bcba5031a027403080be82332c5c08c8100803b00740594bb180fe053a5d7cbaf0ed604cc34a4baf827204c43584ba189d62e825d6c30710652eae1f8841307a52ea60f5818c974f0fb43bd446387e62ab21b0c52f0abe142c231430d86c20c325abc30b07a1288e0168b70865b0cb4511496988422d5a1e5c96907952a2608b80d281ef03dc5444ba582c2062a5d1c1e300cd059e0d1816709b12e8622684da954f0fcc5534b2784b62c9a5cfc07505092e7617c84d88427081c1094b8589ee2a3a32fc0c70cbd2b462008962950b201c243882494db0044542441580a21052353c5a514d91a7e353869e942313d4568406d89e22842009c06d0025287e2768a1e96c70fc45b14b4587ee2d1255cc4f317090cf62a48ab886770cf42be833a94b714bc52d494d8a6225320fbc1f903ee019a5cdc13112d9) (ReplayFast.packedGroup 6 0x1604535845307621f1409083d71412081406382530146006c3c984a317b2066c0e0877d0f4215c42f6825083831cbc0e086a11579070634d86050be21ca433d841f0df103462bd86a880df0adc1af89df10b2253c581822e80ab0e242c0825713be0eec129857b00de018402d80d110da29ac22983b1041a00140b2815d00aa0702322c25d17710c9655e83e9085e19aa0c2c3e9132101be1c4858107a2095c4ef83bb0af61f1429584530405012e12b83c10146095c025801b04a60efc35083250cde06142f8806e864b0c9438988730be21c9c20fc13516da1cda192c6ed0de61bbc43986250a620b041b5894d086e0394192406f8cfa19cc037866a830b14c43028873012f0f94339406f84c225ca025c3c1077e0bfc2a5838904ae15ec5048bad08461f14069852b0006113432d8a1f12be012c1bc40338ebe0fb41f2868c8037006c0378185083e10440198389012d150e0bd875706072ed41a1401b80361c12057c4cf0ad9025e12b858106060c1c432800305ba257c5898a1e80df061420880330786160412b8bb7030a1044019838904a615fc058814d00de002c003844f0606219432a856b012d01be037857b015e113453740af82de113412981850822095c0a68033016216045db857f08ee11ec2b580ae87af0e242c083d104ae27ec4ef8a17056e15fc1eb8699129605bc5aa43d7871216041e8825713f6277c1018a16830b160400d8184863b1c8c33a81350de90bde2bd849f047106161c483d1060e1c12051c3890b0215ec2bc8421038a13545be406f84a616042bc806f08421914556406f85ee094c12b803304ea0614375866904c2028c37181350cd21b7c058814d00dd028e33486df078202c4051418585ee095c12e831d15a60614098867c863b0bdc12982570066097413a80b1063a0f0433d80a30e290c7612b8253029a095c01980b105ee094c13a8581176e097411e856e85ef094c12b803304ea1bec36d866b0dde099417b86f9078202c40a686f3015204cc45142f784a61b6c37d81858a8609942c0865d12de101c32089fb0bce197a051c241015222ba037c0a9114500ce1df82f705fe095c2c083890af615e4019806f0842118c5be89df1486285a037c253006601ac2bd858104ae0bdc181831d0ab20e2403783d710c22edc0078b550ff608d4051818515dd0f5e2c0825707120f5c40646a9893e08d21ebc30705ed01be019806b0af6160412b82f70ab20e245db8a6b12c2108c3e28bac80d7094c123403384a608fc12982f704ae16042bf830707122f5c1eb806f1526277c0a687f302f600cc03546458aa2165c09086448adf22bc46e80c111790c762ac8389041205845db823485ef15e41df801b04ae094c2c086a9077a1c1c38486ed161e1c02057c7570fe5006e5e0801b13862f0435782d50afe006c5c5858104ae0efc129857b015e0e841de8bb7029a0bdc2b740af87420b542bf8b8b0b02095c1df82530af62edc05782f7848e15641c48a6f16aa112c4b040af825a094c1208097806e1fca00dc5790b02095c5e086af077e0c3c354838904a615ec2598097077a0e8c1c28bb7057e0b54234814d14de09d4120856f175e02bc545855d0c8e17fc3f9801b05ee0c741b5888d0d7309843b4456f861e09043f9801b006621f418e88e0812f15e42c0825717821abc1df830f0d52094c2bd83bd074221740a686b90482025c1b9856e8d7311345678a6e812f12cc04b456f91be0c64470409784a6095c5d780af012e1c9a057c7970ee21ae204bc56f04ae16041b58b0b089a101c5678097015d1abe5e085790d5e095c12985810af60f0437b86790e4e113409a8b7d169e18b439b44d589aa0f42357c6af0e692f7637b873717ab098432e4b7d8712108455685510b2e2bec581c1210f891abe5e0830f04a616042bd857917aa12cc2b186410c7e19242f3892f0c521aba4d3cbb714d51abe1c484d1134e081435784f903891abe37b87370d5e2c0c5be46af8ade101c20886af0f631bcc3d8872a97772eec069444596c61044544844497ab11342bf84770caa06da5dbc3af13be27ea398cbb70e612f06272872c8d5310840e284630aa2277c3544bb78e462c3c37a4a4588522912432c86507ad2d9604f80d896b709944ba44e188a6138249cc4e51271259e1ef8966961f04e44344b0987ca2c224e8c53713a10c0e1818bb695d709545874ad984aa2b624f9c3e913e50aae18882aa95ab022455749af88a626ba534c45717810cb61ab832c8eef0fec3bb45038b3a140a4e1c4eb1385281e1058b648ae314b42b8497f89ca2baa40fc3df140d1dde2d2877680f301e440f4029805225da0f4c1e9031914461f382c70a2118ae56a897e8b5314b42d4855f0c56142c534486996da2654502462d90d218b2332c665172d16562cf85948a8b15141094ae58a922b943c3894b03d62ada471c8e30ad623824ddc3fb13752cb627a89d295ff095c0288b7f039524e61f5893893ef14d44fb4aaf86ba0de2552c09f1511109e5528067084e2f12552c42509fe2bb21edc3db0612019c066c42301992a860b5872c89c313e44f384e109de24ea526c4e917bd292e26f84d903ce141a523c3a110c5273e01589ce934f134c58084d0829f02140a740b380560e844ac80b2934b0ebc5784961846608d40f482b89293102c4bf45958b2a)) (q (ReplayFast.packedGroup 6 0x163649c8ac2876f0edc5de43cd84ae014420a810505f20f322bdc453172515c62768b048a2b13b406b445f8a2a117c548456f89ea01440e4451b84a60a92289c2d50bd60e8a288c3f5060e27641ea4509864a2d5c00744bd882628d225cc4f914e512de1fa830709da28241ea851b0722034a254c4ef0b05116e22984f909b615d453944519702041a042c085158911263f5882b086220a2211c7e70fe9107e12b805109ea072a20bc4e50a2110461d089ea87af13e457443cf80562cba1e5c5270a4614a42568b3715010e3e26c84df03ce2ef219ec4f906790e1627882cf07fe2a1a0abc45102ae11da109c25d042616d44bd4377952a100c2bf834282bf006c2c840e386ee210a070c15f01c60384452415f82be037c44043779026039406f887084f7069c442427384e62bb413d435f96622d721aac52b064b0e441c7800e863b272c03282b4814711340518a4a839f13bc22d819f09b500c60e78499001a00c402e8188862f016c031837885ef257c5958a0884c724ac4988262856b02241bc42838a46149c254421b89ce139436740b5896e1124465404b84de141200dc25300361bda019c13312d9006e05a83bf0066006c02587270e3a1c4c09a896c816b02d439a41ed8bce18641268513126d070622989d08377216c3e041518aa20abc52282e8826f0be432c40c58b2e18a42038b96816b00cc393804b003602d438e813301ce03142eb40d789f2279a05ac0b5006603562ad83c2816b00cc00d82570e3204dc052855b04a616040f680b50dc61b8437286690db604d40e084c10dd615440a840b58b02095c00d80a507020e8c0dd82c9016a15645b280d701aa018c09189dd02420bdc17440b5870221841d182c916aa085405a8a70842b2d54007845b14e106ee2ac858104a6095c00d80330ab6029409b81ed07020e8c38c821503760b6c001802701b2086c33686ff0e061c0409884c103820544384421b829a1c6429682830e360c74391877306d62b9c43783171192250446341bb84a600cc2ad801b04ae1c642c080a5026e07b40dd82158dda0a0c37a41bb8b02094c12b801b0066156c052813703da14b40dd86730cea19b42728772837715fc052858107020e8c15882b509be06ec00d825700160364157857b0ab20acc12980330ab604dc0f6814d042a086c3984283898213942d4421b8ab202943b782170436217c1dd8261080e1cac260862a842b15fc15882b509be06ec26c82570016036427c84cb09721e7444180df10f107b61c083a3070a286416a81ed029a1b8c37086dd048219a436d813506d6032446188e106ee035a0f6c38116aa29c434c8a01016a035c031812305d2277205bc261016d07062058bd482a3158c32486290af20c545938434826f094c37b812f84ba081c56980c1042903460f68278816f0a0c4ca898e816b149c45340a389fa279a037c3cb177101565aa805480d7256405a40558ab2261c3fd403384ae19e402a803307820ef400d813100d604c44b688690e3d01ae434871480ab00cc1de83c1003615e40258713015210b40358551082e165c12d805517361c7a035cb9b0e41015602a85bd12de04c44fc405594aa032430686130bca19244ff824c8097095c33c4033877a0f0400d825704a600cc3358579077a0f0437886fb0dde1be42a884170b26259c309864912f629e2019c25304ae19ac37886ef0df202a4512401b84ae094c00d804b0066015433583bd01461bec03583ed0ddd01ae55e86f880ab00cc1de842d04ae028c1e2805500de02dc054806b0e2d01be02a803300960ef45668257085a028c00d83c500de02de33e8a0504c22f54434864b12660d5409781370bea01640ea899680df0ef403587170f1e2e9a035c13110d1015612b804b0b0200cc1de8b6313be104412980a307121ce402a8559142e29ac12380b113be03443e28aa500b600e43f94055816209d4120874313be15bc5448151104100ce037806b04a6095c00d804b00661564192805480df01ac12982570036012c019855900aa155439284bd0dc501ae12b80a30e56094c12b80a30df6094c12b801b0096028c019855900aa2de4296867d0c661bea02ac0a30e721ca43a180a304ea015433d86330df1015612087a8806701542c0838900660f4c20389b50096094c12b80a3003601ac2968baf00de1cac1f48a5c80df14b435886950ee60c1c34e406b81461ce202ac0330096094c02a86f90b02012c12b801b07120f4c203826100de26d403583070d3501be284858d0e52199433d406b8e5204e452e405580d60154019825304ae006c2c089b5157a0c1c3c2406b84a61da402ac727003610ba019c06f00d60154203801b04ae02dc1e78abd04a6095c00d85810afe00cc1f4825304ae028c3d88af90cc500ce339838907ce2c3c34380330746286415f868f151e29d427b89e70d2101be035857b0712095c02a84230f8a14ac22380b70146006c2c0806f0efa070435883e50d4a0e8c50c82bf0d6a130453b41c187d21caa037c06b0a5a095c02a840704a6028c00d806f0ed62ebc52e406f803601ac2968257014618143128055080e1cac5cb867c80d7095c02580a30e72095c02a84070096094c37c87290cf62e5c09a862c80ab01541c4858107a2095c4ef83bb0af60704037804b00d50706025805504ae15ec1c489df0776) (ReplayFast.packedGroup 6 0x1ca423682750ac60a04410439f928e006c16786b507850a064a384eb0ff61904307806b059e0afc39e8a91050209943704325860e1f6c402819f001e0c944198a09013e1282035c9470516113429a855b00d60e241cf838b964a25641068ac080d7156c11f89470ff60e7c4ac80d9089a13ac00d87b7041a01ac35b819b057e0a2c236853509a2158c1c585550c82009c29585e70c1e072c1be83e1010a0e5439f85d6873f251c3fd801b07e6156c29a84eb077a169c1cf858287e720041f98947089a14d45928959041a1a021f9c7fb10020fcc094c383089a2b3c27585350eaa13e40948495033e116c04f846287e70fcc400c28b0ab61344270c4eb089a13823fdc55b05161d744a381fd047e0f8e3ab8b4c87c30f8c1f0478d95921e323f3c28b0ab613423e2c19f05751d96248844314151d46023804d0c26116a140c64b0bea19042f3875105021d92335c5a50cd51ef65d08a0b0346019435147b7833e1ada3b5c45309f22f6a181c75706051d5627c8ba08e4b09c413743038b0215fc0bd83028e3f154c392823884230844418449588a613e44d7849515d11c0628084ff00cd14160ee85c889c3153c27c812901ae110c25842518b3e09ac28241e388a613e42708bda825313e40f18bd9025104de12889ef033604da344c38309aa1c7a2efc5df0a891a061c48afa8c5b137c26c85011491175e340893f0d110f8e49483e28b7b03fc3b5800e88b703fc316800e86cf0d9c525412988a613e42a7893b08b6136c0948b1087e70fcc2de45118826175c28887008d731ae43aa42ff85fe0c1c52547b18596003a36cc55d0c82296c36c47a9827e27923cbc3ff0c711cee13282610e7514a657e8340857b14a415e445988b21dae40087968eab1dac12e87548f43017402f85068e9b262436e41c397c2070a39ec74d04c21cf20f3c4ed138a079c26c436585d20d94101806502cd1e762a884ff16851e5e18289c48eff0c244f1421b84361b54274877e8f27246c487819111f11e3e4d182b48df714fc37d47858d42157a3bec3c7108d12b61d884ac87172b7c1c5800e8ee70ce4101883485bb002c16e477180920de23b7c35906f11d7e200840305ad08463ec8211101d1d6e276875a8ebb078c4338ba08eb70ffc1a043f987f2254a241c483101212044084745928e2dc432c474386ba12aa252c4a509b5079e0f381a28e7303fc26d4717932628f4151402b80560b72385c2d7107d120e24187b682970174030814a8de70d6415a46dd8dba20b215ec52705791b6e2648a608d1725444db4687854a0a8451581df13ad1a0e1fb89f68cdb19b41f786f287c71a2c3ad83e30d0d19c6341867107be19ba341c3ed07c61c2a33fc67d07da1c5a1bdcb4f06f624b21f0c6db0cfe0f84341445f8c1e117a398caf50cf11cbe3898a550e390f3652a8a91014a0f32345c3ef07c21a2a394c17b13b6072a336c66d07c219c2392c3af0b2d1c8e33c83e30e391c7e2a786ed0a551c6e22589d0826304c434947158fd21c3620f80850add1c2601c817b046e2cf2383c0ad01562802380c52115551bfe3df8b710f591afe0b586be8be32d8c1e1442b885617c2356c4e907d60b0428646938d2604e435646618dfa290a291c5230cc1084e29e82128ddb148c37646fd8aa2291233ac59d0ce916861f285a08d6f1adc26d461787ba185a01fc3ef007d1bee1f2855e877304841dc46f989922b921edc38907b506a60f781a8857713bc15d46f387c61bfa376c5290dda2eaa159c52b05660e744c646cd80922a52365c14707fa2e240498bbe879b0afc1e6427384e619bc1f5866c84e70fb41f786fc824f0d6c1ae8272824b049c09285968a3b1b2c36643cb8a3a0f2a378c53f10e91bbe12e875c80530b3c01444d587e2147c26a46ed88262c0c55546e588961a9236ecb6110511b6e1f783e30e891ad629a84f113751ac61f8886489ab149420984d509791abe12b89f68d5307dc0a482530545027604e8232812f025c33783e90e191a961678be28c6710844f043858e6e18cc37b4029880212cc2788385179202ac014469d87fa16944b14479948227ac23c469b8966270a236c4b305150a36236835e850f0a1c1464387859a2744104844b05aa0e1a014c4b3171614d423a85250a3e00a234cc535089a2d2a34ac57310ad1a4609886aa81a30484068468f96aa29c233dc5270cf511f64c4875708f91a362038b848cf72cd423b46758aa609c420e85968cd70fc42c14665971a0ae2066c3890199059e0b384dc8cc70ebc11c43878a6e0e1c5b4426f84de019a330c52904520eea0e4c01b03911976117823107661fe21d1c53b07ba102c4ae402980520e8a04bc3ed012d196e4628367156918d605580288307060c5c3463384c224ca22ac7ad0f7e00b43de438b871611520f6c265172a102c06481ed0cc1117e1bf845e8c5b0c2c26c462580a2100c08145e584ca24bc2f28975080e2ee40638aa6879b100c1e6461389f613f4033460d8a6e2b422dec4210b7916662a784f90b3117c62148066862317c41898311111d17c648f831b1121114622881048bdb036c5df4515860e14522b7c2570add17ae22c8b328baf104c50445bd8aa2269a2dac4f512a916a63228929018e066c435450d8cae14343bd450b8842231220bc4f515ed0b1e1f582c7082e142c2868635152d)))) (q (q (q (ReplayFast.packedGroup 6 0x19dc344866c83b703340b484e5131e190431782c308cd06062ce8180838b006c12c41818cea154c38085930c3a106c13740cd8302033426386a1132106061de8180819b009c066418184e6009c26380cd132105161e28442819b0ab4396407989d601e2051c4530ae1021629b879680f709f4348407980ca028a023c1db008e021403c81f9156a078421588c480f3076c0238085156a156c0f08269098e05142a9825503fe18ec03d8595019a01e40c083c2819b076c2858046810b076c2638145008e09a42cf8aeb156a172409e8700808f076c2638145019a02140e2826d03c6011c38041e384d6078a0e2c1c503b602142638145019a011c5cc859f0f39011e12a814315b2011c2be8979020e024c5b941e387ee13bc56c89550a2e109a042c0cd0ab6076c26381450b3e02140fc89c117961c02066c02703b6131c0a281e30ab613e428081f7048603320fbc55b0a0209542cf808503fe050c12182a083c7071401381db0ab6270413581f70486078c013855b0199078e22981e317b62f4418641f783b6154457640cd83d2133406689351231033626680cc838b076c2cf81c4828b076c0a281f7118a101c393862b0cf107de0ed8897028b076c100828f028a167c2ad802705e607dc0e78a3d05661dac37842f3856614e453e86f085671e14156c4e50e090a3e147802703b608042ad89c703ef09b412984ef09f213fc2668ba9173207dc257807703950a3e31881da845714dc58c4201828a009c100821b0d421b140b583608403009c10d81450d8a05ac1de827306c1076e0ed873681af14dc06b41db804e156c517870503b605144c786490c52191c2ff86410c0218bc05a872683b7051438283bd0a7616343894145804e1cb206bc4ef07f102d627280b507ce014c1b582c308160c7c15682f2819b07a43dc408584aa090c14f406b84aa1e2a013c06b0fce0514013844b159e214c1668b550e35009e3f38145004e0334279844b10a62c944ac84f9160a035c30382b11442263400d808503962684351408589f2071400d8389084215dc0e5859907a6080404283b8819b11b406685630c82183c11540cd8fce112c0a2885309e625644f58b25004e156c00d81db07ee0aec34180cd0efe06742d387510f51076e3f3844b028a214c27989590ab6009c14781db0402016c06985f0851f0e2400d84f30ab6072c51086b1078505163f3806b028a112c1c3894684cf13dc5ce422b87e6251a0f7c0650bc506662928707178d06062008255052e2efc08380ab01b501e60a383fd0d9617b2013c06b128e113403c802682fb0604252402781aa251c013806b089a01e616a82cd0d1d009e03582b301b2156c01384eb128e169429a869d00f207e4129844d0cd603644a9828b09a21ca42ab876502fa099c1478613096208ac2f7417d8b4a10f4150407984a6072c03c82a481b316941348ab50cb619d43548700804f01ac27585350d3a0acc1298947089a19ac35b828b0ab613443948557004e2a64144829703f207bc4a3895901b20a2c2ad84d10eca1134035846d0ac6191c2ec838b02fa06621c5c557016212c43d786130cfa202c203874a804f094c34e85a5039601e401382a3042e0a72159c4eb0a6a1a742d289470516156c1c585810566251c4ac8b63177611121c5c4eb0a6a19ac2ad828b128e0ace22684eb09a22c943de84fb09fa1a8c0d184de8387167c306406b80d61ba20dac6410c1e0f8a0a2c947057e0c84382871307d61432094c1470b4a09542ad80e584861a1a035c06b0ab613ac14581c3036a134407287fb13a6169c09484e081cb0a2c4a384d105aa0b34226875d09d603941cf81fd03b6080412b87c5028a011c532800e836b070c29f846d0e261574320860f036a1de42ad8947057e11341458535072a0df41c5423f864226420dac55b00d608fc226828b0eba251c27585350726095c39488c109a22564592820d169a0aec04281b513ca0acc308848f13cd0e4e11f828b0eba251c0fe8959164a2d34010803b16ee1d120e1c46d0a7e01ac27585350d3a070c389860d0aba167c1c987270c8e17fc32086010516156c268847f128e0afc23687050e6e0f9c1b582f307460ab418f439388da14fc275860d0aba18fc497859f0a6a1a74393832115b21cdc1eb82651729070e03584eb0a6a09544a382bf0a7e11b42ae86410c1e2a4422d894709d601ac29a869d072611b41ed82bf0ef2070a1edc06b09d614d412a8947057e14fc236855d0c82183c548832115b20f6c22dc59f0f161c721edc3210e6e0f5e38e83db04ee13dc30343218d8a13a438241c38a1a1e32035c06b0dd1039628184f90a9e035c25e86a280d7070c035869708da14fc2ae86470bfe190430786010ab60a2c268847f128e0afc39386790e0a1c4c1bd836b07322a4407282f3055a0c82035c4eb00d614d41eb82530cd6251c0e1846d0a7e1574320860f07e70afc1f1cb230e250f5e0e187050d8a1ab4389439f84860f8a125c0810395070e37487050ab60e7c1f0846d0a7e157432385ff0c82179c035825309e611344a3828b0eba0dac56782bf09a2070c179819b05c2092c1eb873687c30ef4393439f877a14b423685630c821c9c33c86c5149a1c12140c0c90e3901ae2ad87fb00d60e7c140801b0a6a283c2d389c88503156c3fd806b047e0e7c4a384eb0036) (ReplayFast.packedGroup 6 0x189404983390ade251c0cf87b0867311c40798304865b100c2798535052a050c09e841f038e11c40ce84150b8e1efa072c44d00a2100c12b84f30a6a1a945e78b7f052a050c09e81c70c2603945d18980841b027c10642598a6a0962195c47105ad0ca624981eb05f9068629781a0863f050c033430d84aa14d42cf81f684df1524137430582de05b400742ff8a56057404f8a22844707ac111849d092608641e542fb820e040c049801c85e71b0c09c86bf0de90b7e3e9803680f71aac03d81330ecd0b7601c803700b6000c05f41318d2604cc098876885ab13245e742d1904e0b3641583c70fb90b263f782ed0fe1090e18384150485078e320863f0c3224bc0f1417d8ae605f434a4047860e009420a8046858702c445042b3810601dc19d42ad86520caa08ec11b023a2bc2150c9ab0f422b5c28341bd837a07f20a7c14f00c2182a14dc00305b9092e0bd824b00710a664d589b683bf077c4b5428f83d22ea44b5428195aa1e7a13ec5790aee135c0828117176109ce1ae850684df13242b6426d826a2dea070c0e11192038443b889c84d72dbc5a9896a80ab02ec0948055031104a62ac81288383154c29a8469038109a62998268813b027429542698b3621ea133c4d50dda0d5212cc4eb0d39090e278844d128e0c1c31642418a8228a210ac0d70429080623a8477005a0d7a0fbc403137107b616582d316a9070616a839b059a2d9a0d0c5310e1d05ae5a0872682cf07cc362415b82d61b120a3c52906e504ae2a685330cca08ba094c20b171d02f605e811d171a285a080c5750afe0a92079c3050829011e50f80470ee2257a06ac4ed14120c1c06a40d789da0b2418287f6815b02b41de80ad141e035a075c19f0add0396309840c81af13042b186410c1e080206ac36709b102b6261803509da025c2ad845d048202b406a8ab3019a134c1e187ab13a60e042d38a030aa225da06ac05104ae13b4201870d0ade107c3f48103033a067c4e5809314b218441a140ad812e035429b80ad0706280c5d68a09019e16f43f283ad02c902b601a855b03b611740b9824109a623cc4c886c307ba1c72043c3f7168a1422027c38905ed00d62608034808f13b4032830102ce13b4180835d0fed00d602380e50a6e021c27a83f9012e011c20180e50a6e021c27a805104aa158c320862f006a04f40a1804f057e18e414a81c7083e06740b4806708ca299c180844706ba1362027c097006a011c04384150f7e0d5c4db4035808e025c20180e50a6e021c2da82550fd2013c05580ad05920e740078b2d01fe067c0e781c705be15bc4e28363128a0a6401a815b10fe20b2056c09701ca011c04387e90156095402784150f7e0c14007819f039e2b540e34087812e02b40a18147027a07b40728537008e100c12a855b08ba035c16482d1006a03ac276863905360e04079810108a615540e08087071e28ec19881048203132c1b286dc81e713b4201843b066a0bec4db8a0908a201941ae800903461372075c0d70742039206bc04701ca29ec0238097015a051c0a180e5080603cc276875b06860c041bc40ad8ab602b404b81ed01ad02b602380e50a6e025c12a84030ac61904317845d09da0e042ad80ad057e03ac22381010aaa07041c78775060e0cc41d084508203100c12a84cb07422a54080817b01322aa2078c4ed05fd03ae0ed8460815b011c0f680e50a6e025c12a84030c7211742768381009e156c53d80ab01fe16f4075812912fa257c1a18339015a03c418081a10aaa29a41a680670e7213dc4c1858904b6101c09583b3048620fa0d0c4cb0ee504a618b81a101e204a20d0c40304aa040c2d981a081d703ac01a40ad8dd614fc0fb404f815a013a0fbc72b0db20f7439041ed812e0394023859f04aa02120f3c075105103962ad80e5078503ae041897c810f13b418387db100a079c3098abb010e001452584b707aa03ac53341a189da0cb44e281e709b206841ae86130a0d04a650f80da81cb011c07280970b4a100c12a84ed0c72145c094841b083a07b4024837112fa2e2436589ea83db2e6438089c082531a9c3bb836f1789039604b80470ab6117407285a509a621ec12187aa81cb04a404b40d78b4a09540a380e4819b003456d4047808e1c140b481f6812f130404b86e9019a19e429f855d0c82179c37b85a90502191204bc4c101ae07b404b8537019a13d41ff89550e6d025e1338259012e03344c8852f0e261ba429f855d0c82117c473871c84cf035c39b4259819a035c134873683db07b406b81db0e6e03344738719132107b61de86c504ce139c04b81ed04b214fc2af426781ae033413382698a2219c42b187130e3a19041bf860f10b60e5a133c67f15161b6212cc6bd0dc6139c0c241ed8cce19a4337867309ce1bea0f1c79b04ce298a06bc25903c6035c33c871d03da1c9a12cc1e301ae1d3c3428753081618aa06fc69f0cf21c74389872714aa102c40f80df0869078e37480cd0712263c32085e70cbe2eb206bc0cd03c60fec276895301ae156c12180b110b61e92100cb3f0e3907fe1c181f98fb6282427b8b4683c7263c320852f03b6181433c83ed0dd2263c320852f0c0a18fc38985e50e45076e27386c4819b11743828a2d09ca03340b4836107de1a8413981db03c619f20fbc4e50586188442841e38a6e03340b4889b06c2)) (q (ReplayFast.packedGroup 6 0x14d402382d305960e2453780f1136a15542958165041900a639680290e4e28b40078713058a158c320860f12720f8c5078704805300d4014872d001e1c4c25a82c70e0a02b439983230c9218a432086190c1e0f9452d86c5009e1cdc285871d0e5e03cc42d404f8036003c389804f057e2c7c1f183890156216a014c72d0e660c8c32486290c821864307800f0e2612d4163870507ca10b42ad80290e6e169c52d86c50036013c15f83e30712035428c89c8809f003c38983e5085a014c02780de80531bdc0078713096a0b1c38280ad0ab21ccc19186410c32183c1f2802911ce0f8c15f8a5b0d8a014c0628678806b1cb4260800f0e261cb416385630e0a1904307845300b20afc1f183890a2a00d202cc00f0e261cb42b186490c52190430782c70e0a0f9458482c506fa0bdc1f1405381e6014450f871c807b0dfc0f1403583f21cda007c3bd0e4e003c38280350cf204cc1bd4035898e003c01a86f7077a1c9c382813906f500d601e86e90a7e003c01a872d004e0ef4393855d0c7e24bc029873700b205b40b7826516b62e5420380870e3901661de800f0e0a1c9c1f380350e5a014c39b8321159100f601a872d007a1cdc029c4eb038500f64c786490c5200d4396844d09d6003c0138401077a1c9c38285370702156434c851302ba014c203840b0a121c7201ac03d006a131c1de8727001e1c142b186410c8e192431786010bfe18a402980b5080e231439b403d801e1c141de87270dee13042b186490c522d42012c6e90dee098c275844d09ee136c0cd893e801f156c012803d09da003c01481c3165a0162007c4ed007a00943968737077a1c9c03a8255098e263c03686410c7e192438e892f0c520f741d1879b1436296c1b484f7025a1b1406b89f50c4a073c3f48093001d01d639b83bd0e4e00f4012872d0ab61bdc2d38b2d03b610ba036c383019e07fc50180fe807b0f84012872d098e158c32486290cf200f438e818503b6006c042894900521cda012c025077a1c9c167869b0ac618fc49780750e6e01b438e8383142501b6167869b0ac618fc497819900da13c41ff83a30f360da427b83431336136a03ac2cf033201b4050853708b20e0450c85510c6901161b8897c804b0b3c34d844d128e009438e83bd0e4e158c32486290cf228644ab894904561cda01ec03d09c60e0c33c83ff0a6e076c5048407008a104c4a98bdc808b131c3158726807b011439b803d0dee01d4396850b012d01d61678024808b0f8433c83e9157900f61f086790052154406284c1097612cc39686e50e6500a6296830f0b0a16742cf87270dee131c2b186410c92192c2ea86290bea00a433c83e9026a2e5c18a8437050a04540e9834900ea26c42e0861f0b72181409a840f01ce032405389f3035e0112014c03d0176154c014871d07061084504403d807a1904496403d8e26239c38e837f01d216740b5859f0dee1c9c2bc85750bb6183c30c83e301e60afc3628a5b0e5a11344e18947096605a42b185a10c9600f42fa862d05f227bc0f98b21049206c2074c5750aee167c2ce872702d6239c37b8679026a1c4c38e84c70ac6190432485d50c1e18a41f1826d057e0da41a1803d019203a205dc59f0dd21bdc2ce87270e6202b4396844d00da0b3c05082430e3a00a4290858f140626645d040298b361cd405d84c100521cb205dc59b0e6a1674393859f0dee04e41ee85630c9218a421a8407086e0da4287825b028e27b41c08a030b32035c10a80bb0eb1051e37b825d0dd1031609a83150ac6096c0628648827f05fc009410d89d61d541db857a815702ac3468a0881e70dfc1e64081950a20ba03fc989049501de08d8bcc80b31cb40ad817303fa1bdc0b3824711d1010e1e289408043024c2084013900e00e4079890700be1e9c09f801312160bc44038901010201dc03f8021055e0eac47d888711ae0ba41d389090862043402c81d5121a126c5b4804280b303cc483834900d216bc02c830f06260f1422189048087074c47f84f91309004e09f80f3120e010c32884911202201c101808100ee241418888fb110e004c2db85f70555010e09f890d028e24240ce8901076622ec089880701e6241c1a58069010201dc03f88fb110e235c0ea85dd008506760a3890901e6241c1a58069100e020403b807f11f6221c46b831b002610c41b64147875604fe0798907100e240c17587571201010e0108013061e0c4c48282b100860b641d088a88027004c4c488e48087010c536847111c903ce041880680870b6c4e7830f008622a2075c1571651039629a81f68157014450f80cf060e13d43ed81cf09ba149429385190a3e06745d680ab039a1642067c0cf07222eb2050c25701421fa4312809301c902ae20187ad0b8a0f42050c535014211340728095027e02ac2a583c281cb03942268a11060a03ac00740e5859603ca050c13f028e095c2018051020a045c09f844d142214d431c80e5052a169c19284511476028457d413f880614d412b863901ca014427988c1087e0aec533819d027d0a5612b840300a2041429a844d052a028404f8ac6828f014420184f3001a002c00382cb0dfe2c740a3429581ca0c1438640e5880614d42da805104ae13cc2268639065a1a945e780e516fe0a540a1813d038e0674033830114ce09cc505432d889a284412b832d0fd2) (ReplayFast.packedGroup 6 0x8561c4871c8193048406440af8a9602ba04ec20b01390836203820c8427108438e403389e20b2c019420d8816081a0c1c6d703e61db2078c1f30e8101562ab813703060864078400b8012000c0058054840f21b438e420584aa100c0e8406b80d61c72100c3d10e3907fe107873b0ddd07e6246849702b507de48d88f9035a22520f2c7df078e20da033c06703ca2cea0f8c0010bf1047608e84ac817b047405e40c7823a031a04bc11d012d078e08e822283c30474156409d823a02720efc11d0571076e08e820083ab0474254406b823a01aa0e8c11d0c71073e08e8b58839b047414341cb823a08b20e1c11d093d06e608e83b4836f047419341b5823a12720d8c11d10fd06be08e83b0835704745e941a9823a2f0a0cfc11d1779067608e8b168337047443d40f7823a03da0ccc11d16bd064e08e8b4a830b04745034183823a0a7204ac11d0129060608e8afa82db04741484161823a0582087c11d021d057608e815c82cb04742c1415b823a14aa0abc2190ff105260e889a8828f0fd438e4141897e1cca09dc54d0ad904de1b9864d0e9904d60868aa3004b15f4012407f84ae01fa012c57f004904be4d68a9a8107020c21c412781062aba08ec533001d046e5a48726822b133c4ad40f3911203cc13d888a81e3112c078864d08e903a624180e8821b26243ab847a820309bc2ba8ba481ff04840918af081d72a8c07540f3911206a40d588e881e315543c340eb82f6094c4e689890202072a074c80f1082121c42740e789262d4a06fc79d05d103663ca817f0ea5035e1df800e81ab0dcc41f40d384e22f2a067c15b0da9032e29a81ed051903265b9896901a5031e5ac8a14818b1b0c0998a9e818702c40bd85fb05f502f60588a4110f627a205dc05d1339009e0138668816f11cc0b9407f8e1215f403f40b583d21412056cab3148102ae47588fd03261e4a054c1e103bd029e08e863c813f027c05388d5032e2362053c1930322236a04fc8cf119a0654469409784ae12a2043c2c90fe9021643380ea80f3046c05e406d80c601b203ac457030501be22582d4801f003c39a406d80ca049a02cc9cd15d600e2029c7011741013e554821f1061011e2208298808b15ac45a403f902e15ac40e403d84d613ac0ab403596ea11da019c44f08f500a629a8b00804f02a436f402582f60bea007c00f0e26009438e837f07be00cc37b803d0e4e24b432086490c9618642e886290bea009c0148035007e10241e48345086500fe06585c30b5a04e4579808f018500d609d8b9f16f500a60148025001e00cc49686410c1e0f8c15f869b0dee097c0f885b0804f00a4012800f006624b4320860f07c60afc4a386190bce190c37b844d09d6009c38e85350e2600d432289ef040a1ba417c85eb0d320c14316403d804e089c01986f7005213ac0078713004a1c741ef853515ba1dec2b0896f0cf21904460860f04ae0f8c19082bf008a060409786e8806b186c2f48136806700a40138033006a167c29a84f904a212e42a7810c806b00cc013800f0e26009438e83df00522c6c3f38035061a08fa01ac0250e3a19e40648029089a13ac013800f0e2618b417c89ef0c36190c2b14033804e167c01484eb004a1c7429a80330d3a036433c86e9019200f412d8034807b081c013800f0e26009438e83df06fe01bc12684070bd212e42f085450e6500d601389c70067009c012871d0052003c3898727006a0c340198678806b003c01287130e0a24b4320860f05820f8a013c7370a76003c38980250e3a00a401e802704c21bdc12c8034804f1cdc01e802909d6009c3628535098e24cc4c784f70c96282c2fa82f9007e1a7459086f6804f1cdc0148535089a009c505865900f213dc0cf803d008e1a6c4a3898304ee05bc0d981b704b6098437486f70d320d7c2d282a3060a0af40a0814905ca019a023c737057e009400781b51409009e17c8737005214d401e803f153a0aec1fe86f70142066c12b80270372131c4c780b70c8204b42f38103018e093a01fc7370a76009438e800f0e2619e406489ef13e2186a01ec029089a13ac012871d001e1c4c393803d140900d656e8678804b00a429a8047006a009c0b7803f0e6e11340128407151e28cc27b86e916d629ba012c029006a009c023803f0e6e14ec007853509d60094129866b12de190430787130e0a0fac55e804f0e4e2c7c0b6816f010e216a027c00f0e2600d4382803f0e6e00a401380470a6a13ac01282530cd61c9c29d896f0c9218a40b6816f07d60c645bd8433080e021c0998678808f003c38980350e0a0fac01f80470e6d009601f8737001e1c4c01a870507d60094023c321157900960148035004e05bc01f8737089a14d41c284f716d629bc012403f805213ac01a80270a6a00fc1f8859d082612e4399804712a605b40b786af0dee084c13385530dd1011e01f859d082612e4113800f0e2600d438283eb06422c6c2af403f8052113401a80270a6a011c2bb83f70712154421086810b2e12e412d8b030e660f6429e82f9061600fc0b7897b14de18fc2ef86e8807f19e438280290a5a0c843628785007e0afc34d40478052011c34d800f089a1c4c01a870507d6009c29a8aad0c661a04185809f060a08fa023c029089a00d401385350712154455682ff0c6500d64738a0f060e00a4226880507ea))) (q (q (ReplayFast.packedGroup 6 0x5c38a4205802e0c720fec26f001d04ae095800e838b005c0e241f7802e1ae20f8c0170e750756518800e839b269400741bf802e14720ddc0170d9106c600b8bb08233005c08c41ad802e26aa0cbc971001d0656304800e82fb2bc4007416d802e18f20b3c95b001d058e4b5800e82b7166c007414d8a9a003a0a5c54b001d050e2a4800e827f005c3b0413d802e09e209bc01704e904ce00b814c826313240074121802e07f208ac0170479041e2b5800e81f715b400740f7802e1da2075c567001d03962b4800e81c303ec0df8164818b005c098405784ae066c0838165009a015a060c4710c9d02de0138726816b005c37b40ab82c605f204fc33701ed025617480d713f9024e2088a47001e15942348094811720a4007817b11262a8c47082370eae262401c89cd116a2484478805d122e030453682dd07660ebc2dd854d1246249c1d485cd05520d44171819108fe077c0094089802e04dc4164087801e2b8c0434085801e0dcc08d88e28037006c0ea4077802e216c0b3405f8eae2ed401c8037116222d402f800705d60ba4459406d85d622ca035c00f0a8e01b455f4059822a003a022c22704a100a606d838d1159009e1e0800e802f009c276800f0782046c00b4027801e0f04393801701ae2d2438980270e5a00a402280b110b629540a38a270a8602143e44045801e168c0224029801e0f0439380171692168c30a85d30052011612a80e48053003c1e0872701ae00a2013c00f07821c9c00b80d70e262d240b585a3058a009c30a85d3040a00a642d8a530cf1009e00780d70b460e64548806b10b5005e0078045002e28dc1e0802905ba212c1b985a3040a01da00bc00f07821c9c02283af07660ea42a580d70b4615ac02c8829104a0dcc18b8089017e024404d87c902b6005c36d84f1033a24f4388813f004d005e007808b0ad6035c2d180af05362acc0d881f910461ff441780130552226400b815303e1022600780450ad60f0439383af00b220a400783af118a0f041b9856b10561c9c106873680b3035c0bd8237139a26245518bb501d622dc0d680590d8101de06b80b1015500a6007804507660ea42598a37098a12cc0a0872d079600a2022c00f0a96011404f84b30112050c09e809300ee03141ad83bb04560502049c00f013e011412a80d70b46024c262872d0e26039416087048127003c06b83c102d61c9c044812d0a96027c2598a5f028210dc31385fd052e2a8c51b84c505ea206c41c872d05c2065c37c84f3016e1ffa044c00f0a96027c259804501ae016404487d701260504225809508f1024e007809f096628dc2d1804504aa016404487d701c21c5c1e0872701ae291c056883507561f1a044c00f096628dc12a83c10b4602d404482a306e609242d981e1130a024c06440b5801e12cc51b82550782168c06281210e2e02d40b18aaf15c1048600784b3018a0f040a0874306f1031600783c10edd027e00780450a96027c0a18aa3018a28dc52f884b00ee0914032835906ba092c25580e904221b9a062c00f027a152c2b5882900ee0d641ad83570776209c10a838d01b60b3204fc00f008a09541e085a300b2027c062800f008a016404f82550782152c2d18a3714be2aa40708717024212bc144825d15aa20c4108884f0dd6161c42a884c8243003c1e080d70b4602f41b940e181ae2ce202cc00f04aa168c0bd823700b21c2401b80fd0242088c00180da818b15ac152878f03360dca04fc00f105215ac4254077801e0f044db404581ae02c402280771546027c007856b015703143e7409f801e0f04022807715460a5c09680d70162216c0a5889e80ef003c1e0872700ee011406b80b1013e19e409981ba813f003c11d856b01ae02c41e0872702f627344c48bb5006e00e4002805d030e027c099866703ee02ac0ca885b1155011600780d70162152c2d1856d01c21fcc5da800f01820112070c00f07822a8c345882880ef003c06b80b10782168c12980e102da1a2c41489cd00ed05b600785a30fe6273428d40e1801e035c05883c101c22a8c345885b0f990386007825301ae02c42d1816d0fae05ec4e680370546000c52780e10cf105b6007856b07820dcc5da84f5082e2aa41998141150613143964085801e15ac2bf85810109052e3e0800f0ad608ec14b814b156e1d8a062c0d710b5021606b885b001e05b451b80d701622bdc5138293010a07344e080c514a21c9a062c7cb0d0a099435d40858f821d8c0428173018a1f0a12fc36b0da501de03b829e84bb0a0400740e3813e0314071825d098a1aca12ec8f511f20bac47b4251962a0dca125c00f031a043c2928ae08457003c292861315c10796115825103ca092c3f041e585e20792128c84905e220ea0b3c14d02620b0a09bc141001e035c39384b30a9215b42ba84c50dee1cb409c844b08fa2a0c08087eb006a05340a7813704a202840b3425b849e249212cc8250fa20c741274251806e205a124c05f00ba095412486cc83d71204242882f002607ac139424f905a0bbc414424d85d620920edc44d03b5092e42283c7109100ce4b28032849304f418f422b909a1df43f141ad9126245c0d688f0818322fc06088e0844f13fc11582271471091e1e2840481b70f1406d424387a61c7211fc3d90e3908b6183871c84570c2438e4227884a1c72111c3f70e39) (ReplayFast.packedGroup 6 0x1e8c1d984b0800f0004003800b001a0054023808b029e0024117820f0112126441f80930f92205c41081e703a620bc3ea834b011a04442d5401580120534119820b171a08bc3f98411011200240a680eb026212640d4883f010e1ff41b9819b04c90036006801500020024005835d029a0de41b98317008e114c03e840303a213b404e84d70206104406d822d068100560038001002a0022006c0070002002400680158af2095c09d81fd024205cc2498b4c801b002c00380010012053400a800d045e08c45068197075e08241d981ff107e01cc3af83cf16e1003600080070926003200ac0010012002c0a680150246047c11782330946148a00ac0010012001c005814d002a03ac0988489092612440c2822f141a20fc06d83af0ebe035c1008165065e00aa00ac00b00020054004814d0cb900560008007001b128c36e400b801600240038001001a04ec36e85770af2005400c83b30be6082c141825501a2035c0114019844a070a00ac00d000e0e9c36e400d802a095400387f3075e003200ac0010262001c523883f074e04c4523883f091612640758009029a06a40e5826b033600545a6400b81760c5c09e4007802e05ec3ab8bb5154608dc1bb806a800300044c480170012001c3e4820f00160ecc1d582030faa20ac413808d022602e41a785ad00321bcc02380bb04e6205c3f58177105d00660048001000e002c0a683a702ba0064411820f0f920ecc3ea808d075620ac08980b90b96180c10188270556022a00cc0d7055e00b44de80cb160d002e00080d7003220fc36e800b08e20a6a00cc0510176001c1b987e913aa205c139800105fa02040c1400b907e1b741958471005a295c37f8178800f002400080d700162902000c0090002001c4128019027620b436e85770af20bb4028837303d6208c3f5807b066a135c01081028033001c3fe8001104a035c075801901622ce4049883f00920dcc05d83170336068c4ea8273027a205440b882f104207640d3807106a6042c13f81f48033001c00084cf0032005c003801d00d60844135401d8ae602ac5d0401988de13c406a4007800e27342928009029a1d5c01c805d03be0752003c0d700120064094801d00be001c267813510b500660bd80d7025e001c07580af0eae15cc086885309e203da003c17b01ae002409d8193003a08ec00b400187560ecc02d803b12860024107809505d2001c153803710461f5441587c90032044c04680b90b9600040a98155002615cc40a405b8ffa00ec16f4051801201e40b6403b801201940f7812a801b11243934009801a014406b814b07660ea4004803b00b620fc060829b017e018411e810f1699016e0288009001a0ea4013814b062e02ec10280bf021e2acc5a6403b801a0ecc013805100c6016c18b803a80c700340a580fb0af215dc01380990122046400b4009801a009c0318317017e002405d83b300a2061c033800d004e018c18b80bf013601440e78205017600240c3846b1699018e00683b30296014436e883f01d604c4234819d039e026c05f806100c60494283825e80e70b4411f405185ba0032024c83f04a6021a01dc24f0116093401d404582b6037a019c083024e0652015c3730e15007e1b9814702b613b41168044802f035c03b40158242095c0d2814f0116005c04487f30faa1fac059810900e620fc41184990922004c417834b03ae16fc2db801501c21eea006c0270e4e00341368027016a035c0358403003e081405d8bb504a600ac02884f515fd00ae0988101156e1f4200fc06b005607f409880a10092007c09087d0805700cc015805080d70dcc08d808a80a305cc067813911a22a8c3fe404982020284565898a805708443d687bf056200aa019c45502e5007e0bd80c30475005e2bb857901d61c24044400d803e009c006837301160364009822b03d220840f881f6801b00cc1368403004e007c09b8017031e07740c68ab10316071c02e8065104200341bc82e9037e06ec41f84bf01e60cdc12d80eb013e059407c87f2802f100c00b819b00a2028427a80eb0f72019c066833e802f004c09b81211042162c0df81bb02fe005c01f403384da100c013801f02ce0164115824901e204840198b4d13d211c40248b91107d0126201831700d626dc1bc8251009208b406d80d70831036606c878102fe1d1a06cc36b01b103de1b9808b01ee03cc36741d5928e133c48c401f8eae00dc00f81d5128e133a0eac02702f609b411b823b03a909b606b826c84bf04dc12f426d804e01da067caa1019d097e4108081037d03de1b5825f04da03dc0f9891281572ea40558b5284db0b041b587888077247401d882483e30dac0f841ff828604c43c341f183fe07c43a4426b82422d32134c7830f31099e0be82170301096610c81c281e313c426740c38aee15e40614017802e03c2033c01704b1003e033800e815302a40074183802e060a0ffc01703fd04ee09d800e84cb005c179407b802e01ea07fc0ff001d00fe01f800e8203040400741ef802e07ba068c01701a1098e00b8b82814f005c053800e808f005c023403d807a003a12ec33d001d01be037800e84ab005c4884253802e0a620a7c017029d092e00b89b2837b005c0de424984d2003a122c017054108f600b899e815f02bc007423b802e09f2115c28f001d089e135800e8423)) (q (ReplayFast.packedGroup 6 0x91455187330282001c4274013804a150a008c0030e6e02d400885cf16d9004609c80b6800f003400884bf01ae001c3968713058a004c00a883d046e22e200ac8630eae1f3a009c72d0e260b14052885b00260b5c3ab8211019e200a009c8f5107a01fc0674007802212fc06b816902e602b44c480070f9e216c04b819b0e5a1c4c111897f0e09004623f84f71742282c2758573040611f4074400380060022000c04f0001003e10e8000801b041c000400b842e0002003c0e5000100160008107008e000408a8027000a004c00780030266088c2018401025a002a002c0130286001c2bf800d0af62a8c000802704c6004c0fd80070012000c007813301ea00340ab81ad002a06d41c0857f00ea068c4df82f9025a0014001872706fa05cc16b8011042900560a18652801b00040048003004e04cc003825504c6004c0fd80ed0afe003c0b981ad02860eac00683b304722a34141819f048626fc0a28303095d003600080150011001e00080e502ca001c0008013001e05cc013826303f604cc257817b0bf606c408b8104800f035c00080090442138c013800f025a05ac0d080070e4e2974203800d04b2285a006c1430a4a0e9c2534007800204b4072800f004e004c00481a102d6086427181b506fa074400680070cad003609f800d161900561d382588027035c0008027026603940cd800f05ae0004013814f022a000c12a813304ae03940a18aa3000a0e9c1d983ab05ce096411c8b55009a18dc04b8375044603bc0f240118c2e08343d986c6801706840b5821b002228fc0058a5c80231e240038a1c801f035c0008115004e003c225801109e601bc5d980a1006a0152008c001022a050c275828b13861a6433d81b70039003e0138132801b04fc0f986d08017102c13440038002006c0058003043a00341d2817c801700041d7821f02f9000e0a6801b00260eec0088001020e035c001800f0536084c005864f10c61d5c00a84ae8027000400180d7001e193c43182d70eae041c1d48a8d0022100c00b401181ae000c3ab80128007000400c80d7020e009c0ad8003176a029c1b982050042064c0dc8011074a05f410e801e8023000401380030042064c00c81b90036041c5da80a7001e08140c0800d0412004440c87908043006c0a685250a4e0034010866302f90086000801b001a000c013820506e6029c083815b176a035c10f801f802202f43c840118002041c0018bb5004e081425740038002006c00c8107004e056c0a6800502f62a8c11b89cd006e2624001801f00221494293800d0e3e087c1dd802104250046000801b000a262400f80370006273411b8aa302f6006408380270022008c0be83a5001a0082011c0010022006c0028989003e00dc00189cd046e2a8c0bd8019020e009c10e802181b603f40e2859101c5006e000815b075619840d7821702f900460008213042a099a007c0010042007c4c4801901ae041c0ad814d041e270c12e844d09d61a640a8803d037205040078ab903320564592862d040e00a4029804300d21f640008107109600fc40788410fc60d1c0a4400f80020974083803d089a05044e18699082200640dc801f005a056c0a8879d09d600844c480d7004e083c0b881db1446032c0d2801b14fe1964109899b001e036c123806901ba1ed43b187e3002201042dd85ad011e1f62010c001003e035c0838121036606f40b78ab91386113426f80cb0ca9007e00081070515007600081070896047200cc15b01a5004e01381330162216c00987c0802f0004013815b043a12bc090814f00ae03142114015804e053c054824b01f9004e01380c4801b000410e81e302c5002608a8000800b00040838834800300143ab8001000a056c00681fd02a200240a6801302ce089c0b081c1074a11a410480c704e208540148b250ae611bc23882d10662072409080f30d89004e013806b001200040028167001a11a40a681ed039e08d2006c00102b6002402c804b01ae001452b82d7004e01dc0cd81a30145002e07f80da800b035c013800b014a00140098049107e04b400a8001004e00341bc807d062e0dcc0ad8009029a0e9410a802901fa0b440e281e0802b00240008027001602940028013107e0dcc00682b506f201f400a8017044a059c0a6816103f22dba00bc00102ce00240a6817d02c60ebc1d2832904660584017820b02be16f200ac001001200540e6822e802b0004013800902520014009883f001a0de403e8049025a002c0528015019203f442d40158002009c006837900fa0c5c1b9815b03c2071407e80db003d004e002800102b6002433083a7075600540c9817d056e032403940058002009c0b3815b0012001437e80310766005411782b70e4a0acc03540058002059c4c489cd0012053400b8013007200dc02e800501ce06240ca8163091a0e940d540178002009c019808b00320bac00b401991da06444894017922a0644477400b8002009c00580330116005c11b806d1161005e00081671312273411b80310c45002e3e48001004e056c4fe8015107e002c1b980bd128d00560008167008a12441d5819480172ce40588001004e056c0158049033605d400587fc801b10a41ae81948017009c1324001804e0002003c2c505821c0a000c017001600040068007001200541148453018e002200ac009029a) (ReplayFast.packedGroup 2 0x3400080030e6e098405a400181ae004401387270012053442d80b5027200140038001098a1cb422581350fda002c007811c8003035c01380110012001439380b50272216c05280850002100c009400781ae000c39b872702d61ccc0a08241041a0212002c003000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17294 : (runProg 6 (evenMask 217) (s17294,get4 s17294 0) p17294).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h56 h64 h76 h84 h90 h93 h100 h107 h108 h117 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4301 u26 26) u56 56) u90 90) u120 120)
  have u67 := (R (R (R (R Z4302 u26 26) u56 56) u90 90) u120 120)
  have u5 := (R (R (R (R Z4303 u26 26) u56 56) u90 90) u120 120)
  have u69 := (R (R (R (R Z4304 u26 26) u56 56) u90 90) u120 120)
  have u12 := (R (R (R (R (R Z4796 u26 26) u56 56) u76 76) u90 90) u120 120)
  have u20 := (R (R (R (R (R Z5085 u26 26) u56 56) u84 84) u90 90) u120 120)
  have u29 := (R (R (R (R (R Z5337 u26 26) u56 56) u90 90) u93 93) u120 120)
  have u36 := (R (R (R (R (R Z5360 u26 26) u56 56) u90 90) u100 100) u120 120)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s17294 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z6803 u4 4),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R (R Z1233 u84 84) u120 120),(R u126 Z2393 126),Z3661⟩,⟨⟨(R u71 Z366 71),Z6941,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2619,Z4956⟩,⟨⟨Z701,(R Z7589 u28 28),Z701,Z701⟩,(R u117 Z1900 117),(R u117 Z2866 117),(R (R Z5366 u26 26) u90 90)⟩,⟨Z954,(R u121 (R u107 Z2112 107) 121),(R u126 Z3209 126),(R (R Z5744 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z6839 u4 4) u28 28),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1375,(R u107 Z2439 107),Z3757⟩,⟨⟨(R u65 Z431 65),(R Z7072 u28 28),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1655,Z2657,Z5014⟩,⟨⟨(R u71 Z745 71),(R Z7743 u28 28),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1946,(R u121 Z2956 121),(R (R Z5396 u26 26) u90 90)⟩,⟨(R u117 Z1062 117),(R u108 Z2177 108),(R u126 Z3302 126),(R (R Z5872 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z6867 u4 4),(R Z268 u5 5),(R Z268 u5 5)⟩,(R (R Z1443 u76 76) u90 90),(R u108 Z2498 108),Z3859⟩,⟨⟨(R u12 Z547 12),Z7293,(R u12 Z547 12),(R u12 Z547 12)⟩,(R u36 Z1723 36),(R u36 Z2680 36),(R (R Z5198 u26 26) u90 90)⟩,⟨Z794,Z1975,(R u57 Z3029 57),(R (R Z5440 u56 56) u120 120)⟩,⟨Z1123,(R u108 (R u107 Z2274 107) 108),Z3384,(R Z6733 u4 4)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z6893,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u29 Z1557 29),Z2581,Z3882⟩,⟨⟨Z654,(R Z7448 u28 28),Z654,Z654⟩,Z1765,(R (R u117 Z2771 117) u125 125),(R (R Z5319 u26 26) u90 90)⟩,⟨(R u65 Z851 65),(R u71 Z2018 71),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z5614 u56 56) u120 120)⟩,⟨(R u71 Z1165 71),(R u62 Z2356 62),Z3575,(R Z6774 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6811 u4 4),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u121 Z1276 121),Z2403,Z3677⟩,⟨⟨(R u71 Z370 71),(R Z6972 u28 28),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1637,Z2640,Z4981⟩,⟨⟨(R u7 Z710 7),(R Z7594 u28 28),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u117 Z1911 117),(R u57 Z2933 57),(R (R Z5372 u26 26) u90 90)⟩,⟨(R (R Z966 u67 67) u84 84),(R u121 (R u107 Z2121 107) 121),(R (R Z3232 u61 61) u64 64),(R (R Z5771 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z6843 u4 4) u28 28),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1381,(R u107 Z2444 107),Z3762⟩,⟨⟨(R u12 Z453 12),(R Z7097 u28 28),(R u12 Z453 12),(R u12 Z453 12)⟩,(R u1 Z1663 1),Z2661,(R (R Z5033 u56 56) u120 120)⟩,⟨(R u71 Z751 71),Z1952,(R u121 Z2963 121),(R (R Z5401 u26 26) u90 90)⟩,⟨Z1079,(R u108 (R u107 Z2219 107) 108),Z3319,(R Z6533 u28 28)⟩⟩,⟨⟨⟨Z288,(R Z6875 u4 4),Z288,Z288⟩,(R u29 Z1461 29),(R u57 Z2509 57),Z3863⟩,⟨⟨(R u29 Z609 29),Z7302,(R u29 Z609 29),(R u29 Z609 29)⟩,Z1743,Z2694,Z5209⟩,⟨Z804,(R u7 Z1986 7),(R u121 Z3046 121),Z5463⟩,⟨Z1127,(R Z2316 u61 61),Z3390,(R (R Z6738 u4 4) u28 28)⟩⟩,⟨⟨⟨Z334,Z6898,Z334,Z334⟩,Z1586,Z2589,(R (R Z4937 u26 26) u90 90)⟩,⟨⟨(R Z676 u30 30),(R Z7512 u28 28),(R Z676 u30 30),(R Z676 u30 30)⟩,(R (R Z1814 u67 67) u100 100),(R u62 Z2792 62),(R (R (R (R Z5324 u26 26) u56 56) u90 90) u120 120)⟩,⟨Z864,Z2030,(R u108 Z3116 108),(R (R Z5635 u56 56) u120 120)⟩,⟨(R u71 Z1172 71),(R u62 Z2364 62),Z3593,(R Z6782 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z6817 u4 4),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1358,(R u107 Z2428 107),Z3710⟩,⟨⟨(R u65 Z415 65),(R Z6995 u28 28),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1643,Z2645,Z4986⟩,⟨⟨(R u7 Z722 7),(R Z7633 u28 28),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1925,(R u57 Z2945 57),(R (R Z5377 u26 26) u90 90)⟩,⟨(R u20 Z971 20),(R u121 Z2128 121),Z3254,(R (R Z5829 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R Z6854 u4 4),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,Z1389,Z2463,Z3778⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z7129 u28 28),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,(R u65 Z1692 65),Z2665,Z5041⟩,⟨(R u12 Z770 12),Z1957,(R u62 (R u57 Z2971 57) 62),(R (R Z5407 u26 26) u90 90)⟩,⟨(R Z1097 u30 30),(R u108 (R u107 Z2223 107) 108),Z3333,(R Z6716 u4 4)⟩⟩,⟨⟨⟨Z293,Z6884,Z293,Z293⟩,(R (R (R u29 Z1472 29) u30 30) u61 61),(R u121 Z2542 121),Z3874⟩,⟨⟨Z638,(R Z7401 u28 28),Z638,Z638⟩,Z1756,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R Z5274 u56 56) u120 120)⟩,⟨(R Z810 u76 76),(R u7 Z1995 7),(R u121 (R u107 Z3056 107) 121),Z5487⟩,⟨(R u7 Z1135 7),(R Z2342 u125 125),Z3437,(R Z6751 u4 4)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z6918,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1598,Z2602,(R (R Z4944 u26 26) u90 90)⟩,⟨⟨Z683,(R Z7526 u28 28),Z683,Z683⟩,(R u36 Z1830 36),(R u126 Z2815 126),(R (R Z5344 u26 26) u90 90)⟩,⟨(R (R Z911 u84 84) u90 90),Z2071,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R Z5650 u56 56) u120 120)⟩,⟨(R u20 Z1187 20),(R u126 Z2377 126),Z3615,(R Z6786 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z6830 u4 4),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1369,(R u107 Z2434 107),Z3735⟩,⟨⟨(R u65 Z424 65),(R Z7058 u28 28),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1650,Z2649,Z5005⟩,⟨⟨(R u71 Z736 71),(R Z7695 u28 28),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1936,(R u121 Z2951 121),(R (R Z5390 u26 26) u90 90)⟩,⟨(R (R u20 (R Z995 u4 4) 20) u28 28),(R Z2162 u44 44),(R Z3263 u125 125),(R (R Z5851 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u76 76) u84 84) u100 100),(R Z6858 u4 4),(R (R (R (R Z192 u67 67) u76 76) u84 84) u100 100),(R (R (R (R Z192 u67 67) u76 76) u84 84) u100 100)⟩,Z1393,(R u108 Z2485 108),Z3830⟩,⟨⟨(R (R Z519 u3 3) u43 43),Z7150,(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,(R u65 Z1701 65),(R u20 Z2670 20),(R (R Z5054 u56 56) u120 120)⟩,⟨(R u12 Z777 12),Z1971,Z3018,(R (R Z5417 u26 26) u90 90)⟩,⟨Z1108,(R u107 Z2230 107),Z3373,(R Z6720 u4 4)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z6889,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R (R Z1547 u90 90) u93 93),(R u121 (R u117 Z2550 117) 121),Z3878⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z7421,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,(R Z1760 u100 100),(R (R u117 Z2766 117) u125 125),(R (R Z5311 u56 56) u120 120)⟩,⟨(R u65 Z843 65),(R u71 Z2010 71),(R u121 (R u107 Z3060 107) 121),Z5502⟩,⟨(R u7 Z1149 7),(R Z2347 u125 125),Z3512,(R Z6762 u4 4)⟩⟩,⟨⟨⟨(R u71 Z362 71),Z6930,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1603 u93 93),Z2610,(R (R (R (R Z4949 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨Z695,Z7559,Z695,Z695⟩,Z1871,(R u117 Z2862 117),(R (R Z5350 u26 26) u90 90)⟩,⟨(R Z915 u90 90),(R (R Z2081 u100 100) u120 120),(R u126 Z3203 126),(R (R Z5735 u56 56) u120 120)⟩,⟨Z1222,(R u126 Z2386 126),Z3644,(R Z6794 u4 4)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z6804 u4 4),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1234 u84 84) u120 120),(R u126 Z2394 126),Z3663⟩,⟨⟨(R u71 Z367 71),Z6944,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2620,Z4958⟩,⟨⟨Z702,(R Z7590 u28 28),Z702,Z702⟩,Z1902,Z2868,(R (R Z5367 u26 26) u90 90)⟩,⟨Z958,(R u121 Z2115 121),(R u126 (R Z3210 u125 125) 126),(R (R Z5751 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z6840 u4 4) u28 28),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1376,(R u107 Z2440 107),Z3758⟩,⟨⟨Z436,Z7073,Z436,Z436⟩,Z1656,Z2658,(R (R Z5018 u56 56) u120 120)⟩,⟨⟨(R u71 Z746 71),(R Z7749 u28 28),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1949,(R u121 Z2957 121),(R (R Z5397 u26 26) u90 90)⟩,⟨(R (R Z1070 u69 69) u93 93),Z2187,(R u126 Z3303 126),Z6030⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z6868 u4 4),(R Z269 u5 5),(R Z269 u5 5)⟩,(R (R (R Z1444 u76 76) u84 84) u90 90),Z2500,Z3860⟩,⟨⟨(R (R (R u12 (R Z571 u4 4) 12) u28 28) u44 44),(R Z7297 u28 28),(R (R (R u12 (R Z571 u4 4) 12) u28 28) u44 44),(R (R (R u12 (R Z571 u4 4) 12) u28 28) u44 44)⟩,(R u36 Z1724 36),(R u20 Z2681 20),(R (R Z5201 u26 26) u90 90)⟩,⟨Z798,Z1976,(R u57 Z3031 57),Z5441⟩,⟨Z1124,(R u108 (R (R Z2294 u76 76) u100 100) 108),Z3385,(R Z6734 u4 4)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z6894,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1560,Z2582,Z3883⟩,⟨⟨Z657,Z7481,Z657,Z657⟩,(R (R Z1791 u3 3) u43 43),Z2772,(R (R Z5320 u26 26) u90 90)⟩,⟨(R u65 Z853 65),(R u71 Z2019 71),(R (R (R Z3097 u28 28) u44 44) u64 64),Z5616⟩,⟨(R u71 Z1167 71),(R u62 Z2358 62),Z3579,(R Z6777 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6813 u4 4),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u121 Z1277 121),Z2404,Z3696⟩,⟨⟨Z387,(R Z6982 u28 28),Z387,Z387⟩,Z1638,Z2642,Z4983⟩,⟨⟨(R u7 Z713 7),(R Z7595 u28 28),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u117 Z1914 117),(R u57 Z2939 57),(R (R Z5374 u26 26) u90 90)⟩,⟨(R (R Z967 u67 67) u84 84),(R u121 (R u107 Z2123 107) 121),(R (R Z3233 u61 61) u64 64),(R (R Z5780 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z6845 u4 4) u28 28),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1384,(R u107 Z2446 107),Z3763⟩,⟨⟨Z473,Z7102,Z473,Z473⟩,(R u1 Z1666 1),Z2662,Z5037⟩,⟨Z754,Z1953,(R (R u121 Z2964 121) u125 125),(R (R Z5402 u26 26) u90 90)⟩,⟨Z1082,(R u108 (R u107 Z2220 107) 108),Z3322,(R Z6562 u28 28)⟩⟩,⟨⟨⟨Z289,(R Z6876 u4 4),Z289,Z289⟩,(R (R (R u29 Z1469 29) u30 30) u61 61),(R u121 Z2535 121),Z3864⟩,⟨⟨(R u29 Z615 29),Z7305,(R u29 Z615 29),(R u29 Z615 29)⟩,Z1744,(R (R Z2713 u100 100) u120 120),Z5221⟩,⟨(R Z806 u76 76),(R u7 Z1987 7),(R u121 (R u107 Z3047 107) 121),(R (R Z5470 u56 56) u120 120)⟩,⟨Z1128,(R Z2318 u61 61),Z3424,(R Z6739 u4 4)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z6899,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1588,Z2590,(R (R Z4939 u26 26) u90 90)⟩,⟨⟨Z680,Z7517,Z680,Z680⟩,(R u36 Z1819 36),(R u126 (R u117 Z2803 117) 126),(R (R Z5326 u26 26) u90 90)⟩,⟨(R u20 Z877 20),(R u36 Z2041 36),(R u108 Z3117 108),Z5637⟩,⟨(R u71 Z1174 71),(R u62 Z2365 62),Z3595,(R (R Z6783 u4 4) u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z6818 u4 4),(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1363 u28 28),Z2430,Z3713⟩,⟨⟨(R u65 Z418 65),(R Z6996 u28 28),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1644,Z2646,(R (R Z4988 u56 56) u120 120)⟩,⟨⟨(R u7 Z723 7),(R Z7689 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1928,(R u57 Z2947 57),(R (R (R (R Z5379 u26 26) u56 56) u90 90) u120 120)⟩,⟨(R u20 Z974 20),Z2136,(R Z3258 u125 125),(R (R Z5836 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u76 76) u100 100),(R Z6855 u4 4),(R (R (R Z189 u67 67) u76 76) u100 100),(R (R (R Z189 u67 67) u76 76) u100 100)⟩,Z1390,(R (R Z2475 u44 44) u64 64),Z3780⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z7130 u28 28),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,(R u65 Z1694 65),Z2666,(R (R Z5044 u56 56) u120 120)⟩,⟨(R u12 Z771 12),Z1961,(R u126 (R u121 Z2992 121) 126),(R (R (R (R Z5409 u26 26) u56 56) u90 90) u120 120)⟩,⟨Z1103,(R u108 (R u107 Z2224 107) 108),Z3337,(R Z6717 u4 4)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6886,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u126 Z1541 126),(R u121 (R u117 Z2544 117) 121),Z3875⟩,⟨⟨(R (R Z646 u69 69) u93 93),Z7409,(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,Z1757,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R Z5295 u56 56) u120 120)⟩,⟨(R u1 Z814 1),(R u7 Z1996 7),(R u121 Z3057 121),(R (R Z5491 u56 56) u120 120)⟩,⟨(R u7 Z1137 7),(R Z2344 u125 125),Z3439,(R Z6753 u4 4)⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z6922 u28 28),(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1600 u93 93),Z2605,(R (R Z4945 u26 26) u90 90)⟩,⟨⟨Z689,(R Z7529 u28 28),Z689,Z689⟩,(R (R u36 Z1839 36) u44 44),(R u126 Z2816 126),(R (R Z5345 u26 26) u90 90)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z2077 u100 100) u120 120),(R u126 Z3200 126),Z5710⟩,⟨(R u20 Z1193 20),(R u126 Z2380 126),Z3616,(R Z6788 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z6834 u4 4),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1370,Z2435,Z3737⟩,⟨⟨(R u65 Z427 65),Z7059,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1651,Z2651,Z5010⟩,⟨⟨(R u71 Z739 71),Z7725,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1937,(R u121 Z2952 121),(R (R Z5391 u26 26) u90 90)⟩,⟨Z1023,(R u108 Z2164 108),(R u126 Z3291 126),(R (R Z5854 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R Z6860 u4 4),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,Z1427,Z2489,Z3835⟩,⟨⟨(R u107 Z535 107),(R Z7217 u28 28),(R u107 Z535 107),(R u107 Z535 107)⟩,(R u65 Z1703 65),(R u36 Z2674 36),(R (R Z5055 u56 56) u120 120)⟩,⟨Z778,Z1972,(R u57 Z3019 57),Z5432⟩,⟨Z1110,(R u107 Z2241 107),Z3375,(R (R Z6721 u4 4) u28 28)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z6890,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1553,(R u121 (R u117 Z2551 117) 121),Z3879⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z7442,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,(R Z1761 u100 100),(R (R u117 Z2767 117) u125 125),(R (R Z5314 u26 26) u90 90)⟩,⟨(R u65 Z845 65),(R u71 Z2012 71),Z3071,Z5600⟩,⟨(R u71 Z1158 71),Z2348,Z3528,(R Z6764 u4 4)⟩⟩,⟨⟨⟨(R u71 Z363 71),Z6932,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1605 u93 93),Z2611,(R (R Z4950 u26 26) u90 90)⟩,⟨⟨Z696,(R Z7578 u28 28),Z696,Z696⟩,(R (R Z1894 u5 5) u53 53),(R u117 Z2863 117),(R (R Z5351 u26 26) u90 90)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z2082 u100 100) u120 120),(R u126 Z3206 126),Z5736⟩,⟨(R Z1229 u84 84),(R u126 Z2388 126),Z3645,(R Z6795 u4 4)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z6807 u4 4),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1235,Z2396,Z3672⟩,⟨⟨(R u71 Z368 71),(R Z6949 u28 28),(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2623,(R (R Z4963 u56 56) u120 120)⟩,⟨⟨Z703,(R Z7591 u28 28),Z703,Z703⟩,(R u117 Z1903 117),Z2869,(R (R (R (R Z5370 u26 26) u56 56) u90 90) u120 120)⟩,⟨Z961,(R u121 Z2117 121),Z3211,Z5761⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z6841 u4 4) u28 28),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1378,Z2441,Z3759⟩,⟨⟨Z440,Z7077,Z440,Z440⟩,Z1658,Z2659,Z5020⟩,⟨⟨(R u71 Z748 71),(R Z7752 u28 28),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1950,(R u121 Z2961 121),(R (R Z5398 u26 26) u90 90)⟩,⟨Z1076,(R u108 (R u107 Z2216 107) 108),(R u126 Z3306 126),(R Z6130 u28 28)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z6869 u4 4),(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R Z1445 u76 76) u84 84),Z2504,Z3861⟩,⟨⟨(R (R (R u12 (R Z572 u4 4) 12) u28 28) u44 44),Z7298,(R (R (R u12 (R Z572 u4 4) 12) u28 28) u44 44),(R (R (R u12 (R Z572 u4 4) 12) u28 28) u44 44)⟩,(R u36 Z1726 36),(R u36 (R u20 Z2682 20) 36),(R (R (R (R Z5205 u26 26) u56 56) u90 90) u120 120)⟩,⟨Z799,(R u7 Z1981 7),(R u57 Z3033 57),Z5456⟩,⟨Z1125,Z2295,Z3386,(R Z6735 u4 4)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z6895,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u29 Z1566 29),Z2584,Z3885⟩,⟨⟨Z663,(R Z7491 u28 28),Z663,Z663⟩,(R u107 Z1802 107),(R u62 Z2789 62),(R (R Z5321 u26 26) u90 90)⟩,⟨(R u65 Z854 65),(R u71 Z2022 71),(R u108 Z3105 108),Z5631⟩,⟨(R u71 Z1169 71),(R u62 Z2360 62),Z3589,(R Z6779 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z6815 u4 4),(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1282 u90 90) u93 93),(R Z2423 u43 43),Z3707⟩,⟨⟨(R u1 Z389 1),(R Z6992 u28 28),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1639,Z2643,Z4984⟩,⟨⟨(R u7 Z714 7),(R Z7596 u28 28),(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1919 u69 69),(R u57 Z2940 57),(R (R Z5375 u26 26) u90 90)⟩,⟨(R (R Z968 u67 67) u84 84),(R u121 (R u107 Z2125 107) 121),(R (R Z3234 u61 61) u64 64),(R (R Z5787 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z6846 u4 4) u28 28),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1386,Z2454,Z3764⟩,⟨⟨Z484,(R Z7118 u28 28),Z484,Z484⟩,(R u1 Z1672 1),Z2663,(R (R Z5039 u56 56) u120 120)⟩,⟨Z758,Z1954,(R u62 (R u57 Z2966 57) 62),(R (R (R (R Z5405 u26 26) u56 56) u90 90) u120 120)⟩,⟨Z1088,(R u108 (R u107 Z2221 107) 108),Z3326,(R Z6713 u4 4)⟩⟩,⟨⟨⟨Z290,(R Z6881 u4 4),Z290,Z290⟩,(R (R (R u29 Z1470 29) u30 30) u61 61),(R u121 (R u117 Z2538 117) 121),Z3866⟩,⟨⟨Z629,Z7398,Z629,Z629⟩,Z1746,(R (R Z2714 u84 84) u120 120),Z5246⟩,⟨(R Z807 u76 76),(R u7 Z1990 7),(R u121 Z3048 121),Z5472⟩,⟨Z1129,(R Z2320 u61 61),Z3425,(R Z6743 u4 4)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z6900,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1589,Z2596,(R (R Z4941 u26 26) u90 90)⟩,⟨⟨Z681,(R Z7523 u28 28),Z681,Z681⟩,(R u36 Z1821 36),(R u126 (R u117 Z2806 117) 126),(R (R Z5341 u26 26) u90 90)⟩,⟨Z897,(R Z2054 u56 56),Z3119,(R (R Z5644 u56 56) u120 120)⟩,⟨(R u71 Z1175 71),(R u62 Z2367 62),Z3596,(R Z6784 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z6819 u4 4) u28 28),(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1364 u28 28),Z2431,Z3715⟩,⟨⟨(R u65 Z421 65),Z7029,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1646,Z2647,Z4990⟩,⟨⟨(R u7 Z725 7),(R Z7690 u28 28),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1930,(R (R u57 Z2948 57) u61 61),(R (R Z5380 u26 26) u90 90)⟩,⟨(R u20 Z977 20),(R Z2157 u44 44),(R Z3259 u125 125),(R (R Z5844 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u84 84) u100 100),(R Z6856 u4 4),(R (R (R Z190 u67 67) u84 84) u100 100),(R (R (R Z190 u67 67) u84 84) u100 100)⟩,Z1391,(R (R Z2477 u44 44) u64 64),Z3782⟩,⟨⟨(R Z491 u90 90),(R Z7132 u28 28),(R Z491 u90 90),(R Z491 u90 90)⟩,(R u65 Z1695 65),Z2668,Z5046⟩,⟨Z774,Z1963,(R u126 (R u121 Z2996 121) 126),(R (R (R (R Z5415 u26 26) u56 56) u90 90) u120 120)⟩,⟨Z1105,(R u108 (R u107 Z2225 107) 108),Z3339,(R Z6718 u4 4)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z6887,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u126 Z1542 126),(R u121 Z2547 121),Z3876⟩,⟨⟨(R Z647 u69 69),Z7412,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1758,(R u117 Z2757 117),(R (R Z5300 u56 56) u120 120)⟩,⟨(R u1 Z817 1),(R u7 Z1997 7),(R u121 (R u107 Z3058 107) 121),Z5493⟩,⟨(R u7 Z1139 7),(R Z2345 u125 125),Z3452,(R (R Z6754 u4 4) u28 28)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z6923,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1601 u93 93),Z2607,(R (R Z4946 u26 26) u90 90)⟩,⟨⟨Z692,Z7544,Z692,Z692⟩,(R (R u36 (R Z1840 u4 4) 36) u44 44),(R u126 Z2818 126),(R (R Z5346 u26 26) u90 90)⟩,⟨(R Z913 u84 84),(R (R Z2079 u100 100) u120 120),(R u126 Z3201 126),(R (R Z5714 u56 56) u120 120)⟩,⟨(R Z1206 u56 56),(R u126 Z2382 126),Z3619,(R Z6791 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z6837 u4 4),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1372,Z2437,Z3739⟩,⟨⟨(R u65 Z428 65),Z7063,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1652,Z2652,Z5011⟩,⟨⟨(R u71 Z740 71),(R Z7741 u28 28),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1940,(R u121 Z2953 121),(R (R (R (R Z5394 u26 26) u56 56) u90 90) u120 120)⟩,⟨(R u117 Z1053 117),Z2171,(R u126 Z3293 126),(R (R Z5860 u56 56) u120 120)⟩⟩,⟨⟨⟨Z247,(R Z6861 u4 4),Z247,Z247⟩,(R (R (R Z1441 u76 76) u84 84) u90 90),(R u108 Z2493 108),Z3854⟩,⟨⟨(R u107 Z538 107),(R Z7248 u28 28),(R u107 Z538 107),(R u107 Z538 107)⟩,Z1706,(R u20 Z2675 20),(R (R Z5193 u26 26) u90 90)⟩,⟨Z787,Z1973,(R u57 Z3020 57),Z5433⟩,⟨Z1115,(R u108 (R u107 Z2269 107) 108),Z3380,(R Z6729 u4 4)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z6891 u28 28),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u29 Z1554 29),Z2560,Z3880⟩,⟨⟨Z652,(R Z7444 u28 28),Z652,Z652⟩,(R Z1762 u100 100),(R (R u117 Z2769 117) u125 125),(R (R Z5316 u26 26) u90 90)⟩,⟨(R u65 Z847 65),(R u71 Z2013 71),(R (R Z3092 u44 44) u64 64),Z5607⟩,⟨(R u71 Z1161 71),(R u62 Z2351 62),Z3550,(R (R Z6769 u4 4) u28 28)⟩⟩,⟨⟨⟨(R u71 Z364 71),(R Z6936 u28 28),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1606,Z2612,(R (R Z4951 u26 26) u90 90)⟩,⟨⟨Z699,Z7583,Z699,Z699⟩,(R (R Z1897 u5 5) u53 53),(R u117 Z2864 117),(R (R Z5363 u26 26) u90 90)⟩,⟨Z917,Z2083,(R u126 Z3207 126),Z5737⟩,⟨(R (R Z1230 u84 84) u120 120),(R u126 Z2390 126),Z3654,(R (R Z6796 u4 4) u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R (R Z6808 u4 4) u28 28),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u57 (R u29 Z1248 29) 57),Z2401,Z3675⟩,⟨⟨(R u71 Z369 71),(R Z6961 u28 28),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1633,Z2632,Z4980⟩,⟨⟨Z704,(R Z7592 u28 28),Z704,Z704⟩,(R u117 Z1905 117),(R Z2876 u120 120),(R (R Z5371 u26 26) u90 90)⟩,⟨(R (R Z964 u67 67) u84 84),(R u121 Z2119 121),Z3231,(R (R Z5765 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z6842 u4 4) u28 28),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1379,Z2443,Z3760⟩,⟨⟨(R u12 Z451 12),(R Z7085 u28 28),(R u12 Z451 12),(R u12 Z451 12)⟩,Z1659,Z2660,Z5029⟩,⟨⟨(R u71 Z749 71),(R Z7760 u28 28),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1951,(R u121 Z2962 121),(R (R (R (R Z5400 u26 26) u56 56) u90 90) u120 120)⟩,⟨Z1077,(R u108 (R u107 Z2217 107) 108),(R Z3315 u120 120),(R Z6410 u28 28)⟩⟩,⟨⟨⟨Z287,(R Z6872 u4 4),Z287,Z287⟩,(R (R (R Z1446 u76 76) u84 84) u90 90),Z2507,Z3862⟩,⟨⟨Z599,Z7301,Z599,Z599⟩,Z1729,(R u36 (R u20 Z2686 20) 36),(R (R Z5207 u26 26) u90 90)⟩,⟨Z800,(R u7 Z1984 7),(R u121 Z3045 121),(R (R Z5461 u56 56) u120 120)⟩,⟨Z1126,Z2310,Z3388,(R Z6737 u4 4)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z6896,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1585,Z2586,(R (R Z4921 u26 26) u90 90)⟩,⟨⟨(R Z675 u30 30),(R Z7502 u28 28),(R Z675 u30 30),(R Z675 u30 30)⟩,(R u107 Z1805 107),(R u62 Z2790 62),(R (R Z5322 u26 26) u90 90)⟩,⟨(R u65 Z856 65),(R u71 Z2023 71),(R u108 Z3114 108),Z5633⟩,⟨(R u71 Z1171 71),(R u62 Z2362 62),Z3591,(R Z6780 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z6816 u4 4),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,Z1341,(R Z2427 u43 43),Z3708⟩,⟨⟨(R u1 Z398 1),(R Z6993 u28 28),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1640,Z2644,Z4985⟩,⟨⟨(R u7 Z716 7),Z7625,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1924,(R u57 Z2941 57),(R (R Z5376 u26 26) u90 90)⟩,⟨(R Z969 u67 67),(R u121 Z2126 121),Z3242,(R (R Z5820 u56 56) u120 120)⟩⟩,⟨⟨⟨Z87,(R (R Z6847 u4 4) u28 28),Z87,Z87⟩,Z1388,Z2458,Z3776⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z7128 u28 28),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,(R u65 Z1689 65),Z2664,Z5040⟩,⟨(R u12 Z764 12),Z1956,(R u62 (R u57 Z2970 57) 62),(R (R Z5406 u26 26) u90 90)⟩,⟨Z1092,(R u108 (R u107 Z2222 107) 108),Z3328,(R Z6715 u4 4)⟩⟩,⟨⟨⟨Z291,(R Z6883 u4 4),Z291,Z291⟩,(R (R (R u29 Z1471 29) u30 30) u61 61),(R u121 Z2541 121),Z3868⟩,⟨⟨Z632,Z7400,Z632,Z632⟩,Z1755,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R Z5265 u56 56) u120 120)⟩,⟨(R Z809 u76 76),(R u7 Z1992 7),(R u121 Z3055 121),(R (R Z5485 u56 56) u120 120)⟩,⟨(R u7 Z1132 7),Z2336,Z3434,(R Z6746 u4 4)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z6917,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1597,Z2598,(R (R Z4942 u26 26) u90 90)⟩,⟨⟨Z682,(R Z7524 u28 28),Z682,Z682⟩,(R u36 Z1824 36),(R u126 (R u117 Z2807 117) 126),(R (R Z5342 u26 26) u90 90)⟩,⟨Z909,Z2058,(R u62 Z3191 62),Z5646⟩,⟨Z1182,(R u62 Z2368 62),Z3613,(R Z6785 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z6829 u4 4) u28 28),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1368,(R u107 Z2433 107),Z3733⟩,⟨⟨(R u65 Z422 65),Z7054,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1649,Z2648,Z5002⟩,⟨⟨(R u71 Z733 71),(R Z7692 u28 28),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1934,(R u121 Z2949 121),(R (R Z5381 u26 26) u90 90)⟩,⟨(R u20 Z983 20),(R Z2159 u44 44),(R Z3260 u125 125),(R (R Z5850 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R (R (R Z191 u67 67) u76 76) u84 84) u100 100),(R Z6857 u4 4),(R (R (R (R Z191 u67 67) u76 76) u84 84) u100 100),(R (R (R (R Z191 u67 67) u76 76) u84 84) u100 100)⟩,Z1392,(R (R Z2480 u44 44) u64 64),Z3823⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z7134 u28 28),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,(R u65 Z1698 65),(R u36 Z2669 36),(R (R Z5048 u56 56) u120 120)⟩,⟨(R u12 Z775 12),Z1969,(R u126 (R u121 Z2997 121) 126),(R (R (R (R Z5416 u26 26) u56 56) u90 90) u120 120)⟩,⟨Z1107,(R u107 Z2226 107),Z3372,(R Z6719 u4 4)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z6888,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u126 Z1546 126),(R u121 Z2548 121),Z3877⟩,⟨⟨(R (R Z649 u69 69) u93 93),(R Z7413 u28 28),(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,(R Z1759 u100 100),(R u117 Z2761 117),(R (R Z5304 u56 56) u120 120)⟩,⟨(R u65 Z840 65),(R u71 Z2007 71),(R u121 Z3059 121),(R (R Z5500 u56 56) u120 120)⟩,⟨(R u7 Z1148 7),(R Z2346 u125 125),Z3454,(R Z6759 u4 4)⟩⟩,⟨⟨⟨(R u71 Z361 71),Z6927,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1602 u93 93),Z2608,(R (R Z4947 u26 26) u90 90)⟩,⟨⟨Z693,Z7550,Z693,Z693⟩,(R (R u36 (R Z1844 u4 4) 36) u44 44),Z2825,(R (R (R (R Z5349 u26 26) u56 56) u90 90) u120 120)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z2080 u120 120),(R u126 Z3202 126),(R (R Z5729 u56 56) u120 120)⟩,⟨Z1210,(R u126 Z2384 126),Z3620,(R Z6793 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z6838 u4 4),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1373,(R u107 Z2438 107),Z3754⟩,⟨⟨(R u65 Z430 65),Z7068,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1654,Z2655,Z5013⟩,⟨⟨(R u71 Z742 71),(R Z7742 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1945,(R u121 Z2955 121),(R (R Z5395 u26 26) u90 90)⟩,⟨(R u117 Z1056 117),(R u108 Z2173 108),(R u126 Z3294 126),(R (R Z5866 u56 56) u120 120)⟩⟩,⟨⟨⟨Z267,(R Z6864 u4 4),Z267,Z267⟩,(R (R Z1442 u84 84) u90 90),Z2495,Z3858⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z7252 u28 28),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,Z1712,(R u36 (R u20 Z2676 20) 36),(R (R Z5195 u26 26) u90 90)⟩,⟨Z788,Z1974,(R u57 Z3022 57),Z5438⟩,⟨Z1118,(R u108 (R u107 Z2271 107) 108),Z3382,(R Z6732 u4 4)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z6892,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u29 Z1555 29),Z2566,Z3881⟩,⟨⟨Z653,(R Z7445 u28 28),Z653,Z653⟩,(R Z1764 u100 100),(R (R u117 Z2770 117) u125 125),(R (R Z5317 u26 26) u90 90)⟩,⟨(R u65 Z849 65),(R u71 Z2016 71),(R (R Z3093 u28 28) u64 64),Z5610⟩,⟨(R u71 Z1163 71),(R u62 Z2354 62),Z3572,(R Z6771 u4 4)⟩⟩,⟨⟨⟨(R u71 Z365 71),Z6937,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1614,Z2613,Z4955⟩,⟨⟨Z700,(R Z7588 u28 28),Z700,Z700⟩,Z1899,(R u117 Z2865 117),(R (R Z5365 u26 26) u90 90)⟩,⟨(R u20 Z926 20),(R u57 Z2089 57),(R u126 Z3208 126),(R (R Z5740 u56 56) u120 120)⟩,⟨(R (R Z1231 u84 84) u120 120),(R u126 Z2391 126),Z3656,(R Z6801 u4 4)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17294 ok17294)
