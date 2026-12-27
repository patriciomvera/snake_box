import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s30377 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391859) (lf 90117) (lf 90117)) (node (lf 57727649128487) (lf 15704612970) (lf 57727649128487) (lf 57727649128487)) (node (lf 58829979623499) (lf 1117019159478976566) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411962027) (lf 972870987395973132) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 80999653353768227677749252) (lf 94567328481320) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228259887) (lf 8634058096983858167836) (lf 4228259887) (lf 4228259887)) (node (lf 1008921229322158224) (lf 9150639012831959007304) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 136905775456441) (lf 936849887629803542) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10537312389) (lf 105562176487478) (lf 10537312389) (lf 10537312389)) (node (lf 105015911276699) (lf 11543150636) (lf 105015911276699) (lf 105015911276699)) (node (lf 120410684874907) (lf 82471626653704) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260687) (lf 7453277330577507614758) (lf 3260687) (lf 3260687))) (node (node (lf 1302683) (lf 1053952273028038728) (lf 1302683) (lf 1302683)) (node (lf 15235375299) (lf 14227767348) (lf 15235375299) (lf 15235375299)) (node (lf 1859747) (lf 101166075904008) (lf 1859747) (lf 1859747)) (node (lf 3408193) (lf 118760544862278) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597575) (lf 3391869) (lf 1597575) (lf 1597575)) (node (lf 102816082665643) (lf 8043555121041219354652) (lf 102816082665643) (lf 102816082665643)) (node (lf 42336231399437) (lf 8634058113476532584506) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030076833839) (lf 972888579582279692) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1187979) (lf 327687) (lf 1187979) (lf 1187979)) (node (lf 16040452263) (lf 11543085096) (lf 16040452263) (lf 16040452263)) (node (lf 1744981) (lf 15033172044) (lf 1744981) (lf 1744981)) (node (lf 1941693) (lf 7305676349792728727578) (lf 1941693) (lf 1941693))) (node (node (lf 1777849) (lf 123151745204235) (lf 1777849) (lf 1777849)) (node (lf 35738356244535) (lf 1008900880974053420) (lf 35738356244535) (lf 35738356244535)) (node (lf 6241755165) (lf 792723702625468452) (lf 6241755165) (lf 6241755165)) (node (lf 3277083) (lf 972886382303821862) (lf 3277083) (lf 3277083))) (node (node (lf 12953297041) (lf 128652189450316) (lf 12953297041) (lf 12953297041)) (node (lf 954873085387358340) (lf 15704342580) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 129757942939812) (lf 118758664650760) (lf 129757942939812) (lf 129757942939812)) (node (lf 3408201) (lf 8560199081786545356862) (lf 3408201) (lf 3408201)))) (node (node (node (lf 4630683653) (lf 774704907143184412) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131661) (lf 1008892084880850972) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302214727) (lf 8634031095177303195712) (lf 5302214727) (lf 5302214727)) (node (lf 974899) (lf 891813891221798932) (lf 974899) (lf 974899))) (node (node (lf 1140957193) (lf 1008900883859898412) (lf 1140957193) (lf 1140957193)) (node (lf 1466419) (lf 1053947873035026472) (lf 1466419) (lf 1466419)) (node (lf 990910679573102740) (lf 126458065109076) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 135255903944894) (lf 6272640672762163413028) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 120409073868947) (lf 102263641784378) (lf 120409073868947) (lf 120409073868947)) (node (lf 21475369022) (lf 8634085127377715462188) (lf 21475369022) (lf 21475369022)) (node (lf 15101321435) (lf 909831586185822270) (lf 15101321435) (lf 15101321435)) (node (lf 3457321) (lf 972885283060613162) (lf 3457321) (lf 3457321))) (node (node (lf 11476967587) (lf 1117009264881107028) (lf 11476967587) (lf 11476967587)) (node (lf 1035941177416278150) (lf 1053952271081603126) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 131407143526599) (lf 891817184522125320) (lf 131407143526599) (lf 131407143526599)) (node (lf 3473749) (lf 1044957173837004894) (lf 3473749) (lf 3473749)))) (node (node (node (lf 9740205138888510980100) (lf 954848892238331932) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 95119232770189) (lf 9150485866255372320796) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 1053952271081635912) (lf 1712209) (lf 1712209)) (node (lf 958517) (lf 8560226080294565445652) (lf 958517) (lf 958517))) (node (node (lf 12013707411) (lf 9328754740) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578646) (lf 136347495612456) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16711950553) (lf 123159932829786) (lf 16711950553) (lf 16711950553)) (node (lf 3383707) (lf 909828290805055524) (lf 3383707) (lf 3383707))) (node (node (lf 103914386186381) (lf 1008911878707740736) (lf 103914386186381) (lf 103914386186381)) (node (lf 1597507) (lf 136347495350324) (lf 1597507) (lf 1597507)) (node (lf 15101321425) (lf 882786895388639240) (lf 15101321425) (lf 15101321425)) (node (lf 3473717) (lf 972886382974910512) (lf 3473717) (lf 3473717))) (node (node (lf 1368103) (lf 1117012563684425818) (lf 1368103) (lf 1368103)) (node (lf 128106595147973) (lf 119852807929910) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282196222757367775272) (lf 828744804203675660) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3490145)))) (node (node (node (node (lf 286731) (lf 3539315) (lf 286731) (lf 286731)) (node (lf 57727112224777) (lf 16643981323) (lf 57727112224777) (lf 57727112224777)) (node (lf 129206509461699) (lf 109963645616186) (lf 129206509461699) (lf 129206509461699)) (node (lf 1071986469458493610) (lf 891813890684928012) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 95118293082253) (lf 9060319272) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449468971) (lf 9150593952646429409308) (lf 7449468971) (lf 7449468971)) (node (lf 6107603027) (lf 1035944469373550668) (lf 6107603027) (lf 6107603027)) (node (lf 1153058410315055288) (lf 7453340372176197894166) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 954848892909928580) (lf 5100716039) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 855787295844221082) (lf 1008900880973873196) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 990912328639266970) (lf 747674512212148236) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3195157) (lf 855785095410728998) (lf 3195157) (lf 3195157))) (node (node (lf 10671579287) (lf 1117002667811340360) (lf 10671579287) (lf 10671579287)) (node (lf 46734412128323) (lf 126450683002932) (lf 46734412128323) (lf 46734412128323)) (node (lf 15772442787) (lf 792724797103849480) (lf 15772442787) (lf 15772442787)) (node (lf 3522881) (lf 936859785516154954) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335443) (lf 3506557) (lf 1335443) (lf 1335443)) (node (lf 129205167038635) (lf 85765531271196) (lf 129205167038635) (lf 129205167038635)) (node (lf 51132727140365) (lf 8634112156672061128762) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040943847) (lf 7231799298206673846292) (lf 16040943847) (lf 16040943847))) (node (node (lf 1695889) (lf 136348502523944) (lf 1695889) (lf 1695889)) (node (lf 35737416622125) (lf 426024) (lf 35737416622125) (lf 35737416622125)) (node (lf 12544308438262509879316) (lf 15704342604) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 17249001663) (lf 7453277323980437848090) (lf 17249001663) (lf 17249001663))) (node (node (lf 50031738724379) (lf 1105974) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576148511) (lf 954857684774584364) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101305045) (lf 101166210834470) (lf 15101305045) (lf 15101305045)) (node (lf 3490077) (lf 8560226090190170095654) (lf 3490077) (lf 3490077))) (node (node (lf 1843345) (lf 116557292945492) (lf 1843345) (lf 1843345)) (node (lf 56630151028807) (lf 954865381221548086) (lf 56630151028807) (lf 56630151028807)) (node (lf 57731273252903) (lf 909823886718533640) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342667) (lf 1044953873959944260) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11074183301) (lf 85765531074571) (lf 11074183301) (lf 11074183301)) (node (lf 26941055082509) (lf 102265050841116) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 8634058116775067467840) (lf 7449862223) (lf 7449862223)) (node (lf 811059) (lf 7305793440084505690132) (lf 811059) (lf 811059))) (node (node (lf 5435957257) (lf 11543863340) (lf 5435957257) (lf 5435957257)) (node (lf 12550824099) (lf 5771984936) (lf 12550824099) (lf 12550824099)) (node (lf 65426780905495) (lf 1035947767908483158) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249018081) (lf 7453232293481722200100) (lf 17249018081) (lf 17249018081))) (node (node (lf 8043618171440365453450) (lf 1035930177937129530) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115691389105) (lf 128654404042796) (lf 106115691389105) (lf 106115691389105)) (node (lf 14967070879) (lf 118760812798026) (lf 14967070879) (lf 14967070879)) (node (lf 3260715) (lf 972888581595545642) (lf 3260715) (lf 3260715))) (node (node (lf 12013854883) (lf 123154631229526) (lf 12013854883) (lf 12013854883)) (node (lf 40136939708425) (lf 119852807847990) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266394310) (lf 118760543928328) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3424599))) (node (node (node (lf 1138699) (lf 981870486713761803) (lf 1138699) (lf 1138699)) (node (lf 103915728511117) (lf 1008892084881031196) (lf 103915728511117) (lf 103915728511117)) (node (lf 53331750395921) (lf 1053952271081717832) (lf 53331750395921) (lf 53331750395921)) (node (lf 8121147447) (lf 7453178242589612261398) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161240211) (lf 5771788299) (lf 14161240211) (lf 14161240211)) (node (lf 16644571321) (lf 14630469672) (lf 16644571321) (lf 16644571321)) (node (lf 52232909840411) (lf 128657491050586) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260681) (lf 7453340379872779288612) (lf 3260681) (lf 3260681))) (node (node (lf 12684861581) (lf 12885426187) (lf 12684861581) (lf 12684861581)) (node (lf 5570617411) (lf 12885426228) (lf 5570617411) (lf 5570617411)) (node (lf 15101272273) (lf 118757188075528) (lf 15101272273) (lf 15101272273)) (node (lf 3408183) (lf 1044953872617766960) (lf 3408183) (lf 3408183))) (node (node (lf 88858040197222780681601030) (lf 15033171979) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 119311039013061) (lf 136347495612470) (lf 119311039013061) (lf 119311039013061)) (node (lf 16712016073) (lf 828747003226963980) (lf 16712016073) (lf 16712016073)) (lf 3457383)))) (node (node (node (node (lf 1106053) (lf 3424633) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 85767007567900) (lf 1400875) (lf 1400875)) (node (lf 1053955576127045770) (lf 1053944574500241466) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7315742797) (lf 999900281742016524) (lf 7315742797) (lf 7315742797))) (node (node (lf 774698310208405636) (lf 116553870016523) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879702699) (lf 136349911810076) (lf 11879702699) (lf 11879702699)) (node (lf 5839151123) (lf 704588) (lf 5839151123) (lf 5839151123)) (node (lf 1007725) (lf 6272631660065350516762) (lf 1007725) (lf 1007725))) (node (node (lf 10256777031044682629126) (lf 116557561364534) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953559227) (lf 8633913990591875072044) (lf 12953559227) (lf 12953559227)) (node (lf 6241869909) (lf 936825696562053132) (lf 6241869909) (lf 6241869909)) (node (lf 3211543) (lf 936849888703545382) (lf 3211543) (lf 3211543))) (node (node (lf 1302685) (lf 116557561364556) (lf 1302685) (lf 1302685)) (node (lf 11953832472922519257092) (lf 1035947767908483124) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15906709701) (lf 909818389160312840) (lf 15906709701) (lf 15906709701)) (node (lf 3195205) (lf 999913478834339920) (lf 3195205) (lf 3195205)))) (node (node (node (lf 872488965) (lf 9060139019) (lf 872488965) (lf 872488965)) (node (lf 129205167022243) (lf 954848888547082268) (lf 129205167022243) (lf 129205167022243)) (node (lf 100344827939109294114947084) (lf 136351925076026) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911055) (lf 7453223277486374420500) (lf 16040911055) (lf 16040911055))) (node (node (lf 1302663) (lf 900814492802809900) (lf 1302663) (lf 1302663)) (node (lf 106114751783085) (lf 126450682740776) (lf 106114751783085) (lf 106114751783085)) (node (lf 121510330785989) (lf 1117009263874195540) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577847519) (lf 936849887898239002) (lf 16577847519) (lf 16577847519))) (node (node (lf 85232590831888008332066826) (lf 136348770959414) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953575611) (lf 1035922479141011500) (lf 12953575611) (lf 12953575611)) (node (lf 1826911) (lf 118758665314346) (lf 1826911) (lf 1826911)) (node (lf 3227941) (lf 7453277332776530870314) (lf 3227941) (lf 3227941))) (node (node (lf 1335331) (lf 981901273039798283) (lf 1335331) (lf 1335331)) (node (lf 56630687883331) (lf 1053944574500094006) (lf 56630687883331) (lf 56630687883331)) (node (lf 108203214782563847118798886) (lf 107764488110088) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178833) (lf 8781587036667273412678) (lf 3178833) (lf 3178833)))) (node (node (node (lf 73735) (lf 864776894657298443) (lf 73735) (lf 73735)) (node (lf 11068262641749675245580) (lf 8633941003393546321948) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16040730831) (lf 123158187999296) (lf 16040730831) (lf 16040730831)) (node (lf 2023635) (lf 8191246162823429537812) (lf 2023635) (lf 2023635))) (node (node (lf 14026940557) (lf 9328574516) (lf 14026940557) (lf 14026940557)) (node (lf 1387172460461703188) (lf 1008922871206674472) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 123709622493385) (lf 1053965465221333078) (lf 123709622493385) (lf 123709622493385)) (node (lf 3195139) (lf 7453250307880231714852) (lf 3195139) (lf 3195139))) (node (node (lf 1279072873654468628) (lf 1116994971229945914) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 106115557171377) (lf 109955995058228) (lf 106115557171377) (lf 106115557171377)) (node (lf 193520556818524) (lf 127557845344360) (lf 193520556818524) (lf 193520556818524)) (node (lf 3457325) (lf 909828291610361904) (lf 3457325) (lf 3457325))) (node (node (lf 8338730055520019054755) (lf 1138774) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729796874309) (lf 136347495530550) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870068535266164902) (lf 118761215098888) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473755))) (node (node (node (lf 614411) (lf 1035913685262712860) (lf 614411) (lf 614411)) (node (lf 8707709976289488486564) (lf 8043735265026314502172) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12396644407632502292496) (lf 8634058121173113978952) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2040055) (lf 7305658333195195957270) (lf 2040055) (lf 2040055))) (node (node (lf 46732801122323) (lf 128652189450292) (lf 46732801122323) (lf 46732801122323)) (node (lf 11585104751532957909034) (lf 1117015860944044072) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 104576584825608357357895706) (lf 9150621011627589025888) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3195149) (lf 972886382169604132) (lf 3195149) (lf 3195149))) (node (node (lf 1302559) (lf 954873081225707592) (lf 1302559) (lf 1302559)) (node (lf 13356277955) (lf 1117002666804314164) (lf 13356277955) (lf 13356277955)) (node (lf 1859683) (lf 118757322309640) (lf 1859683) (lf 1859683)) (node (lf 3391803) (lf 118760007991358) (lf 3391803) (lf 3391803))) (node (node (lf 1035923583015338118) (lf 1117015860944044043) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8560262142083443769540) (lf 14630469686) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 61030076604459) (lf 6272640659568023879692) (lf 61030076604459) (lf 61030076604459)) (lf 3441003)))) (node (node (node (node (lf 1597573) (lf 3539321) (lf 1597573) (lf 1597573)) (node (lf 90067113590792198824411146) (lf 10469310492) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921925) (lf 1008908577555529786) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941739) (lf 972885281047347212) (lf 1941739) (lf 1941739))) (node (node (lf 253969) (lf 123154362794024) (lf 253969) (lf 253969)) (node (lf 11745452199) (lf 954857684640038952) (lf 11745452199) (lf 11745452199)) (node (lf 14295916691) (lf 14630469708) (lf 14295916691) (lf 14295916691)) (node (lf 2105581) (lf 828753601236353050) (lf 2105581) (lf 2105581))) (node (node (lf 1777815) (lf 119855827861558) (lf 1777815) (lf 1777815)) (node (lf 12953559197) (lf 105564659515436) (lf 12953559197) (lf 12953559197)) (node (lf 6510321741) (lf 101165137092630) (lf 6510321741) (lf 6510321741)) (node (lf 3326231) (lf 1071957877524906022) (lf 3326231) (lf 3326231))) (node (node (lf 1843359) (lf 123154362794060) (lf 1843359) (lf 1843359)) (node (lf 14295834821) (lf 1053965465221333044) (lf 14295834821) (lf 14295834821)) (node (lf 129757943185604) (lf 792726996127137800) (lf 129757943185604) (lf 129757943185604)) (node (lf 3211591) (lf 1071984267011932264) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1409392645) (lf 136348770959367) (lf 1409392645) (lf 1409392645)) (node (lf 8633913990596238000266) (lf 900805692213346332) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5436465227) (lf 1008911876090331200) (lf 5436465227) (lf 5436465227)) (node (lf 958547) (lf 7453232284685629177876) (lf 958547) (lf 958547))) (node (node (lf 1695903) (lf 954857688331354156) (lf 1695903) (lf 1695903)) (node (lf 97318457409680) (lf 102260353220648) (lf 97318457409680) (lf 97318457409680)) (node (lf 990910679573217476) (lf 9150566961834990714964) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 140753999085790) (lf 7674755346455666966554) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 102814874558611) (lf 900822184887795723) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819325087) (lf 8486484153190006341676) (lf 12819325087) (lf 12819325087)) (node (lf 53332690001951) (lf 111063023444042) (lf 53332690001951) (lf 53332690001951)) (node (lf 3211559) (lf 936849888971980842) (lf 3211559) (lf 3211559))) (node (node (lf 2886000675) (lf 1053958870366240852) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768159698950) (lf 12885426230) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108608643271) (lf 14497021960) (lf 128108608643271) (lf 128108608643271)) (node (lf 3342673) (lf 999917878491463760) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1237127) (lf 85767007469579) (lf 1237127) (lf 1237127)) (node (lf 11068532859376786243596) (lf 8043681221830785957916) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14966972615) (lf 136352327729216) (lf 14966972615) (lf 14966972615)) (node (lf 1728691) (lf 8191264177221939052564) (lf 1728691) (lf 1728691))) (node (node (lf 1543675923) (lf 109960223064116) (lf 1543675923) (lf 1543675923)) (node (lf 34638307581975) (lf 119852807929896) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564368585) (lf 15704342614) (lf 14564368585) (lf 14564368585)) (node (lf 3318163) (lf 7305703376888051138596) (lf 3318163) (lf 3318163))) (node (node (lf 10537361557) (lf 954868679756480523) (lf 10537361557) (lf 10537361557)) (node (lf 141300197695665) (lf 119852807667764) (lf 141300197695665) (lf 141300197695665)) (node (lf 123710025212113) (lf 855760899175186440) (lf 123710025212113) (lf 123710025212113)) (node (lf 3244337) (lf 1044936280431722544) (lf 3244337) (lf 3244337))) (node (node (lf 10773096719422698307588) (lf 1053962168901124186) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12101532530700077023300) (lf 1035944469373550646) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 66527500754985) (lf 828743704692031500) (lf 66527500754985) (lf 66527500754985)) (lf 3342687))) (node (node (node (lf 1663115) (lf 10469212171) (lf 1663115) (lf 1663115)) (node (lf 8707709976289488437388) (lf 9150539909450900865052) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123159329751240) (lf 123158724870216) (lf 123159329751240) (lf 123159329751240)) (node (lf 1693419988264583272) (lf 855785094336987158) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10182836931262867980292) (lf 136348502523956) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105016045559979) (lf 16643981352) (lf 105016045559979) (lf 105016045559979)) (node (lf 121510733373595) (lf 128658296356966) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326221) (lf 7453250308979743342630) (lf 3326221) (lf 3326221))) (node (node (lf 4228112407) (lf 981894675969933323) (lf 4228112407) (lf 4228112407)) (node (lf 13624729795) (lf 128649974612020) (lf 13624729795) (lf 13624729795)) (node (lf 13060772241828601151522) (lf 118757590777864) (lf 13060772241828601151522) (lf 13060772241828601151522)) (node (lf 3211583) (lf 118760410644548) (lf 3211583) (lf 3211583))) (node (node (lf 26940786663461) (lf 1117019159478976519) (lf 26940786663461) (lf 26940786663461)) (node (lf 1044953874766045380) (lf 15033172022) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 131407546245323) (lf 7010528436916257636364) (lf 131407546245323) (lf 131407546245323)) (lf 3285391))))) (node (node (node (node (node (lf 155653) (lf 3424627) (lf 155653) (lf 155653)) (node (lf 57727112241161) (lf 1117021359777448042) (lf 57727112241161) (lf 57727112241161)) (node (lf 99739700883462732043010058) (lf 15704342582) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407411765419) (lf 828759097855049740) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 81000833945388945089052676) (lf 9060122664) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449485359) (lf 119857237147676) (lf 7449485359) (lf 7449485359)) (node (lf 123159329702032) (lf 136352864600136) (lf 123159329702032) (lf 123159329702032)) (node (lf 136904835801273) (lf 118759605059606) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14295474325) (lf 109955995058183) (lf 14295474325) (lf 14295474325)) (node (lf 105015911211163) (lf 900814488306368556) (lf 105015911211163) (lf 105015911211163)) (node (lf 999920078253867210) (lf 91267317153800) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3293455) (lf 7674638259462424887334) (lf 3293455) (lf 3293455))) (node (node (lf 1302679) (lf 13422878792) (lf 1302679) (lf 1302679)) (node (lf 8338874188302428700867) (lf 1117009263874179124) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772475619) (lf 891802890870751240) (lf 15772475619) (lf 15772475619)) (node (lf 3440961) (lf 999907981276201030) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1204363) (lf 3416479) (lf 1204363) (lf 1204363)) (node (lf 129204361732267) (lf 8264916049926136627228) (lf 129204361732267) (lf 129204361732267)) (node (lf 51132727140421) (lf 119859250413626) (lf 51132727140421) (lf 51132727140421)) (node (lf 1648378493627318350) (lf 8191264172823892541452) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 1187975) (lf 1105960) (lf 1187975) (lf 1187975)) (node (lf 16040583343) (lf 1116987273641295912) (lf 16040583343) (lf 16040583343)) (node (lf 51132995624981) (lf 1117015860944044108) (lf 51132995624981) (lf 51132995624981)) (node (lf 1810621) (lf 7453250302382673575962) (lf 1810621) (lf 1810621))) (node (node (lf 118759605059732) (lf 123154631229494) (lf 118759605059732) (lf 118759605059732)) (node (lf 35738356211759) (lf 1053936877918847020) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101305051) (lf 909817292534661156) (lf 15101305051) (lf 15101305051)) (node (lf 3375389) (lf 972888581327110182) (lf 3375389) (lf 3375389))) (node (node (lf 15100780689) (lf 1105996) (lf 15100780689) (lf 15100780689)) (node (lf 1630279) (lf 1117021358502264884) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 101166881308680) (lf 1892455) (lf 1892455)) (node (lf 3457353) (lf 972891881472655422) (lf 3457353) (lf 3457353)))) (node (node (node (lf 10000375941) (lf 85765396856843) (lf 10000375941) (lf 10000375941)) (node (lf 24741897609229) (lf 10469425180) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989323) (lf 116561118134336) (lf 6375989323) (lf 6375989323)) (node (lf 1007699) (lf 909828289731313684) (lf 1007699) (lf 1007699))) (node (node (lf 3288473613) (lf 1035922481624170540) (lf 3288473613) (lf 3288473613)) (node (lf 3691421747) (lf 12885426216) (lf 3691421747) (lf 3691421747)) (node (lf 52232641470535) (lf 128657088397396) (lf 52232641470535) (lf 52232641470535)) (node (lf 2105593) (lf 6494001601647080685604) (lf 2105593) (lf 2105593))) (node (node (lf 6862900449933387776138) (lf 102260353220619) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 175926223028272) (lf 123156845821996) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321423) (lf 909831586588475454) (lf 15101321423) (lf 15101321423)) (node (lf 3162411) (lf 7453376411968333201450) (lf 3162411) (lf 3162411))) (node (node (lf 12013838499) (lf 1117009263874179083) (lf 12013838499) (lf 12013838499)) (node (lf 1035941177349128326) (lf 13422362678) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407143526567) (lf 909831583300042760) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490133) (lf 1071984269159415912) (lf 3490133) (lf 3490133)))) (node (node (node (lf 79791760605864921497911300) (lf 85770967367708) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130303739125901) (lf 954848888547278876) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750412361) (lf 13422395464) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023543) (lf 1044953870738718740) (lf 2023543) (lf 2023543))) (node (node (lf 14161191059) (lf 116557292929076) (lf 14161191059) (lf 14161191059)) (node (lf 11437512780695877238806) (lf 1008926169741606952) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16711885001) (lf 9150593986731289870426) (lf 16711885001) (lf 16711885001)) (node (lf 3178761) (lf 936849888569327652) (lf 3178761) (lf 3178761))) (node (node (lf 121506572230797) (lf 1008911876090232843) (lf 121506572230797) (lf 121506572230797)) (node (lf 4765294659) (lf 1035930175722176564) (lf 4765294659) (lf 4765294659)) (node (lf 15101305049) (lf 891794094777597960) (lf 15101305049) (lf 15101305049)) (node (lf 3506485) (lf 8560181059691454447664) (lf 3506485) (lf 3506485))) (node (node (lf 30239724216359) (lf 1035951068658057312) (lf 30239724216359) (lf 30239724216359)) (node (lf 119311039013063) (lf 123151745466422) (lf 119311039013063) (lf 119311039013063)) (node (lf 16712016103) (lf 7453160222693544607756) (lf 16712016103) (lf 16712016103)) (lf 3514795)))) (node (node (node (node (lf 286739) (lf 3252619) (lf 286739) (lf 286739)) (node (lf 57727649128457) (lf 16644137080) (lf 57727649128457) (lf 57727649128457)) (node (lf 129207314800843) (lf 102260353368122) (lf 129207314800843) (lf 129207314800843)) (node (lf 1062978719843958954) (lf 909828289194442764) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 95118293049477) (lf 5100601355) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228243495) (lf 8634112140179386712092) (lf 4228243495) (lf 4228243495)) (node (lf 5704933443) (lf 1053958868151468108) (lf 5704933443) (lf 5704933443)) (node (lf 1007723) (lf 972886381230080022) (lf 1007723) (lf 1007723))) (node (node (lf 1237015) (lf 5100716043) (lf 1237015) (lf 1237015)) (node (lf 855787295844155546) (lf 1053936877918666796) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 999919527894007962) (lf 765688910319009804) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227925) (lf 882806693175001126) (lf 3227925) (lf 3227925))) (node (node (lf 12819095707) (lf 1117002666804314123) (lf 12819095707) (lf 12819095707)) (node (lf 46734412161093) (lf 704564) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638225093) (lf 101166210138120) (lf 15638225093) (lf 15638225093)) (node (lf 3547567) (lf 118760813297738) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3539325) (lf 1597587) (lf 1597587)) (node (lf 102816082649251) (lf 864776894657495068) (lf 102816082649251) (lf 102816082649251)) (node (lf 59928551661581) (lf 126456320278586) (lf 59928551661581) (lf 59928551661581)) (node (lf 131407411994831) (lf 7453160227091591118868) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1302667) (lf 94561490010123) (lf 1302667) (lf 1302667)) (node (lf 35737416605737) (lf 136347495333928) (lf 35737416605737) (lf 35737416605737)) (node (lf 102762974726246480931749908) (lf 1117021358502264908) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17248936159) (lf 855785094605422618) (lf 17248936159) (lf 17248936159))) (node (node (lf 32437673615379) (lf 442379) (lf 32437673615379) (lf 32437673615379)) (node (lf 96111964126363120197550110) (lf 8634031084182186917932) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101304989) (lf 118758396878886) (lf 15101304989) (lf 15101304989)) (node (lf 3522845) (lf 8781587019075087368230) (lf 3522845) (lf 3522845))) (node (node (lf 1843393) (lf 116554004594699) (lf 1843393) (lf 1843393)) (node (lf 56630687899719) (lf 102260353220662) (lf 56630687899719) (lf 56630687899719)) (node (lf 56631493189671) (lf 118759067353096) (lf 56631493189671) (lf 56631493189671)) (node (lf 3391821) (lf 972888583474593862) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13221666949) (lf 85771235541020) (lf 13221666949) (lf 13221666949)) (node (lf 59926672416805) (lf 864776895462899740) (lf 59926672416805) (lf 59926672416805)) (node (lf 14027448523) (lf 119859653066816) (lf 14027448523) (lf 14027448523)) (node (lf 679987) (lf 7674728321559367811092) (lf 679987) (lf 679987))) (node (node (lf 5436219409) (lf 1116987274916986924) (lf 5436219409) (lf 5436219409)) (node (lf 12550824083) (lf 123151745384488) (lf 12550824083) (lf 12550824083)) (node (lf 12618104422856248672326) (lf 1053962166686400598) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17249018049) (lf 972868789983297572) (lf 17249018049) (lf 17249018049))) (node (node (lf 8043618172539877081226) (lf 1053944576715079738) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953575609) (lf 9150638997438796218412) (lf 12953575609) (lf 12953575609)) (node (lf 1008928926708908190) (lf 118761215451216) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309867) (lf 8191264189316566958122) (lf 3309867) (lf 3309867))) (node (node (lf 15235080355) (lf 126452897726550) (lf 15235080355) (lf 15235080355)) (node (lf 57729796874311) (lf 123151745384502) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266394278) (lf 936859778536783880) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359067))) (node (node (node (lf 106507) (lf 981870490002604060) (lf 106507) (lf 106507)) (node (lf 130304007577741) (lf 1053928081825824796) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750363153) (lf 13422477384) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986798679) (lf 6272631657866327261206) (lf 7986798679) (lf 7986798679))) (node (node (lf 7748434236364146507923) (lf 119852807651339) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1531963) (lf 1117012562409111592) (lf 1531963) (lf 1531963)) (node (lf 50033349713947) (lf 9150639022727563657306) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293449) (lf 7453367401470543560740) (lf 3293449) (lf 3293449))) (node (node (lf 14832345229) (lf 12886040640) (lf 14832345229) (lf 14832345229)) (node (lf 6644359235) (lf 109956263641140) (lf 6644359235) (lf 6644359235)) (node (lf 17248821465) (lf 101165136265224) (lf 17248821465) (lf 17248821465)) (node (lf 3424567) (lf 891817192172601406) (lf 3424567) (lf 3424567))) (node (node (lf 88859811084653856798556166) (lf 15033524320) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128107132035269) (lf 1008926169741606966) (lf 128107132035269) (lf 128107132035269)) (node (lf 136355080093896) (lf 7453178237092054122508) (lf 136355080093896) (lf 136355080093896)) (lf 3309929)))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 1138821) (lf 1138821)) (node (lf 58827831877675) (lf 954848888546983964) (lf 58827831877675) (lf 58827831877675)) (node (lf 1053962173398212746) (lf 12482871354) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 7315742765) (lf 1044936278015803404) (lf 7315742765) (lf 7315742765))) (node (node (lf 774704907479523466) (lf 9060401192) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11879702695) (lf 94561490010152) (lf 11879702695) (lf 11879702695)) (node (lf 6107586627) (lf 136347495612492) (lf 6107586627) (lf 6107586627)) (node (lf 1007709) (lf 6493992588950267789338) (lf 1007709) (lf 1007709))) (node (node (lf 86871553228934) (lf 9060401206) (lf 86871553228934) (lf 86871553228934)) (node (lf 12685107373) (lf 102266124582956) (lf 12685107373) (lf 12685107373)) (node (lf 6241869901) (lf 118756652048396) (lf 6241869901) (lf 6241869901)) (node (lf 3227927) (lf 118759605190694) (lf 3227927) (lf 3227927))) (node (node (lf 12953313437) (lf 119855827861580) (lf 12953313437) (lf 12953313437)) (node (lf 117111478853827) (lf 1053962166686400564) (lf 117111478853827) (lf 117111478853827)) (node (lf 15906709669) (lf 936839987327189000) (lf 15906709669) (lf 15906709669)) (node (lf 3227973) (lf 1044949475108126800) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1409359877) (lf 109960223064075) (lf 1409359877) (lf 1409359877)) (node (lf 6862972516324592599178) (lf 1008892084880834588) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 100344827939107644646129676) (lf 8633977051981774651456) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040911023) (lf 7674584206371291693076) (lf 16040911023) (lf 16040911023))) (node (node (lf 1433735) (lf 94567060308012) (lf 1433735) (lf 1433735)) (node (lf 106114751766673) (lf 128649974431784) (lf 106114751766673) (lf 106114751766673)) (node (lf 121510599237829) (lf 8265123246295321624660) (lf 121510599237829) (lf 121510599237829)) (node (lf 16577847487) (lf 999900282681540634) (lf 16577847487) (lf 16577847487))) (node (node (lf 85232590957989897410068490) (lf 864793392096739386) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953575599) (lf 1053936877918928940) (lf 12953575599) (lf 12953575599)) (node (lf 53332690034775) (lf 101166881923120) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260709) (lf 972874287944171562) (lf 3260709) (lf 3260709))) (node (node (lf 2617548835) (lf 981901276328181844) (lf 2617548835) (lf 2617548835)) (node (lf 56630687948871) (lf 12482723894) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214755541699262988326) (lf 108863999754248) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3211601) (lf 999917877820375110) (lf 3211601) (lf 3211601)))) (node (node (node (lf 188423) (lf 900805696441352220) (lf 188423) (lf 188423)) (node (lf 11068532859376786292772) (lf 105563585773596) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 13893198023) (lf 126456722931776) (lf 13893198023) (lf 13893198023)) (node (lf 2023603) (lf 8560181044298291658772) (lf 2023603) (lf 2023603))) (node (node (lf 1450129) (lf 102263641554996) (lf 1450129) (lf 1450129)) (node (lf 11363716796102272647188) (lf 1053958868151468072) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 136904298930389) (lf 1117015860944044118) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227907) (lf 972870989006585892) (lf 3227907) (lf 3227907))) (node (node (lf 1279072873654468620) (lf 1116994971498381370) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 12953559225) (lf 5100716084) (lf 12953559225) (lf 12953559225)) (node (lf 1585320401457348688) (lf 738667307118723080) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3522861) (lf 936849889374634032) (lf 3522861) (lf 3522861))) (node (node (lf 1351717) (lf 136348502523990) (lf 1351717) (lf 1351717)) (node (lf 44535120437257) (lf 116554004594742) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870067985174806694) (lf 122060286967816) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490139))) (node (node (node (lf 1155211) (lf 1053928081825431563) (lf 1155211) (lf 1155211)) (node (lf 8707655931444491223180) (lf 8265096193911231774748) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12396644407632502259728) (lf 119860189937736) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16712130791) (lf 7453232285785140805654) (lf 16712130791) (lf 16712130791))) (node (node (lf 29139004465157) (lf 1105972) (lf 29139004465157) (lf 29139004465157)) (node (lf 11585104751532957909018) (lf 15435874344) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 104576584816600607743361050) (lf 128657893703776) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3244301) (lf 972891879727824932) (lf 3244301) (lf 3244301))) (node (node (lf 2080595991) (lf 954873081494143048) (lf 2080595991) (lf 2080595991)) (node (lf 13624713411) (lf 116553870311476) (lf 13624713411) (lf 13624713411)) (node (lf 7181492323) (lf 855768595756695560) (lf 7181492323) (lf 7181492323)) (node (lf 3440955) (lf 999903583229689918) (lf 3440955) (lf 3440955))) (node (node (lf 126455045701766) (lf 15436144742) (lf 126455045701766) (lf 126455045701766)) (node (lf 972891882211819716) (lf 1117012562409111606) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 109412288176133265261609034) (lf 828753600296828940) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3457387)))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 1138823) (lf 1138823)) (node (lf 90068884478223274941366282) (lf 1116978477548240924) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928820162635) (lf 1053944574500323386) (lf 59928820162635) (lf 59928820162635)) (node (lf 15906726061) (lf 7453376395475658784780) (lf 15906726061) (lf 15906726061))) (node (node (lf 385041) (lf 123151745089547) (lf 385041) (lf 385041)) (node (lf 12819226795) (lf 94563771711528) (lf 12819226795) (lf 12819226795)) (node (lf 14698569923) (lf 1117012562409111628) (lf 14698569923) (lf 14698569923)) (node (lf 2105565) (lf 7453232287984164061210) (lf 2105565) (lf 2105565))) (node (node (lf 1515669) (lf 119852807667723) (lf 1515669) (lf 1515669)) (node (lf 12684992669) (lf 109962706092076) (lf 12684992669) (lf 12684992669)) (node (lf 6510321693) (lf 118757323137046) (lf 6510321693) (lf 6510321693)) (node (lf 3162395) (lf 7453340380972290916390) (lf 3162395) (lf 3162395))) (node (node (lf 1286289) (lf 123151745384459) (lf 1286289) (lf 1286289)) (node (lf 117111478853765) (lf 15033172020) (lf 117111478853765) (lf 117111478853765)) (node (lf 129757943185572) (lf 855777391849848840) (lf 129757943185572) (lf 129757943185572)) (node (lf 3227975) (lf 7453367415764194721854) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483134469) (lf 85770966990876) (lf 2483134469) (lf 2483134469)) (node (lf 8633913991695749628042) (lf 85767007682588) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5436465223) (lf 1053947873035124800) (lf 5436465223) (lf 5436465223)) (node (lf 1007735) (lf 7674593213570546450452) (lf 1007735) (lf 1007735))) (node (node (lf 1695919) (lf 94567328825388) (lf 1695919) (lf 1695919)) (node (lf 864788446912544912) (lf 1053944574500093992) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 990910679573217428) (lf 8486511196778003169364) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 140753999085758) (lf 972888580521803802) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 120407060603027) (lf 102259682131979) (lf 120407060603027) (lf 120407060603027)) (node (lf 864796144299262110) (lf 8634058105779951190060) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 52232909938767) (lf 114361558327376) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227943) (lf 999900283755282474) (lf 3227943) (lf 3227943))) (node (node (lf 3422871587) (lf 14227767307) (lf 3422871587) (lf 3422871587)) (node (lf 927851487757353094) (lf 109956934729782) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 131407277777095) (lf 122058139484168) (lf 131407277777095) (lf 131407277777095)) (node (lf 3375445) (lf 1044953874765250640) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1368199) (lf 85771235721244) (lf 1368199) (lf 1368199)) (node (lf 97318390292645) (lf 8265042150715703230492) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714439) (lf 954873077803089992) (lf 16040714439) (lf 16040714439)) (node (lf 135255098540210) (lf 8781559987581718446100) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1812111379) (lf 109955995041803) (lf 1812111379) (lf 1812111379)) (node (lf 65424633159703) (lf 123151745466408) (lf 65424633159703) (lf 65424633159703)) (node (lf 16711885013) (lf 16643981398) (lf 16711885013) (lf 16711885013)) (node (lf 3449251) (lf 972874287541518372) (lf 3449251) (lf 3449251))) (node (node (lf 10537361549) (lf 105562176667712) (lf 10537361549) (lf 10537361549)) (node (lf 17248559289) (lf 123151745204276) (lf 17248559289) (lf 17248559289)) (node (lf 15101321437) (lf 909804095508938760) (lf 15101321437) (lf 15101321437)) (node (lf 3375413) (lf 7453340386469849055280) (lf 3375413) (lf 3375413))) (node (node (lf 11611185315) (lf 14630469643) (lf 11611185315) (lf 11611185315)) (node (lf 12101424440460528091144) (lf 1053958868151468086) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 57731273269289) (lf 7453151215494289850380) (lf 57731273269289) (lf 57731273269289)) (lf 3375457))) (node (node (node (lf 1155085) (lf 10470121500) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 1053928081825906716) (lf 1433647) (lf 1433647)) (node (lf 1008921229322158224) (lf 126457259802696) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1693419988264583272) (lf 882806692101259286) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10182981046450943836164) (lf 136348770959412) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105016045559963) (lf 94561624293420) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610245066955) (lf 136354877866086) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162383) (lf 972870989140803622) (lf 3162383) (lf 3162383))) (node (node (lf 6375596055) (lf 1008916276754251848) (lf 6375596055) (lf 6375596055)) (node (lf 14161600707) (lf 622644) (lf 14161600707) (lf 14161600707)) (node (lf 1892579) (lf 747687700647411720) (lf 1892579) (lf 1892579)) (node (lf 3244351) (lf 999906881764573252) (lf 3244351) (lf 3244351))) (node (node (lf 22542605918217) (lf 1117019160485757030) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 1117015860944044086) (lf 1663051) (lf 1663051)) (node (lf 131407546245291) (lf 7231889365801174908940) (lf 131407546245291) (lf 131407546245291)) (lf 3309935))))) (node (node (node (node (node (lf 286725) (lf 3473779) (lf 286725) (lf 286725)) (node (lf 26940786647049) (lf 16643981319) (lf 26940786647049) (lf 26940786647049)) (node (lf 99740291179273090748661770) (lf 1117021358502264886) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1071986469458690250) (lf 7453277316283856453644) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 81000834017446539126980612) (lf 9328574504) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3154468903) (lf 8634085118581622439964) (lf 3154468903) (lf 3154468903)) (node (lf 1728595) (lf 981901273039798348) (lf 1728595) (lf 1728595)) (node (lf 1153058410315186392) (lf 999900282413105174) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 14295408773) (lf 109960223064118) (lf 14295408773) (lf 14295408773)) (node (lf 102816351084699) (lf 94563100704812) (lf 102816351084699) (lf 102816351084699)) (node (lf 999920078253867162) (lf 12349038600) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326223) (lf 972874287675736102) (lf 3326223) (lf 3326223))) (node (node (lf 1564831) (lf 13422911560) (lf 1564831) (lf 1564831)) (node (lf 1613893) (lf 119852807929908) (lf 1613893) (lf 1613893)) (node (lf 15504007331) (lf 118758261948424) (lf 15504007331) (lf 15504007331)) (node (lf 3473729) (lf 1044943977549987910) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1335435) (lf 3441021) (lf 1335435) (lf 1335435)) (node (lf 102815948431523) (lf 8633850931400998748188) (lf 102815948431523) (lf 102815948431523)) (node (lf 59928820162629) (lf 8634085135074296856634) (lf 59928820162629) (lf 59928820162629)) (node (lf 1648378493627121710) (lf 8781559983183671934988) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 1302673) (lf 327691) (lf 1302673) (lf 1302673)) (node (lf 1450033) (lf 102258474123304) (lf 1450033) (lf 1450033)) (node (lf 51132995510293) (lf 15435874380) (lf 51132995510293) (lf 51132995510293)) (node (lf 140753327849660) (lf 7674611231267590848538) (lf 140753327849660) (lf 140753327849660))) (node (node (lf 1269787) (lf 126452897726518) (lf 1269787) (lf 1269787)) (node (lf 35738356211743) (lf 11543347244) (lf 35738356211743) (lf 35738356211743)) (node (lf 14832853205) (lf 909817292937314340) (lf 14832853205) (lf 14832853205)) (node (lf 3391773) (lf 8191264187117543702566) (lf 3391773) (lf 3391773))) (node (node (lf 15101075613) (lf 622603) (lf 15101075613) (lf 15101075613)) (node (lf 43435608825923) (lf 16643981364) (lf 43435608825923) (lf 43435608825923)) (node (lf 61029942616135) (lf 855780690384781320) (lf 61029942616135) (lf 61029942616135)) (node (lf 3162443) (lf 972886384317087812) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11074117765) (lf 85771235524636) (lf 11074117765) (lf 11074117765)) (node (lf 59926403964965) (lf 1116978477548355612) (lf 59926403964965) (lf 59926403964965)) (node (lf 7449731147) (lf 12885606464) (lf 7449731147) (lf 7449731147)) (node (lf 1007667) (lf 936849887495585812) (lf 1007667) (lf 1007667))) (node (node (lf 5435957261) (lf 1053936880133685292) (lf 5435957261) (lf 5435957261)) (node (lf 3959857203) (lf 13422362664) (lf 3959857203) (lf 3959857203)) (node (lf 47834326425623) (lf 9150639019429028773972) (lf 47834326425623) (lf 47834326425623)) (node (lf 2105569) (lf 828753601907441700) (lf 2105569) (lf 2105569))) (node (node (lf 8043492070650799079562) (lf 981886982408585274) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 21475369008) (lf 9150593961442522431532) (lf 21475369008) (lf 21475369008)) (node (lf 15101321375) (lf 118760007491646) (lf 15101321375) (lf 15101321375)) (node (lf 3195179) (lf 972886382572257322) (lf 3195179) (lf 3195179))) (node (node (lf 15235063971) (lf 119852807929867) (lf 15235063971) (lf 15235063971)) (node (lf 1646665) (lf 1117002666804314166) (lf 1646665) (lf 1646665)) (node (lf 135805726941383) (lf 118760006991880) (lf 135805726941383) (lf 135805726941383)) (lf 3539285))) (node (node (node (lf 9740205152082650513412) (lf 85767678558219) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 97318390243469) (lf 85767678951452) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750395977) (lf 116561655005256) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121147495) (lf 8560289130689348747284) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403111059) (lf 116553870114827) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503480342) (lf 1035947767908483112) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1117015867454554312) (lf 126458467762266) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3211529) (lf 118759605174308) (lf 3211529) (lf 3211529))) (node (node (lf 10537312397) (lf 1035933476472012864) (lf 10537312397) (lf 10537312397)) (node (lf 5033730115) (lf 12482723892) (lf 5033730115) (lf 5033730115)) (node (lf 15101305041) (lf 909808493555515400) (lf 15101305041) (lf 15101305041)) (node (lf 3522869) (lf 972888581998198832) (lf 3522869) (lf 3522869))) (node (node (lf 56628540153895) (lf 1053965467436007520) (lf 56628540153895) (lf 56628540153895)) (node (lf 128107132035271) (lf 126450683002934) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257865) (lf 6051225687487578062860) (lf 15638257865) (lf 15638257865)) (lf 3539297)))) (node (node (node (node (lf 548883) (lf 3375481) (lf 548883) (lf 548883)) (node (lf 10920940892388331929636) (lf 774704900767809564) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 129207314768067) (lf 981886979388571706) (lf 129207314768067) (lf 129207314768067)) (node (lf 1071985919098699946) (lf 936849886958714892) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 6346382602072256233604) (lf 9328754728) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449468967) (lf 126454307012636) (lf 7449468967) (lf 7449468967)) (node (lf 6107619411) (lf 14227767372) (lf 6107619411) (lf 6107619411)) (node (lf 1007707) (lf 7674755344256643710998) (lf 1007707) (lf 1007707))) (node (node (lf 47832447049751) (lf 116557292929078) (lf 47832447049751) (lf 47832447049751)) (node (lf 846779546229620890) (lf 11543167020) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1810525) (lf 792710508485935116) (lf 1810525) (lf 1810525)) (node (lf 3277077) (lf 891813892429758502) (lf 3277077) (lf 3277077))) (node (node (lf 14966579355) (lf 116557292929100) (lf 14966579355) (lf 14966579355)) (node (lf 42336097181701) (lf 136347495612468) (lf 42336097181701) (lf 42336097181701)) (node (lf 15906660549) (lf 855775192826560520) (lf 15906660549) (lf 15906660549)) (node (lf 3457347) (lf 1044946176573243466) (lf 3457347) (lf 3457347)))) (node (node (node (lf 1597603) (lf 3383707) (lf 1597603) (lf 1597603)) (node (lf 129204361715875) (lf 900805692213329948) (lf 129204361715875) (lf 129204361715875)) (node (lf 100344827939109294114947140) (lf 128655343566906) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943823) (lf 7453178241490100633620) (lf 16040943823) (lf 16040943823))) (node (node (lf 1433739) (lf 94567328546860) (lf 1433739) (lf 1433739)) (node (lf 91880723694654925561987088) (lf 5771804712) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12544308438262509764628) (lf 16643981388) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 17248936127) (lf 891813891624452122) (lf 17248936127) (lf 17248936127))) (node (node (lf 50031738740763) (lf 1138742) (lf 50031738740763) (lf 50031738740763)) (node (lf 11732417495893935505438) (lf 116559775957036) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 14832803997) (lf 909820591069544490) (lf 14832803997) (lf 14832803997)) (node (lf 3490079) (lf 999917875672891430) (lf 3490079) (lf 3490079))) (node (node (lf 15101075601) (lf 116557561380948) (lf 15101075601) (lf 15101075601)) (node (lf 47834057990211) (lf 981886979388424246) (lf 47834057990211) (lf 47834057990211)) (node (lf 61029808136231) (lf 1044931877552914440) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457357) (lf 972891882009526342) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221798021) (lf 837755296490422283) (lf 13221798021) (lf 13221798021)) (node (lf 59926672416781) (lf 8043645193033766928412) (lf 59926672416781) (lf 59926672416781)) (node (lf 14027448519) (lf 9150566950839874437184) (lf 14027448519) (lf 14027448519)) (node (lf 111830139851395718072385586) (lf 7674737328758622568468) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1187981) (lf 9060139060) (lf 1187981) (lf 1187981)) (node (lf 102266595197074) (lf 622632) (lf 102266595197074) (lf 102266595197074)) (node (lf 12618104422856248672278) (lf 14630469718) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17248821441) (lf 8560036937906308562980) (lf 17248821441) (lf 17248821441))) (node (node (lf 1286173) (lf 12483354682) (lf 1286173) (lf 1286173)) (node (lf 12953575601) (lf 136350985551916) (lf 12953575601) (lf 12953575601)) (node (lf 1843297) (lf 1044949471014486096) (lf 1843297) (lf 1843297)) (node (lf 3391789) (lf 8781559999676346351658) (lf 3391789) (lf 3391789))) (node (node (lf 12013887651) (lf 128652189450326) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453641) (lf 128649974612022) (lf 44535120453641) (lf 44535120453641)) (node (lf 8781695141208057757862) (lf 118760812396552) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3391835))) (node (node (node (lf 221195) (lf 1008892084880637963) (lf 221195) (lf 221195)) (node (lf 130303739076749) (lf 10469605404) (lf 130303739076749) (lf 130303739076749)) (node (lf 101553310987325458780586000) (lf 1117002666804428872) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7986798647) (lf 7453223278585886048278) (lf 7986798647) (lf 7986798647))) (node (node (lf 1220629) (lf 123154362794036) (lf 1220629) (lf 1220629)) (node (lf 34638576050203) (lf 1035951066443415592) (lf 34638576050203) (lf 34638576050203)) (node (lf 104576584825608357357961290) (lf 136354072559706) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3326217) (lf 972885282657959972) (lf 3326217) (lf 3326217))) (node (node (lf 121506572181645) (lf 1116998269764829248) (lf 121506572181645) (lf 121506572181645)) (node (lf 6644392003) (lf 1008916274136809524) (lf 6644392003) (lf 6644392003)) (node (lf 17248821457) (lf 855766396733407240) (lf 17248821457) (lf 17248821457)) (node (lf 3522871) (lf 909831590682116158) (lf 3522871) (lf 3522871))) (node (node (lf 88859811120685952352403462) (lf 1117015860944044039) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128107668906181) (lf 1035947767908483126) (lf 128107668906181) (lf 128107668906181)) (node (lf 1925227) (lf 7010501415318493364236) (lf 1925227) (lf 1925227)) (lf 3359083)))) (node (node (node (node (lf 1204357) (lf 3473785) (lf 1204357) (lf 1204357)) (node (lf 58827831894059) (lf 1008892084880736284) (lf 58827831894059) (lf 58827831894059)) (node (lf 1053962173196812426) (lf 8634031091878768312378) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7315497005) (lf 7453340366678639755276) (lf 7315497005) (lf 7315497005))) (node (node (lf 774704907278172292) (lf 5771689995) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12819243183) (lf 94561624227880) (lf 12819243183) (lf 12819243183)) (node (lf 14698586323) (lf 1008926169741606988) (lf 14698586323) (lf 14698586323)) (node (lf 893021) (lf 7453223280784909303834) (lf 893021) (lf 893021))) (node (node (lf 1237141) (lf 5771804683) (lf 1237141) (lf 1237141)) (node (lf 12685107357) (lf 9150422824656682041388) (lf 12685107357) (lf 12685107357)) (node (lf 6241869853) (lf 101165002874900) (lf 6241869853) (lf 6241869853)) (node (lf 3277079) (lf 999900283486847014) (lf 3277079) (lf 3277079))) (node (node (lf 15100797085) (lf 119852807847947) (lf 15100797085) (lf 15100797085)) (node (lf 13490495683) (lf 14630469684) (lf 13490495683) (lf 13490495683)) (node (lf 15637979301) (lf 118758396182536) (lf 15637979301) (lf 15637979301)) (node (lf 3342661) (lf 127557845844072) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2483101701) (lf 9060401163) (lf 2483101701) (lf 2483101701)) (node (lf 8633859947400709554314) (lf 10469408796) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344827939109294114897932) (lf 109964048269376) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1076488969238724782) (lf 828753600833699860) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1695879) (lf 94567328743468) (lf 1695879) (lf 1695879)) (node (lf 864788446912544912) (lf 442408) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 119311307415701) (lf 8634058127770183745620) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577716415) (lf 7453340374375221149722) (lf 16577716415) (lf 16577716415))) (node (node (lf 102815008792731) (lf 864793387331960843) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953575583) (lf 11543429164) (lf 12953575583) (lf 12953575583)) (node (lf 53332690034719) (lf 108864000188486) (lf 53332690034719) (lf 53332690034719)) (node (lf 3309861) (lf 855785095679164458) (lf 3309861) (lf 3309861))) (node (node (lf 2885984291) (lf 1008922874092453972) (lf 2885984291) (lf 2885984291)) (node (lf 98530627489893313900199942) (lf 1116994970222805046) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563847118569510) (lf 111063023042568) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3244369) (lf 1044953874094161990) (lf 3244369) (lf 3244369)))) (node (node (node (lf 319495) (lf 900805692213133323) (lf 319495) (lf 319495)) (node (lf 11068532859376786292748) (lf 900805692481929244) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14966972619) (lf 128655746220096) (lf 14966972619) (lf 14966972619)) (node (lf 1859795) (lf 7674755343157132083220) (lf 1859795) (lf 1859795))) (node (node (lf 1712273) (lf 105562176487476) (lf 1712273) (lf 1712273)) (node (lf 1387172460461588500) (lf 14227767336) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15101272277) (lf 15435874390) (lf 15101272277) (lf 15101272277)) (node (lf 3260675) (lf 828759099465662500) (lf 3260675) (lf 3260675))) (node (node (lf 10478164980977407000588) (lf 900825487650652224) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953559217) (lf 116553870131252) (lf 12953559217) (lf 12953559217)) (node (lf 193520556818512) (lf 765688905285599240) (lf 193520556818512) (lf 193520556818512)) (node (lf 3178801) (lf 118759605272624) (lf 3178801) (lf 3178801))) (node (node (lf 29140078338083) (lf 1008926169741606923) (lf 29140078338083) (lf 29140078338083)) (node (lf 57729259970569) (lf 981901273039798326) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 127557845188616) (lf 1908841) (lf 1908841)) (lf 3539291))) (node (node (node (lf 1269899) (lf 1053928084040663068) (lf 1269899) (lf 1269899)) (node (lf 8707709976289488486540) (lf 8634031075386093895708) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123709085573321) (lf 9150566955237920948296) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023655) (lf 7453250300183650320406) (lf 2023655) (lf 2023655))) (node (node (lf 46732801187861) (lf 425995) (lf 46732801187861) (lf 46732801187861)) (node (lf 11585104749883086422042) (lf 15704342568) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122610379350219) (lf 9150639026026098540640) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260685) (lf 1044953871812460580) (lf 3260685) (lf 3260685))) (node (node (lf 4228112411) (lf 109960223178824) (lf 4228112411) (lf 4228112411)) (node (lf 14161584323) (lf 119852807847988) (lf 14161584323) (lf 14161584323)) (node (lf 6913024067) (lf 891797393312530440) (lf 6913024067) (lf 6913024067)) (node (lf 3506491) (lf 891820490707484740) (lf 3506491) (lf 3506491))) (node (node (lf 126455515504774) (lf 15435874315) (lf 126455515504774) (lf 126455515504774)) (node (lf 1044953874296258756) (lf 1035951066443415606) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 109412288176133265261609002) (lf 7453232280287582666764) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3178861)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (node (lf 90068884532267570048622602) (lf 774704901438930972) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535388921869) (lf 12482953274) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941677) (lf 972886380558991372) (lf 1941677) (lf 1941677))) (node (node (lf 385035) (lf 126452897726504) (lf 385035) (lf 385035)) (node (lf 16040452267) (lf 1035922479140667432) (lf 16040452267) (lf 16040452267)) (node (lf 14698569875) (lf 1035951066443415628) (lf 14698569875) (lf 14698569875)) (node (lf 2105533) (lf 828755800259641370) (lf 2105533) (lf 2105533))) (node (node (lf 1777813) (lf 119856096297014) (lf 1777813) (lf 1777813)) (node (lf 864795044787617948) (lf 9150485875051465343020) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 6241820749) (lf 765696606900404250) (lf 6241820749) (lf 6241820749)) (node (lf 3195163) (lf 972885282792177702) (lf 3195163) (lf 3195163))) (node (node (lf 1581213) (lf 123154631229516) (lf 1581213) (lf 1581213)) (node (lf 13490495621) (lf 1117015860944044084) (lf 13490495621) (lf 13490495621)) (node (lf 127558517031076) (lf 891806189405683720) (lf 127558517031076) (lf 127558517031076)) (node (lf 3260743) (lf 7453376422963449479230) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630618117) (lf 85764591550475) (lf 4630618117) (lf 4630618117)) (node (lf 1417261) (lf 954848888547098652) (lf 1417261) (lf 1417261)) (node (lf 6376005711) (lf 12885524544) (lf 6376005711) (lf 6376005711)) (node (lf 974947) (lf 7453250299084138692628) (lf 974947) (lf 974947))) (node (node (lf 7600842271574581133446) (lf 981879286095626284) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105564995960976) (lf 12482723880) (lf 105564995960976) (lf 105564995960976)) (node (lf 972894631594852500) (lf 123159530176596) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 140753998954686) (lf 8560199061995336056858) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 120409073885339) (lf 954865384644313146) (lf 120409073885339) (lf 120409073885339)) (node (lf 1581121) (lf 119858310889516) (lf 1581121) (lf 1581121)) (node (lf 105784551419033653416149022) (lf 14497022075) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260711) (lf 7453340383171314171946) (lf 3260711) (lf 3260711))) (node (node (lf 6644097059) (lf 14228217940) (lf 6644097059) (lf 6644097059)) (node (lf 8486430125394151096454) (lf 981894675969933366) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407277777063) (lf 127555697704968) (lf 131407277777063) (lf 131407277777063)) (node (lf 3391829) (lf 1071975472529522768) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1630343) (lf 954848891969896476) (lf 1630343) (lf 1630343)) (node (lf 97318390292621) (lf 8633977032190565351452) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 981894675969966152) (lf 16040845519) (lf 16040845519)) (node (lf 991349) (lf 972891878654083092) (lf 991349) (lf 991349))) (node (node (lf 1812127763) (lf 109960491499572) (lf 1812127763) (lf 1812127763)) (node (lf 11437260579116744491030) (lf 126450683002920) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 136904298930377) (lf 8486511200076538052698) (lf 136904298930377) (lf 136904298930377)) (node (lf 3514795) (lf 8560081973902582349860) (lf 3514795) (lf 3514795))) (node (node (lf 12684861595) (lf 981890280943468608) (lf 12684861595) (lf 12684861595)) (node (lf 17248559281) (lf 128649974431796) (lf 17248559281) (lf 17248559281)) (node (lf 123710025179345) (lf 118756651139080) (lf 123710025179345) (lf 123710025179345)) (node (lf 3391797) (lf 972885283463266352) (lf 3391797) (lf 3391797))) (node (node (lf 11611185285) (lf 14630871130) (lf 11611185285) (lf 11611185285)) (node (lf 114912455614661) (lf 14227767350) (lf 114912455614661) (lf 114912455614661)) (node (lf 66527500509225) (lf 972858892767887372) (lf 66527500509225) (lf 66527500509225)) (lf 3408225))) (node (node (node (lf 42333143932933) (lf 1116978478555529244) (lf 42333143932933) (lf 42333143932933)) (node (lf 3288719403) (lf 10469687324) (lf 3288719403) (lf 3288719403)) (node (lf 114912791167120) (lf 9150620998433449492552) (lf 114912791167120) (lf 114912791167120)) (node (lf 206716307161204) (lf 891813891356016662) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 14295408787) (lf 102263641554998) (lf 14295408787) (lf 14295408787)) (node (lf 103916399583387) (lf 94563100688428) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610245066907) (lf 136355146301546) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211535) (lf 828759099599880230) (lf 3211535) (lf 3211535))) (node (node (lf 6375858207) (lf 1008916277022687304) (lf 6375858207) (lf 6375858207)) (node (lf 15235342531) (lf 136347495530548) (lf 15235342531) (lf 15235342531)) (node (lf 1925347) (lf 765702099425329160) (lf 1925347) (lf 1925347)) (node (lf 3350935) (lf 909835988728627270) (lf 3350935) (lf 3350935))) (node (node (lf 57727112241189) (lf 1117019160754192486) (lf 57727112241189) (lf 57727112241189)) (node (lf 50033081294923) (lf 1053968763756265526) (lf 50033081294923) (lf 50033081294923)) (node (lf 130307900334283) (lf 7453250294686092181516) (lf 130307900334283) (lf 130307900334283)) (lf 3482023))))) (node (node (node (node (node (lf 548869) (lf 3506547) (lf 548869) (lf 548869)) (node (lf 57727649128485) (lf 16644104312) (lf 57727649128485) (lf 57727649128485)) (node (lf 120410416439491) (lf 16643981366) (lf 120410416439491) (lf 120410416439491)) (node (lf 1071986469458690218) (lf 972874285930905612) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 81000834017453136398098442) (lf 109960223064104) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 4228243499) (lf 123155772080156) (lf 4228243499) (lf 4228243499)) (node (lf 5839167571) (lf 1008922871206674508) (lf 5839167571) (lf 5839167571)) (node (lf 1153058410315186360) (lf 1044936278686892054) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 117108525670533) (lf 109955995058187) (lf 117108525670533) (lf 117108525670533)) (node (lf 855787295844221098) (lf 94563771793452) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 999920078253801626) (lf 108859503460360) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3178773) (lf 8560081975002093977638) (lf 3178773) (lf 3178773))) (node (node (lf 1826975) (lf 1117002666804314119) (lf 1826975) (lf 1826975)) (node (lf 42336097181763) (lf 123151745466420) (lf 42336097181763) (lf 42336097181763)) (node (lf 15772442819) (lf 1044925280483049480) (lf 15772442819) (lf 15772442819)) (node (lf 3506497) (lf 1071965575314260038) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597579) (lf 3473789) (lf 1597579) (lf 1597579)) (node (lf 129204227498147) (lf 94568469331996) (lf 129204227498147) (lf 129204227498147)) (node (lf 44535388872717) (lf 123157785346106) (lf 44535388872717) (lf 44535388872717)) (node (lf 1648378493358686254) (lf 1044953870201847820) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1433745) (lf 1138728) (lf 1433745) (lf 1433745)) (node (lf 26941189365801) (lf 5771788328) (lf 26941189365801) (lf 26941189365801)) (node (lf 12544308438262509879364) (lf 1117019159478976588) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 17249001695) (lf 8781415875692177211418) (lf 17249001695) (lf 17249001695))) (node (node (lf 32437673631771) (lf 128652189450294) (lf 32437673631771) (lf 32437673631771)) (node (lf 34638576148527) (lf 1116987273641558060) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832853149) (lf 118758262661156) (lf 14832853149) (lf 14832853149)) (node (lf 3440925) (lf 972891879862042662) (lf 3440925) (lf 3440925))) (node (node (lf 1581201) (lf 1138764) (lf 1581201) (lf 1581201)) (node (lf 56629748359235) (lf 102259682132022) (lf 56629748359235) (lf 56629748359235)) (node (lf 61029942616103) (lf 891809487940616200) (lf 61029942616103) (lf 61029942616103)) (node (lf 3195211) (lf 972891881875308612) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221601413) (lf 85770967105564) (lf 13221601413) (lf 13221601413)) (node (lf 59926403964941) (lf 8633913981795782049820) (lf 59926403964941) (lf 59926403964941)) (node (lf 6375989319) (lf 8265123235300205346880) (lf 6375989319) (lf 6375989319)) (node (lf 811091) (lf 7453340371076686266388) (lf 811091) (lf 811091))) (node (node (lf 3288473609) (lf 11543085067) (lf 3288473609) (lf 3288473609)) (node (lf 3959873587) (lf 116553870311464) (lf 3959873587) (lf 3959873587)) (node (lf 52232641372183) (lf 136353669906516) (lf 52232641372183) (lf 52232641372183)) (node (lf 2105537) (lf 7305658340891777351716) (lf 2105537) (lf 2105537))) (node (node (lf 8043618172539944263818) (lf 981886979388424203) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953575613) (lf 126455380754476) (lf 12953575613) (lf 12953575613)) (node (lf 14967070927) (lf 118760544362566) (lf 14967070927) (lf 14967070927)) (node (lf 3244331) (lf 7674755355251759988778) (lf 3244331) (lf 3244331))) (node (node (lf 11476983971) (lf 123154362794070) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453701) (lf 116553870311478) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805726941351) (lf 118760409694216) (lf 135805726941351) (lf 135805726941351)) (lf 3359063))) (node (node (node (lf 9740205152083120300038) (lf 85771235803164) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 130304007577765) (lf 981870486714155036) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388905489) (lf 9150539933640156676168) (lf 44535388905489) (lf 44535388905489)) (node (lf 8121147479) (lf 828747003898052630) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013756563) (lf 9060401204) (lf 12013756563) (lf 12013756563)) (node (lf 16711688377) (lf 1053962166686400552) (lf 16711688377) (lf 16711688377)) (node (lf 1794139) (lf 9150621008329054142554) (lf 1794139) (lf 1794139)) (node (lf 3227913) (lf 1044936279626416164) (lf 3227913) (lf 3227913))) (node (node (lf 14832345237) (lf 12886007872) (lf 14832345237) (lf 14832345237)) (node (lf 5033746499) (lf 105558217064500) (lf 5033746499) (lf 5033746499)) (node (lf 141302345441489) (lf 936830091722391560) (lf 141302345441489) (lf 141302345441489)) (node (lf 3359031) (lf 972891880533131312) (lf 3359031) (lf 3359031))) (node (node (lf 56628540203047) (lf 15033491552) (lf 56628540203047) (lf 56628540203047)) (node (lf 128107668906183) (lf 704566) (lf 128107668906183) (lf 128107668906183)) (node (lf 136904835915977) (lf 6272586616372495335436) (lf 136904835915977) (lf 136904835915977)) (lf 3195235)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408249) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10920940888539839889416) (lf 85765531172892) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 981897982089117834) (lf 1008908577555447866) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1941613) (lf 118759604977676) (lf 1941613) (lf 1941613))) (node (node (lf 702640716170477700) (lf 116557292929064) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7449600047) (lf 128653330300956) (lf 7449600047) (lf 7449600047)) (node (lf 5839151171) (lf 1117009263874179148) (lf 5839151171) (lf 5839151171)) (node (lf 1007675) (lf 972891878788300822) (lf 1007675) (lf 1007675))) (node (node (lf 10256632915856606773254) (lf 116553870131211) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 855786745484361882) (lf 1116987273641377836) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510321755) (lf 101164466003980) (lf 6510321755) (lf 6510321755)) (node (lf 3162391) (lf 909828290939273254) (lf 3162391) (lf 3162391))) (node (node (lf 14966841503) (lf 116553870311435) (lf 14966841503) (lf 14966841503)) (node (lf 46734412128261) (lf 1008926169741606964) (lf 46734412128261) (lf 46734412128261)) (node (lf 15235326117) (lf 891803990382395400) (lf 15235326117) (lf 15235326117)) (node (lf 3178821) (lf 118761215950928) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7158066364012550996100) (lf 9060024331) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129205167055019) (lf 85767007666204) (lf 129205167055019) (lf 129205167055019)) (node (lf 100344237589254090412032012) (lf 9150639005135377612858) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943791) (lf 7305649324896429572116) (lf 16040943791) (lf 16040943791))) (node (node (lf 1695883) (lf 94561624227851) (lf 1695883) (lf 1695883)) (node (lf 11215841098488869093392) (lf 123151745204264) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311307530437) (lf 14227783764) (lf 119311307530437) (lf 119311307530437)) (node (lf 17248805055) (lf 909828290133966874) (lf 17248805055) (lf 17248805055))) (node (node (lf 85231410240267290920763402) (lf 136348502523958) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11732412989545260630046) (lf 9150539918246993887276) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1008927827197329564) (lf 909820591472197674) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3195173) (lf 1044953871946678310) (lf 3195173) (lf 3195173))) (node (node (lf 1008911880251736208) (lf 981901276059746388) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 56630151012419) (lf 1008908577555300406) (lf 56630151012419) (lf 56630151012419)) (node (lf 108203214782563847118798918) (lf 104465953177608) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490125) (lf 8560226107782356140102) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1105927) (lf 864776899422322716) (lf 1105927) (lf 1105927)) (node (lf 59926403915789) (lf 8265006121918684200988) (lf 59926403915789) (lf 59926403915789)) (node (lf 14966989007) (lf 8634085138372831739968) (lf 14966989007) (lf 14966989007)) (node (lf 2023651) (lf 972886381095862292) (lf 2023651) (lf 2023651))) (node (node (lf 11879456909) (lf 3624304651) (lf 11879456909) (lf 11879456909)) (node (lf 1387172460461703204) (lf 136347495530536) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 12618104419007622332438) (lf 1117012562409111638) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3162371) (lf 7010528450110397169700) (lf 3162371) (lf 3162371))) (node (node (lf 15944730714125) (lf 12483387450) (lf 15944730714125) (lf 15944730714125)) (node (lf 17248559295) (lf 102258474139700) (lf 17248559295) (lf 17248559295)) (node (lf 1585320401457348688) (lf 122060287205470) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3440941) (lf 891813893100847152) (lf 3440941) (lf 3440941))) (node (node (lf 15235113123) (lf 1106006) (lf 15235113123) (lf 15235113123)) (node (lf 57729259986953) (lf 622646) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076843046387410583718) (lf 1071967769371164680) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3440987))) (node (node (node (lf 352267) (lf 1008892087766876188) (lf 352267) (lf 352267)) (node (lf 6936768500368374268044) (lf 1116978477548535836) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12396576851988690042896) (lf 8265123239698251857992) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7986667575) (lf 828753600967917590) (lf 7986667575) (lf 7986667575))) (node (node (lf 29139004465171) (lf 126452897726516) (lf 29139004465171) (lf 29139004465171)) (node (lf 32439015923739) (lf 15033172008) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584825608357357961242) (lf 126458870415456) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178765) (lf 7453376408669798318116) (lf 3178765) (lf 3178765))) (node (node (lf 8117414155484147122316) (lf 1116998270033264704) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 97322144410151951708749891) (lf 13422362676) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 9445746397716005191888) (lf 909809593067159560) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3359035) (lf 936853188446388286) (lf 3359035) (lf 3359035))) (node (node (lf 95668720124038) (lf 1117015861950873696) (lf 95668720124038) (lf 95668720124038)) (node (lf 128107668971721) (lf 1053962166686400566) (lf 128107668971721) (lf 128107668971721)) (node (lf 59930565173323) (lf 972867688861040652) (lf 59930565173323) (lf 59930565173323)) (lf 3391851)))) (node (node (node (node (lf 1335429) (lf 3506553) (lf 1335429) (lf 1335429)) (node (lf 58827831861283) (lf 1053928081825529884) (lf 58827831861283) (lf 58827831861283)) (node (lf 8634058124478159274122) (lf 116560715481146) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1639370194860736556) (lf 7453367388276404027404) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 139275) (lf 119855827861544) (lf 139275) (lf 139275)) (node (lf 16040468655) (lf 94563100622888) (lf 16040468655) (lf 16040468655)) (node (lf 14295916739) (lf 1053962166686400588) (lf 14295916739) (lf 14295916739)) (node (lf 1711434936395595868) (lf 6272640667264605274138) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1515671) (lf 9328836662) (lf 1515671) (lf 1515671)) (node (lf 12953559213) (lf 8633941012189639344172) (lf 12953559213) (lf 12953559213)) (node (lf 6510321749) (lf 118757188919316) (lf 6510321749) (lf 6510321749)) (node (lf 3293463) (lf 1044936279760633894) (lf 3293463) (lf 3293463))) (node (node (lf 1581215) (lf 119856096297036) (lf 1581215) (lf 1581215)) (node (lf 14295802051) (lf 1117012562409111604) (lf 14295802051) (lf 14295802051)) (node (lf 15906414757) (lf 1044926379994693640) (lf 15906414757) (lf 15906414757)) (node (lf 3162439) (lf 1044957171689521246) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630585349) (lf 1105931) (lf 4630585349) (lf 4630585349)) (node (lf 8633913991695816810634) (lf 837755296490635292) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1695823) (lf 981890277923455040) (lf 1695823) (lf 1695823)) (node (lf 958563) (lf 7305658332095684329492) (lf 958563) (lf 958563))) (node (node (lf 1433759) (lf 954857684640038923) (lf 1433759) (lf 1433759)) (node (lf 105564995961004) (lf 136347495350312) (lf 105564995961004) (lf 105564995961004)) (node (lf 121510330671253) (lf 119860995244116) (lf 121510330671253) (lf 121510330671253)) (node (lf 16040845503) (lf 7453376403172240179226) (lf 16040845503) (lf 16040845503))) (node (node (lf 120407194837147) (lf 900822189115768890) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325103) (lf 1116987273641639980) (lf 12819325103) (lf 12819325103)) (node (lf 53332690001999) (lf 111063023394890) (lf 53332690001999) (lf 53332690001999)) (node (lf 3162407) (lf 909828291207708714) (lf 3162407) (lf 3162407))) (node (node (lf 6644080675) (lf 1035944471588290644) (lf 6644080675) (lf 6644080675)) (node (lf 98531217785703672605851654) (lf 954868679756480566) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214782563297027211302) (lf 114361557975048) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3293521) (lf 1044953874362597450) (lf 3293521) (lf 3293521)))) (node (node (node (lf 581639) (lf 900805696709787676) (lf 581639) (lf 581639)) (node (lf 11068532857727317475340) (lf 7822320292945868685340) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16040714443) (lf 9150639008433912496192) (lf 16040714443) (lf 16040714443)) (node (lf 1859763) (lf 972888580119150612) (lf 1859763) (lf 1859763))) (node (node (lf 14027202705) (lf 105557411659787) (lf 14027202705) (lf 14027202705)) (node (lf 30239992635415) (lf 1117009263874179112) (lf 30239992635415) (lf 30239992635415)) (node (lf 136903762026697) (lf 1117019159478976598) (lf 136903762026697) (lf 136903762026697)) (node (lf 3285391) (lf 7010555471708161441828) (lf 3285391) (lf 3285391))) (node (node (lf 1279072873654419468) (lf 954868683179196480) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 12953526449) (lf 5771804724) (lf 12953526449) (lf 12953526449)) (node (lf 193520556802128) (lf 792710503452475400) (lf 193520556802128) (lf 193520556802128)) (node (lf 3211569) (lf 999900284157935664) (lf 3211569) (lf 3211569))) (node (node (lf 29140078370853) (lf 1035947770123173978) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729796874249) (lf 1008922871206674486) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500755017) (lf 130856380121096) (lf 66527500755017) (lf 66527500755017)) (lf 3318163))) (node (node (node (lf 1400971) (lf 10470088732) (lf 1400971) (lf 1400971)) (node (lf 8707709974640019669132) (lf 116558702215196) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085524113) (lf 8634085142770878251080) (lf 123709085524113) (lf 123709085524113)) (node (lf 2039929) (lf 7453277321781414592534) (lf 2039929) (lf 2039929))) (node (node (lf 46732801122309) (lf 1138740) (lf 46732801122309) (lf 46732801122309)) (node (lf 105016045559987) (lf 1117021358502264872) (lf 105016045559987) (lf 105016045559987)) (node (lf 122610379350171) (lf 136354475212896) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293453) (lf 828755801064947750) (lf 3293453) (lf 3293453))) (node (node (lf 6375596059) (lf 981894678989979720) (lf 6375596059) (lf 6375596059)) (node (lf 15235326147) (lf 123151745384500) (lf 15235326147) (lf 15235326147)) (node (lf 6913024035) (lf 909811792090447880) (lf 6913024035) (lf 6913024035)) (node (lf 3522875) (lf 936856486981271620) (lf 3522875) (lf 3522875))) (node (node (lf 1035923583015338118) (lf 15436177510) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1044953874766045382) (lf 1053965465221333046) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 109412288167125515646877738) (lf 828755799320117260) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3244399)))) (node (node (node (node (lf 1335431) (lf 3375485) (lf 1335431) (lf 1335431)) (node (lf 90068884532267569981440010) (lf 774704902915325980) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 59928551710789) (lf 8265123232001670463546) (lf 59928551710789) (lf 59928551710789)) (node (lf 1957999) (lf 7674755338759085572108) (lf 1957999) (lf 1957999))) (node (node (lf 81605370723245044590002182) (lf 128652189450280) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 1053936877918584872) (lf 12819226791) (lf 12819226791)) (node (lf 981901281160872082) (lf 1053965465221333068) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1941725) (lf 7231889373497756303386) (lf 1941725) (lf 1941725))) (node (node (lf 14564139157) (lf 123154362794038) (lf 14564139157) (lf 14564139157)) (node (lf 1564735) (lf 981879282807177260) (lf 1564735) (lf 1564735)) (node (lf 6241820701) (lf 118757591572506) (lf 6241820701) (lf 6241820701)) (node (lf 3244315) (lf 7674737338654227218470) (lf 3244315) (lf 3244315))) (node (node (lf 1843357) (lf 128651921014860) (lf 1843357) (lf 1843357)) (node (lf 14295801989) (lf 15435874356) (lf 14295801989) (lf 14295801989)) (node (lf 129757540286628) (lf 909820588183601160) (lf 129757540286628) (lf 129757540286628)) (node (lf 3342663) (lf 7674755366246876266558) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483200005) (lf 85771235426332) (lf 2483200005) (lf 2483200005)) (node (lf 26941055131685) (lf 981870486713974812) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449747535) (lf 1116998268757835840) (lf 7449747535) (lf 7449747535)) (node (lf 974931) (lf 828759098391920660) (lf 974931) (lf 974931))) (node (node (lf 1187857) (lf 1008900880973791243) (lf 1187857) (lf 1187857)) (node (lf 105564995944592) (lf 1116994970222805032) (lf 105564995944592) (lf 105564995944592)) (node (lf 990909030104334484) (lf 9150593983432754987092) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140753462083774) (lf 1044953871141371930) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 120409073901723) (lf 954865381221548043) (lf 120409073901723) (lf 120409073901723)) (node (lf 175926223028272) (lf 8486511174787770613804) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025195727) (lf 122058139721822) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309863) (lf 7453367404769078444074) (lf 3309863) (lf 3309863))) (node (node (lf 11208532131) (lf 1117009263874179079) (lf 11208532131) (lf 11208532131)) (node (lf 1035937878814244998) (lf 1008916274136809526) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 135805324288199) (lf 130854232637448) (lf 135805324288199) (lf 135805324288199)) (node (lf 3424597) (lf 8781695128555888640080) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9740061023700435124228) (lf 954848888546885643) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 103915460059301) (lf 109961632350236) (lf 103915460059301) (lf 103915460059301)) (node (lf 8781650092566125297862) (lf 1008916274136842312) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 958549) (lf 8191291198819703324692) (lf 958549) (lf 958549))) (node (node (lf 10403094675) (lf 5100699659) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503578662) (lf 704552) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101272265) (lf 8634085152666482901082) (lf 15101272265) (lf 15101272265)) (node (lf 3547567) (lf 891813892295540772) (lf 3547567) (lf 3547567))) (node (node (lf 14832345243) (lf 981890277923356683) (lf 14832345243) (lf 14832345243)) (node (lf 9445602264933595545776) (lf 442420) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15101321433) (lf 101165002031112) (lf 15101321433) (lf 15101321433)) (node (lf 3424565) (lf 7453376415266868084784) (lf 3424565) (lf 3424565))) (node (node (lf 94569074278532) (lf 1117012563415990362) (lf 94569074278532) (lf 94569074278532)) (node (lf 119310502125765) (lf 1117009263874179126) (lf 119310502125765) (lf 119310502125765)) (node (lf 1621353597059530792) (lf 6272568601973985820684) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 3440993))) (node (node (node (lf 42334217805837) (lf 1116978478823964700) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719399) (lf 1116978477548617756) (lf 3288719399) (lf 3288719399)) (node (lf 123159329751184) (lf 128656283091016) (lf 123159329751184) (lf 123159329751184)) (node (lf 206716307144808) (lf 909828289865531414) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 117108525670547) (lf 102258474139659) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015911276715) (lf 1053936877918650412) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245001371) (lf 76974068432904) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244303) (lf 7305703377987562766374) (lf 3244303) (lf 3244303))) (node (node (lf 10551960982613777399830) (lf 1035937874518523976) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 14161633475) (lf 1008922871206674484) (lf 14161633475) (lf 14161633475)) (node (lf 1859779) (lf 792723697592205320) (lf 1859779) (lf 1859779)) (node (lf 3375425) (lf 936857586492899398) (lf 3375425) (lf 3375425))) (node (node (lf 26940786663433) (lf 15704342539) (lf 26940786663433) (lf 26940786663433)) (node (lf 50032947060803) (lf 15435874358) (lf 50032947060803) (lf 50032947060803)) (node (lf 130307900137643) (lf 7674611223571009454092) (lf 130307900137643) (lf 130307900137643)) (lf 3359091))))))
set_option maxRecDepth 524288 in
private def p30377 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7fc88f453b8a76027a893cf1b1eb63ad479e8dc31c2a09fc03681b903fe031c12091258eae086a84ece9b1aee3aa46f58ea300aa0a2c0ff806b04824272891d0cb043d4486189830aa23f031c39f50cba1961c8288dc06d05160b6473b8d6f1cea378c0ff80c705da06e41208757043d41be06a847c86570a2c02a81750656446c837511d8d361a8c1af511b8e76202c3bd51199ea207fc6da51179e1e445616c8e7ea22705e439f47a98efa1ea2888c81b0e35443e06782bca0cf016c833510d837e0a840f7408f80e60674047510b830602f2856d0ad043d3f7603b8fdca21311642e947018e02027a872c05521c9426684c80848e1b1fe43865107879a11ba882c7970dc5440e053847ca2030a1483747a7903a1e9a87fc077052202f2843c09f210e044220bc079082d43f61e9846ca1f702a405d82b8a1f3011404a50f785b21cfa381c0310109189e04f87030fae1fec31350f5a1521d1a879c051079a0eda37fc09f0dfe42a403150f18ad21202382c705013d43be85487b48df71bec04f48019046200432650ed90161c4c86a50eb80a207ec01a805e86570bb4195508fa1521d6283bc051006e0f54030473f80a2423c3eb873f03d2002c0029076a11f01443758717211d43a61ab90e784ca0afa872c0dd02e601bc17682d9025e4354844871ea0f3003c04f90790da141ee03b907a8f27202c3c950e3838209d23cfc77d0f3d426684c809ea1c3011413090df8382077a86ec6fd013d436e85e8344a1b30144060808100c2435e85486f2a1ab0374087421985da0862869c50f091a14cc27750d1816e4322867c06f0431433615583448ee3208c3b850cb8ff21d22864c0a5057942ee06790baa18f034c15e50c58f721df437c50c380ba11341ddc371077543063a587d70ded42fe03980cf04ca427a85ec8110f0542ee13282b88cf719ec85cc697101e208c41050b78ec21d063fe87408dbb1b743e150b5890615423e6c8230f991dbe84487468dc31b843b74811902620423dec8230f7942ce33082c505a142760dc909d20dd42c616282cea0d7033483550af88a202f2853c661058a429a856c09f20f21d123a1c81b0e8542ae405873aa153202c37350a180aa07fc85050a7859e413c17950a5905a1dba209c0790825428e33082cf20c219ea3abc7450eae0aba850c03300bd1bc640e86f09fc3193434b8fe10ffd04b637d8743013e04b410f509f808a023284ec21b0e72426e40e8744a123015484850998df6206c37750978186092415750958dfe027a3cdc80b0f35424e39b9091837207aa847c05f0006043a846c6f10eaf20743ab508b889602f236bc6d7013d42264058712a10f1c4c40586fe8daf1b5c3805085808a077a835c07302ca41aa387c81b0e1d41b604f906d0dc5420e14f81ef80b607ba38ac7f90e411b5e36b8715021d4206039808ea0e741cc39b507f82e6043a83ec81b0e6d1c7640e871ca0f7070411d479790361e5a83cc81d0df9051e03a81468e7b1c543fc873ca0ef043c02f90758e1e41ce40d86e28e132074384507180ee41c236cc6d90e7d1fbe41187eea0e30a6c11b506f837207a23aac2ad013e1d54836c81b0df541ae021808ca0d3016c14f9067837e07ba832c05d06e20efa40fc019005a077a3b6c81f0d2d052e03a814a8dbf1b7c3b6504fa09e1dba0e5c1c90396196a831c5e70d091b7636e8816a08341043b75061901e1d76411875c8db7204436d8783067d417e3d8846ea0bb19ac1d584caa0b71f8436e878706811dfe0e2802e8dc31b843bf8340a0b30d0417090578efe1d9e4168766a0ab079479350538a9e41463de88230fb91d7e3af83410db61e0a827c82d0eb54136168900b8d2e402c3af467d8cba19f2825c2c303ca0b7a401c8030c991efe40987be8f971f2c4168722a09319c435d50478fa61f8c3ba50458f76410e41687caa08320b440647c7905a1f1a81fc30906160b2411a503d8e4e40ee409875ea073073c14e8234a06f0c643525035853608ca819c299046940c633c902f8a9e120e40888130fbd11e623c80a9090540b62cc869f097140ae3618686a053197c24384a6a04f005401583a09c3338641248f5ca04b070c0e0830ca0470c24186807703820a6c11a50218382097c119501f86620c227f8c3791fe140766e883cb1b91406e189830ca0330294054854aa02f1b1c80ac3170d49404e02e83baa0231e74807c7f90e2916e62dc85bf0cb5403605780b5005d402e4098824838b070c0e2865aa013017422983baa00f01743428673078540165a683131861400e22e80bca003113c7ffc1870a953ff621c84709ff7028c05881ae9ff319c43444ff78ac2113c2404ff5857a02dc0d74ff381a60d5c15e4ff180f2114c2074fef8ada15943524feb80f20dcc7f54fed889a01741ee837107793fae225840e9fd31a5c19f882110461e027f3c5130d1a10043088fe589da3f8e34b87cb1fc320b440f4fdf8bf63f7614e82369fb7071c119425384a63f6634b87510ffa209a23bc68d0a261004279447588ea11dc05e4fd781d205127eac6550ca2173c2e482a103dd3f4e32e85dd0cfd3f4632e86690cf93f3e24b8499005d3f3632e867d0c820b3a7e5c68f058e0c8417841f7838e0a640fb4fc98a1e1a34299848d09d93f162328fc49f8f079410646798cba19e27e2c3ab07b1) (ReplayFast.packedGroup 6 0x6e402a827d00de046c08b8d230dce38c4736814d047a036c389803302e6023437186cf0df60064023907d086e3bac84883630b4644a47774d238372015413e806f0dce08fc7188d231a4a036c38980330dc61b9483e87430d9e1c240f49091043e15d407c80fb0cda0bbc83fcf2520db122c81cc6d50eb51b9e06381b904fa3fdc10d86e71c6140d615186b8a06736d46e6c1211b9909ce05d833a84df09cc350826ea04301140485009819a02423abc27d0ead40063ad904309d93fe602280d121013fde0da80351feb086c87a805e9fbf186c13a4fdb8102430410d4f239e1e048479143778f120d021bac37706ea196a7ebc1770df53e8602f90751eb509b6022826d012138f6022882d819a4202415c6c31ff120a616f88278ece1d6a412c0c704fa08fc0da87578eae086a405c14f1015208e40287e10a9d208606a847a903b41b4389481b8f5e2012409c11b1c79202e06d83c2901301ac84c48078196441a1e1c2870785086603782189007032487e47ff80d643623fec0d31fe91fee21d90f28e0701ac38147f38d1e429a031c05100c5017e028805e80cb0144032406180a20182033c05100cd17de34585f68beb1a2c2fa45f38d1617ca278c68d09e113b634684ec825f01b409741e980aa07a2042c06b0109086e037821a826301b4098413380da04ca1dbc057076d02060358080880b01c420243b580ae0ed21dcc057077107b602a81ec83d701540f5411180a60442087c053021d100e0388402810701ac041408780d6021a169c66105a50b4633082d085ab198416a44ad8cbe12b2255c65f095512a632f84a8859f1984167421f80de087a178c68f05e113ce34684f289df1a3427742f58d1e0bd2179c68f05e519fe32e867e894f197c25347e39026200a3e4c8130f911dae409876a8f57208c3ff47a590461eaa3a6c8230e991c9641187248da7202c369473190161cc2385c80b0e151bee40d86fa8d9f206c367478b90361e923c4c78b0f111dde3c587768ecb1e2c3b247538f161d4a395c78b0e5505fe3f1817e8fc31f8c3f047d38fc61f4a3e1c7e30f851ebe3f187ae8e531f8c394436f8ffa0dba3f6c7fd0fe51fa63fe87e88f5b1ff43d647a38ffa1e8a36ac82d0da91f6641687ec8efb1df43ec47b98efa1ee23cac77d0f291f5e3eb87fa8fd71f5c3f547358fae1cd22bcc81d0af11b4640e86d08f2320743c8472f903a1cba34bc82b0d2d201641486968fff208434b47f5904e1a5a3f3c8250d2d1936404864c8f1b201c326472d900a193236ac7ff0c99185e3fa86168af31f9c2bc436f8f1a0dba0bfc72d02fd003e36a800e8da71b4c00746d18da2003a367c6cf001d3d7e02a91009eb70374029907e9e4b19848584f1b8d1a434a780c07720713b2603b90329cef01dc81a4e7380ee408271cc0d51fed103e03c840e812b01cc04a409180e60242208c0790821105603c841483e7016c0f941f180b607c20fac05b03e908ee03b823a846701dc119423580ee08d211bc077046d36a603b8fda847301dc11c4d9180ee3f7a1dec05d0779044e02c8112811b01cc046409380e6024a3fcc0751fad051603a8144828701d40a1414980ea05221dfc05d077d0f0602e83c08ef30de480441f780b607da37bc6c50d49027e04f86f70ea3045c7b646e78e8e202c37387128e8b35940a78d5a8def027c37b81171ea11bde04f86f70e6d1cee2c3802e8e6f045c79b47218ffa1d4237bc06f0502027c37b81b9022e0454390880b0e8e087c1768eae8e431b9c6da871b9c861c4e06390a08def027c08b8f0e878701bc0ba82ed224604ba10ec17500aa0b6486a412d8ac2400204fc6f7013e3c6c7ad8eb51e7a370c7448f6d043a031c0dc806d03fe09fc1e1812d02ca391a37ec5951f4114ee039823d012104b606e80c7037201b40ff827f00aa00cc85086e310361b3c39b812d001e07ac21b8361075e3e7402e83ba87874494039823d047e43e477443bb80aa0eec1e186e30b46206c84943bb80be019c01b83c507763e6a10ec0dd02e6031c0dc806d04fe087410d874710161b9c850832f8236391a10ec0cd018e01b4039823d047e41ac7748e47008a428404686e3029a206c38d8130813f1bdc1978f011df2364474d8e7300de0bb40ba80dd0e4204cc097814d09ce031c028806f0502033410e8745103a1bf429d809f1e4a10dc7ff855f1e4514ee0638051050214ea10ec06f00e6087c10e81b5047a427c764453b8e8e1d14405881d0e261bf429d81108e430bb403782810e421fe43a4821f043a06c40da823d210a3b22197c28b065e445c16c8e691cee35bc73a806d05da06e410f874710161b9c063811b0e751d2e036814d02ca04bc06d8e2a8e774284715432f85160cbc6bb8ea91cd2031c0ff9112865f0a2c0368175065e05d4145911f1e611bde893873b222e1de47808ef91b223a6c6fa828100de0bb40638031048208743a587d70dee02040a7811b1c711de616c911b1cd11cee893909d224e01b40ba873b1e023be46c88e731bea0a0417680510482087487687468e7705d4036805505161de46d48f311cee381417681b901ba0304018821f0e8e1d14405881d0da61cec37e800f03da027c1b083af0b4610dc7af912980ba0f0a3bcc28b02ea01b4894832f85da06e410f8745103a1de41975129851605d488fce751b3e)) (q (ReplayFast.packedGroup 6 0x45408d8e7e8307060c08b83ad1c15060e6f1880b1c55000e0018ee9025709948104003850a06e4037805505da087c3a38749213642a4844871521ba08740958059086e01cc0c180bd052e0cac0a68fdb0006036c03083c502ca10dc72d843f103a3952195d0bf022e3b82095c2ed1cda1d2c85f41278ada3c8c14281b900de015404f832b02160ea40ba8d411a860ebc70a803100be1b8c372907d0e861bc43848f5f2122087c10d866d05de049c0958243022a020c3678ee91c8e15d407d848b07121cb47cd836f0b521bf21d7c1751a86350414281b900de01547a8906b1c8e036c019805f0dc61b9483e87430d9e1c247af9091043e15d433682ef024e03ec245864d0dbe0b821d4c09f1e4615b41958285037201bc02a83af0752087c34782ed05de350470a803100be1b8c372907d0df61bc43848f5f212219b41dd81151c8d0eee888849287530a1403780550e8e426c85490ab21ba017c0339091086e00dc01883c50752168c70b86e71c350ebe04f8f230ada0cac39c82851ea2016414281b900de01548358e4701b600cc02f86e320fa1bec3679091086e0d841d783bb1f391ce614281b900de01541768fed043e05343a3909b217e42a485590dd21d6017c0339091086e00dc1e283a90b463bac3738eee8927036c0a786cf0262020c07d8575075e124c1c48f4c875b202c721432b850a06e41958e8905da3fb410f814d0e8e42a4875805f1cda00c4850432b850a372c39f82d91eda03741d68ee91a86350419590e71c2a1ce419743ad850a1cfc16c81b900de015401a90eb0dc61c3c83e86fb0d9e0444848843706c20eb42d191291f390cae19e8ff71d120cac1ab9114a14342fc6f14ff7850a1cfc16c83571ed93d4611e82651fee3ba22b6c09f1ea215b284fc62d0d713d460698f511b691d162be85988adb027c0698d771e461d142b64d5b8a1e1f9a3a2c1b90e8a370c40590e51ab5427614b82b49acb0a5c15c474580f60a140dc8dc30e8a0bb410f87472112087408a8d6e8adb15b479181b91b860f0c87280db1ab735bc08a8d648adb15b47918285037201bc02a8dc31ab60bb40ba8073043e1d1c84d908921ba087421b8d6f1b9f01648854dcb82ea05cc744456d829a3c8c04f82850372015484f8dcb013e0a5c05b81af0ada158435f4dcb813e0a5c0378dcb1b8642746e7509f86ae36d284ec2ed02ea10fc8565099869a0a548635085852a40e61a682bc84d3033c3fe82bf0ada1594134826b0d49400e0c7833a9fdb002c371805f000600141e1400b85da0a1c88887431fb6002c10f4fdb85da05d40974f5186920a5415e4ef9831e3be2696c3630769027e04f8d2d1ea13e862d183bc9a5b027c6968f369ecb11648944f4d86de1cb277cc2a32005395e22c83c09b9b15f43054d2f8e1203ea696c09f1b9a3aba409c4592025027e04f8ef88eaf00c40608fda8e73053c06d8031018206e4036828500aa017c37186e520fa1d0c36787091ebe424410d821f0cda15d412182ef0e7114ee16282f085b7410c3ed854e813f3c8c29d809f1d4637ac0dc8241018635dc0ff8756813f3c8c29d809f1b9a37f46cf81ff018609fc16d81171ce90b6e018805f0dca1c24371870f1a5a34bc036805502e603747d081110df60b6c16b90851e8e395c0de81b31026053c07c80fb059e121c81c453b8a763be27a5c2cf0eba1e0419f4f4382223cfe807800e9df304847b2481d819a11f229dc09f0a763be46cf881d1025395e21b907d00aa07ac2d183b31e8644a47f683611e7e00dc367481d903a3d1c0688ea301b6031c036827f00aa01cc0c2834b022e39d40b987130dc6444437d90991e9a11247a58561025a395c0d75099886e0a8c05e805d0d6e3d0c2238f4aa10b10fc21e8f4d0d6e3d2a40ec0c71d4601b413f805500e6033484281171cea05cc40e5085a10a10ec02e8f42a12742943b6453b819a14ea691c371202520961b883a08a773c8c29d81ff1b9a35da29dcf23037209f404f831f0a7635dc412811b022e048474a8e2d1cd2348c02280330e26036411e86e30dca02343a18709029a087c3f980f8a10b10f4842818f1e95421621b843f017a0a8c7a6507f8aba12023ebc14d021118963eb8624a06b40d419d506d8e1a003a6e6cf231b9a14ea819c3712251373688c81ff1b993fd608d8e0a9cb306e43a1821f05d60cea29dc53b2066031c79181b904fa396408d8e0b048200c47fa4e598a7640cc7918e590242348c1208e209a4706e413e821b0e8e42a46914e59837209f47058e4304821c4c87a821a9caf139c0a681309a7304bc865821e9a6f0bac097453ba0663c8c29d809e9a4b42a4031482d88b61b9e1b883bc8a771b9c022853b0e370594416453b8a76349436c86eb0e35349629d86e7008a209406681b904fa07a4848866d0372015413e806f1a6e34e472180db0e2600cc37186e50d9e1d0c38485750436087c11e82ef011a053439cc0f920fe03ea29dc6e7008a03340dc827d0696046c08b81211a4a1ce484d853b0435349641280cd030a031c0dc805504fa01bc0f490910cda348c37186e50e861c2410d821f047a0bac34782ef011a0cec0a682a31a4a036c01980f90d9e03ec3308f250aea41b2692d1111c56396c0b980dd0df604c421f844909ce39540968e589a471c4c72b46e7904a3b8441280cd018e) (ReplayFast.packedGroup 6 0x90476b488d911a075c470511b80f201d42a0850693b3276443a4ecf80f201dc309911a9d8310042f94e6b9d9e39ac16c8ec0a26f1224254513580f201d4292912ca26714643f35131880217da897c4a91d270b44748c7650f893796039807700ea379474882411d2544b624a8508a257004c01281dea24f02ac0118112a127042c1704d1d8d1e01dc03a82f51a3a424a08bc1172239449613a9123815a028415e4d399a7217d288fd1070cf1446e10f89a093b304a44ec51198d1e1eaa456c8ad0c2623c288bca010c262322872c68f21c9442e334910aa22b1dc43b4511384ce0ae283bc76520ed442e170867d220f1b7c40c5101902e3f4287ec07900ee184c10f8926a1f30b1482650f78062018486b8702a1eb1b7425450f3815a028415c4e179c2e1f9a876ce89094d41de40c8678a0eb41dc83a810ea1d3011c04850e78cc21d743d5824f05a9439630982130eda429417850d9839a073c32d50d581ae11fa869c05503661b3a221c07108861bea865c20b1e2d431e0c58303028542c606990ad830a02f2853c0d32143061c05e509988b60f02226c44d08f942460e08232a10f3d3c7b59085830a0a541a6833a85df1a3c1778800a0e70d043c087830eba20447e6506b8cba40b685c8fd085cb103c30642dd85ba19041725021806210740414ff782e603740974ff5852a0cea7f6d0ef08dd3f6e3f088049f43158423d4f9f80ee0a6c05e4f9d81ce052a368c6d10dc93e6e02990869efb1b1435c4f6d84fa06d411f821a831306247afc0e502253b862298ee0857f062c181829b067509ae13580cf01210ade15f80a7056d3d4681d87829e9b121c2544f498a5212e27a3c4b91e7b19542cc4f23892a12e2777c29d1ce53bae068847e9dd30b9c3444ee186f20ef2768c0471d6b0dcc1d04e8d85861d941674e898f86201273fc50f0aa139d62928495097539b624a84be9cd304f40b74e5b8732130272cc7f50fda17da72ac773207642ca723c2292035390e70f84a89c6315f43024e2d8a4e38ae09e85049c4b0e648164e1f8f86205c33e4e178f7e12a270ac80f0cf937362c0857f005d1cde28d87369b9712542814db58ca2140a6cfc3130d491c6e288871a9adf42f41a041958346065405e4d43820612ea6a0c0f502a934e63f687f490174294391476f8452181a3abc6970c7619f23a8c76d058a429417a474b84520c1a3a4c2c505e91cfe0e082348e7b1af435d8307053a117431a473ba17219f239cc6b506111cde036806b02a51cb678d87cf102219f238dc48909e51c5e03980cd01791bf600a81de8dcf0dc41ef90128db31fa439645c1808e42022b6c037018e082c1ea80628927160c302448b9ec20f247ae43c39c4a16b470d43af80ea150c2a080bd003a05121d6c4fd0ff10e9e0bc82d9021d0e9606f818102b2050a1bec0c5007a109c042421f8c32373210ec143028e03a428141e98b121cea0dcc4e70a95060e2e085c50cb504ae29686a4813f0a5415d409b86fa0dec32d4003813e3c8c00180bf013604ac6cf80c901823d1c6fe8ea303063b4485f804509261b620c1c1b903f606cc79e81830e6e39d20c1c2d9043a1cf40f4412b8006026404d80bf1e46027c1d780c90182060c75c8deb025638b40218165210104ae0958033043e0a541a681851cb21b8c03283c51d7609a62b48478825707ec0958e94843f3ad41d682d901b23d7c39e810e8307000c1d780c10192026c791809f04d2387c7fa81831c2a06e61a682950749060e0dc82ed043e1d1c844821d030509a613480430e3509a6001809f091609a2195c29506920e92134c3af1e4606e400180990136027c13481fb06563db47218ee105da036c85f814d1a710cae1d380db065604ac774432b83720bb410f8747211208741e1814d217e0caa1d3c12b1c6109a600183af0192025c04d8f23013e15b41348e4301b600cc1d38f6c8db305ac373835586ba0d5435243a783720154176821f0e8e42a485586d300ca42441b083c5074e168c36c8f7c84d3026c064856d06ae02fc37e826901160afa37ec0bf092609a4373c1691fde0af405d847e8db311341de456d83723e7c176821f0e8e422410e8e8d022e3e221d7cd770006027c24583ae892709ac048448b817e42121d7cf230006026c6da81170372370c6b782ed043a1dbc10f400380060ebc79b42b5852a034c1a682b48777122427643af82423d22095c0cf02550ea60d990eb20e607a2001c09f2132000a1d2c0d705790dbe06990388657045c73641ed814a0cea001c0031d6a07b40bc83ac83db15b4001809f1e460ea475a8eaf1bd600c414281b901a60d5c08d81ed00c21b8c3a1832b043507b67578deb006238b41b783c5050a06e4037805505b2036408787110e2e403c36886d90e020d841d281ed086e3e8475b43ad9cd2045c75743a99d6a033c1d483ad03f63a548748eae875b0eb437190eb00be3a5401990bf02ca38b21d6c285037241f43a18f5f0652087a1a8c3510d490ea675780cf075207ec8748e9487533ad414290f706df045c7344003813e034c001432f80620f4c2138061024f435c0414003800605d43a88dca822b1ee423940038ada3c8c09381fb050a06e404f8003022a3db470a8357065e053c3ab832b847a0afa08acf23050a06e4176821f0e8e422410e809f0ada049c0fd80030306))) (q (q (ReplayFast.packedGroup 6 0x28c02e902b1dae12047bf82851d3a224c1d58886850b36dc02e8f7f00b23a0405980a3009e008400881ff03f63d4c77182bd0572096c132823d062e099c79c8e0d0d4a0a1401880c109ea13dc1d08f891d623ddc220842102e62022777c05d1b6607fc7a74ed7816a028c02d84811e213b3e28b8eb5890e41742a787c70fb53a762f1889c9cd73e446ffc0b5014612026fdc17302ea41626fbc6550cb207426f8c313061137b62368d259a4a1ed21dec45b077937a62c1860c9acb18ac2c185c89a3b0dcc20744fd89fa052a685c1cb03dd27ae1c0865a93cb12a43df878293b3199c3348be68fa31fb43e849c98fb21d6a4dcc4ef136b1f2c0a949ad86221a924cec6750d7125f6332867892e71854216492d8d9a4052478c63f0c8244ba470c1851f3d23762be821f1dde181242dc57b10b523062cd8599009a3ad245ec57d0446181a45dc395073a00ba45cc4d51ce922d60238094910b362c78583c91e1921be056802503de1114057807900ee087c31a892d114e27dc50081e50be33bdc78785f11e3121ae33986cb0d0d219e3f3903b059d0fd636584db0d11091e1cc83f48007253c22282470d9a000c430c67109c21a22001c0031415216e2f2859890af19b4285c5731fc1095618f86ba848f000c1238a0a82cf059c1aa4247888a091c12a850b0d1e22ec4e489ad124e211628b865f0489142e05780ab00e601dc03a91351176152c7088eb31e760bb41208f73069a3d5a12ac4450d9619c4343853100f201dc10f86cb015e02b42f186350d71093e03c80750a4e141a123c19d0ce21b2c222868909b6111405780ab048e152c03a825510c226d412789b284ab111412382550a161b2c05780ab0a96121c42b885b108a21ba42dc53313b9215e0398e11014201dc79d82411eae359435c4841804a07ba12ac0af0156152c03a88c1108222f4127c1290a663aca123c44500f201d489a867104aa142424288c90d961a2405780a100f201cc03b850b08f6091c43089b5132225cc03f8465049e37fa123c9270d1e215c28b824690af21bc271884592fa147c32f868f124e26741c590ec84ab1114338913500e6009c00980770a160e8412a897d118221bc4da899d071601fc48e8dfb04262792285c6cb09c61a2212ac50d088a1b2c3388689226a24b43478255117222d432f8487118a20143e184a70716138c45842558a1a1a7c22286cb0ce21a2489a866f058e1a3c03c807300ee249c12a850b0caa182c1238861137201fc1098df6848f197c744824684ab249c28691350d1e264432f88050f8609547a6450b80ea01e42858531124e143422286cb0d1244d4347807300ee2114430807f10ae342c127c213049d215e40287e10a9e11942718972908b249c2868023004a197c2438fe10ae213ae166865a84ab216c07a88e0848f121c7a684a709c6091c07a885b0716215a123c8e107162372122cfdb0aa1000e4969127088a23241228867000621ec478865d015a01cc03b802500ea145409482c70d1e3a746f48e67048e1a5c3bb82f305b207bc74c400391920914433887b000626f4309851f0cba1a3c8164003848a01e403b8003043e2792001c8c9048a219c001887b134e1114039807500fe37a4094911b13b9000e22288c9048a219c03c8077110a148c001821304aa21ac4f5885a84ab0b1c32e82130c26143434790e50d2e347418f875304aa3b5a001c8c9048a111443388850a46143434f82c70cd21974347800300f201dc422886110d621d4244860b0ae23f82001c2c70d1e01cc03a8003134227646f640038cd21974056807900e601dc01280750c1615c42c181f1000637c430a807f1fc237a427589dc9be33b3c4c88fe10912265a442c44510de267403f807900e601dc6fb8213043e22124f5c4011e6d247603c8077043d245e3c689118f86129a456c51d0e75219e0d289ea848b067446488ad048a44d4435850f0cba1a3c422876d208601e403b821f10ea216c433884b88023f22422c07900ee184c10f8874848b0674122424f843e26e2122c445109619a432e868f00e601dc4308517108a19f4407875d0f563c9412782451bed212e0ce884a915b232432e868f0a3622b46f890fd12221db489a9043123a04a478d89169be337c44644df98a961afa12ad11d00fe0a9412a4df18cd2146c32e868f124e1cea6f6c07f1bd1249e30a8ece915b2324222851b124e1f0c250814d0d1e01cc0118013115a03d408484a90c7e19f46ec90e7101d22b603c8077043e146c32e868f125a3f4440788ad0f55249e32e868f102e20147e890fc9247148c88d444585ce282c222894f12462322462c07900ee231244fc89f05a12316308821f1189248e18b807300ee24b4334861d04ee074c47b88d19e4a227e3b288190cf9223626884b8907f0b0c1684445907e253a1ffc4450c4d0ff61fe83ff20f12216286868f0cba249c33489a10c2a1cea41fd12705ce282c0ce81ab06960d5c056802503de01e403b883f110a223410f889e910b1a3c32e8885124643f4468851b03ae377e8058f24911b08f4009802503be01cc03b8e6b111a01fc6f88ddf05b237e2478d13513b9227e109889f1bda075c4784ed790b604a44cb4ded924e19a433e88f11bcb203c3ae8f24907f08f4009802503be02b40f7807300ee212c41f884503ae379473582ed1bda) (ReplayFast.packedGroup 6 0xd344b08343217a19fa71dcd5f00ba110c1e28e2f1c823dfc4d1805b1c763c32717c11f00b2110c0768122888701747ba81211ec204841e2907f023e357c0198e8b01b2110c71787130dca1c24397c0a30042004484083a1029a3bba221ce8b01da0f1402e872f1ac6393406380b50146017402d804f1e423eac13f87130dc63e842218fb29c9b00840088e4d1fd51cbe019805d1c5e07fc38986e50e5e16547788e1d036609240ec444382f6110a745c05d00b23a2a40ec0b5103941fe6af805d1cbe048483f514b8166028c30e82baa0ff3e941e98fac9eeb0d5c781416982d21a92777c4a101f53b6602e805b1dde3c3273dc1fb1db1357e02e8d5f1b91393673a83a09c9300e40a780fa82bb02c400e815d05f6050a722c021002214a41d04d5f80ba04846d9455d8caa12fa08fc11f1abe0f1402e914b1b6636c41e381bd1b6d047e08f83d30aba0f147248e4500ba06f47264e49823e0f4c6af83c5016a028c02e847d211d35a61248084823f01746af855d1eea35a408f8e489c5315ec2cc455d879215746af8d6920fe016473d811f1c5122261e285ea86a32224781835906a1357e6af914b824235a2722c11f1ad1357e6af83c51ad2390605a80a321e1357e6b4805d229612d46af8e41079a39128a7c6670cf935a672f8f81023635a272ec6791c9f41841684d6980ba35a472783cd1cb944de72f8f8180ba36e47c083cd1f1d39966b08e64a0ff131c4e74fb5898e271a732c05d203a37526b0c3cd079e3eea2aecd610aba39947da8e5f079a046c7c74fb59ac2157402e811b1f0139962ae8d61023636e272fc3c50379394e85581ea9acf19c434245d1a0ee20fa2aec5d11ac2359c729855d023e36ea729cd610ba2359c7298e5f023e13541e3914b1b61397e6b08d671cbd398630d84109cbf047c6db4e539ace358402e811f1b65394628891369acf17446b08d6707920f4c1c2805d1ca215747294e5180ba047c8474d678ba235841e2805d1ca2157408f84d51ace44ec7bb4e53823e3e0a728c3c509aa359c08f8f7a9c9707ec77145d18ba2279a71bc64105a138ce407875d107d38be02e805b1e41358e7d683d71f6935862e8805d00b638cc71b8d631c9639346b083d71ca639442ca91511c5d3946719805d1c9e157c7284e4b80ba38cc72885611bff0f146ff4e33878a02d4051914f079a0f3c7198e631cc241fc7324e33a29e17441e28e5f1bfe38ca71dc1ff113138ce1e483cd1c9638ec2ca8e329c77016c71d915183f6226272fc3c5229e0f3472f85610abe397272fce5f037b02d4051847c837706f40dd86d4a29f357c0908d68a2970f146b3c02100220e822e8c3c5016a028c2a689a30ba2452c2408d66a29715348a5514d83ca22a28a5c9a30ba20f1405a80a3229612046db514b823e174405a80a3078a268c2408dd09e7315ec2cd4d979e72365a8a2c5eb0af6167a444c0b30146187415c45d18ba2222408f9144911322242ea89a3229619fc40b87e10aa9452e8a583c91112268c1e28285016a028c02d84811e4e3e9c2ca8ef303f622a28a5c9a3078a02d4051805d229522262e8914513460f1405a80a300ba222408f914b89023eb2444c3cf0ba245144d183c5016a028c08f84811f7517464d183c5016a028c44485d1079e120473051498eba0b522e8c9a3078a02d4051805d229117362e8864f0b9922264d183c5016a028c02e888922931204726488993460f141e48dff1c96016c71d85d5050a165471981fb1152222433f8519205d45164d183c5016a028c8a284811c89451608e89a3078a02d40519144a28f3e041e78f94a28b12047c7508f9efe375e1e48f76905f20bc37d428d80b636540278dd7211e0a343135143901e1d7416748778a3621da41ac8351f35450689d8db2a27f01746d983cb1b7944f628b8550a057414425649f38ce240aa3c8c03700c20e443c886e4850b0a144f984e313ce260c4d1c46513454176243905c90a725c407a88529ac301746b083cd07a639226b0c05d1ac60f1c6b050fda1fa223a89dc3cd07a63dd289cc61d202d446e30e86a493e70a1433886c30d0a27cc4514f4ba1d61b8c0f386fa93e7017402d8f4b22360f344f98f20a237016c4f98d949e9717a44c14eff85ce20aa4f9c5e313e53b1e76382051dfd27ce49481e513e50a1633882850d861a147a585e9223544760fc81fb1b55423e02e8dd70b5a37227ded08f055d3e8e02e80591d1e3eb416c85ad1f461adc7de511b816a02cc051805b057a12046e88f271ece07fc4515059816a028c82c50fd936e079448650598bd212027a5c2e720b10b5e449891311ce07fc0fd82d905ae3d2a82cc285105540564e5891303ca224a7c4c61908213ce60fc8dac9d9f434c76786fa8fbf40ec3ef4f378a5a0e82781c0b301460af276bc401086139ae2a586bc9b27149c35249659d2242ca443c1ff03f63b52142c4e309b6221c1428e6a910f136c2718671016a02cc051805b0d060b9c443896509020af46c98f2904163c0a767c32305bd2596443889d12ca0794482891f12263b3c486496593c626dc492896511de145c161854f0fba1f7c3f2875d0f921e2416781f9067e272c243866f05b2133244ec05d00b63a72443c05d00b622644498887111e145c243854f0fbe1f2482e889d1d3b15ec2e74285816a02c42a586c30ce2)) (q (ReplayFast.packedGroup 6 0x34ba701c413082212541b984be9bff104c208802d06fe38ac11c4dd3802e006411a80bb0821371634f86990d721afc32883030a0936fe32384f29b7704f42834daf8d421a7c6bcc13d1ae3141432c830c9ac701b403787489ac3029c0548235005a1042697c9ff1a5e23d26afc45d053a02f2697c6610c3a1a2c30788c70fea01ac037872104ae075c4524a6788b21b9a4f7c6610d1e1fd24f1c653060d271e09e86d69347410c27949998bc61a142e585c9053e116437390670b3925b619886ba85270a4c0fa496186120c3c1898f00923f0d5c0d748ed837e07ca44cc57d0c32166a431c2cf0c96129a41dc457053a180c31a48358d8a1af2418c04902112076288851f0a3a299a3bec52909751c4e389901c8e5f3754389cd611ac513f607484fc8daf1254282453d8cb60dd42c2802e877b16ec1de44c9838e3b22240c18b1ebd119e76381ff1cf510be1148270811b011c04641bd8a3210ba0aec2c31fc1043e23f83f2811f023c087815d00b2119c1e283cd037a3a3a233c0591ae10a36146867e875f056c84043a98a221224253428d901e1444244828c874f3f6c2ab435189fe051216bc2f91ce5043e087808f8242023a146c7bd094d057e47383ab11dd047e447883b01ea220a087c11f01b2057402d810f07920f340af8e5f1cca3c9c7d381ab1e063d9c063871303fe09fc371870f20fa165477983a9036607ac2b18fa31f71057e087815d079e0f34047805b02be0a3426389d305ce256c16b8f2720b23cba146c15d02be0a341e2810f0792047c1e680d9011e016c14285550fca1e246ff8f271f4e119c4b683af06a23d9c38986e30e1e0e9c1a0446780b63c9c1ab8f6703fe22a21d7c0b1014600840088f37035d0a364f78fb50509057e1e280b5014612040ae810f079a0f247d3805b1e4e39941e7815f098e132433c88170fc2165477981fb0aaa22620afc11f021e05741e783cd006603644e3867f102e1f842aa85570ac6145c28d8d2f0e21043e047815d023e0f1429e8dd1078e10ec6e3891f08ce0a34087817902be3712087c0d9009e043c36b871100d60004384872f1ab90a3605980cb10c5057e23383c502ba14f46e883c71b8e057c722843b016602c405188310d8a067c3be856f075e36ac35b8d7902e60a32233c3c502ba14f46e883c71b8e057c722843b00b6365405980b101460b646e286c50ade1adc23383af1af201b43be8173051a36aa3becf75011d0a36065828c88cf067c0afc08f02ba14f448f811f01b2374421d877d016a02cc05880a3009e06bc0a68835103a3714233833b05d6057c3808f9b0e2a131c6e98ff71ffe04f46bc415f8a7a37440af810d1346271a0afc08f02ba14f46e8811f01b210ec3be8467103a02c405181af106a247c02d8d95009e1b5c0bd817313460a146bc896113de057c1a888ed113236ac0fc9072923f016c6ca80b304fe218e7f98daa88cf11ac2338998903b016c40e8d94906b01ac0368d5d02b635e23bec05b1b2a013c1ab834b1b56371413f80cb05b205e471d453d82ba047c1e280b50146120406c80b101460074008854d0ac2374c0bd8447098e158c38c819f0efa218c29e84e7028a35e40a790811ab920be6d7881d85b224a2047c08f078a047c02c8d6b01b220bc7c08db702ba10ec1e38db1103a05ec26388351b46278c3888709227e008400883a1094212cc2c8859506aa360401f80fb029a13547fd483580b235ac02d8d8b04fe032c41a481d811e05744178db7078e36c489f8f811b76157c4d1891f1b7601646b5805b1b16017416c881d1b5d278e047815d105e36dc1e38db1227e3e0408f80591ad6036402d8d8b00ba0e9c6d785631b76157c4d1881d8d6e1ad46df85ad13c6162c2e943438ad2048a047c343018e03040ae83cd078a023c7a9881d1c05023e1e280b5014611f40ae83cd0686030470680b30146004404782bc868705741e783cd00ba016c1a18e5f211e3c447c990eb08871654771434382ba0f3c1e683c5016a028c02e8343228e43c47c943438dc61c3c372815d079a047c02d8059088620bc7c08e811e2203641d38f6f0686157c2b18f908687047c0ae83cd00b23a0406c8f81078a1c2401980b10042007400883a10e5e128425985911c1a03ec724814d1ff63ac41a78342905f0f1405a80a321e244da2b5c0590245158e0bd84c70221110e0ae83cd07923de47bb856902ba0f241e68dff1eed05761e280b5014601746af84431c5e057489d856282bb38bc6af805d08860f1405a80a302ba3e141eb8563a1e23dfa1a1c9ad02850576717805d0886357c02d8f0d078a39047bf80c902ba1b8c87585951dbd05762218d5f023e016402e8e7d01b20f147178e411efe03241a1855f1f0605ec21e8e4d063e15ac2b180a3002244444178f4f210e0d34175914b0d4a057418a83131d5a02347fb814f1c1120be02e805b1e1a013c0ff827f105d0d0e6af844300ba0f1408f80591cfa38bc7208f7f0192016c786804f06863e0c0bd843d1d163d3c76c827f0e2620bc3714e8b8886357c08f805900ba39f406c83c51c5e39047bf80c906863e0c0bd843d1c9a02cc05190389c9b016402e8e7d00b63c340278f6b05160b6471dc8310dad0d0e221805d078a016473e8e2f1c823dfc2ea805b1e1a14c414289a313de38ec1a182d9123d0d0e02e8f4f1ed6) (ReplayFast.packedGroup 6 0x1b1c198903f061647fe14e86baa383199c3348be29c9f14b48d38e4f062a3de48e291c119a13de632c8651060e0c240c6854b017611747bc91f98d321aea8e0c68b0cc20c7c1988c3917f1393e29691c523fe334434584bf01da47048fc8e4f23b148061838e2f0cb547fe32891fd0caa4714668868b17f219a433e880f0eba0b0c33082cf03a6167c34c86bd063e30e28fec6c706621af28fdc68b17d647645e5876d208611da61cc6691e9e30e439d51f98cc2190416191d90e75334664f8cdf19a2144c34691bea3ef0dcc20851f58592160432d51b98a5a46e28f9c53305b63f228e2d1c50c22184c59251f188ca31ca655c46518fd2d2e5a586110c262c9a5a5cb4b0c2a32aa8f7d1c50c2232628f6c52d0206136426051eb8ca212bc34251e983ae0b3a8f3c12508ed47968b2859ca3c7184c5a151e18b9e172c8efc45b2025477628c850f1931476e8b2859ea3b32fac2898bcaa3af07140ef51b989b646e28eacce10a2632828e9cb4b180a2bdc8e8c1d722e1473e334915a9c2b1a3470a51cd8f020d125fec6650cd22ff28e5c1d30af647262ea859c8a7b19d429e51c784920b528e2cca90c2a2d228c1c51b0a3229aa8b9c6c322e53a061888e810d8e460a8e1c3730829470625f80ed1e0146fe333915a9e033c0431d8645113d46f6076872f8e5e19fa8ddc5190a1e325a8dcc103098146de07691b589b639d28d9c6610e4e1cac81d86972363191416851af8a32456a8d6c51b02a146ae24684eca35346a4289850f194546a667185191935469e08184bea34b161432d51a396ee144c5c751a1861a0c2414d82349e031974780519f8586227a8cec65d0e75311e232854e9873466c61c8513188d466e2878519186d19ee32e867a9c6f19743f3903b097e03b471b915aa333195c1835197a16a19f28cac0ed107d2cfe59f81d715d93c068ad87e70c823c02544d19514de146454451958a42146c651519389b212ea527d1931872148452751938a32146c5254a158a4228528c8d19116ee148451951918a32146c517518f8a4a12540268049097d3de67bc8234a31b194c2e74b29891a2ca236dc6db0cf132c67e48cb0a31712346584ccf890e333a8aad1550cf13de62c08f789b8b1d946e2518983de173a8c3c65f1fc5461609282110619385624490ec9bff0b0c4008e149b8b19041674c958a22147428b8c9490cf19844334daf8d3e36bc6ff84571b89460e19889e29d273a4c25651818c960b4a8bfc1d715a504fe09f83390a0a194435e517d890e407a8bdc2c30cda1b527b7cf6f1c8145e680f883e8a03140432d50ed8cbe43b28a1d1431fa145de18a86a4a2eb01ec0ab51738ce21ae204ac045012945c616182ce9af3149c18a8d7893d70dfc4f54afd8c26184457e443380fe10ca746ce8d0d2d45be7ec8256a2db03d48244a73a2da45bc531851914e545be28d8521190d45b628e85170a3e29a28b5c045210145a61528270a2cf112c2b7504991e241224e4c68b0cbe1cea2fbc9c90bed454e07a88f122a545960e982cea2c712740a08504a2c3194c71d515f889610428aec7630eca1f0c34b864309553d7e07a8f5ea2b7198439d4fb58c223ed2744ce89095945661bc84530821278e4f186bca2af406c183818b028925ee047897aa2870b0c8a15155901e1f347e451538e5e19f28a8c551090619e28a5c6c31ce52626047898892ab023c4aa4981811e26028a4d1450b41451e32e866111f144fe333873aa26f3f2465750f981da0b42875c31f05bd436e36486a4a17b436c33e50b1832202f2847c6c51339421e36386b89d631a2c2b9866510023ac282cc4871999413e33a857b0ba53966827853a9b7f1a3c33090f88c73115c14e90588c6f36fc31b86390bee1f442794dbf8eda39648218dbea0ff3f8c38d507d8cea174a839c1cf0382166a82cc23b005a105a824c67d1ccb203c3ae87bd1cc940e632584a8a03f3a44254501d83a63fce1c2859e9fc3450c33f4e8186623a027edc7ab0fce203c81d8e370cf13ee62f1857b1f7138a62f18e289f7319cc2e44fb58ae63962397d149101d1c4e389872e9f6720fc7a883449f570d1485e86789c87121c72147dba0861f6a7d1d03b0f9d3e8615982789d031b1c7404f818e92413c7924f798382167a7bac5d30b96179c809410b82161332721c0f50cce390a719ce331fa13dbe3e28f5f8eca20fa727ce4f1fa13d3e6b78fd09e6f07742cf4f03952203d46634f01a0760b42777c65d0cbe2e0a76fc18101793b6681d883e9cb31a2c72c4ec9811e2362763c29105793ac640786789d5b03d42568e9105a93a3e04789709d17121c0ae4e7b87de39ea740c6bf0d7a19d441d4e7b87c61732739c6710d793996254864b05a11d4634787509cbf42e433f49b98a2a26e26f6c0c91bd9201e21f880692c3195c4b0491f81a6247a217c61b085d392606d8e489ad300ec6b448dd8d422372726c29521610cbe062832e84330a1c10c47ff80621ffa446c529111936ee2938dba938f14944e341c9839207ca1a8c18d06a1391614b8ff2917b186c45e43f585ce0fd2720c5171e991c0e06087029c770c4480f4e318c3238c227ec18d09f90b5e14d82d69acf1b0c6b348c58c2a23121d6c18d075938be3008f009c571b0c8244da9853236a2704c521133535862ff82631ac2374c0484d2f8c32)))) (q (q (q (ReplayFast.packedGroup 6 0x325c5e48bbf8d16473a4e1c68d13862cbe30790230cd240ba4e1c68d239e2f3a4dfc38b12e719a467a438d99ee32cc8cd8bbe870f08ac8ea903f190e32d433088050f5e478c5ef8cb918ce33144df8b2f1386323c1618465080225cc218838d070e198434b8765209a0b3c0ea82430c6e036c8368e48a3c740fc6438cb5239e2f728ead03f190e32d43308cbf205a2f5a811d0230c2a1844585502f89121984161867d101e1d743de8801059e0ea42b8901ca0472f343098b0499eb387c1d4400f825e1c540074bbf992a198440287c3239e2f2c5df8beb07160ea257fd02f0cf92bf664990232342167c00b869f20111f6657e87d915fd338e1158b80971b328c5c68ce308ee33d2804d00902dd46ee00b802d074131c63de87ab0d1a190c3458c71094d32ce346868b19bd321e64385190a1e3212643cc870a2632ca8d4c63f21d919063ab8765059e1914320873aa337478c64f8615168131c664b838b18e140fe661861316593ac625387c50f861d9440b8fcc9cbf0ea4253851717d532d6346868b19692f66334866517b13346161866905bd324e32b8581234130fe155833e971b338c2448cbe88bf3de418342db8a1e0b6a115cb8d0732117c1158c3f1735117e296845e98af11548fb4b8da3722e3261fc58d17162dec5ca8ba116de100423291f285b73c6c29982da8827104c61cc45508ae45ca5c6c52d240608ac5c68ba504562dd42c68b79172747148ce4b8d96f247145c647ef824a1fba5c6d1a3173a47048ce4b798d1a1a2c5c94b758cd2199c5ab4b3f8cd219ea4e3c5331719212e5c58b7b172a212c5d0498193022aa24c1caa90bba2dba4c0c5d9173d25ee32e8e5e8fb318545bc458d8a32143c5ba422b8a5a2cfc115845f892a271c09e854723ee1422115cb3f073e0e5c18a852d04561b0c33886a50b2216346b391eb0cb612d48fa82cb1c6e403422f8fff0fb245ca3fac309061601dc7bc47ef8a6245823f6c07500ee0c2a3ecc0b3113a18d22fac45d1ffd08ae115819d18a231640ce919a84572cfc296831504561b0c3528591099327cc0908d6688bf0c547bc802f02724682115c22b08be14c48e28661099246a46758244899308ac22f8531238a19844bd84c90d16091462b8669240913262968b3f020614c418a8e37073e0e641cb91bb13023de490a8307026a13242a5845d08b2413c5fe919688bf471461f8cf723821a2c8ea915a84570c5429681031c6e2cfc1cb8399073e1fb436f8f79242a049409a8139005e117c25d819b090a19442c083151c6e471433087d9063e0c1c35e86c10422070411586990c3e166c05e85d50c6217d48d48ceb19fa30143b682c30fea410c64945f5a38a19fc40787ef13061a2c2fa863d19a1260e5fe8c388fb34714330920e8dbf023c4c1445f8dbe2cfc2578661062a14b41cc84790fda040c71b8397082a47141cf801f00520b248fa853d06120c1c33183bf024a04d4108822b18721a2c0cd80bd08be187c66891a90eda410c3ec85f50c8e15cc649cc9319cd33468e28c57a3ba456a61cd1c5237633f48ad868d19d11b7e59f852d07321fb4081839f072e0c7c61c82c90dbe0c0c90a4c39862a38dc19e91c50cc2066c874816f027200bc4c089890d1630e490446df863e2cfc2578661062a14b43f691c5059216048fa92150cc61aa409286a50b2e07440f0897b19d646a434b876d0dbe410c908864b05be301a4bdd20b24111fb618a852d020638dc59f91c5073e0e641cb866112f630fc62b8f7906120c1c092813502720844017822b19a212ec0cd84850ca202f48fd86c10c3e18c43f647f58d163ac48d488568fdb1a2c33087ed0bea18f43fa4cd1862a14b40818e3712f63de42578cd09ef30b24165802e9c6f01d4039816e99a319848e28c3f0d1633443f6897b082a11e418a8309060e01d409a8139042200bc29e90d904560efc331819b017a117c30f85f50feb15cc6788cdd193a144c8ad47ed8fe21fb440887f51fa246a2668cbfb23b247048ad4c5799ee482c5fc4c3f99a233d259fc52d240646e461f8b3f0a5a38da626c30b061201dc329903e987f48342988b3f062a121432c8f79063e0cc4909919b0cc2315c6268fe7187d484e8e28661242a0494907d2131e9e4822906c52d241a469a826c661209938de8e28e36a2c345848fe4e37897e03b471b866105a2483c3b2903b0c7620643f391a91fa2481271bc6610c8a192c16192051c6e3012907c66105a2227c81d91a919d61f9a8cdd1c50cc2466c5dc8669241e1cea906c65123fa196459f91b9242a04949065215820614b418a816f2342066c00b8090a41b47142428661241a484e8d48ceb0eda410c908ccfd19da324e23b8f1b192533ae346868b19d530165f98be917a230142998fe6a41b471433092090cd219f4407920d23361eac907c68d0d163122906c6690cfa203c3ae86550ca245c40e9859f0d321af4905c31f1e9d48268e29205240e456c3338be6a40f1a343458bee8eaf20643ab52058a32143c5e44b3f8a5a2cfc901c495234d393e1488234967f14b459f84bf01da47143308cf30d162fe416182d10eca475434b4b3f8caa121472791c519ee33cc5fc91d505861a2c330869710ae1d9416781d30b3a178c59f4e4f8a5a0c547278495138e04f425f85470a1203b4208802d23420b048e0889ea07f) (ReplayFast.packedGroup 6 0x329e24e850496c708041058d8a915b19744564aa596c62a940f28b4e991f0c6c2be861b0452181c647813d0a4e35c435b830a99372dec2328b6e992b0c6c649c52b0ded323e30d857d0452182c3038457081e008418d8c8f0112034c13a4c8f8afa186c11486070c16115c03c831b0c5e02f419c81350615321e24d841098eb04f42844c718ca212e2626c56f0a860652602c48920b12ff62888bf097df0a741854bdb9c323bb23a6c74d04ad271e4e3876c97a71b242708ee8978b2f142888513191d2f1665c851d19352f0618a8339026a0c22594c48916512ef6244918a976f0cdc8ff83069747197489f472d8cce38ec092872c973b19a46ff4b998a3a2dda23bd18508ed2e5e74884aa971f271c3ad4b8d8d8639cc5ae854a970b14b45c24b87858619bc3f14b8587ea19445c1c10309b612ea59dc68d0d162cea5bec68d0d1633a25bcc29d1c552db60f285b096bb1b0c715845d1ce51f4622a854a8be71f442f94b598a5a04f4896484b89b6359a422c29d04691f661508d0a870f166402681de8457138c5aa412f825e0e1c671412f870e2e6c1c38ba1025e08ac1c383150a4e1b0c352884b0a621f64345884496ab17a46b3484b8a4e04f46d78506845708ac1c38b9b120e212c5c049998af62662425c65f16f247143b6904310952d2e05d829d168b1b1c6fc4afd8cea1aea4f8c3852289271e82184ee93870e2c23283a7a0a60ea21c3c12f099208ac1c3812f0bd2270c23c91c50cc2271c4f8868b0d2e1d9457e83a708ca2b145e191d1163527c64f88ca91956352a4e3c22b070e04bc2f489c30bc647143308683168a1a2c1d386970eca2bf42328bc318f631ac4e38c64968b270c23c89f1195232ac69d4b37863e452a597d009163b011c0b74afd964a2f3c8e88acc93e3471433086970eca2d2457a91d1180527b645d8598938f15cc3368e8a92130b048b2459d805200b424f4387a33619841158cf30d16242434b876516862fe41618386825f04bc5d2822b025e3bbc8e2859d0d9e2e8434586d28d9f146428b8b728b3b08ac0978b990d162dfc5bb851d1dde4714367412f825e04f418a859d0e770cc4626459d845604bc18a813d19261cec5a589c7198e145c3308cfd195a301c66d868b0586121c3f3885721da40ec67d8385071645c464181d30bca16724e3c73b19ed26fe22a84108e7704bc11591c50e7626fc28b89c70a2e47144f849bfa38a22744f6473b825e47148e089bf19421474330873b138e1a2c62749f9871640a24f8cc55177e2ee24f6c9c718822efc5db49c78cc204f429383151e021d5c07687892012005c8d083410cb20c7c2848dd30615270e28b889c921332f4481c51d1941227628c8c8c825f08ac483812f1dde1f6444e8b9716f244fc5c2489d845604bc44e8b8316fa2e7477784891746271c7f3489d825e08ac777822b120e2de43ec86d3a05a2d7a367d13f170d0e1e16781d715dd04be1c386cf025e33b21c4c2c3209904be48184890456241c3308ceb169620143e987c31c2a12a407680f101ee24244e1812f164e10047e48b36825f19846758b4b100a1f4c244838513da1f9c81d8315029a0bac4f88857163a11dc1c48fe7024a01b4298853515fa04bc329871f0da6179444e885b0d321a7c35c86bd02de18c431983390e2d1b4e4fc86d2963b329c2bd85e523c927c62448c0493db0b041618afd23ce2f424e1c385091219845a5822b120e33ac3f3903b100a1f4c0a682eb194627c44f68b45171a0e247f3812502ee2bf409782c1059e32cc38f49098456241c3308ceb16961f9c81d91d2920708ac4838ceb0cc22d2c40287d3197e3314647840119611b3e367822b120e47bc481868b239e456c3338be0920747bc3308bef16760b0c3ab8765059e075c57346cf870e270c244868d0cc208ac48383c5062a2c7440287e7239e38543e187d3207620441c284a901da03c407b86cf121204946498afd058219fc48182ce9213122423b867d0cfe3f348e58bfc8f1f15ec2ce46cf870a0c5458286cf024a324c7e689030cfd1b3e484890b0e360d941c8878f0d9e07547e64b1d8d1a2cba57ec31515f92c0e29886bc93871a341158907207e26fc4e18b030802198434688050fa63f248e78bd2960740fc3308b2b17b60b0c3f3903b22fe0b3a4e1c22b1919003e06d800e937f08ac65e4907992a321a1c3c3870fb208ac4df858d13862df45b88b83172e241c5d149c3870e08ac4df87d916f23bbc4e18b0316b216348164b038b1a1f645bc8eef16062c748168b50963b12241c5838f075210043e1910116b92c0e3ec902d16a51fbe27687ef09e5270e1c3822b137e16343ec8b791dde42e47e88b54937f2ddc5b68b5b173a2dfc4df8b8e920f1224200838f87161194253842d071b1eb43e04387829a0e1c1c68c950cc20e3c5a58ceb120e31d464d8465074d241e5a586610d2e1d9440287d30f86053465684890cc20bac2548e1501e203dc1c58389178a262c4c38b1d19023f9c23b8535025e1c7c369c6d303aa45c2481c1d323910e3e64a866113860e3c8f78c71101e3f443309207177a20141c587c31cbe18fc8ad438f93861a3459784890d1a19841758c711c2a201434b91cf101e0e3c1c583890f861f4c3b2890712062f0458184a908ee3f9c0788535025e1c7c7e68cb383aa1b4a4e1c9c323de)) (q (ReplayFast.packedGroup 6 0xc4419889e30d7e047c0a2921b05ba14b44d7872d13510b7605a80b3135a17ec31a411f80ca279c9108663099e14348cb406582be279c910806506d6198c33a867d101e1ef43ae85330d8e14c4327811f13ae15e44a482dd0d1e3c944db81d30a2e40a45d183850c93183c2cf45798cea249432884cf1c5a149443889b7076f03d441f411f8cc619f440a87e9101e131c29986c70a62047c28b85190af214c41db82dd1319047e04786630cea19f440a87e9101e1d7426385330d8e14c4327805d00b6047c2bc83b705ba25c449e868f1e4a2e8c0e9860f21fa167c2cd83ed1e410ede047875d0ca20edc4bb89af216613640768399097915e60478651016200748b08579028a25dc4d785ab8a5a040c8c945798d8e0cc435f861f0cea198c2678525111e43f42ec85b4899f19440f3ce810a05047e3de8e4101ea047c3288919108e149c71683190d4a23f430781e6823f128402e805b099e047c0f281211e41047e250811e899f485c0f2811f833a047a1b5c6c70cea279c331865112260b0c33e880f102a20343ae87bd0fd21d9c26189a90a2e023c48989cb02f614c444990150bb20b7c18f86bf0c3e16d42d884470c8e0dac25483b5202244b2261c08f12ea136426191950979130e047839912e90ede4a0853312890cb616282f283cf1a3c5d141bb89b239d2032c15f2442198c33a80651226272c1618893202a176488f82e280cb1b1c33a853102be279c910865d0cc614e4299853700ca24944eb82c3229e442c407880d063e1d743b386bf05c606ec2438649136d06ee19e81e70f8e023c05a80b3099e06ec36a836b076e1e642bc85ed0c69079e14580590d1e3404167832d03f606cc729877a80cb279c29c922102be197419e866300b2130c33e880d0ece1f1c26783ab12520b0c171910b0b5607940f38b9d0d1e340444f832d00661dec8548064910702d405985f90c69130e4f385330cea14c402e805b00b2121c2618e711106192487e488380ba016402d8e711232079444b46498d8e0b7632880b50042149428185051f1248720afc8e702be488429886c70cc619f440a880d0fd21d9c4699225119a19d4477866305c60b74324831f0d7e187c44185b091a7198c33a88ef119a14c426392230cfa20343b388150fd2236418f833111a63cb616382de91b31b1c35f861f0b6a220e2ec888282bf4884473866300ba016c912815f1e423b248a784d9101a238c3e384870995057e331922113ce19d40af88d90cfa3cb491488e29e5b489405a80b100b6136479691c70a9548a628b90b4a44f1f842a85225919a19d4477922383ca220a910c671140d487e2969036a43b02c400e89ad0d4a0c640a1521b8a2e465a90cc51f0959485e02e805b1e1a131c78a521589b2471a909c68f058a1b5287ad0f50cf14846163832105bd483e40787bd20511d2e189874a8abb18742ae859ea39b1dbc11491988edf186c3b751c787323c8a8a2c39910b531d62938c74970714b45c146398c0618e2217c313085d35a60618d689ce71b0c7394ca78a4e329a873c61d22893c8e2928f2282bb19840ae4f4b80aa3d2a42bc68b10ad0ff603883fc87ff01c41ff49998ce626620f5c3d3006e0182002c05f000a07aa126d1c70d22093487391cca38f1eac3f387812076471c1a24e898cbe3a22906c2b3056202f2904c5130fcd39ce33886b9054639ca901c6750c661aea8ffc0f5216527e628e89f890c31b14430503da07a42ca8fdc6bb053a2edc18580e7028947ce26a877c9adf35bc33c51ef86be47ae14b90a6a3cf0cd419980bca3cb146c2a851e38bba2bd28eaccfd0c2232b28e9c27904ee0ac411d51cb84b60d241854fa181123e828e4c6071b52174a8e0d1850571468e03a80790a1116362c691a2a34f15fc1cb8598932f144428e89969c2b144470a45c78b8e196a07fcf7901fd468628c8ba2a337125424c814a9c6f14b40818e3681ff3f3c07f802ea28b16040ed859aa05f00bc09c87f49deb3bd46ea81fb1e5d3cce0eb902e9da708fc19f4c1f8a1e47ca607c397092e12fa606cc0d183e144c6074c0d8a1e1464606481b8c2a184c61d442d80ea01dc186438f88ca145c1c7842d0c86206a703c079228938060c783089bdf37bc7998e0704863b6a6f7cdef047e09247004def9bde0904769518b8a2e155a653c13b194d461614882970c0d397e2be859b1cbe45fe0268598870f195c0e18386a2cb062c0a546fd80521bf28a2c373005d44b606c8110a2030a6c11d50db86fe103a85cc4d5098142c629691a6a0db0c7c82cc75f059d414e6dc8f5503fe3c4a777c6611ddd40fe14f81f0a05f30fc7a88f24999f149c24e813b199e40b64df8508999f149c65f8505082204ec8064cb9977a333c65c4137826e141207fcdff01fe04e408c80eaa013119421a4df98c2a0962443cdf91b02221c762420d83ae08327e6c1d71e493d661e583d71b65397e2be860b21be166a6fcce5f1bf13ba615081f09d17146423285569cbf08140fc8d8a9c9336f470ccf5903fe3c5a6ffc52d1f9e00bc07f84ba8ea319843a84df99dfa221c6d14375859a0dd26e9c52b21b536be07080e30cb535c6271868499eb14b409084ba99e3066c8584b6396c63bf41018da299c72b1463d85d9190533166ea87ff1c4d32fe293850299670dcc658c457081d2bc657881e519e1) (ReplayFast.packedGroup 6 0x15ec8c44d079c56247405780ad0c69340e68385a91a0535d603b80751b3a37046ba50fda0ce3ce2001c07300ee426c001861d062e09d286ec0a1003602ac05780ad1082434e2bd90cf8cea173a861c31304e942de05680ab00060cea4b0c5cd00ee01d418789612319426e03b80751b31422e03b807522413666188830a9afb23245008213129d35566aa8d7d049236626e0c2ed1b81411e016802b059939862bd8e60a0631a2c30885210f55405633a91a4a0230c4c808822508bd404601781410fe93fee2be802b04520b2c3b7821f2036115c0a0840e9e6f18741cf8f36885f08a4189842f1fe709dc06790809f7b146c3d54f8989fe3ffa7a5c66920ee45c279fc061022b04543764f2da20a08da783c0d304f107ae06481ea9adf19a46b74edd858a084c17a4ecf8c36160c3034b6d8cda2db2106d0b704193b360c3818122c139fe1988b5d229638ac18886c723dd39f62c186290c0d0cfe1908fcb067e08448b44e71863604aa730c1c70ba5394e1bf84fb082d3866198835e84ab187c12a4e01844a406a3f9c1290fe537ee30e859a93331b0c715899922e5365e22e91ea9b0f18a48b94d4388ba11542494d01831a380265fc6750c52172a5cec1e51e592cde59b8d971b0d2cde59b81ff03f63b7259bcecd040a3c1a581c02d004a007c00b831508bd27ee29286a493bf199c299903093af1a7c35182748a03140418643518c3608a418583070cae039c1a8860a855f1d6415740e381be038c28249cb8a5a12fa4dbc0c100c526be31a845d0d79267e14e823a932719b40f29210931b1b1c8f386bc931303542b74841908202f24bfc20b00cd25de01a806092e300c4040495d81ba04c24add0d90465255e22a8d1c92ab436473b495187ba430a4a6c03100c1252605280b908f9251622591f685e70b1c1794941831a050a49ec04d072e00ba499c06f00da379a1bac02d00560dd23cac06f04fa08fc3aa46f98f2a1be2492c61d0b310a662bd85e30b35071e0e3829903dd2466229837922511ce630c8738920b014c02a82e282230b8c08880531e7d240629185410a0923f615081f48a7f14fc8b3850291df03d428f904891b3031c7de806291ab14cc73f46dd8dba453a469c661173922ce21c846e913f1a64714477d81da1df21c0c6550a0a14241c089be82230b7c171817902211b6622a840e8b5f1b642d74897881a140a449c2c70a36054c1908723214a0bca447c04d1c0d220e82384ee90ef14c459b834090e32d8c70c484f8b5a169c7c2484795ea20ce3088acc8f5308bc110812e8f43060403a80d521151c160c0814282d305ac0b4408786ce110402b807102e61c1486e87a921361bc420190cf0252021a37fc0510dfd1e660e581f28ef701dc039826f110108de22083670769073e11b8233039e18121a7c34f068e1a9239cc57d0c0d1b5e29286d68e5b138c415470796061542374c1e50b6919263de87a08bf742cc2aace911c81133618f8b0289870e6430e885a891f160c3b742dd827a05fe32c830882bf145c82440218042193c32889e70162028c0bf82dd050a451c47c848f131224bc0af89c10a2e06bc89e84cd0fba1eac3ae87bd22e2130c81444cb8ca6194426544cd8ca61944346868f13be2544265c13d1c5a0c5439c44c3870a074c324448f82fe0b7414289d285bb05fc16e867113a50b76338817f004219d44fd865105d20b721d9cf4b22e10b7649789e70a66277c29880b30162017402d8059076639f478682d905ba0cec7168ffa8767016c02c84c7229a39ba0bfc021076623540bf853113ce198c3278651091e256c48089552286074c33e880f0f7a0b0c44f80ed098606ec4ab44c38a2e03d4814884f070a38b4499868f0c922e8a247c9e712ba14cc4ad43b382fe279c331864f0ca223cc33e880f0eba1ef41d9868d0a66143c8ad89130c1e45c426181d313523fcc1d443b3876623cc331867d10321e24407875d0cee008448c917103a60ba402d8345054a221c44b43b382fe00847fd86630cfa20643c483410a6219447168929064225321b5c6530ca21414351830885bb017402c8e79098e3daa0bfc67513ce198c33e88170fc20b748f289cf101a1f1c3b3880f0eba023c1b58ec9120a25fc41982c322e2227c247817f099644f41d944cb90321e2440b87e10aaa1246065834482ff04341928dfb02fd123e06c849109990ece01f808f00ba016c02780fb0e0e1c3437480610766132c6c7848f21a50ece1d983b11d9d0dae4f386630cfa205c3f0913d0cc61944010867d102e1f840af836a8af3221c447436b93ce154428c898c85bb279c01086630ca2255490d895702bf13647fd811f8a5a350a032c6030821008608f89e70cc648840af867d102e1f8403280b1016a152c01088770aa1008618c86c70a4e1a9435886630cfa203c3ae86530ca200842848c75024a253430787710cba193c34787490f56084428c860d0c3a267c10988b28043149c18c80b50146008400884ff1c76253485980ed02de3984048411f8cc648844f3815f0cea19f440787710d8e0194328811f06d60b742938cbf0a0a487409288830d7e0c7c196894c85bb0dac331867d102e1f8432880b1003a050c16e8504899f04a478d436b86d6143c28c899286d7198c8cb42dd8a1a154208fc6c70cea019491086630ca6279c058801d22c2))) (q (q (ReplayFast.packedGroup 6 0x1ba26d2c6c71b4940d63368b9ca03719948ce5003a16a453a7f4c6731f723a748868f389fb30fe481983f69f5b12542d54f89820a0e6c25e46e98cde0eac3744f4f89a612ea79ec5150252271a798c3370615251679189451b953b9e1908f4e9d8711444e84d039a063eb2756c98908fa15ba746d03f03ee0c1a729c0f52431054607a851f02a1265e2a489970a0e140c0c586510d81183630689978d3e1a6c4cb460d8a0e140c10e86510caa47f436082bf0c19392672480bd0a922632724c5470c5a421a12cc07f0a423f6412c4e198c52124c306861b1b5116162c185850475385e30a8fbc904315a44104e0b8dfa20c2703c23103a137a633883f49bbf123420d842509da41148144ddd8cbe385a6d2cda50d79376e82b82de9bb30cc46d291fc936718644d94dc98d8e0c4470c4dc38d1e0b1c4004c478a32311a2dec5bd11f9370633a85430c621ae26d2c6c706be365c35d4149828605240c685029b3b026c8094d9b853e400a6c6c0cd0125362628f8eac9b0319d435e4d7fa06a1af26bec419083e208a6bdc049008a05ba6bac31304523fec647915681bf037c0a24d7381be35c60c081448fb715443ed84ec9adb47c464c4cb39966182a6acc30309f9355e347919c9aab186c114831304ed354e3308fe89a4b01e422a90a09a0f3ba43034d0390f60f4c6e44c3f86320c440a149658a3e03d44b284ac9843185403f852122dd2cde30e859e9407193c3288e2493fb402c8e849f78c3208c445d874493c3186c114860a82570c5409549dd887a05f437d49d1854642b24dec0471c0d23162af85c68e6700dc3994735879a2312399c3d30e6506ce0fd81b3006a23140ec87350dd524c61488930936715f42cf494b81aa11444a543bd86e20ef24c8c0d7132123ee47d8dd88b8f11547c445c38b86171a300c6b30c02196a4cbc6b90c9e18124c8c297215d25ae1e38d2c92c3436411d494f8b06180c2e5494b87de43c2498c25b0571249e06486fe85cb13ec1728e5291f704846ee417982f22322465c0d31b9d232603782872129231606480629187032c23948b39caa0cb21dec3e1077922c661f8f5123d121ee43d8dc7079a3e9a43dc3c70792374241cc68b107108061898200826f149c09b48398d1a1a3c6104733819234941f8470d8e1a1cca0b2c1651071210606090f69073010c084446f809604221f8c41911650f7622d9128842b4314237400d801a0ed2104c1fd1dce3c5c0fd8dbc83fb082410181fd1b01082676282091b15081e27086848403406c0c5830682cf2d8c72440258cb60bfc305402381ce050a00dcb370046085400d8b37004608546bf4023966e081c10481fd1b11006e1008d7a80270f742cc400392c202b4050807900e601dc48e80250036269c50088c90802004c4a58d7d10f637f447b800304923cc40ce82ba8007006c48e8025134e258450084010026253c28991170d1a000c32e8dde802723244de807900e6008c009807d11ee042443d807f116101f60cf812e8037000c00d8025123a258434684e70cba02b4050807300ee0af4137883903a6230c4d38a010c221f9c81d88f71e4a253a00dc9270c3a00942ea807d02ce216c2bd80af015a02ac00d80a107be210486741678c3a01cc03b831704ea09dc1f880ab0046004c089812302ce04221f8c31700ea472c222407d8006229c2ec89f6804b0fc4462896b11f624744b080ad002600944648985073247b443d894b1196426c1a481ef03be01f445348cb9402269c20088c900f201cc03f8e0a918b23141f8c5d50c3a249c49884d907e12316465810301da000c19e891d12c21a3432e80ad014201e40398077118a0aec47b89a71402232443d8513080201fc3f38e051bfa40ec11f82d4919717544658927930a23ee47d80029197136446589271cb522b633388ac92df14643458ba292c32774001891d134e2804308868b226a26f428e8ba313a1252e4648d7d1296269a4a9cfd120823f2a4a5c07900e601dc03a807f1bfa379c2008129129524c61cc8f3d1119249e34f83f1873202bc050802708fe216c89483f091f7177445348cb8a52134472d48c5924e231459248c3932e26cc289899080fb085403e45f3880218442f984ec8007282c05780270006404c2ea84e31acd22c607a8dda90ff01e403b8de890e3194c32b85c8842f01fc21a40038006282c2ea8d670242006c05580af014202b442082170baa02b405082bd10e2229a10bc5d5042e1114435886e842f0cc484d42158406082c1048ec28007175486e800321e608544378331211508568918002810f1d748b840038006021c10a8217107301cc03b861d2185085e00980250baa077c03e88cb1186220436186711ae2176c4584215815a02ac437833a810f02b401285d503de434a03ec07300ee355403e8d53047e355a03ec241048635fa001c91d00f201cc034807700ea17540018d07107224c4501896f10fe23ec89389531aea0c846b98d9b1ab2370c6d28d6d042a084c10b80c308820d9c0b980dd010e1c0483c84010e2a01f409848fb923a02b403b80750616258435090fc90ff2474501868b12de24c40568077004a01d42ea89fd03e2340c6c68953061e0c2c84588fb0cb2195c35086a3062a232c8d1859b10fe184c4f081d30a2a3a326c6cd75064216a46c64d07815a00942ea86711a0e) (ReplayFast.packedGroup 6 0x28c889835480b3007402d80590d8e35ac6c58011110e0d344174247906e007c00e80b100b21b1c0088b8f1b0a247c123401f833a0072008c011003e23340ef4247848e36aa163c61b0c0d078e16381e3064e0b7a1b4c96b076a0da425348cd803a0c5c88d48a98a521bda42bc01d00b601648298e83069a3dc241bc1ab00391b7627b89e28cbf149473643b588760ed22bcc4e7081d15ae30e8e70849b0c847698fca848f016c10281f91b29007600e86de80831a34904401d803a17a4020401d803a359c0204165863618746e9401d803a138c174415b8c22215a04cc09900c103e63628afc809f1b7428f902880830ba400ec01d12ce281c020804f11c626a48a788190f12016c1a282a5121a450c0e98578809f1b7c05880a309b215ac08181ae8083281c07c804f11ce1b7c26f856b01da244c02040f98dbe137c503815b01f223344b3920b1ee1056e503866700b21b7c26f819f0ad603b40208b8e81f30164741404192521b7c02e82c31cba1754123401da472007447c804113ce1284027c6df09be0592020c041003a239a020c4870a2e453c40787bd095240a402088170fc2153400e80b1014601646d98557049a07ac3728709035e053419780f901b2036c6f0815b1ccd007636f83c52472259c027801d01ee197c4f385171152281c489867d217a205c40c87e10f12155c1a0843d019605f414089cf049a018437188370df5281e91c8a069153016c89e87dd0fca1d743c48345054a36cc497917103a6221c4544db39226486a32fc0ed09be15aa126c05d00b235ac2638db282cb016491d401d92ce48e436f90490cbe12841e28059003a048c5c78165029a067c4f385171b7234f4707824d0ffd412691e90490a2e137c4f3523d93a6137c4f38e410f8a1d9441f892ea477067c5c74f719ee2016c16c8f12a4731cb436f523780b6221a91ac62920f948ce1028d94a463196424e922f84620c3258ec04b163948b630d82291c8e0c2c32b86a50d5a1dba3fcc4950ff148ae32d830512b5376618883310fda3762489c6670cd2244a438c5470dad1f668f38da48b9f195c32986590b9e1f6443850d38c0a182c14e895a9e8f0a6c8694ed59daa1a0c76d49998c52266226bc5e90732135c34286990d363d1a712c64f0ca2135c7124827904e0b8a883c581037e166a5cec321173a441c8a34ef99df234943025229883a1c0a76fc0751dbd431672980f521b911c686284709bd701ac0388deaa44b196c911c4fb08aa436a910c313060d48761558b4ca43310e420e846d218b4314042521780de01ac0388dfca4233f3c25f51fb81fa12f2532ca650a9547c632d849d893a126c0174a6f980e31641908c3094cb1b1435d4a6394c629bc532881d216947be547861114d911ce21f84729d871b1441a8ec30add47ae418846f0b3d47a64f084570edd474e05c840e942b146450a51cb8c3616241138606a38f0c4c1148fdea21b4434536851b1941019622b8064a35305048d2c49d01d5357e03b8d5e9faf01b47eb51a383160c0401151978b0e162407e4de59bca19e28c9c3311f330c441834a578a42147452b484f9f32213c78b45fd8caa17f4284518d8d76365c35e5189856e3d4a8bbc06f04fa42528b7c4d912891926814864907b145a618d8a90a2cf089c0e8515d9b3a174a6edcddb0681455e2f587449d233a447285115a21644544c95097831a051a370c3210dc2442a846c2811ad2423484b4fdb8cba3f6a8a9c53123c945363148492a28f19942ec8678a283179479c513f998618446464b6d8ae62db2893c1851afd4486039826ea07b18445bd4109805600640844b8f8022007489049ed825203d481e43e5a1ce27b2009c3e50025220e0948b8f21650bce44182f2a2472d3c51b80f5175144860848122a23f409c23741518a3e03d48d98150a22f1a3c4bd510d8a321484543510b86420bca87bc6a30d42167c4d98380a07b40f40a850f39492305a76cced91741292652480f516c943c62cf83e10b353b6652380f518290a2e76c8726850f0a2c1438ef69d5b14fc75650dd9d220b4a869c6530cb225820a4c1490a1102be02e84d92026477c22c80af002e194c84390d30d8102be02e84d9202602bc07e845923be194c36084d9202611641df91df0ca6196402e9087133a1a6c25f839f21a702e405d80af1ef20cea07ec0fd020a00ba70cc5831c31251629289449d870354761435186260d424bfc0c712fd14fe291853e999f00a46674fa186323e825a5c0b71695350628f8d40a19f146c0a950cb83fe432a7a7c5291e9d3e2626c8f8892d710ec4b540d781ae427265fc583197d2536060894c936f00c44db4eeb88963baa6e0c6c51b81372e2928dca9ae705646b947458c321d12499c06b126542e629490b8a1870cdc8fd438f8cbe0e3a85ac65f227d245e32f89168c6f1a3431b502f862a40ba857c31723a5190633086408eaf19743ab50ad8cbe4572850c51f22a53dd63398f74999f00546674cf5820633d25c3c661170d2d2e1998b4a9387145c4e1473b86221cea09fc549027d41e629391769f4b03342e043af819a0eba3bfc0490efd25c612089709a070a74301873e8c4f05f4313487b90f6340c7d25057a2823dfa822c52909a61b242b74d7d853e07d2276c8051c2a1f4c6be84eca083145c8d4867a9cb7136472d46e98bb6)) (q (ReplayFast.packedGroup 6 0x39224c5c0111b49261e00889f692eb0044692496b802226f2447c011111d259e0088990927b00444e8493780224042497c0111b9924a6008893c88bf004422f491f80224832489c01123cd1e8600887a0921b00446cb48f9802240ba479c01119e103fe00880fe91cf00446ff48e380223de229ec0110a7922ee00888ba91c3004447048cd802243fa451c011214d225e0088f9e90fb0044726471780221c5a0cac011032902f600880bc88eb004423a402f802200ba42ec0111f9d20de0088fd4905f150408247f583d21dba3e3c53320051b4600886c518991a262a08901190e141a2ffc0f50bf512de3bc85d288df18548d043b58a3e147452a421d843a141a1d8d0ed0c7e46721bbc0110cea37044c6436b8476267c14d86ba85fb160c8e442dd802206843ec42858ca2436c911909e848f0c4c9164243845246644f0414780220c5409e8b59081a1fd2077c31505ba31d2010c4b700421b0c0778243028e091c29885410c3241e45b78c6518f2297c349864301ea1a22123c0ef18ca00840a382430d86041434986450c86297c5b780f5225d008625b80210cea18a4718873904331de473040218762090c0a3824706d6086435580210d4617ac14242198afa186407782191c61008612385ff076218640a386ab1b3e1a948ab80110486151c2a4891d0c5e02f405f8147062a0dac6a280ef08f2352c813846f237622d468b8d1305fa13fc41d888f1a3e34c4693814f00410bf60a38315043e352417e841d1a3e053c52a436b8c321abc35b8e310e7213d41da4247876203bc121814706ee1b4434d86a30d7a1afc4f181f706d642640c482468da3090c0a3916322ae24742be861901de46ec085804d0bd6166a2ffc3b101de13921d8c57d0c3203bc12185410d8a148c1018377106a194428182198bd62302085c011093a225c01741059b7641e42ff8d7881e70c5473440ef821618ec33e8011028e08641219135020a39d426d88370a4a303c24a84bf073e15f47bc865b05d219d483284cb1316261c6368c7d14c22dc469a8d15076203cc07781191f4a46a46828d0f005e25340d886d0821731ac008880d0f8e090c89a84950a4a041425f839f028e303c7bc88370c8618ec4178231005e458c8d48531021520be00881470432090c89a81051cea136c41b8525181e125425f839f0afa3de432d82e90c32181c1bb86b106d606244178d18906f0414121849523e639d426d86930d1632046348c77229e205c3f08c611956155a082c243028e20dc25b80110ce2136c29284950972041489a91970cb60e5c7bc48578ce21494269870683d300440f448538a4a12542a086c509aa3ab241bc0ed0486149424a883710ba214c42b850890bb0044121913501da20dc8cb8525092a051c350885d0a120bf4305485d8022051c1219135043203b441b8105092a103407e8f79202a17ac3a282e9096a34f242bc011048644d40768837232e051c24a885310ae196c182821e90af090c4298dcb0d6238c2429c011048644d48cb8105092a051c20680fd1ef208c432d83070d661ce241bc6930d161a445d08f0119011c1e008854112463b0c36f43778e0e0c7c349869119060ddc3ab482f9a7e372c26387791a691c1e10c8c34891f18a424746df8a823df2344c4a920a247921dac2f90d4908be19b862f0d75086610c822f0a82090a117c68d18e608640a38547096e08bc17383b4845f0044198909b1bb2372432990a7045e464a1dac1470662426c10c85470a920ed400886c7034e048405e8d51240617aa25bc68b18fd0ed600881470662426c1da82e71cfd0ed610c814706620c4436385d50d1631fc142c1470c3222643a286a513f6013429384f509ca0d4423c88b5074235246a58d130212107468b8b6b18b603d452a4219828e090c0f3814706621b1c8a586bf1b0242648b081890622278c0fb8219048f13946a78d451a56351c68d84c705b22eea121c68d18e5079e8fe86510a46079a10cce811b95082e2f582038c5226720fec61b0d49051e3478c08821f416c2ab40b5802235e47168225093902ce2c186290c0e1a644ce408f8d1a3f9201dc303028d008601d8243036a02048608218803b034c7634011803a0044173801d00221b2c41b89e7050a14c4010808f0d120fd48a5833109c63b247478975126e17ec0ce8852814718ec32190f480bb121c6ee405b83a6450a02cc53115fd004645180110dbd007e3088ec080230044286869b106e279c00e802100b2007c292852700b6244c33e88170fc20d2c383405b925e23e44e0887d00b6274a00fc83700b2008400880b3016a028c02e84d9003e12dc08740b3803a004441b80b1833a14ba02cc011106e01644e9892f11f20044286801d033a215c43e84d91382016e24380f522f1016601089e7122619f440b87e1003a143434d85510a621af41a6923703a624a48a188f2803f007436380b501620162008c0110732007a02cce75069639aa00fc8370022136405a80a300ba043a008c8370162016c00f80590022082c10180b3123e048478240b380b607f40598b628023091c00e801106960ed2008c011003a48dc1a683b5906e007c4f380210d7a14c41da851b105e274c4899150905f20bc4e0892f11f203d47b7482f8a36199c8a843b590fa36cc42e42478d8e007202cc24702420162059c01d0166) (q (ReplayFast.packedGroup 6 0x176454645cb97ae2ad22e4d17117b911d65cf8db308e9016602c916e88eb33e45df8bfe853f1b1429484d10006175433a89c10a8a11d43199203053e172c2e6865512a222322e1c54122dd004e0098bcb00f9004e03e85d521ce18740098dbb130227642e18a131cd6374a2e1cc5f22b5004e33a857b002617242e78e9d106e170a602cc051af11a26161868898bf1a2c6018cc31d1e2e825ebc5d917fd2f2e30e8d30978f32443088cd897330b0c5d94a779cd632342908a768b97173473d85cb12a231c25bfc68f0d162aea565c66518bd1b3e3678b9916fd29065208bcb0a3a2f5a520c5190a2e2f1a50aca410a3614845e54a11942a2b2c28d8a108c4f11243134a41947614645204d35a3062a12637c4d91e4528f66378bc70a4228f2637c51f0a3a28ea509ca130a3e3592614c68f0d1630a262fc6670cd22f9203ec07d0bad295601091ce947334d413846898a3e03d4749407d80fa351c2ea857b1bf6074c51c89828397033413a407d80fa067c344407d9a8e1a242ea807d0006369452a849521620e7c1cb8ccf005e19d40e58dc894ab477462f8c6e8d1339fc03e8d470af6369452a86751b821a226d2cd471b4a19a47334e7f9b4a19a46a38a5b1ccf349c010919c9b4b2f0c6a3cd470bba17542bd8dfb156a016c4c14d479a8e067c6d24e4d9c9a29b42898a829c9b148428a8c988d1314a43444da58bba471455a8da5159a2864290906a9c932f3c2908a428d1315043448d17234620d21d6c18d0759351e2ee8ab515ea36946a38acd130619a441991ae97932f3c8d08be696a33d646db83cf1efd28b62908515179101f62bd807d0baa260c516857b1bf6074c51cd143178528b62ea8dfb03a61774251d143156901f603e8c6500fa177456a43b58a3a41aa03ec9831cce128c69383b517862c6c03e84a583ae450a1dac5d500420ed45a88e4914590ed61da8a388947399c2ea8e4d1306177403ec5d500fa143428e89d90cfa203c40c87710f7a1e2455a9143233e074c07684a509461e3c79c86a1165e35e461e8b25027a09346094863825e33cc6288bf91686390c613407d90c601f4736486390c619a46018b0d0c260ec61d886409cdb1a3c3458c2c90c719f440787bd0eba15ec8ce860f0b323ce41c281d310c539367268e7f03a61e3c79c860f1cd622d488f8e8f1cd9399e7338b6f1cce2c6c5e1914303ae2b1251cc02114720ec60e983b1070a1e3a733c19d1ccd39a673483b09ccf17547334e6d961a290c7368bce9ccf399c726cba116be28d4580868b1c99399e73f81d31e72183c7334e7fa2863a2473f868b1805399e3c783851cd63a3c6018a430d16399a747c669239e467c34580f5151d349e63f8613163528e6010865d0d2e1d948a18a3901ea46046934e8987162f3c8a18b7a9cff39fc8a1864b18062c3452186130a3e349a741c3a9172939fe8a190c5148539b603f80f511f539ae28f851d14d92f565ea8513178d39a632184a69ccf43b4744848701ea2d5a726c6131c93147c8354e438426254a69fc58f1a7d37fe347868b1621378618d911a87bb0f747b286b89a931ce410f862d081d343e4c08d490bb233546608d0f151937760e986409bb32b546e9c5d91981373681e8ba09b9315ec74e837123c136ee6d985d9108d36ce67c86111949369634591e30041351e6a38c78920714ac3669036913b240c44e8cbc9207145c4814d9796f62e842008b949af30ea42538d6b8a3a3262563c5232235284e56385211425359628e8a109abf17645a34d4995a235226a7c61d07c932760158019103e187464e4d4b81a60ae26a4cad5155245b450c45d78bae2b142ec8c7a8baf17742eb8af29a33346456a4d478bba2bba6a2c0d508fd341e0fb8d06993b000c2ea88bb125e1662644c39923d92b465688c890a2e14642ec8ac695a32b4468c851d0bb23272698c39909b234c265dc1f11dd222f2568ccbb0bb22b4269fc4af0cb534d68b582749a6317548d380030b3219542c089bc9a57195c1c3859a9913145c28c8c889a4f03d46ee439389b239d41c98f229a4b14648ce4d1f8a461a9268dc65d0489073e0e786089a33145c28e8aca94e3144c5384d17892a196a3e3c50f0f8d34560d4893c84b3185412c48838a2a220a383c5230e0d0e4e1c980fc9a1f147c72149c18d8a270262ec63318b718c405e4a59890e03d486e84a894af0c4c8e64a5598ba295452c43b5876a295c62d462b81ea3972249c62b1aca114c24944b7896e124a678c5492296062c36b4c5f8a26317a3bec4850ef926d64da84f2990f26bc35d4c81835202f263ec85d097527064e086b898ef125473a83a5874a240262ec5150a42317252ac51314a9296e52d85210a36317a52dca5b0a322952636c135123d26a6363834d135131a685b891298c345940a58545106917d635e85f50d7531363308fe290e314b409e8b5910e2091c7014bbb91c6196a5c7c671138245ca4efc50f13bd2dae3148fdc96c7089c30542bb85760a5414b86c095ff411c6ce4afd8caa19648ae43ad875a0514165920083cf15040f3401180223be2503c011246127de008921093cf00446af49d380223b7a3ecc0110fb1274600891f0893b004424e49cf802237624e0c0111d8526f600891fa8eff00443bf49a98022463207ec01101f90f9600883e49323004473f498d8022) (ReplayFast.packedGroup 6 0x203c3b888110636040c6448ba11e96074c19f8ca9063638dc00186a90d2a2f1c6798c2d195601f44ef8ce88d53000c32e80410d52146459f86db9d160082354cc2510e2337a315c0cb18a917be0ee89f689a312244b9843191a60e142b8859e882b0b0c31543239f4a09e2170c695106d03760e9833e8197032c001868b01ba0b84517903d167d0b8606e80cb0cd229dc17040dd833e032c33480dd14e61344170c68b22b6184489f88ef14d90376065866900061a2c06e91c5113a19ea06ec0cb0cd228ac001868b01ba1b3c81e867a81bb0c6c30e8669000619e440c8789101e1dc47a581d3067e227417040cb8006032c06e819f0cd219e4407865d146a40c45bd40dd89a2032e33480030cf2203c3ae868b0cee20fc07680cb09aa14a40cf88b90efa303c20a80dd1c9a456a06ec5ef05d23e2a065ca2b01ba44340018f4b0cd219e4407875d107e00fc40687670586241440c8789102e1f84392868b22b6184c3088bc714da328408691e51f560d0429885370a660c8c2ab8c9901961b5c4048430836b12344e440dd8cd228ac0018679101e1d7441f80ed1e96074c16184a1101a1d9c0a6852d181e037417086db036a04bc18a861d0aba39c471b839f0d511b6e51580030942053406e82e10d2a1a2c36d812f1826468443146db8cd2000c33c880f0eba20fc0768f4b03a612840a680dd05c214b460782c3101a1d9c30e831b0aba38dc1cf86db181a04ac354c1e101fe47d411286a916051b6e34a852d181e34c409e8c130d16468461342e18cd2000c33c880f0eba20fc07688170fc21f34345915b0c2247145e38ca1134e304c03e8c99091a3f242f788d2836b302c28c8c1881bb3d2c3348679101e1d7441f803f058620343b387711c860c8488589530db60b8406e81b503b21c3407d4325946a14545ca410d864a04341704a4b864235ba3bec83f0efa234a515cd390006357c5278d39000619a433c8811101e19746598b671456125452590310a2a30da525ca4b008229325b3ccb3157528ae3ae91f316ce03b4818883f14552d9e8f980ed107e2d9a6b2c541211d322e3458c8a9abf2da43348679101e1d7452983b71885293e69c80030cd21a2c5278cb30cf534e60cf8d389a8f0c6c30e8c92917722ec59b4d3998a232cc334868b233a146461e4d31892a40b436b4c85a32a2e8255dc6690d1619ea0f0c85d0cb2321411281e121d648824b7d17100062aec36d91d112dd2aee54f824d1575334628c8bf88db719a48b886db03f23342687c2ab166933e68e88b2c99b31a2c4bd4ccf96823a2c5914cb38c2230f264ec6150a3a0e2c7344c918c222f3a645c6131f79321642e82251bed134681e84d086f70efc1bd84b898e319848184c698cc2484a127c33118d102d612780b488e7032c2394b9d8cca2e724b8c0c112e10b9622a82e4872744d41c9403b831600ea079c52701e5090e189824297af17a471245fd8d3e17f25e5c02b199d2efe0368dea97630bfc7a34b738d1e3cf2588c68b1a712bf6659860695a3144c6ef47db8a1e1f6a538c5170cf5081e364820694c702dc861438f87160e3a518c5e31fd1261e03b898685cb0dfc17245f38a2617ca217c61b085d2726330917a926f186472f47eda11624da22fc7ed08bd25be1908b10920f194457e47af800620e4483897a8c6735444bd4551a24e20d21fcc3f91502144c53543f98a2a148464b43e5a30634d42908c9e87630cc4643407d8a4e03cc04585510a6202d2009c68f0d162ec2001c00318061a2c3198bf900fa17542e58bcf0a3218440098c8917ba0ec45af400392de01f41fc857b002618cc00185d50f5e2df4736812f21ce18741f28dfb193a333a4b7c3f90baa183c79c81d3228637323d7c63300fa004c644889d20d50fe603e8013191218cc1fc868b0cd236ec568919c8d3b1a6434e82708da714446b54633833e004a268cba117362e2c4b78b7a88eb357c55043f995ea176467c405d9cda1eaa02cc6691559004e02c801300fa17541fc805d145e11d202ec01300b201f402e85d507f313441cc83f880bb01746ec85cd0b9603d471945cf99321844674405d94ee01722e1c0f50d16147c1c441bb8d8e0cc46c040598cba443402c8ba10d1640f43694059a21a01f40dd85d50b860e648a1805903a6183c2d045c38b9601f488681bb0986471451841bb8376443423acba1207a2d7c33489c9170110c60928152853f40a453e41bb9a1e443402ec07d0cba276402e91430cfa074c40791410c1e317c3d5405d97ba290c5e78c0317ce03d4308868b00b901668e78e3316fa03b40dd401380fa173c00980590b86393202cd10d0027173c03e8059053e260403e85cf00b2170c009846116fa19748e291cf100a2c345218bcf18062fc43d7807f1dad016600984310b9e118403e91c508ea1994319868b16fa01646794633a03611d2218c07d0026173c5318ba10d164714230865d16f62c0451a863300fe14c4402916f0f5e365c2184a63802647142e78a3180fa17541cc8ddd0f1d173e53b85ce906f207441b85210a2a3212319c65d10462e6a2e7c013238a317c31991c50cba20148e785ce945f298c518851d145d298e28f852116e5284e5098a750a3a29aa509c51f0a42322a41bc693103a29c45314633970242d45c545cf8f862d7c5ee8a4301ea3d345f345cd9432)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x186c3148a6b22992c0e36386750c3618a48a682030d76115419a854a94d729ac80b4ad38c5220dc43a904e86ef248c1bb40598cce01621bbc541035a0dda563c6e71d39253e39c8e310bca071c4a74ac18bca20da545ca8b17d219ac6004a8b8cda19bc66b4a858c3207cc43a910695032a8430a8acc874b0e943834a7b8bd6226253ac1292229285e1ca8d49142e255a535c4f5210d29a62ea87450005284e5098b4c94772d2c84840f98d8a18a4767820301f2088c51d4a5d8cea186c2c18203244a4532186c2290619027e04f86be94a339cc31a4a4f8d4243dc2cf8075125d293622b86b8948f182c302862f212128fe6a48373043d10c60f8903f086128ee2a2833a945b1a3c3458c2e94573f7483886ba944b09146514a218db21ae2360c2331cee02dc05d862f14ca1b0250fc6070c12161c2074a179cee0a6c19d802d23a5284e30a8cac826f152409b44098812265e3168604808710bc0218d548c1b265c30647358752323201ac0350e6925ce35886d90c09255e207895712e5281e3178e30874b19441d24a01825213ca059c5830c5219d46d480b30c0e366c8fc49f79826147460b49cd899604f4503865a861b0c3406f830703160c32416cee1105a18124d3c13d0a4e126c206850887071944327838293433fcc13849738c5a1afa4b7c455210d254e3348a7091f701fc6fc48d38e2620941e8480995de119456643d5a406316c35d43d190120f541e883d31ba90f566e883d51f7522e63bc90991c6121d60e385bd0e71218e4318d8a90e3371c6ae84271ba11bfe49386ff01823832435c86b0b4e16a47c3486b9e1a169478c45bf9baa16fc79748639e1a0f3478848378ef216ec718481b81a647020f4c6070c1201e40f448099f523e9c1eb8dc68eb31d6488e8d8503fe3b6a3accf0524663b2a16ccf731d0a0b6478a45bf83fe3da2156c5bf1b390016063827f055a1d6485490ab00091e6638988408efb00cc01888fa8e4b2d44392462ba0ae18ac6eb8db68e4b36f47c983cd1f091c3672b909922e51b6e2f1886a8d531194656462ba2760f1c6d845ef852e18d22d0c527223515762ae85210a2628822aeca1f0a2a2c7a29ec4951a620dcc28444838a2a144c53443e58832109c710433f9d16120c7e9407d80fa300c03e83e5033e392419f44d1945a28ec2898a3e897b2ff45ea443185421aea1fcc5ef0ab90f9603e833f17f21a543458bc8867f000c03e868b192225ea0a0d20523b1032e001897a80fb032c5d082c3000601f43348e5d01da05040cf8a1311720fe203ec07d238a032c5d080031e960f940eb86690586397419f8b3f0862285c07a8ad28863032c5d082c3000619a472e80ed028222e45be43e581962e8416180030cd201f472e80ed067e050451280f5165622e45998b3b238a46fa19fc19f02830504065807d174219a40018679101e1d7440c8789101a1d9c3b8896f162e47445604141819601f409783e5019601f45d08669000619e440882c31cba03b440787a50eba45c40e9812f0862205c3f08141067e092c0018faa867f183c51288ef16560cfc6678d268283032c03e8ba10cd2000c33c82c31cba03b4407875d025e205c3f08b3f097a47440a084d1019601f45d08669000619e4407875d058639740768b3f102e1f8425e91d1142d13461db8ad2828319a406580030cf2203c3ae8ba100fa0b0c72e80ed102e1f840978b3f097a47443468ae701962e8416180030cd201f472e80ed0cf2203c3ae9171102e1f8409788110f4a10c459f84bd0d1a20543d187250a4a303c6988125028233cc7d58249219d05060a08a6a897b2d045128b3b11de2cac2928b231cb61b6a218c65d162e313c52888ef0a36310461d881b008201fc62485250cbe396c1c2900918650fbe03b80732249078629186f680fb19a40018679101e1d7403e80cb17420fbc0f08a1308620edc89f8669000619e4407875d17420edc41f865d22322cfc76c8cb506261b145634431819601f454741e187de19a431580030cf2203c3ae80cb174220fc07684d50a5247cc260839f00063d2c0e986690cf20b0c4068767140207847738c2c87df000c0658ba10cd219e4407875d07de12f421883b7227d10c61f780cb00fa19a40018679101e2e8425e86950d2218747a581d30f7a29d42188a7a897b187433480030cf2203c3ae80cb174220fc0768f4b03a60cfc6548cf30cd2000c33c88170fc23a2c63f43ef80fa032c00183ef1426317c59f43ef819632a400180cb17423d2c0e986690cf2203c3ae883f01da187419f807d102e1f8440a87a31022197402081410a422cfc36d8cf2867f13641cc859f0caa12f20a0c00310ea29ec5428d3515022e8c29284950cbe1a3c6078e5b070a0e7c5238d3111c629740a0853d1f8a2a2a03ecd47019618ac33480030cf2203c3ae8c85102e1f84354833f193e268428b807d0d1a1a3c3868c96867f1aa431580cb0a3a0fbc3488cf300fb187433480030cf2203c3ae8c8510321e2440b87e10f7a1dc418d8ba11e96074c19f84d10862306c66589cd00f910c6243843120510fbe354851d0c3a19a40018679101e1ef411e80cb0cee2e847a591cf1cd2074c1c2838b0b3e168401086550c9e15ec3cc82e91a5234f41f78d3b03663412386c07d18211aa631580cb1986187433480030cf220643c488170fc2) (ReplayFast.packedGroup 6 0x2cc33c880f0eba47bc1db8dcc816719a460c836916f602cc5b78679101e1ef44fc8b8a81670da40dd8ba105c619a400d8a770166306432e81e3062e187460d91411b2e2e545cf84890ae619e440787cd16cd078e1b481bb174202cc00d8a7705c6078c3348c190cba19e440787bd06ee2e7c2b98b8b1876121c7a681e71b8629221bbc35906ee0e142194369803606ec53b81e318320da20f1c1e3151d0b8e0dd801b18320b8c4a983698cd21052171c669037630645478a870d1629c214fcb750cf5078e60c8aba8377078c60c89b3003628f45af8bdd113206ec2f28bff0cca290c07a8385053e174453d8b16853f3f6c85691b0842f03d45cb83b683c719a44d9889903760f841f685e507d60f141c288750036306433c880f101a1d743de876718aa29cc10b82c303c60b8c1db829e85c719a46608cbd03ca0b8c6578f21098e454210bca73173e2e6c5548a3516f62e040f2804f1d963c9c6ca8f2108d225dc8828368837706ec00d8217148623bc5ee421783762d7a105cdc10c5219d48a686df1a3906ee33b88990bd6006c30c80b30376082c535852f202d082e00d81bb14e630643348679101e1ef43ae89b3070a085c0f18a6d1cd233e20ddc677113217ac4d9801b204e46ec05986cd037629ec1668a5c837706ec60c86690cf2203c3ae801b03c6474459683b7144d078e56a83b7143106ee3348619016606ec18b8c1b136629ec00d8a2f183219a433c880f0f7a0e142568b808377006c60c8679101e1ef45b78b7b160232745c0401b80360e6405981bb062e187459b86550afe16047c48c0d065106ee60c8c5500360e644d981e30cd219e440781bb0eba47141058a1509b23c8c2ae8b3b12f50d662f2878e83c7471432e867f101e1d741ac81e307b228545858a1d18e22c121eccafb1452322c5d04359952a2abc5078c8b15650ca626c89bc841747148c88cd91741078e3ae865d03c628545a08a2318e22c820f1ca3316ee40c45d041bb8eba19a48e28a11155220fc33d80ed0d1a1a2c0dd4059863e424a00dc20b179e082c60c867f101e016430e80b3062e19dc8a4839f1342071c62a801b18b60f640f1865d221a473c88c868b182629ec65441e398c6306433f880f0d2a19a44068767102e1f843b8861d062e19dc8a4839f1342155c231846b06b20ac40f185ed00ee18748a4839f072e405c25984b11dea17ac2c58675177625820f1c9a505862414108823d1952185c1148c1303c614ec19486fa87b3082c62a8ca08417316c62a820b17f20cfc5e1420b8036316c1ec820b0a320cfc52a420b8cee315400d8c190cfe203c5438c7104150f6633b8c5518b61844105833f15ce31fa1acc7590966405a105cae719e5006e5af8a3516f619dc02c8c5508f2317c60c86690cf220543d1919118b602cc1ec8a5b0cee187460c8679102e1f8440787a5062e1194623801b0a6219dc32e897b206234ec6a68ba106b2082a00dc27904e201ec0e3843513e2006a1ecd03d17422dbc2be89b3113221d423283850bd60f641d1923498bf31545cd4c5b956a3064334867918b62b3440b87e11d162b1262dcc5515dd016660c8c5518b6296c642805918be0cfc5924c859832325c02c8c9f18aa2c5c6424c9f8cd241dc8e84c9798aa085a642c67f20c2285262fcc55168528560eb91d1142a190262dc677238a2b9e44c8ad395a617aa10bc65d183219fc4078ae723221e9452d897b0d162e844d98385173628d45808b7b08ca085a573c691173628d45808e1716f506ee32f8ae680b3306462a8a8108f2284405986770cfe016440b87e115de2b145668c47101225ec6ab85311a9a2af40dd85ea98ab06ac05945d19cba17441628bb2989f20fc168903917b9254e5d08b8117362d7c345895285c319dc170443396f62e54219838d075130ee3e68b9f172a2e2c5af8d970ae612345b3c7ef1b862d92219d1c51602365c2194a6d96ce29b461d4c49832e069c6004c41980238c2238c0c508e122d64a785ea816701f44d988b514f619dc41b80b294f710bc0238d54906f08f444c89b3078a0fb41f582e910ea3102059c07d113215f453d8837016648d2620cee51e263e3c0d98db894b7008452d897a984b17ac2e9c6190afa174a45ac07d116a226443a894e92cb0b2461244ad895a0ea48798a8312ca2e52536c61514da23bc5bd4c3b9602394c51348b580fa22644d98677116a30ec53d83c507d60ba443a82b71f1e36e47728e0f1e263d5412481b294f719dc53d807c987701f44d988990cee0fb42f54c3784923872619c87522cd30be2dd8ff11c6130b611289a0984b226443a8e0698371b3468f4c198baa22640014c11856e221a5a8c5230a092c4e5a88b12981f089c57e4bc7978e2be23bdc7591bde1dea0e8c1d10cb51b0612a8271019e09da11cc6c10471303603b89a083a3074442e4c0b8c521ce2600c91d04a92ff6228844f0d7d2f562e38e809547286c567807f15452f262338d8f03f2369a25bc583096d2f1e90e8c589623160c3148cbf0b7241f24a7c57d0c3219d4314894f096d0806100814484ab18bc31680bc8427084c872825516212d9e646861516592d4630a8c128ba719d431480b3229a3fc42e94b33a1b20daa595c6c70666480a059c629038e3b3c05942f585ea1c6c591c211163f0fec10f4b17961a18545e74a6b8cea)) (q (ReplayFast.packedGroup 6 0x18c6663810b152116be2b985ae8be715cc2f9462789f6152a30bc3850e8918361508e2a8ba706fc68341078a5a041c58e89ca8ba333dc28c8cac8b5733dc3548c82895b12b45b2426784ce006a039c07700e609d21cdc61b23da3eb42d5839b0caa303c42e45cf80ee448203ac527194e01d22e0c9751499168622c845b0d7d161e2a3863113390f861f091c6828f14b409e8147020e2c7432f457f9cfa071c65f455d842239f2231c46319c2146c54145579686146c513453d8056051226bc2c5173112d62738ff081f3123c07c44ad8d1e0a7a241cc6f172911be19b86be88d7151c205860c88d317041f944678a4a14f2051c693014510262c3840888c7143c24142e58caa0b92219cbd709ad0b7618b82dc885f14544da4415851e189a085c51f14b101d603a810a84030794677404384520d444f14015845210bc53d8043002a006432f84150cae0804723441593c247a420743e18452090c6cc8a5708ae31b21dad04713d501d603a80790a0d0e7618c8d9286ef0c6c2d0428d818a486209cc68f0d16305209bc48718d103ae2338bc91b05016659b83ed1bf5006e09b801b01d601f42358059026e006c1f08c1906ee04bc0098139028225ea09cc059026e006c1bb812f01d630641468495025e004c1f0852d216219fc4bd853d101e04943b88139174e14645d74139827214645e68edd160904e65fb8edd161104de00d80eb0a5a016460c861913660e141cc837702720e7480b81370ba619fc40a87a3179e2fe45e18bff1f8a2f9a1cecb17179e2fe45d98519222d04e64d9891d062a323c1da8138851b2d4c5a78afb16b62d5c347846e81d7016400d80eb00fa0c641468a41073a0f8436385a1240e30644bd43e19922300a1cec28d00b2290400d80eb18324714097801312f50a3600d843301d7306402c89b3070a03ac5ee828d17e10d761ce839511f10d6e2be835a81d719dc1f0835d00360164075841513660e1460c8bdd17f22ecc58b868f20810f861f0801a882b149c2be89b3123a0c5409e89a7163a238c4e640eb9832006c02c861901d6186400d816d862a324a075cbdd179e27645d9851d0d1e19ec64a8b1680b301640b6846301d619a460c8b7d08d103ae075801b08c6105403e446987b2211c33d446388c626cc00d80eb08d20e6433b8c8f113212b46124137892a26cc18d861d123a04dc25a86c10e7112d624a83970afa3cdc296891d0446089c0178ca70276066c4ba8508895b118c075801b08d71874296901688c719dc00d80eb191e11a4231846b1131118e00d80eb08d215f430e89b315fa016460c8fa11552323c2be891d0c3a118a234c0eb08d219dc1ae4469803603ac20ac527227103ae00d80eb02da016460c8669238a04bc5bf867b07b32bbc28c8acc81d726cc44c867701d6306433483d902da19e440889b31132016433b865d05d22a0443a8d19129e1f9c2f583ed1a790f6602c86690036306418c86190d8e364c32e8a810cf220441ec41398a5a0e7c1cb88e7005e12d409c8b2e87b32ba40208acc82db006c6a3801b0866006c33b8619113226cc0b6820b0bd6186464983150d8a240c48e852b07d60fb450b8a070da10ed62be896483c706ec5ca804116f505b600d89b3113214ac362854103c6214c30c801b136605b41c28c190cd219e440787bd00b20f643478a8115aa0ed456643d9982e27dc8148c1c83c70fac1f6856e82db0c540f0405980b2006c0b6837700fa14b40f18c19227219a433c8811193e04bc6ff91c50cba2d0c8998b2486b730bc91a416d8cee016444c89b301d70e645694059803611a403e83d90c3a078c1ad8c190cd219e440687671206203c3de831b0586155c80b86c7095a0e1459b86550cae193c2c0857b06d642bc437827102c605b420a82b101d6016464344ad895a1eba2abc31b0aae0e1459b86570c9e15ec19886c70e79155e60c86690cf2203c3e687bd0aae30146618cbd196e100489b45578e6a3262256d13f0752173a234c67700360f641ad8c8f113211a4235c837184911a660c835b00360f6430e857d13662bf4647891d03c63e84231c6690cf2203c3de8771044608441c284630a760c7c363819304aa02f4302840912ad118e61183a9182d0d6e1ec861d0036149c1ad901700f9105630e8581125e022c857435b80360f6444c88750636168433b835b06bb226443a883711690d6e1ae835b110d0f660f18c19193e118c20a83d9238a19a460c8dff165a29c45a1446380360f64219c1a500f9105600d83d900fa069409743d98cee226443a83d905d230421ecc01b13660e140f18c1907b20f8618c86190d8e364a1ecc6690cf2327c40787bd165a0ea459e41e396f619a40f18377174240f45d0868b1a4a2e6a1bbc19f00350b8e7418b8083c7078c4d983990cee2b9a0f1c1e30cd230645c08679101e1ef417186cf0cee26cc1c2889910ea006c25384850c860ddc41b8c8f0bd6409c8dd82cd16210dde17186cf18320da60dd897a85c719dc00d8619192a0ba444c88751821078e00d861903c62e040f3c6c7243d078e00d84a10c32240c36789b3070a19a460c8679101e1ef48148b8a83772c0430a8b7a816703d44788e650cf1006e00d8c1914ee02cc5ee8b5f148603d44ec8679101e1d743de8c4e8167006c53b81bb183202cc661913f157502ce33481bb1832) (ReplayFast.packedGroup 6 0x18943db4215814a029c05480d51e221c5c6f98d8b087a283c05f82150e05014e06a8f1101a63bf405280a701521c5c6f98d8b087a283c1b3841d00a648a437986ef0f361e2c11b85330805014e06a8f11083a283c05f80a7047a09241208ec51dee1cfc2f684050f16417a01bc0d51e223c5421e8a0f006e3c340668df301a6362c77e803100a63c3c20e8a11051a0a9c6f640539b1600c40698efd00a60354788843d141e02fc072846d1bda1ecc44386f10e0608f41208a0681cb034c77e8d8b01aa3c4421e8a0f0152109c0328f0b1dee0dcc20885ed01ca11cc3a340e5848209f402b821b1eda06c4762888f1196111c0bb817b1d32039473748cba15216541de4065884e01941b98f0a8f63283c23940539e32014c3c9c0d31df911ce854894c822b139c68e405381aa3c4450784730f6a42a44fb40359b16221c01a8ec4806f3c5402980371e1e0de408a8df3019e1e4a08acf15022a362a3c9cefd050609f478c80651ded045606a8f11087a283c05f8115141e253201bc0d51e2210f450787b10f6a42a43c980371dfa033c4fb8df2806f0a0c01b43bda19626da01bca0f1b1600dc4bf8f16806f3c6450780d51e220ef4785803708320d941c847b1941e035478880bf08da10746f980cf11863bf2029c05300c703346f9405381aa3c4478a843d141e02fc054806b00c639bc029817b0df61ec423686e7884e3c2c3738f1280c701ac06a8f111e2a10f450780bf0152029c05088cb1b163bf40288031142e3f5c4ee8e991e1227c403186ed0f72230a4f8c0e51b1600c477e8a0f01aa3c4405f90cb129a1b9437686f10f7227c42398a14942f00c450780d51e2202fc37187b100c611b423990cb142b109c78c83bd1e1528466c5803100a23bf403580d51e2210f450780bf014e1074146846d1bda08f412087b1110e3bdc7eb89dd21223a641818f08941f3c4c50780a914221b9c7854a1181aa3c441e98d8a941f03544314a079a063bda4fbc94d1b1527c60428083048205348638ef693d73a640c48e6e893f207c37e849e939b04f412349bd8d063d824dac6c121ce17a48dd468583a630621b6c6730d0906de44b89e714c905767818ba4811f47fc3ad9043214a1c6c5918748801f0b0c346866102ba1a5c3b6904d011e0db43b29043059e13bc0db803f001d268634c831b01123c1a121c24306a23a024cec6150cc21f9a4c2c5330a1e09124b2c211163e13ca010c6c90ade1a7c2958523130a28c44ce8e4511fa1434822802112ca21ea4cec7130041261636485bb0d0a19cc84c4977a08a1b242b78d670b7614ac291850d12ee21ec01049779ace16f44158e4512cb0e142ca89650eb22b7a4b2c75912c32ad45548ae915aa2864246821692af3c9c7b381ff1ba1254e52280f517bd13fe27f86d89017202c6a0494f929e17540108c83000622640e98bc322862dba4a7c02119062f0c00d81d31e962dba42bd0e102dd209e34b8dc50cf51e3e72c90b28d0f19cc3434617991e29ec4d942078586079441391d080432dbc1038c090ce2008461a84c985ce273a010cbc309922c6c01085d50bc631ec56285ff83ca0832010cac509922c6c2ff8c6517861984010894f23a231e43b1876518d6145c3e18697090e129c30b8d26899313241038c090d8618746cf850d062617fc6328bc30586198433885d50bc631ec562878f076e297c6c98c8f18c631cc63f848902b51e3e33681e506261d843ad87e90ece0b7c18f86bb0086187c5b68c7e8bff2f0c1618207181219c436184db1ace2b142ea85e318f60794336820d16361874497831313f6298c178831f1bb50bc61898043190d08368e882ab0419081e5e1820718f22dbc3388c6b05e20c8461a83f5033a31942ff8a5e85e31e3c2f18b6f158a31ec39e81e5058a0bac81a87690ed61d743b887831f9a3c941788b1b03a6084430e8341186a0b9c18b8f09210a09c23c7c9f30f1e0b9c61a478f9786081c6b38ac518f22dbc33082eb0ce21b0c4c283211e6631ac26d8b1b18ca121c2fd80f514be0ddc6318c730a663f9c63f874511320dd48138904840f19c41038bd31869081e5e18b6f05d619c45628207129e178c58d8c7b02ca264c52f878f0ed2215c3ae91ff18c9253e5e18b6f0ce247440eb82ab040e1d842ea85e30e823f1c63d492f8d8615aa021cc8f008514fe1e6877c88df14a43628541092a3c8c63b89890ade372c29f8373033202f48af825508dd24160ee81db005d1df63be80609207015c038844121290d8e379879306c60e4247cc5e31bf51fe62de87f891e3339c5f981e515d50f8618986c706620f84021482f8d8a20ba473cdb50e0d200e1cc89b28f2f2bfc80941ed814e07b22ddc5bb2131111e0619176887310e420c880286030c047ce400d8e1e1e5c2638447001a158a2cec59d038922d60c281872295223679081f91de1026e04d83dc90bb3fd414a90c890a7452c715854504a920de2af870516a1205656f880d9a1e31123fecda11e8a0f247a044b78c5212da3fcce2b1b3645ca3d7c9eb081d1e9614a8e2a8f1f297c63d8bc3181229d4639473d9afa23f4715473588a21b32368c45d22111a1e2f186868d9f1b04354888c8d9b29448b943238ffa0c8a07ec4b9072e03f2360c61d0b02076c2cf46a98caa3cdc42e41cb839628e2234c45b08d11a4e3fc80df23e5))) (q (q (ReplayFast.packedGroup 6 0x439c4b580651c6a362c01983c507d23c4406480610dc6011c84083731a3a1044653813b0015017e0238031210243a41b98f13074215ac02f8f110896159c23d405f8062011c8408373074212840328e351b1600cc0a68f1301aa3c341e680c900c21b94384805f01f5002e2f6831b029a3a6401881fd12ea088c77b800b0d5e3c22042c56108fd020612a87f48073019471a803900bf036473780db019d00e678980e51e2203140328e350072362c0428f0f083a408404086f3078a218c1eb870b06e23c5c07d84a100be0efc2f184e4810b362c0728f11018a019403d80d51e1a14fc371870f010a3c542b18036810b0194062807b01aa3c3429f837300f2157c36c85c70109039e232894e81cb3c44785832f1b15021627380851d3103561ef8778810b019471a814f01b61b8c37291110de2021409840a1889615a423f408580ca38d40a7803102ee05d478a8f0908aa238443e808480bf02841b8854d1e22019471a8d8b0066032406a9013086e017c78b83d71e7d017e78880a106e203543bc8f0f01ca404c22c8f1500e2477c78c843720ca168c6c580c900ca38d401980510a9a165420a8ffd1e121ed4854805f110e04240738df2821311c411e82b481cf0dc402383a081cb10741d080471be503561ef8f1281433c4c785854d1e22362c06a80a11e1d03560f590ef0871033e0c48e988143137c3bc40859dee25c477e408382e61c3c88886fb1eb63fdc13d832705d60cec7844081929a03040934067889e00c423f4065823a3c4a031c45d0179001e78b83a31b161e6c854894d00c2019c6f9800702ce08243fd886b052e42ea029cf2d1299012e19e8d8b019201b4025834f06aa3c2477e8281124e0a340b3404b808e00c41368ec521d209ac1318efd110e1e5477b4037823239ba01ac43f087a3c644868f148063014c78a803501520294053871701a637cc77e80311c6a012c38f8063047a090401b8ef71d3205dc0e68233029e036c69b406380961bcc05280a701521c5c6f98d8b00c60354788837d24523c2c68e8f0e8097029405380a90e2e37cc3d88d8a8063029405380a90e2e37cc6c5803101a6018c0298f15006a194c32c8a0f01aa3c4405080e11ae63a640bb804b00ca070c3bf83610102059c0ef8595047a3c2c213837d0df20e42040c03500ca070c05280a701521c5c6f9806b1b1600c40698efd01aa3c440298f15087a283c4db86ff0dca0a04141827d0de23c2478c8ef717620bfc1198603047a48a47874065814a029c05487171be601ac6c5803101a63bf406a8f1100a63c5421e8a0f017e221c76289b70dfe0924372828304fa1bc478c8ef7245202140328f0e8097034c77e80a5014e02a438b8df31b16283c06a8f110092012c4438ec51e1626dc12490d706f9018e02980350cb2035478884e70102018c74c85050d3e1a8c0668df3029e38d40698efd0106012402588871d8a09e47858249084e2a5a041c03509ce02040318e99019a37cc0a78e3501c2014c36b87d680c7018c01a8081029a468c78480e7014a050c1828ef700a63c540be80d51e2210f405f8d8b00a21ec4464408181aa3c440298f15087a283c05f80cd1be6034c6c58efd1e26020c08c8e6f010225740678e98810300c4028806b0e3e1c5485486f50e0226dc1538080819f034c77e8d8b141e00dc3ff408380a63c540bb817b13d5014e0298f0b014202a405388a31dfa029438b8df31b1600d43298659141e0354788894d0dc61d0c041841d1e1e0dcc27f89bf1d3217b406787ff029e38d4070804b005e1dfc0e68ec51eda3bda067c035014e028411e824904823b1477b81c3009a238c1194083941e253437286f1006200d405f80a7014221046b48083047a090401b8ec5029a3bdc74c81c3009a08cc0a788e3072e042471a4053814202a405388a31dfa029438b8df31b1600d43298659141e035478880bf084e014c74c832f1082053c1248e351d8a03843bf83610f21014e05280a701521c5c6f980d51e22109c05088a31dfa362c5078841006f00d432b86530cb2029c11e824124563bda01acf13019a37cc0298f0d1b1600d406a8f110876283c05f8fed129900d605080a9006e029c0298f0d019a228c77e8d8b1be6283c06a8f11084e3c2c06790a9077a165401a40cf806e03346f980d51e22109c7858429014202a405388a31dfa14c450787b5019e253c1f6816713e62b7c8018af8819f035478880531e1a10ec50788c280a700dc50780d51e2202a45338f0b00a63c5c0728df3019e362c0b38efd0ada1bac39987eb1e1e24642d185e1197e000a072c793006e299c78580d51e22109c0548053054a362c0b382150abe3ffc399843f1e1e3c6448c84fb0305014e1f382ad1cad00de06a8f11015202940538f15087a00dc789871701a6362c6f98efd00a63c34072821507ce16ec1e089070b71085650780d51e2202fc7f683bc81cb00dc0298f0d014a029c05480d51e221c5c3738df280a7029405380a901aa3c4478a87171be6362c01880d31dfa283c0298f0f042a109c0728f0b1e320dcc68e82830822086c46c90cb051b1654443421b9e22109c7858efd0492090403f8ec51dee01340e080750b2a059c50c421580a63c3c05280a70152035478887171be6362c0698efd087a085411e824904823b1477b8d030e7e3c642f68283100e) (ReplayFast.packedGroup 6 0x1ef4171838514d2292c5af404b8f9e1dcc17a4049800e0124025804f01071b1c3148b2b040619d4041404f809601745c08045172a1444346898106d1012e0d5805d062e1b1c88d80450161001e027804b1742185c55481db0afa278418986190cee123c5cf8d0716be079400382e906621b1c021404f808a01740278a6913b20e1470f82e2809f011402e8b81172a14443468368809717b403e85ed008a365c81e805d17022e5428884890d1a19743b690430fdd0116022804997421a2c6e6800300ba2e045bd851d12f5011630c80450a461b140f0854104062e7c024892d06262aa45b48b65173a2d7a024c0450d8a150410189d900ba2e045bd851d037601245b2868f130219ea024cb010376011402e8b8116f6147400d882f146a025403f8b8b009e42d41c58d1309be253a022c6190036074c02e8b8116f6147432e88f7009602840dd8b010182087c8a6821103822e7c3328045093a31d451a807f1842095c321874f10221efc33c8099094d011658081bb0036074c5bd804d0092011453480f312fa28d4407807f0e99030647b801b0096028458081bb00ba2e6c2be861903a62e045bd851d07f6030400b804d0092011453480f3155228d403f897b0eae0e3c67f8753129e23ec42d81ff1a0e3422060c40d11ee006c02580a1160206ec02e8b8116f6147433b88e317160304118919315522da415b82ab17460ba469940c191ee012c00d81df014315f44f081db03ba3fec206802e81330e14534404b96ca1a3c02e8b9b17022dec04c8a691716199c0258679102e1f844568425231502661c28b8b009701745c08b7b0a3a012a02ec0c1129e0e64241805d15520264060894f09862e7c8a3880f0cca02845bd8b9b0a3219743468b8b13be455420d87aa818302645cd8b7b067e2aa202ec0a100ba006c51a8b7b01322e6c28c81bb1602025403f80c116de11e42328d1112f503061cc80c10d1a120a060c1bb01422dec04c8b9b0a320a7a02ec05d014329a41cc898280bb2dec04c8b9b0a3201740dd84ad16f602645cd851900ba06ec2968315025e18643528b5f167e1a345ca84951c5a1abc0a3405d9552187402e8b6916be01f43348c8f0cf22d944078b9d0ee22e7c2ae8fca80bb2d7c3348b7b01322e6c28c865d0cf2203c18c852d0d8e079c88d860f0c3204bc02e409981322e5447b84d508dd02665bd85130d1a14a436289d9171612340508a35003619f48ce880f0c1e06ec6e687cd0dee367c04c40a18a521b144ec84e70cba19f44088de103c5026646e8b6507f62802042c1e50015020e2bd861918160bf46a18da912b64244878890680cf29fc1d58a6080cb38a414c8a31009a2092030c61b132d017e33089fc80af149c4e640519e962c32025d20f229d011e0ca80398a821b7c1518834806f07d433a8d0a806b1b1c4b640339e523efc2d68fae801b3cac2d48fb080173c4c01983c51b16002c0038f0f07c60f7c788800d1e1500ce0198f11006a002a019c0071e1e00cc78583651b1603241e984190f2100ce789800b06e2404c8ef90650232002c22c8f151b16254478880c91e32168c02880071e1e39bc0bd80331dfa0a0c1ff40339e32002c22c8f151b1603242d18051000e3c3c0388033082a3c22019c0bb06dd002e00581191e2500c61819100801739bc78680071e1e019471a8d8b006600c40058047046d002e01880651c6a362c019800b1cde03640038f0f1e1a0d9c220805700e20f1443183cf1e263c5c4a58f191c723c540bd85631e861c4438c81b10f4e1e7c20283b90bda17c43108f9b018e030477e8df304ba393a018cd8b001639bc78684c71e2a3c4c01883c51c72218a018c0651c6a00cc0038f0f1e1a11040188f1101923fb4030400d83d6032400640318abe019a005c0651c6a39bc06c80071e1e3c342208031006e3c4401c8f0b110a002c78a844f0109011e3ce879f201e1bb404c912c807339bc01b8f111e260fa41344037800e3c3c018841d083237cc78580471f4a43a41d7814d02d63a6401b80c91b1500de0b980651c6a036478680071e1e00dc38890890e3a240c098827b09d23c540c3871708ba3c6414182891dfa097477b403782e611840328e3501b2001c7878f0d0882015c03885631e2a061c6c588630066018402580830dc500d6018844c801b1bb43dc83f0800f3c4c01880a1000e3c2c789807900623c446c58051019207ac3719111001a00dc786845306f21de41f38f17023239bc01a80bd12ea274c0b881851e2a3a6483a8f09087a3f5c1478287064e3c64301813309ce105a01ac0791e263c4401b8f0d08a624643bc83e71e2e046473785a3000e3c2c6c581eb0dd61fac85483d30192014401a81670bbd00d605b8031006a0a544668f0902f23bda01bcf13006e10ec789800d000e3c2c6c581eb0dc61c3c85480c900a200c42b18f150abe171c4ba8e9904f601b40b99094801b019471a80d9006d002e2b184c70e321e7c69640079e26019471a80071be60354786800b1e2200e4062814f1d32362c431877d0dc60464737800d118a3c52005cf1308960fa441040079e26017c1f680470062420487490e712d6001c68e85270015001e789805f07da0f141f48f1101aa3c346c580c9000e1fdc21d8f17008e00c4840845508ae329c78c886b238617b4311400b9e26017c1f6803121d2)) (q (ReplayFast.packedGroup 6 0x3e020807b1552003c0768ab51c662be46f4817280f701ec423807b150203ac0b88aef008228645618aa90a36003c076831301320c341608ab505a23ecc3b182a50e5245d48e340eb95522b0c00780ed157a42cc3ae878106820c8455a407b82e22bbc55480411432146c00780ed00f636fc55e407b82e22bbc0208a19001e03b4554851b00f62bd4345813a80f72aa40208a19001e03b40b88aef1586146c8d9815700f646b409280eb15420c4c1148e471aaa0c2c16081d320d903ae0208a1900fe2b32020c04102062af45408833191e2bd2020cab51552003c076883f207605c407586c30ce2040c55e83d9159a1984453838900821a2c5748af50a4e04fc082822f0a8e066c05e40eb81d62be2081c0eb15f205c41ec800f01da2aa4162868f15de4134540892f15aa17ec56f40eb9552003c076817115de057c0818ad4801f003c07581af02a22e1457c400f95be05c457780eb03d606bc561820904362ba4287868d15522ad4161814d05d6198445288a10cde12342998217001e1eac3b4810c84370c54296849516b238b409e8373137e091c597421781d606bc0f5860f0256085c3618af8842f05c43e38aee84132aa40b88aef03d606bc07586610cbe272c57486590d1a2b7c1048984835f05640d78de901d506be50c817115de146c0758ac309b639d45748adf0a6606bc8a5831f0682489c3c341af81d605c426d8e75203222d40d741eb81d6054457c81eb236a2ba20f5c17115de03ac0a88af9157a085c50c8adf0a660f64566868f155219840f5894f08ca208c4978a80842f2ad409486e11bd22b0a0f5c15115f210cc075caa901d607aa104c833150235d457a40eb845603aa0b9caa914322b5407a8adf02e22bbc72087c50eca2aa441f8ab481d703ac56186cb15be2b540b8894f113a0b9c4f985d5159a20241c5864907561a1c57940eb82e22bbc5548ad5113a253c56f82091432085c57486c302e6086c18f914b01d614c455e913d0fbe3c9210dc17115de2024087417395aa253c10b8ae902e22bbc554889d15be082450c821b02e61e0210dcaa902e22bbc1a0831f068a227456a86610d86452c0758531157a44f434787e1100a183c1258d9306362a82104c0f5041239043e287890e561d941a2834102ae423416a421782e22bbc4a78adf15aa14cc4e18acc842b3a4441f42098a363a2c1c5902a82e32aa40b881eb95f22ad402d801a8133247404c41e387321b3a0f0c01918c1077e28883ba81c3038441841c38af623e20e0cacb151506c60038ba48347062c1804199875a425a0cac58118650616327897283070f14469417d86b632fa0bdc51f042d00160ff8004821b19bc08641798d820fe20b8cadf0ce22aa40b88abd09c200645748ab5114e05ec092817d15aa14a40cc8b8f0a8605e427088a70a522e3c2988ab50cde0064574848d1ace0b0c330819f14321454346875b20861b548d583fb0bc62bcc2b98af501f638c20becab51552067c50c83b701ea3a420bdc01915d212345548171157a067c50c8515156a229c0bd8ad512c20edc3ad876320861ca42798d4108422b320bdc48d0ce213842948199171e1a4c298854309de1f3c81d8179907e03b47a78659035202f40db8337061d05c6270819f143200645748515156a05c456188a702520c84885877320762aa48ff8ad515be14a424682f30a622e3a0bac0f5091204a444184cd116505ce3de89f9159905c60ac816785ce21820accaf902a3006c55481d30945051e1c5894e82870fec4d1875a82770e2455a4133856e3d5a098c65d104d049e0e9801a823b2bc45fd41099bca309a00fc573003d03be3089130810718a433a8035010503ae18a907901de04f40798d610615038e8e891391699027e4ba8e190da102660508616808f46f432f40399b461a0c6d640198a821b1400c8d811b8235944918d148033248c2a086c50a46006404c81a302b2240428386510072170402340998a46150400c80e303561b1404c8551074a194441b40998032148c2a080e312461b1409f80990ca2193c2818901013e15bc4c487a1066e1afc41d825513c6251435091ea813f047400c40998032047438340678c56253a00cc1ab0a821b14291801901a6026488d8313210a1afc14b80d3035615043628523033e066403384570211026684e809e80cf141c281821d0ca21af415d82fb223500660d585410d8a148c00c8dcb11ce141c2818569024a0604328865909361af46bf83dd057e04f417d821f1a3e01f430784e109be048467d8127070a46ec2c885971d1a059c04c8066803306ac2a08523003245cc36f89190ca224040c480ea824f18ac6338b7102a22982075c6c505d20d0c075401988ae0064084c63501f706a40cc8c00803320ec22b86c50a4600e431782a30ca2194c48080191bc24884382802b082103ae2b784df129e17ac392401988ae00e432889010a8218bc151883b0d8a10448fb802b0032278c0cf870480330064015881f149d039618b81fc81b70e6453440d98bc60db206ad185221d033e0e3906904e1008641591730e6a0082064d17f0b35031e07a8e3e818b254c5b040c18c2a1f9a033ca1b00ce03aa047c129011d02ce435884e81332adc555868915ad017628f80b2809f2d7c0f28aa8809312448c5400793b2001c0248b6916ca0174022867d101e) (ReplayFast.packedGroup 6 0x2134330807100d6217c44e885910ca00c4271885513f20e2c23281bc8063000442c8a090d86036441e807100de27d40e48fb503ca21cc1148efa801300c40044057909245c443281d30f7e121c5c390290ae20e1459b40319412015c0188019173646dc15d403180ae01b40358019173600c465e405780ae01b4035873711261c8c8528d63119d017e8a9914a80af139c504800102ce01b4035829f10a2146c46b8d630eea1ca46a08155236e2562018c80b1ac5002643c80019412059c0cf803113b60024361800100da01c4346808b0a1e34bc09580910cc2017c457890b00ae243a048c68d00da01c445588df11ca185415f405f80121b0c000808b0a1e34bc095868d012222dc4c7861500be2242048c6610d86022c287868d00da01c438d87cf0fa640ec40288c723a21854445408b80da01c445f89211736266c2898d2f025632f438d87cf2076474444d40578c2a41fa018c009027a000409789a7062a01a433886c31b2617f4697889d092a0a5468b400980d2002461c8031229645cc0f6893c806300c400480010d8619c402b808b1c56024449985f902d102461da89be811700c4000800900ae022c35b818f187219c42a5852707020b9432d806f00da3a9c8238d9b1d2e3dd44fa89190b5a3a82045c009000200c402b86b705ca01bc0368ea71266022c30386a11a5e227408381ed0121022e036806f0b0616244fa89191d4216b481f8e9680af30e436186711456180c715818f0c4e2552018c0090b8e452c739818b067500263618001001200c402b816102c6062c3528d2f113a466c5c140578062000400486c30ce201b4038806f1d4628ac73b89550536005c02b9173039e34bc44e8091092a406202bc07100da01bc7518001006239dc0e68da91d362dac7578ebb13ea1b0c338806d00e2026c3418eb70b523af2018c00100121b0c036807100de38ac0188ea31b2205a2018d14b00020024361816102c613f43528d2f17062272004c6c30ce201c4035806f1bfa2efc5158009229638ac27e8d911c5e434a004c6c30ce201ac038806f1bfa28ac5df8e7712aa07346ac8e231b0e026c2408e1b056e378c2638e05101a2252000c07100d601bc00080090062015c0458dfd177e452c8b98e7322ca068c01480e90c0208ea045cc3900ae0024000808b126619c48a581a30f5d022e01880090c7245cc02bc03100120004036806b00de015c0c6818f177e379c31c8e2a80af002401880010fa219c45df814b1f3a13f4014865b0a9601ac038806f1bfa02ec22e84590b0a015c4fa4031800201ac038808b00de37f41128229177e00c409a80091719022e0048c8f238646e444e82f31349015e1e181f11be90026000806900da01ac0378009027a03cc02b8bbf1bce08941108bcb11e60404203900c80130c6c004889d0d8634bc6c940098a4e000418d84950ce21b0c67881fd166624cc90b85c71afd000618d806d00e201bc17186c3000200242938d9303fa098c69788f51d4622747758c3908ce3a947018e9f01da108c15d893a80130004171823d00da01c4497861d136a00244cc857d1976022c13089b3113217a423c8ed1105a35dc10e8eb91d3606cc74a408b936a00242be861d00da01bc10f8a3f1dd63fc42cc8e9f1d4a3a842f48081878e253a004c6c30ce201b4038806f08260dac75140018d860b8c044808b063608f404b800900020274034806d00e201bc04080b508263a8c130825d1d2a070c75481f71d3607e40ec8731055d02d6044808b0636149c09f9079016a098c2a3830b066e02f2040ce4704520b2c185833901010bd649a8d6311ad0b8e36182e285e701b4038806f13fe276c308863685c7058c6f042a3a216233a0b3c2a302ce282215fd1870e350ab638d87cb1a810a8e4f482a3055a28220dec38d03790aee72a8d62855b3bfc03482e709c6136c15688eb138a25e44d88991128e358c3b987bf13f22652156ceff09b6138c17386cb055a01a417386cb1dfe138c26d82a70faa1ddc6b1899105750ab615387cf0f9223a446d82ad11c90aee15387cf0f9224fc4a18939055b14cc82e868713e90a9e03680710e363f244d542a58a36146442c42a393d2282447a82a31a5e14644d242a38d8e0e7443c8de90a3601b403582a502aa0a8c39342a581ea26ea151c7bf207620fc168864b0952243a14fc95f0032258a06ec0dd22e10a5608388e2842f085c5cd428f99de0a360f28bf88513117c29e830a850f438c13c427d9f6e389c20e8fba844f00b430d8589044e09f2141c02f11c63802140c2cf036109f63038cb10c15061e4bd8645030d09ee34b904d0eca0b1416a8abf03ae2c520abc1571521061e167804480c7061c031426d87ee253a120c241129d09a6134881284d7071c149827084d311647b285e7200d06d634681b484af19ac3378ab084970c7c0b842479e3a0f94793404f809e2e7a0e4c1f7039235f491042418e2641941e84237929e11e42328f26846711e47934231862e0d7c12d8f98829310440a4422f9afa0a4c1af421d9aee3ae41e68eb68437000c0988ba0842f42cc61342099ece0f947ae41eb852e1e920d7ce4b1b6d05ce2458daa82e30b0c414883e82bf19cc8314151863607f209dd03b102245c43428678821b221c00741058a563782081c4dd16a903ae0ac8eff00f501060ac8de900f5)))) (q (q (q (ReplayFast.packedGroup 6 0x47443b087e90dd2253c30c92151b2618c2037c6750ce2198c037408b8362301c66d8b4d19fa07948e882070d1615cc3b0875b0fd2272426285b680df33ec5d28b4d02b2301c66d8cfd03ca4744103868b0ae61d843ad87e91392121c2628cc70b6648542ed8ce2808b45c406282d4802700f43638675045e002c1af80d30ce2194c328801322721a9415c90fb05223e640ce86190016011400d8cfb02b207946034045903e1bf40a440138d8e19c433186530d3e14342928527008a004c603801b03a608c433e880f0eba06c402cc4d70501004e3388eef01a6198c327865305722c5c40d82911f32004c0298b61018a09ea029c0030cf50116338850d0d3e006406986c70cea193c32980450572206c1488297238a3e6435f853102b2079467d8c291a3633ba022c5270a4a006436386710cea193c32980450baa37ec0e9823100b2014c8a1898080b3079467d85cd1302135c660810b19a90116338867500b2079467d801b03a63d2c33a8671008a33ea02cc67102b1014e08e8aab15c2286c56b80f5013900f60d5806f0cea19c4363822f001600f402c85310d7e0d7c0698069032e099c12a86a500061b1c29886bf0cea01a40cb891f08ae16844b3819d0ce201b40ed826500e23e5408c805280e319442f5859500e1014e7438f851f1a384c2638dbd0e4a014a037c6c7007a0d7c29886bf052e352a02cccfb11e204742998058807b1b1c33a822f00160d7c3388663007a01bc045809111e2026c55b8aab0166024c56b83b7033a286a049c6710122026c363835f0cea08bc01e866300de002c478848d01a6025c5518093143638444dc81291ffe1ac422a8125157e38c439d40b38ce22aac55b848d0d1a193c3ad89c90ae62bdc30c881a813719d433886c7045e002c048811d06be00f4331806f011607945b08b0f03ae026c5b08bdf013a0674062409d8aaa0b5204dc67101221b1c1af8675045e00f4587866300de002c478848d01a62f4404b8a45012601fc70889b91ffe1ac422a8125025238c439d8bb4812f1b1c90f81930c3243ec2f78b4481231b1c1af8675045e00f4331867100de022c005800f03ca02440a0900281231b1c1af8675045e00f4331867100de022c007828d0015022e338867519f6024404b808b15da1f1c572409797361f1c5c8409197ea1f1c5f6408b8cea19c467d8cef0f8e129459c406f845e022c0378cfb15ba2cc45c484a517c901be346800b00b219740378adb15362a9c556850f02760304564406f8d1a07942ec8b0717c62d5c0eb850f162e04c202ccbe9010a2b8201ec03d00b219d466a861d00161b1c331865300de175433c801b101e074c118875d01222d5c0f28aa681233c945d580851571022e6648be1010a2b6202cc03d0cea016489c850d20062fac571808519b9016601e87c717361b1c33a86630ca6187402c806f19dd01662ea801b03a608c4084403d833a19c433a86c719f6187403785eb22720ac411e80d300d2016403681db04b642fc2ca803d13a6373c7ff82d91ee63cec75982ed176900f61e2867500d21b1c3288bfd0b4200f44ba807187060ca4297403d9ef638447c18f9106fa00f4213836280df002c33a864f0b3201c42d080b30d6201ba038cfff206601be7cb85a91f0501b633886750c9e44e430e859f1bf617ac1cc852e80b31b1c33886750c9e194c6f882311d9a062406f8dfb0bd60164091406b8d8e2cac2c380bc80d3426c437405f86620c6436383e10452278c52b80890616063412a405794d21cbc0d840318c2e074c16780158582002604c8d74800300040048fd112550026407875d11ea24ac000812722e100060b389690012000446340098012059c03d40098012075c47a4009855601ac03782510e421e148664001800201c4004803100ae017c434886d1086219433085331f9212343e787d520761ddc6b1884d109221648b88fe703a60054439405f941200c4004816700be27544af87370e521e1c1a0831f22962d747ff405f82ce25a40188a0913d2145403680710e6e1c8c39490430f0e21dc278405780120004036807100d6015c475884311ca1224217405780ae00c4004805f136232f415387cb0e6d017e036806b1a82017c393891b20760eda02fc06d00e201ac156405780622274004800100da01c4434885f0d1a1c6c3e7903b00ad00c6018800900023932018ca090d8619c4004800100d201b4038806b1a5e00c429484d31b3e2704298805f0faa13c443488eb128e358c3ba872902a5017e697803114121b0c2948d9f0002059c036872b0eee0bd402f8d630545017e036806b02a62132018c06d00e200c439387232076410c02f8009000221a447589b101ea20fc48d4031800200c443c405f8e3613cc24689aa806326ec036806b1a8223d2004c009141200040b380191086235c02f8b9a80130024504800102ce01b4035803101221b0c04b809b126a0c4c04589591a8203d4145409b8062025c504805f8e6e1cac39487e50f0e0d0418f805e812f282400c8091006201b403580970ec61ca46a08cbd236e38240aa4097803220fc1db91b71979024600c892114121b0c01880090a3634bc04885251b3e23fa048c031121e1cdc07a87270f7e390448a403180122824000884d00321b0c189886d011600c4424408b93f60a946974031800200644368a090012) (ReplayFast.packedGroup 6 0x19dc44e80230cfe203c3ae80a712f6191414040238036175453485970045028e00d80b5003219dc00284e50c3a02a405185d5004502a636386750b0e2cac42d85e520ce2b1a051c61d000a21bc05181210d8e0ddc18b80a906660304359846b034e244a060c1a7131902a6060898a814f06ec7928b128147017433b801b03a619fc407875d00b3016400340538036074c351805d0d8e0e7405a801901821aec64380a7053a0a5c51c805280bb1b1c1888331135a030435d86bd190e13dc5f7405380a61a3c34581391db2028a002c0050035015643a85eb0cea12da002c6c702aa0e7400281d30baa0154003867f101e1d748b88a4280ab00142ea80b503a619fc407875d000e01742e44005800a0554011c0031832074c53483850d8e0e7405a857f130217346c48dd8800b006405a889d1aa202a444c81d3012202a444c857d02aa02d4363823d062e44e48738a6b0132174c002825b04c2008c624809a804715f4064891d093a1b1c1ce833500aa3afc27c80230c0238c202acf691c4e030c797827f00aa15f4064891d093a1d1444c86c7073a0cf407089d10c021ad47e18fc1089205dc2df813481c3389c07081111cc60f140a78cc4800b02a4535889902aa15f436385d31e5e0264064839d016a0594072800481531b1c0aa839d02c20c5c89c90e702c602a4198922102a63662054c1610d8e439c00d816303ba05541ce80b502ca420c797800506923e52002c317047a0cf47b4827514723fe40548dd5030600144a785a31fb1059618b86c701823e5435e84450a8e152448f81ca82c70c5c363816306d64404026416380ee0c5c363833104423b3406083b1034e0f520b0c1550d8e05841888331135a1cec27b89e30d7e41cc4224161803202d400d8d510d8e074c029c0530cee06c48a1902282ab006405a889d0c1e186400d80030b2618ca029c89d00a6044e32e863d0cc6199c3348b7504362eac0898b06816b006c2929139231e074c24a80b523ad04de3358136801b00342d385a51e3d054e8d183050db9052e5b081e51555052630e857d1ff608a410f8d4f118105068e88f51219904fe3468d5a804319c43619173004235fc60080d1238d04ee0ee801a826304c431d86452145044681391bb059900060008110826b00043aa412788863dda091c543036d046628a90a5208604a44b28748822f23b413540fd8d5203f425d40f386220e1c18340dd8d0e1a6414c4065937a3d8a024cae917e2012462582e70db603cc6724049823232dc5ca8bf105862ba408580dd09c233846668f6f01ea2a0c0248b3d00ca22c46728321133204bc61140658bb617fa024c001172a32dc5f88ce1199a045c361867102160f1430e8c9900ca26d423c8d6d071627e4672870d08621f043e287bd1d6a0eac3d187890eca1f7429c85371e3e0f6c02483b281bb2e545f886c30ce2359c06c85d519ca1cf4574866d03ca083459e81230d46037461181271506298c07a824b05e1049e08583c502ca338411b8c9881bb18744c987690ed61d743b8878301b9048e30e8de11b3e2a0c61180f5064205c208ccbf10d86042c1e284db01b22ba4672873d03ca333438683ab1e41045e5ca86c30ce214343698cb707ea136c5f88c4b1096036457485d519ca07941068b3d1bc23932085c10b19da08ac4a741138c260b14109410b8036074c5ca914317e101b601b806c8213194c8c98b4b0cea0cc436386350d7e34045a2405f8662017c12141019e4a3d2c5d640f38e7a021201cc0391b5503a61da840e81cb0cd430d82b3123a244c12a82c70c12193c4b740e39bf622ec2f54097828a30fc02640378bd616541f9402d8cc219d43388cfb0cc6193c3298651001e301c66d81e50586025c17480851afa071c14988ed006e23f40f99221058e1a7405b80bb0d7e00a40168a6f186233f44a0811322520b7c7558f350ae639e47b58769098a0bba04bc6711522301c161867519f6003c0f2866301ca0c7c19882df02e230c43b481ab1e061d7467b80e30a4a025a072c3170ce219d467d8c0719b6013467681ab19ee01b407281d319fa45c42b981b50eb503963388243152230c404bc6710a9a025c0e9806c812f3c943ad904319da133c66d406f81e62b82026c0130d8e006403780c1012e067402680e50486149407440f39436037c56b40e98ce206c43388cc7152219c407a80e919a645f410b40e98ce2336c06fc0f50bf639045da8f5f0f8901a655b8aab15ee286c2e18ad6809b004c09080690a8e1b1c35f85a117fa037c037819d0cea004c1ab804d018b21ec1f9894e809b1a7c0e58fa5050e09e44cf804d0fda0e542ca824080d319c406f85251dde1a7c03780c123aa06740098019012e19d403486c70ca6031408b81cb023604840d381971a8a07dc05e829d04421afc516853109ea13dc8d28a2502b21d644ab8e3d120a16ac1ca8871048e05640ff820881bf44e403740c58d8e0ac41598635017a152435f40c180de006c0e9867103621b1c89c83770a4a030452190a117b903063389143036101be037801b03a602d633881b10032450c58b8bcf19a21902059c80f0eba061a04ec691012325ec58b8f4b037501be33886c700de0564048861f0137024c35f40978ce2194444e8cf51511024e30c8e3109ea1a92048c6750ce233ec36381b1180e336c5a682c303ae)) (q (ReplayFast.packedGroup 6 0xc7c01d81d30ce219d467d866300d601a43ad804480d31d9c852853b00d101ae338802d009a194c0048e3b1c162a4417482b7178e031a034cabf20962ed2033c3fb000600b430c8c93009a19c429881df0f9e40ec02240238c321b1400c80fb0e72097c16b881f004500b60168063800a01f2016c003003219c433a8cfb19d633f42b98671000600640d8867519f632e460389c90eb600b45a691d115f100b633881b10d8a0414016405f875616ba026c671009a331a02ecbdd165a093460b405b83623d2c5ee40298a560542001c0290006013602686630cfa203c3ae801b03a61722026c6710361000e01480070006121c00d805b17cd000e44e802900be198c33e880f0f7a129c1c288ef000601f432786190036017453481d3009a290c6f284cb1765017e001807d0ce2198c32786530d1a122400d81b103a619f4407875d1e4a186402e915b1766002458b405d8eba1ef4253901d22e10136014800300fa1d1433a86711112042a01ec64f0ca600f2014c671005206c201ec74b0d661dba014c671198e19c433a8cfb113a3bbc331865319ee003c6038cdb0586121c01482eb007a33f434585730fc620043c6864d0fe21da43e18765209612a48e8831f1e06401418384cb042233b40778cac807b19c466d8c071416003c33a8cfb0ca62a1404282e9066238ec188805f009a04946768b4d1e363e8c8e840298ce2301c33a8cfb001e336c67b86631862037c5488029150a02140ce82e880531a3c24382c319fa47542854013806e003400286c706220cc4766909b033a069c009806b19f6070401489cf23fa1aec090811b0c3e279c73a830b2326475403481532272022a014c33100260c4402640138662426c18881a7033a06ac7668037001a1b1c01e8653232638ec5a58145017a00a42d08bfd046a004c090805d0e2609b202ec67500d900f6198909b06221b1c8fe86bb14c6018a01bc671099208ac00782e7006e00f44f98e391cae01742ca806680bb19c439e886f1352221a01ed173006e0034366845b22960d2c396805d13e600f477f405da2960d2c4f980371ce607d48428595021900f64a58066806f22d401b8e2b007a069c62e403d8d8e1114343403786961b6a006c00d034e19d436386290d760d2c1a3833110fe080c2c18b2b013e1f62019c68d138d00460d88c310fe62a42006c6c7001a19c46248e311c5645cc61c8331068e024c074400d8356004423c857d0c32001467d85ab0bd622642cc85d320ca312400680328023069c62481ab123a15f430c803d006e38ac8b98333002100f6718891d0c321b1c89c88bd239625d435c86bf0ca2244c2058409033a14bc1cc8328806f001467d8a851c621ce40d586190d8e00dc1ce846b049e1afc04d897506220d4c116800b072604740a58c07010a01ba01bce310e7218643638b4b12ea1afc740834f1476200c05840058356000e02e800501060acc00d893101ca000a002c0050035000e01e800303a600da015c62d0812288403040058106076c18b861d00e6017419a8333005600f489c86c7069600140b581a105ba275c2e08c4106d50016041831700ba18740679139000a01c42ea8003197e175c06d852e80e300f402e808303b60c5c30e80712202072a038c1d30106001401e8b031596026202ec0a30057020c0158317069a0172015c083062e187401582750036067471e403780b219fa015c19d000a19dc041803d0cea006c5a5907b0c3a01c402a81db10de04ec89c802b005e102429784d900e219d4041861d007a193c00d8005169641ec6248605123219dc6a280368057020c33a801b00e2165433b803d000a2d2c83d861d00aa076c437865100560ca404180050a5e44e2038c0830c3a00f43278675003600145a5907b1892181489c89251fd6067429784b31406090201ec6c7010644e418b823d000a19dc198909b00be000c05386530cea042401e91931c762ff42d0822517aa006c130819d024201c4713827d0f323752053c33101471b1c00285f4812f23bc5d44083812e0014363801b0106028c30c857d148e0a141da81c504723522051c0a3034a471400280831072000c00d81d30d8e029c089867a814f0c948a184d081470014041801b1476207c6a48839033a118c8e280ca813b1bf42ce849f09d5020e0ce801b013a025c36383310d7647f484d8311000a19dc0cc8e3b0e76409432c82cb0c32020c4d6852f12521d1440f83290bd5027604b86c70662014c8fe909b062200140d2854514c606b405e40978356025a04cc67900b3203c3ae867700b1025e04c809d0ca60cc471d801b0dfa060404b409d813a026600d8099000a28ec40f8d48813b027400d81d30d8e026430c921f113a194c00286771c762f5449b805501230f14085868d0121027600d80990c32193c00285d514d2032486f8a3e8133198c04c809d1725026600180050132006c07681d30e5e163204ec00516f9026632880050d8e143444e801b097e165c90f846280bb0d5c00940538d7a117435d4023830a1afa002c0190cee02d400284e50036028c198805d0c3a44e404c80a90046014a02ec01b03a602d400c889d014e01742ea809d0262001a053c0b50032006c0e9889d0c1e186400180b30cfd017605a80190cee001427280a30662006c37e80a901e6261c02e40a38146006c0e980b50032) (ReplayFast.packedGroup 6 0x16003800f00a2075c00a800501b60e640238f4b1c9a0112028c0670036074c23a805080db2d1c1558c5280d70aac5dc40698cb647a44f090db06262784114850080cf01040318619228a005202fc61b04e2035413b405d8cbe010a013c6d70085008626c8e8b129d007e244851709d90066270806b00be01b402e86b700423bfc013819f116a359c2de82b70c3e0e140338019008619c40d48759011a01a46f7888115262a5454d8a0d18ba214c246817b153a2a7c54c801f152d01b6035805f08a241ba02fc02100bd01ae8b985430a8a38ac013806700420064021806b0e7a01b41c2819f03520ad444b808d0eb237bc5498a95141a2a64594817a80db009c035873d1c56019c6b38eff004219c43648529033e162c2c8839f056e1a946c6831d05ee0be43bd81d0804f0084013805f8d92057c03380eb0e7a3bfc15b8758804f0064021806f1dfe00846b380271c56035c4a785bb02e6205424680670b7a1d6430f8b5d0baa1a3436480d91366095c31a80ad00da2a4c54a8a9f153a1984161805e80df009c415832b00ce1b24075875901b21cf2036c17300ce19c403680d10aca2e3c034806f0ffa08fc776406f80de0f243fe823f1de101be6c2823f1b4101b60b9806d1b0a09246ae406d97b60f2461b8ef0804f359c33888b500ba03142a180710f2e16ec0138e2b066e3202033cd670b2a019c03780c480cf359c2c98fef004244ac00c86a3025a2e3a010c02100da45cc2ac86c90c3a367c08184e10a8638ac77f81ed08f90086036806709c2006433886c908a200842ac80d90206187488d8d9f04be01cc074821e80e71144881863480431384364806d105619c441a832b1dfe03640818949004101b603684e100dd01c6364826880df1b2406c81030e1901b603384e11ace1654062406780ce034c03381eb09c23bfc15e406980321514091406789c201a413781c700cd01a627080690d3e1a8c138852b0b9e159445a80cd00da150c8b9846900b901b605e889716f101ae36480d880d3138436481050b9e00643388b8f0a8a150c38b86c900d20c4c53140699ace3bfc3fc80678eb2003a02ec97722e5007e269852900322e3c0218531003e17cc3f884850c9640ec87c8f4e80b70064021405785d22f1c0994041802a0016002804108f2006c02b8595072e19dc4a7807d00ba01a4035805b00cd01ae03e867708f2006c2ca858f0b2e253c416806680d319dc2ca83971a7e02bc033c2e90e49017603e804108f2006c02b8595072e163c2cb894f0e2620b402d84931a45016e80985c508a638c2020c01b00ae165433b894f09aa001402082e91f29015e00d81d30cee016c85c80ed00ad016e23c80050cee253c03e82e900b61d12020c5dd0081016e3158059958222e2026d1d1001d01261558b24808701240218ced00f62fc400d8b9503a63d2c2ee810a80870014676403b85d24622017c313008500b664d8b9a805715cc09b4015802a018a00ec313176e0bc200ac677000a00bc00e801505d2006c542800b03a600ac5529143012e28da015c02f0036074c0039143058a172c7f04015805a1ce430c891d003a0054002801b005604ec05083130a5e1a943568289014a434451c402d845200b2017c00300c618a46058e31043218642f2857e80470b24917401d80c60074011891d062a006c40f86fd0076149c09e90251af600ba01dc015003a008c33b801b03a6018c001803b10ea175444e817d012217aa01dc6190afa0c543a28899019234ac49b86fd21be07a4280862d1a39008e6478062803b00740018015004600b600d802b83a619dc00a889d007606c2011c063123a15f4293831b06ee04ec00d81db00ea274435582cd0e7238c42e38daf10ad007600a8063113a008c00e801b044e07bc0e9817d0056016433f867d14d2260431f83851d6100ae33b8c1717b223440d8401d80c6008c001801d183229a484883751a91007633f88190f12203c3b880050cee0074621805d00b5007633f88190f12203c3b8875d000a00ac003801d020100ae40787bd0752018c1c289b3000615f404e402380c6000c31780230e7208b411c40238176186c0154015802a008c362852b02a2018a015c223143d008e03180190006008c2be809d0035008e03180150c3205b200ac0070046005400d81d30075008e00c82e0802b008c00a80068047008c00d81d31e96001a011c0630c36000c2be80050d8a006c48e80190baa052401580e911ba07f42ad8550802b001403180f90036074c00a876510322ffc33b914702b1005679282d5059e005489140038ce2000c0d8401d967a308c5f8824d1895000e00e80030d8a006401681050036074c8a184bd0045011658b8130805b0074001802d009a006433a86630ca6207400d81d30076006c0e980092142450c2e68de5146d00ee8a18023962e190200ec671000600645e2802d0c3232e433a804d0d8a193c00e85eb0e8a22640648385147e074c86f8105008a24443b1401d805a19d45428619000619c400c8cb9009a1b1401189b311320e141ca8a3f07da0fac0c2856f001a14ac174801d110e2adc0bd8a1a8047000c00c83c5021600b430c86530046324c01d86b300ce002418486fd1ae1019e001802d0ce201346188619192619c40478a908077000c01686191926074c36280190e7238c410880670d7e))) (q (q (ReplayFast.packedGroup 6 0x8e0d8806900ce0b1416781d3003f011404d801f0afa183c0a889a10322008c01dcc010c0d00c603d8045013606c434a860f007600c403382c5025201cc04981e7192601bc02c82cf03a600fc4d94059810a14cc34a875b0ec6410c3f080f30836153a018c57d13c20c4c01883fb115203e43ad403b810a1234022857d013606c434a8059007627840a1803080b3026c307852d06361bdc64480768077019c042848d008a06c403980fb0362019c162808501360114307828105a2074c07689b31132200c02c8077041600ec06d80a280ef01bc04e82da807f020c0378399007d01d636384a101ea000c0ba805b00de17ec0424069806a0054097405f80be037c0748db680bf03846de404180ae0104052838880ab0e2402040539eee36dc0728f7e80a301fc15b80991a1a0962011c6950636324c0378085004603042968533008e01ec56883a7083e307a011c08d0636324c03780450446021480b8023008e121c0c888f304aa38c41fd80d10a661f6a011c2110636324c03781b1047a0134033808500a2008c2988533004e0494053875080a3023434a804507360c6c649806f010608f4026803f813a025c087402380de06c4330803f000e143c011403f80de007c11e804d00ce06c4162868f00f6198428c904d01da208c25d84d901cd00ee30e803b062622a201dc529011a05e403d807300ce016c09491f300b614a430e86510caa1aa424c84af03c227049118eb708022d8c03840358c320012017c57d00d2242430b4011803e026c02281b1002208441148067005e00d405a8073011e011a01ac00303621a6c0398035063e1af4298804723fe1d8c3f091e500dd00d6052878e805f026c02280110452019c10881b10d3e02ec017889910060152017c01f03a63e0409480728023011404d801f0d461a7c39c821f181618b40178011017622a425a8579022a469c2f5803b1fbe3fe401a403ba1aa00d626c80c4805f15f402f4011808a15f400f80030e7218bc316821f011a026c34d81dd0022019c034802f11c60ce406780bd0352035a008c09b03a6000c022821f07f606c400f850d0d461a6c34f82eb0022031c35e81ed10ba28e2008cf250eb6410c1758003006a14c435e831f002100d60ef84f10252014200fc50d0d3e03042968005006a007c0d8804500ce00ec39c821f0c5a0fec08a89b303a63c9404890008077007c04d80450446084434f800500ce02340d8852d00061a6c01d831f00a623ca01dc52d018214ec3b9903b0f7e3c940e9804713660e141d4401f8a5a011c295852d018201ec777803500de1a3400f40358a5603040378533010900960a38e1480471a341224005802a0c54649812f000a030c06086a500460344012807911e5009618a87a91e61008e06080c3062a035406986af02fd001600a809b0d1a008c77783151926227401d800500261a5c3b28035002a04bc1fd86570c1607dc03b80030cb2009416482c101460ba4695800b0bd602b41ae91da800b004c00a8315192604bc5e0842d00760fec011868d113a3bbc34b876500ea0c2418f8e310d6e095405f804100de001429a801b0116020c02381b100f620fc8b88d53007e03c40ea82a907f901d618a8c9300de0c540118eef1926227434688050fa6049478d808480770c546498023113a1a347778100806b005418a8c93025e39f43d48035007643f465f404d802a006a011c0150036005404d8041062a324c00a812f004606c4330806f027e40ec0264023862a38dc29680c3000e034c0118107019e03fa021c0530371005600a8c8f00e201ec18a861d192601d40d88045062a324c08440158362323c0388045062a030c060911b002a032c06686af0d561a9c845830b0612084411086590582195c05e80d301120fec8ac8c5702de398459b80ed0146074c16985730bed005606080c3062a035400a804300f219541bf8102821310043458c4d01e5040e30e8283120a2c742cf40d58186030406a41019fc603ca071c90501c503ee08c875a816f1b0c8a58b5d190e02dc0dc40f9a08603ce0378fc9010903be1cc847881d7001c05d84ba81c303847c940758a1e144c03a40e98796253a072c3c9129d03861e6894e81bf0f3c4a740db8756253a06bc4e70a5d010e282804281ab141c02140d38a12010a068c40b0085033e2068042819b152402140cb8a8e010a063c4f50085030e09e80428183149c02140bb8a4a010a05ac523008502be0ed80ae816719b482540b18d1a2612057c195113100d63148675006900ee2f28479013a026401d405780f614840394005800a015a056c005029500460028010815300140ab40a7800a1742052c00502b9028e0028cfa81430014551409f800a3c0a04ec0050b55026e0028a12813300145e34097800a29ba049c00522d102460028bbc811b0014505408b800a2812042c00519b5020e0028c5880fb0014593407b800a32b203ac005194501ce0028a9080e3001467e406f800a33da033c0051861018e0028ace80a3001453c4047800a331a022c00523a901060028c06803700145a64015994e010a003c49500850016020800519120052002c04100c6001448e800703c60052003c00700c60014033801501b60e64022880f0eba00c4003801b03a6019c022880f0eba3c9440b87e1002a011c0218c1d11aa309a022cacb0cf1) (ReplayFast.packedGroup 6 0x5a001c07300220064003800900860014026805301d6130425d800d00060e7c32c80ab015e31f200ac015006d000e026805300ca0014006818f0005002e01c800a80570484005402980a2002a00cc03d0015004608d800a800f0044002802f023e001c328805303220034097861902550046014802f00a6001403985d50032002c08d802b001e00a40eb8073005e00242608595000a00fc00982ab00be03bc008402b801e00bc004803f00762c045868b35000a2d0c2ab8031006603b42608b250056017c07780e71ecd00ae0028b43166a14cc246807300a62c04330800f005e3f9c5a4803500be165443a802b00da036c44640338a661a341618fb305a241343ad876320861f847e4855308360122018c00b005e046c075401581ce012a005c07100160054018802f00d215ec02180330d3203242cc82a1104a0172019c07520ce0052005c03100ae015423c803300ee01bc005407780ee003c65281e5179d01de073828f001d01c602b803080ab0154018406d80da003a00dc01b1649019603180b900e1006600c803680733d7401c80e500c901ae2ca8ef3040a07ec7b38f2700860a4a00fc01f00d5003600f800c800702dc001406d803e01b201cc039000501d606e800280cb019400140739096000a038c6cd000501be39e800280d31a1c00140678e1a000a031c01f1afd01865ae800280bf08ac001405d9f72000a02dcd6700050166715800280af138c001405589c2000a029c6c3000501463408002809b19c4001404b803e30f2023c01f14a5011600f8c528087178c0014041803e2ee201fc01f056d00f634180028077007c58c4037803e314201ac0d9000500ce001872d000600d40198f7f08b2116c8b94033806636dc0e9805f01ca049a01ac035006600541e08f7f00a6165402f4035800600cc0df81ef21061832019c00f035e002c00180dd00660a4c7a94033801e3b8c1028db6806320ac00140178006007c26d8009062618741f780fd002e076c1898c2c805f136c001402b801241941bd4029800600a426d86c301b100a65cf80030e7a136c5c5804f08661c34013c0db1e41008600f8003000a32f4361867118862e045ee800f02822cb4010831f0642452c35d8b5d182e14c41a8831323ca008c3ee81d3010d008e001861d053217bc4d7822104e1008600f800318860504596861d05860d0482c878303a61dac14c80b31981007e01b80028037039c5a14015800619cc2f186871b92227a004c0030012359a009ced5000500366bf804304e606e2004c0030866000c34f86a300263bfc1f7852d0a5200540068008802b1a7c32a8499092e12c4482859e8027175434d8529002600545cd80198006003c5a18bf901b2080410640158026005400180e71dfe0adc29484790d36003c06c873d12ad00560078b7b179e05045924013800614a423c8eff0d36314461e80031dfe039c06c800f17721cf482a8c528023000c77f8ef301ce30f2006c595064500267a48009000610cc23c4009800612e434d80c50012036438640098866000a002c019000700340ce80850006011c00281b10012027c2fd4003810a00340ce8011091a00242998005036219840018b7300e5004605d801122720032008c01b000a1a3c02b80030362198400887e720763f34050401183621984002805700121a3c00187e72076004403e8fcd00c5004602b89ef0f5a15346df80ed01d6017426c8385013a10d2006c0090a9a0014347800300f606c40538661058a219c3f3876d03a61efc0068047010a40a41c2814713660d64038802b0145003600680090a9a06c400280a700061a3c162904d01da198407580110a62136404e882280230034004854d0362001405380030d1e0bac330876d214a009c09280970659003600481b10006198405880848013021403d806f00b6144c0d88661000a1a3c001900b0012006c0d880051f9a003a004c06f0d8a0414037805b091a01ec289800503621984046800300e604a46df80ed014a13548f985290ca227042988032800b0014033807b00260024001800d009a00d4034831500e2016c00781b10a261a2c330899d03ae201481d82cf04a61f4c32582c108ed003600482b7003606c400780730cc2075c12c8051012a3482004c01301310016002806700e2002400a81b100ae1a2c00180548013002403880ed002a06c402b86610d16000c40287d30fc201ec006806f004203ac20080f2801b0c4c30e88a8801301c4001801503621a2c02040058012019c30d80050362198402b803d0d1a000c34b8765005d0026033891d0afa0022001c08d008a026c2be8003001a019c004c00913c2123c7fd82c9019e038a006c003013606c4307800d202e030405d807300ea011a006c2eb03620b1400682d10eba1e040418097068100360768045013615f4001801f03620234008800d013d007e068806080230044175800300b6026c0468695007e05e2006c19b032223cc60088bc8007000c00680448007000c3b187c30062011c0d8860f0046026c18d8045002a019c162903b009604942be8011005203b400f816f03360644870803a80533944023402380061d8c3e187290062011c244807b0d2a0294255842b0151000e01880470006026c02281b100461b1401480588047008c01880470006026c02281b100b301cc01789ed00cd)) (q (ReplayFast.packedGroup 4 0x198400d8c8f02b633ca00dc00f0016004c0f28d47002e002433682c3184e0c846ed40178002002c007861d0b460c6c08b801300be07946a38479000e00640738f268003014c00180090016003c30e85a30636045c009805f03ca351c88d80c108f2227416180070032328464682151e4e03dc07880010102019c79040138006003c003801900be2f745e78005028e2fe423c80e71f4e01ac6e8400183ca19b4244868d094e245c3dd87bd0aea15dc3b387dd11aa0002008c009001e002c00180070baa00340a6802101ea147c2d18013063e005c00882d0802f000c0a680210a3e192c4f283408027000c02980070052053401080f500260b4485982c1003a2eca009c003029a008407a851f0023407c2438be6801b000c0a6802101ea147c33681e5076e05c43b08763063e1fa43e180590c3e16c432384a88017003c2d18009000e175400c806f001a075c005866d03ca47443b0875b0e821fa43b3805f041e02cc18f8ecb00b2165430f8f1d01ca16d2005c0530012075c00380290032175401f85a3003e017c0098595103e0f74005400d961a168c0378005000e006400781e500be006c11940098012001c0218b9e801300240028b9a8013017c2d1800700321534027806f005a08ca003c02b00b5000e03980190012000c02980071bc2) (q (ReplayFast.packedGroup 3 0x2c0018029076e2a3400a8ca50182051c0738025074e36cc2988191191e0042006c0130006001c02180290012003c000831f001a14c402283211856005c3b187e10a9e039c6524017800e010c0308059005245c48e881d3168e185c18980530045000e001889c802b014c6f0401180a6018a006c0530d79002e0018cc08003002c006831b0002003c2d1800700be187400c8117008207946a3801504650036008800f000e17540008009001a011a008c041000300440008a430b46003c008800100de0794003801900be168c033802714f90006001805300160c6c009911b0182351c00b8cbd09120004004889d0586) (ReplayFast.packedGroup 1 0x2f8005000e010c0008cef001a001c0218001008a1d7c00080070086002400982c3001a003c02288b1168e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30377 : (runProg 6 (evenMask 217) (s30377,get4 s30377 0) p30377).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6479 := (m.poolC false [20, 43] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h56 h64 h68 h76 h80 h84 h90 h91 h102 h107 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s30377 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3835,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z977,(R (R Z4712 u56 56) u120 120),Z977,Z977⟩,⟨Z1879,(R Z5501 u91 91),Z1879,Z1879⟩,⟨Z2758,(R Z6978 u44 44),Z2758,Z2758⟩⟩,⟨⟨Z268,(R Z4124 u84 84),Z268,Z268⟩,⟨(R u7 Z1137 7),Z5032,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2081 u120 120),Z5703,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3106,(R Z7252 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R u76 Z477 76),(R Z4318 u91 91),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1485,(R (R (R Z5205 u56 56) u90 90) u120 120),Z1485,Z1485⟩,⟨Z2339,(R Z5963 u68 68),Z2339,Z2339⟩,⟨Z3386,Z7582,Z3386,Z3386⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4498,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u65 Z1704 65),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 (R u114 Z2542 114) 121),(R (R Z6796 u28 28) u68 68),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3615,(R (R Z7750 u28 28) u44 44),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3874,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1051,Z4929,Z1051,Z1051⟩,⟨Z1931,Z5562,Z1931,Z1931⟩,⟨Z2838,(R Z7023 u44 44),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4177 u56 56) u84 84) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2136,(R (R (R Z5735 u56 56) u102 102) u120 120),Z2136,Z2136⟩,⟨(R u126 Z3208 126),Z7336,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R Z4343 u91 91),(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨Z1554,(R Z5261 u102 102),Z1554,Z1554⟩,⟨(R u62 Z2368 62),Z6359,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3446,(R Z7614 u44 44),Z3446,Z3446⟩⟩,⟨⟨(R u80 Z798 80),(R Z4540 u102 102),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R Z1760 u102 102),(R (R (R Z5412 u56 56) u90 90) u120 120),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R (R u114 Z2612 114) u122 122),(R (R Z6825 u44 44) u68 68),(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,⟨Z3653,Z7785,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4056,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1079,(R Z4959 u91 91),Z1079,Z1079⟩,⟨(R u7 Z1990 7),Z5613,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2941 57),(R Z7130 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4228,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1235,(R Z5123 u84 84),Z1235,Z1235⟩,⟨(R Z2188 u122 122),(R (R Z5780 u56 56) u120 120),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7489,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z644,(R Z4386 u107 107),Z644,Z644⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5294,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2430 127),Z6577,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3512,(R Z7663 u44 44),Z3512,Z3512⟩⟩,⟨⟨(R u65 Z843 65),Z4582,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1816 u107 107),(R Z5450 u91 91),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2651,(R Z6849 u68 68),Z2651,Z2651⟩,⟨Z3712,(R Z7849 u44 44),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4084,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1108,Z5000,Z1108,Z1108⟩,⟨Z2030,(R Z5659 u102 102),Z2030,Z2030⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7165,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4272 u90 90) u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1364 u28 28),(R (R Z5163 u84 84) u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u76 Z2287 76),(R (R Z5820 u56 56) u120 120),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3341,(R Z7525 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z686,Z4442,Z686,Z686⟩,⟨Z1659,(R (R Z5325 u90 90) u91 91),Z1659,Z1659⟩,⟨(R u80 Z2489 80),(R Z6740 u68 68),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3568,(R Z7714 u44 44),Z3568,Z3568⟩⟩,⟨⟨Z917,Z4644,Z917,Z917⟩,⟨Z1847,(R (R Z5473 u91 91) u107 107),Z1847,Z1847⟩,⟨(R Z2691 u56 56),(R Z6907 u28 28),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3841,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z986,(R (R Z4723 u56 56) u120 120),Z986,Z986⟩,⟨Z1909,(R (R Z5529 u56 56) u120 120),Z1909,Z1909⟩,⟨(R Z2769 u125 125),(R Z6994 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z287,(R (R Z4146 u84 84) u102 102),Z287,Z287⟩,⟨(R u7 Z1145 7),Z5040,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2089 57),(R Z5712 u102 102),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3120 u122 122),Z7259,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4325 u91 91) u102 102),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1496 u125 125),(R Z5215 u91 91),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2346 u125 125),Z6051,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3413,(R Z7588 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z742 71),Z4506,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1717,(R (R Z5385 u90 90) u107 107),Z1717,Z1717⟩,⟨(R u121 Z2551 121),(R Z6807 u68 68),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3619,(R Z7754 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3878,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1058,(R (R Z4937 u90 90) u91 91),Z1058,Z1058⟩,⟨Z1939,Z5577,Z1939,Z1939⟩,⟨(R u127 Z2862 127),Z7045,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4182 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1184,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),Z1184,Z1184⟩,⟨(R Z2159 u44 44),(R (R (R Z5747 u56 56) u102 102) u120 120),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3244 127),Z7347,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨Z609,(R (R (R Z4358 u56 56) u91 91) u120 120),Z609,Z609⟩,⟨Z1565,(R Z5268 u107 107),Z1565,Z1565⟩,⟨(R u126 Z2386 126),(R Z6411 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3456,Z7625,Z3456,Z3456⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R Z4554 u107 107),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨Z1771,(R Z5421 u91 91),Z1771,Z1771⟩,⟨Z2623,(R Z6833 u68 68),Z2623,Z2623⟩,⟨Z3670,(R Z7813 u44 44),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4063 u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1088,(R (R Z4976 u56 56) u120 120),Z1088,Z1088⟩,⟨(R u7 Z1997 7),Z5628,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2946 57),Z7145,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4244 u56 56) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1279 121),(R (R (R Z5139 u84 84) u102 102) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2209,(R Z5791 u107 107),Z2209,Z2209⟩,⟨(R u126 Z3302 126),Z7495,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z650,Z4402,Z650,Z650⟩,⟨Z1637,(R (R Z5307 u56 56) u120 120),Z1637,Z1637⟩,⟨(R u127 Z2443 127),(R Z6659 u44 44),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3522,(R Z7674 u44 44),Z3522,Z3522⟩⟩,⟨⟨(R u65 Z851 65),(R Z4596 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1822,(R (R Z5456 u91 91) u102 102),Z1822,Z1822⟩,⟨Z2660,(R (R Z6865 u44 44) u68 68),Z2660,Z2660⟩,Z3719⟩⟩,⟨⟨⟨Z194,Z4091,Z194,Z194⟩,⟨Z1116,(R Z5005 u102 102),Z1116,Z1116⟩,⟨Z2045,(R Z5676 u107 107),Z2045,Z2045⟩,⟨(R u57 Z3022 57),Z7182,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4279 u90 90) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z5169 u56 56) u84 84) u120 120),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2310,(R (R Z5832 u56 56) u120 120),Z2310,Z2310⟩,⟨Z3355,Z7533,Z3355,Z3355⟩⟩,⟨⟨(R u80 Z692 80),(R (R Z4459 u56 56) u120 120),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u1 Z1674 1),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u80 Z2498 80),(R (R Z6744 u44 44) u68 68),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3574,(R Z7728 u44 44),Z3574,Z3574⟩⟩,⟨⟨Z938,(R (R Z4663 u56 56) u120 120),Z938,Z938⟩,⟨Z1855,(R (R Z5479 u91 91) u107 107),Z1855,Z1855⟩,⟨(R u114 Z2706 114),(R Z6922 u28 28),(R u114 Z2706 114),(R u114 Z2706 114)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3860,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,(R (R Z4910 u84 84) u102 102),Z1023,Z1023⟩,⟨(R Z1920 u102 102),(R Z5538 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u62 Z2780 62),(R Z6998 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4151 u84 84),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u71 Z1158 71),(R (R Z5054 u56 56) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2099 57),(R (R (R (R Z5722 u56 56) u102 102) u107 107) u120 120),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u62 Z3181 62),Z7308,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4332 u91 91),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u126 Z1530 126),Z5231,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 Z2354 62),Z6083,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3424,(R Z7592 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z4516 u102 102),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨(R Z1735 u50 50),(R Z5392 u90 90),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u114 Z2598 114),(R Z6812 u68 68),(R u114 Z2598 114),(R u114 Z2598 114)⟩,⟨Z3633,(R Z7760 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3915 u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1067,(R Z4942 u90 90),Z1067,Z1067⟩,⟨Z1948,(R (R Z5584 u56 56) u120 120),Z1948,Z1948⟩,⟨(R u127 Z2868 127),Z7089,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z327 71),Z4208,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1210,(R (R Z5097 u84 84) u91 91),Z1210,Z1210⟩,⟨Z2167,(R Z5759 u107 107),Z2167,Z2167⟩,⟨(R u127 Z3254 127),(R Z7357 u28 28),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z621,(R Z4364 u91 91),Z621,Z621⟩,⟨(R u127 Z1583 127),(R Z5280 u107 107),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2401,(R Z6479 u44 44),Z2401,Z2401⟩,⟨Z3491,Z7637,Z3491,Z3491⟩⟩,⟨⟨Z811,Z4559,Z811,Z811⟩,⟨Z1779,(R Z5427 u91 91),Z1779,Z1779⟩,⟨Z2635,(R (R Z6840 u28 28) u68 68),Z2635,Z2635⟩,⟨Z3689,Z7826,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4071,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1097 u30 30),Z4987,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2013 71),(R (R Z5635 u56 56) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2956 121),Z7155,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4256 u90 90) u91 91),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5150 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2279,(R Z5798 u107 107),Z2279,Z2279⟩,⟨Z3319,Z7506,Z3319,Z3319⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),Z4414,(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨Z1643,(R (R Z5315 u90 90) u91 91),Z1643,Z1643⟩,⟨(R (R (R Z2477 u16 16) u44 44) u64 64),(R Z6695 u44 44),(R (R (R Z2477 u16 16) u44 44) u64 64),(R (R (R Z2477 u16 16) u44 44) u64 64)⟩,⟨Z3531,(R Z7691 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z859,(R (R (R Z4612 u56 56) u107 107) u120 120),Z859,Z859⟩,⟨Z1830,(R (R Z5462 u91 91) u102 102),Z1830,Z1830⟩,⟨Z2664,(R (R Z6874 u44 44) u68 68),Z2664,Z2664⟩,Z3738⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4102,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1124,Z5013,Z1124,Z1124⟩,⟨(R Z2054 u56 56),Z5683,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7220,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z450,(R Z4300 u90 90),Z450,Z450⟩,⟨(R Z1469 u30 30),(R Z5176 u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2319,Z5845,Z2319,Z2319⟩,⟨Z3373,(R Z7548 u44 44),Z3373,Z3373⟩⟩,⟨⟨Z705,Z4474,Z705,Z705⟩,⟨(R u65 Z1689 65),(R Z5361 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2507,(R (R Z6760 u44 44) u68 68),Z2507,Z2507⟩,⟨Z3591,(R (R Z7737 u28 28) u44 44),Z3591,Z3591⟩⟩,⟨⟨(R Z966 u84 84),Z4667,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1865,(R (R (R Z5485 u56 56) u91 91) u120 120),Z1865,Z1865⟩,⟨Z2735,Z6959,Z2735,Z2735⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3864,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1044,(R (R (R Z4918 u56 56) u84 84) u120 120),Z1044,Z1044⟩,⟨Z1925,(R Z5552 u107 107),Z1925,Z1925⟩,⟨(R u126 (R u114 Z2803 114) 126),(R Z7012 u44 44),(R u126 (R u114 Z2803 114) 126),(R u126 (R u114 Z2803 114) 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4162 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1167 71),(R Z5063 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2119 121),(R (R (R Z5729 u56 56) u102 102) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3201 126),(R Z7322 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R Z4338 u91 91),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R u126 Z1542 126),(R (R Z5244 u56 56) u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 Z2362 62),(R Z6195 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3430,(R Z7596 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R Z4526 u102 102),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨(R u114 Z1752 114),(R Z5399 u90 90),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R (R u114 Z2607 114) u122 122),(R Z6818 u68 68),(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,⟨Z3644,(R Z7768 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3966,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1074,(R Z4954 u91 91),Z1074,Z1074⟩,⟨(R u7 Z1981 7),(R Z5601 u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2936 57),Z7101,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4216,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5106 u84 84) u107 107),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2183 u122 122),Z5766,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u127 (R Z3258 u125 125) 127),Z7383,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨Z631,Z4375,Z631,Z631⟩,⟨(R u127 Z1595 127),Z5287,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2408,(R Z6547 u28 28),Z2408,Z2408⟩,⟨Z3500,(R Z7647 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u1 Z823 1),Z4576,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1791,(R (R (R Z5440 u56 56) u91 91) u120 120),Z1791,Z1791⟩,⟨Z2642,(R (R (R Z6844 u28 28) u44 44) u68 68),Z2642,Z2642⟩,⟨Z3696,(R Z7843 u44 44),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4079 u102 102),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1102 u30 30),Z4994,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2021 71),(R (R Z5650 u56 56) u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2963 121),Z7160,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4266 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1358,(R (R Z5157 u84 84) u107 107),Z1358,Z1358⟩,⟨(R u76 Z2283 76),(R (R (R Z5811 u56 56) u107 107) u120 120),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3326,Z7515,Z3326,Z3326⟩⟩,⟨⟨(R u80 Z679 80),Z4431,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1650,(R (R Z5319 u90 90) u91 91),Z1650,Z1650⟩,⟨Z2482,(R Z6722 u68 68),Z2482,Z2482⟩,⟨Z3547,(R Z7695 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R Z887 u50 50),Z4636,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R Z1839 u44 44),(R Z5468 u91 91),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2675,(R Z6891 u28 28),Z2675,Z2675⟩,Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4111 u56 56) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1128,Z5019,Z1128,Z1128⟩,⟨(R (R Z2077 u102 102) u120 120),(R (R Z5690 u56 56) u120 120),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z7248 u28 28),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4306 u90 90),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1475,(R (R (R Z5190 u56 56) u84 84) u120 120),Z1475,Z1475⟩,⟨Z2330,(R (R Z5863 u56 56) u120 120),Z2330,Z2330⟩,⟨Z3380,Z7572,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z722 7),Z4483,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1698 65),(R (R Z5369 u90 90) u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2530 u50 50),(R (R Z6775 u44 44) u68 68),(R Z2530 u50 50),(R Z2530 u50 50)⟩,⟨Z3608,(R (R Z7744 u28 28) u44 44),Z3608,Z3608⟩⟩,⟨⟨Z971,Z4701,Z971,Z971⟩,⟨(R Z1870 u68 68),(R (R (R Z5491 u56 56) u91 91) u120 120),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2748,Z6973,Z2748,Z2748⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3837,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z980,Z4716,Z980,Z980⟩,⟨Z1893,(R (R (R Z5503 u56 56) u91 91) u120 120),Z1893,Z1893⟩,⟨Z2761,(R Z6982 u28 28),Z2761,Z2761⟩⟩,⟨⟨Z269,(R (R Z4126 u84 84) u90 90),Z269,Z269⟩,⟨(R u7 Z1139 7),(R (R Z5033 u56 56) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2082 u102 102) u120 120),(R (R Z5705 u56 56) u120 120),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨Z3117,(R (R Z7253 u28 28) u44 44),Z3117,Z3117⟩⟩,⟨⟨(R u76 Z479 76),(R Z4321 u91 91),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1487,(R Z5210 u91 91),Z1487,Z1487⟩,⟨(R Z2342 u125 125),(R Z5977 u68 68),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3388,Z7583,Z3388,Z3388⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z4502 u56 56) u120 120),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1706,(R Z5380 u90 90),Z1706,Z1706⟩,⟨(R u121 Z2544 121),(R Z6799 u68 68),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3616,(R Z7751 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3875,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1053,Z4930,Z1053,Z1053⟩,⟨Z1935,(R (R Z5563 u56 56) u120 120),Z1935,Z1935⟩,⟨(R (R Z2846 u56 56) u63 63),Z7024,(R (R Z2846 u56 56) u63 63),(R (R Z2846 u56 56) u63 63)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4178 u56 56) u84 84) u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1175 71),(R Z5071 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2143,(R Z5736 u102 102),Z2143,Z2143⟩,⟨(R u126 Z3209 126),Z7337,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R Z4344 u91 91),(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨Z1558,(R Z5264 u102 102),Z1558,Z1558⟩,⟨(R u126 Z2377 126),Z6377,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3451,(R Z7619 u44 44),Z3451,Z3451⟩⟩,⟨⟨(R u80 Z799 80),(R (R (R Z4542 u56 56) u102 102) u120 120),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1765,(R Z5413 u90 90),Z1765,Z1765⟩,⟨Z2613,(R (R Z6829 u28 28) u68 68),Z2613,Z2613⟩,⟨Z3656,(R Z7787 u44 44),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4059 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1082,(R (R (R Z4963 u56 56) u91 91) u120 120),Z1082,Z1082⟩,⟨(R u7 Z1992 7),(R (R Z5614 u56 56) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2943 57),(R Z7131 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4236,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1239 57),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2200,(R (R Z5783 u56 56) u120 120),Z2200,Z2200⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7490,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z646,(R Z4387 u107 107),Z646,Z646⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R Z5295 u56 56) u120 120),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u127 Z2435 127),Z6579,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3517,Z7667,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z845 65),Z4583,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1817 u107 107),(R (R (R Z5451 u56 56) u91 91) u120 120),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2652,(R Z6850 u68 68),Z2652,Z2652⟩,⟨Z3713,(R Z7851 u44 44),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z164,(R Z4086 u107 107),Z164,Z164⟩,⟨Z1112,(R Z5002 u102 102),Z1112,Z1112⟩,⟨Z2035,(R (R (R Z5660 u56 56) u102 102) u120 120),Z2035,Z2035⟩,⟨Z3018,(R Z7168 u44 44),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z422 65),(R Z4274 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1365 u28 28),(R Z5165 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u76 Z2288 76),Z5821,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3351,(R Z7526 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z687,Z4443,Z687,Z687⟩,⟨(R u1 Z1663 1),(R Z5335 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u80 Z2493 80),(R Z6741 u68 68),(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3569,Z7716,Z3569,Z3569⟩⟩,⟨⟨Z922,Z4654,Z922,Z922⟩,⟨Z1849,(R (R Z5474 u91 91) u107 107),Z1849,Z1849⟩,⟨(R u114 Z2694 114),Z6911,(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3854,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z989,(R (R Z4724 u56 56) u120 120),Z989,Z989⟩,⟨Z1911,(R (R Z5533 u102 102) u107 107),Z1911,Z1911⟩,⟨(R Z2770 u125 125),(R Z6995 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z290,(R (R Z4147 u84 84) u102 102),Z290,Z290⟩,⟨(R u7 Z1146 7),Z5047,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2091 57),(R Z5713 u102 102),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7274 u44 44),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z493,(R (R Z4327 u91 91) u102 102),Z493,Z493⟩,⟨(R Z1497 u125 125),(R Z5218 u91 91),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2347 u125 125),Z6053,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3415,(R Z7589 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z745 71),Z4507,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1723,(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),Z1723,Z1723⟩,⟨(R u114 Z2589 114),(R (R Z6808 u28 28) u68 68),(R u114 Z2589 114),(R u114 Z2589 114)⟩,⟨Z3620,(R (R Z7755 u28 28) u44 44),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3879,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1060,(R Z4939 u90 90),Z1060,Z1060⟩,⟨Z1943,(R (R Z5578 u56 56) u120 120),Z1943,Z1943⟩,⟨Z2863,Z7047,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z324 71),(R Z4191 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1193,(R (R Z5086 u84 84) u90 90),Z1193,Z1193⟩,⟨Z2161,(R Z5748 u102 102),Z2161,Z2161⟩,⟨(R u127 Z3245 127),(R Z7353 u28 28),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z611,(R (R (R Z4359 u56 56) u91 91) u120 120),Z611,Z611⟩,⟨Z1574,Z5273,Z1574,Z1574⟩,⟨(R u126 Z2390 126),(R Z6435 u44 44),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3458,Z7626,Z3458,Z3458⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R Z4555 u107 107),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨Z1773,(R (R Z5422 u91 91) u107 107),Z1773,Z1773⟩,⟨Z2629,(R (R Z6835 u44 44) u68 68),Z2629,Z2629⟩,⟨Z3672,(R Z7819 u44 44),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4064 u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1089,(R Z4980 u102 102),Z1089,Z1089⟩,⟨(R u71 Z2007 71),(R (R Z5629 u56 56) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2947 57),Z7147,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4248,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1280 121),(R (R Z5141 u84 84) u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2210 u44 44),(R Z5792 u107 107),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 Z3303 126),(R Z7497 u44 44),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z651,Z4408,Z651,Z651⟩,⟨(R u80 Z1638 80),Z5308,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2449 u107 107),(R Z6675 u44 44),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3524,Z7675,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z853 65),(R Z4602 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1824,(R (R Z5457 u91 91) u102 102),Z1824,Z1824⟩,⟨Z2661,(R Z6869 u68 68),Z2661,Z2661⟩,Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4092,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1118,(R Z5008 u102 102),Z1118,Z1118⟩,⟨Z2048,(R (R (R Z5677 u56 56) u107 107) u120 120),Z2048,Z2048⟩,⟨(R u57 Z3032 57),Z7203,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z436,(R Z4283 u90 90),Z436,Z436⟩,⟨Z1447,(R Z5170 u84 84),Z1447,Z1447⟩,⟨Z2313,Z5833,Z2313,Z2313⟩,⟨Z3357,Z7540,Z3357,Z3357⟩⟩,⟨⟨(R u80 Z693 80),(R (R Z4460 u56 56) u120 120),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u1 Z1675 1),(R (R Z5352 u90 90) u102 102),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u80 Z2499 80),(R (R Z6754 u28 28) u68 68),(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3575,(R Z7734 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z940,(R (R Z4664 u56 56) u120 120),Z940,Z940⟩,⟨Z1856,(R Z5481 u91 91),Z1856,Z1856⟩,⟨(R (R Z2717 u84 84) u120 120),Z6926,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1032,(R Z4911 u84 84),Z1032,Z1032⟩,⟨(R Z1921 u102 102),(R (R (R Z5539 u56 56) u102 102) u120 120),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u62 Z2781 62),(R Z6999 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4154 u84 84) u107 107),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u71 Z1161 71),(R (R Z5057 u84 84) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2100 57),(R (R Z5723 u102 102) u107 107),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u62 Z3182 62),Z7309,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R Z4334 u91 91) u107 107),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R u126 Z1535 126),(R (R Z5232 u56 56) u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 Z2356 62),(R Z6087 u44 44),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3425,(R (R Z7593 u28 28) u44 44),Z3425,Z3425⟩⟩,⟨⟨(R u80 Z787 80),(R Z4522 u102 102),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1740,(R Z5393 u90 90),Z1740,Z1740⟩,⟨(R u114 Z2599 114),(R Z6813 u68 68),(R u114 Z2599 114),(R u114 Z2599 114)⟩,⟨Z3635,(R Z7761 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3927,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1070,(R Z4945 u90 90),Z1070,Z1070⟩,⟨Z1949,Z5594,Z1949,Z1949⟩,⟨(R u127 Z2869 127),Z7090,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4210 u102 102),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1222,(R (R Z5098 u84 84) u91 91),Z1222,Z1222⟩,⟨Z2173,Z5761,Z2173,Z2173⟩,⟨(R u127 Z3255 127),(R Z7359 u28 28),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z625,Z4370,Z625,Z625⟩,⟨(R u127 Z1588 127),(R Z5281 u107 107),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2402,(R Z6495 u28 28),Z2402,Z2402⟩,⟨Z3493,(R Z7639 u44 44),Z3493,Z3493⟩⟩,⟨⟨(R u1 Z814 1),Z4560,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1782,(R (R (R Z5428 u56 56) u91 91) u120 120),Z1782,Z1782⟩,⟨Z2637,(R (R Z6841 u28 28) u68 68),Z2637,Z2637⟩,⟨Z3690,(R Z7827 u44 44),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4074,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1098 u30 30),(R (R Z4988 u56 56) u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2016 71),(R (R Z5644 u56 56) u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2957 121),Z7156,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4258 u90 90),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R Z1312 u28 28),(R Z5153 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2280,(R Z5800 u107 107),Z2280,Z2280⟩,⟨Z3321,(R Z7508 u44 44),Z3321,Z3321⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),Z4416,(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨(R u80 Z1644 80),(R (R (R Z5316 u90 90) u91 91) u102 102),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z6717 u68 68),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3534,(R Z7692 u28 28),Z3534,Z3534⟩⟩,⟨⟨Z864,(R Z4614 u107 107),Z864,Z864⟩,⟨Z1831,(R (R Z5464 u91 91) u107 107),Z1831,Z1831⟩,⟨Z2665,(R (R Z6878 u44 44) u68 68),Z2665,Z2665⟩,Z3739⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4107,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1125,Z5014,Z1125,Z1125⟩,⟨(R Z2055 u56 56),(R (R Z5684 u56 56) u120 120),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z3046 121),Z7221,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z457,(R (R (R Z4302 u56 56) u90 90) u120 120),Z457,Z457⟩,⟨(R Z1470 u30 30),(R (R (R Z5184 u56 56) u84 84) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2320,(R (R Z5847 u56 56) u120 120),Z2320,Z2320⟩,⟨Z3375,(R Z7557 u44 44),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z716 7),Z4476,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1692 65),(R (R Z5363 u90 90) u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2518 57),(R Z6770 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3593,(R Z7738 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R (R Z4698 u56 56) u120 120),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R Z1866 u68 68),(R Z5486 u91 91),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2740,(R Z6961 u28 28),Z2740,Z2740⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3866,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1046,(R Z4919 u84 84),Z1046,Z1046⟩,⟨Z1927,(R Z5555 u107 107),Z1927,Z1927⟩,⟨(R u126 Z2807 126),Z7016,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4163 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1169 71),(R (R Z5064 u84 84) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2126 121),(R Z5730 u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3202 126),Z7326,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R Z4339 u91 91),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨(R u126 Z1546 126),(R (R Z5255 u56 56) u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 Z2364 62),(R Z6219 u44 44),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3441,Z7599,Z3441,Z3441⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R Z4527 u102 102),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨Z1753,(R (R (R Z5400 u56 56) u90 90) u120 120),Z1753,Z1753⟩,⟨(R (R u114 Z2608 114) u122 122),(R Z6820 u68 68),(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,⟨Z3645,Z7770,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4050 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1075,(R (R Z4955 u91 91) u102 102),Z1075,Z1075⟩,⟨(R u7 Z1984 7),(R Z5604 u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2938 57),Z7102,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4220 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1232 u120 120),(R Z5111 u84 84),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2185 u122 122),Z5769,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z7384 u44 44),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨Z632,(R Z4379 u102 102),Z632,Z632⟩,⟨(R Z1600 u91 91),Z5288,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2412,(R Z6551 u28 28),Z2412,Z2412⟩,⟨Z3501,(R Z7649 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4579 u56 56) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1813 u107 107),(R (R Z5445 u91 91) u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2645,(R (R Z6845 u28 28) u68 68),Z2645,Z2645⟩,⟨Z3707,(R Z7844 u44 44),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4080 u102 102),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1103,Z4995,Z1103,Z1103⟩,⟨(R u71 Z2022 71),(R Z5653 u102 102),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7162,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4267 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1361,(R (R Z5158 u84 84) u107 107),Z1361,Z1361⟩,⟨(R u76 Z2284 76),(R (R (R Z5814 u56 56) u107 107) u120 120),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3333,(R Z7518 u44 44),Z3333,Z3333⟩⟩,⟨⟨(R u80 Z680 80),(R Z4434 u107 107),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u80 Z1651 80),(R (R Z5320 u90 90) u91 91),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u80 Z2484 80),(R Z6725 u68 68),(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3563,Z7699,Z3563,Z3563⟩⟩,⟨⟨(R u114 Z897 114),(R (R Z4639 u56 56) u120 120),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R Z1840 u44 44),(R Z5469 u91 91),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2676,Z6895,Z2676,Z2676⟩,Z3758⟩⟩,⟨⟨⟨Z247,(R (R Z4112 u56 56) u120 120),Z247,Z247⟩,⟨Z1129,(R Z5025 u107 107),Z1129,Z1129⟩,⟨(R Z2078 u102 102),(R (R Z5699 u56 56) u120 120),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7249 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4308 u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1476,(R (R Z5193 u90 90) u91 91),Z1476,Z1476⟩,⟨Z2332,(R (R Z5866 u56 56) u120 120),Z2332,Z2332⟩,⟨Z3382,(R Z7574 u44 44),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z723 7),Z4486,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1700 65),(R (R (R (R Z5370 u56 56) u90 90) u102 102) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u114 Z2535 114) 121),(R Z6793 u68 68),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3609,(R Z7745 u28 28),Z3609,Z3609⟩⟩,⟨⟨Z973,Z4702,Z973,Z973⟩,⟨Z1871,(R Z5492 u91 91),Z1871,Z1871⟩,⟨Z2749,Z6974,Z2749,Z2749⟩,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3839,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z982,(R (R Z4721 u56 56) u120 120),Z982,Z982⟩,⟨Z1894,(R Z5504 u91 91),Z1894,Z1894⟩,⟨(R Z2766 u125 125),Z6986,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z270,(R (R Z4132 u84 84) u91 91),Z270,Z270⟩,⟨(R u7 Z1141 7),Z5038,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2083,(R Z5709 u102 102),Z2083,Z2083⟩,⟨(R Z3118 u122 122),(R Z7254 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4322 u91 91),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1490,(R (R Z5211 u91 91) u102 102),Z1490,Z1490⟩,⟨(R Z2344 u125 125),(R (R Z5991 u28 28) u68 68),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3390,(R Z7584 u44 44),Z3390,Z3390⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z4504 u56 56) u120 120),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1712,(R (R Z5382 u90 90) u107 107),Z1712,Z1712⟩,⟨(R u121 Z2548 121),(R (R Z6802 u44 44) u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3617,(R Z7752 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3876,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1054,Z4933,Z1054,Z1054⟩,⟨Z1936,Z5568,Z1936,Z1936⟩,⟨(R (R Z2849 u56 56) u63 63),Z7026,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1182,(R (R Z5074 u84 84) u90 90),Z1182,Z1182⟩,⟨Z2154,(R (R (R Z5744 u56 56) u102 102) u120 120),Z2154,Z2154⟩,⟨(R u126 (R (R Z3210 u122 122) u125 125) 126),Z7338,(R u126 (R (R Z3210 u122 122) u125 125) 126),(R u126 (R (R Z3210 u122 122) u125 125) 126)⟩⟩,⟨⟨Z599,(R Z4350 u91 91),Z599,Z599⟩,⟨Z1559,(R (R (R Z5265 u56 56) u102 102) u120 120),Z1559,Z1559⟩,⟨(R u126 Z2380 126),Z6379,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3452,Z7620,Z3452,Z3452⟩⟩,⟨⟨(R u80 Z800 80),(R (R (R Z4543 u56 56) u102 102) u120 120),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1766,(R (R (R Z5415 u56 56) u90 90) u120 120),Z1766,Z1766⟩,⟨Z2619,(R Z6830 u68 68),Z2619,Z2619⟩,⟨Z3661,(R Z7799 u44 44),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4060 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1083,(R Z4964 u91 91),Z1083,Z1083⟩,⟨(R u7 Z1993 7),(R (R (R Z5622 u56 56) u107 107) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2944 57),(R Z7132 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4240,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1242 57),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2204,Z5784,Z2204,Z2204⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7491 u28 28),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z647,Z4390,Z647,Z647⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5296,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2437 127),(R Z6587 u44 44),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3519,(R Z7669 u44 44),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z847 65),(R Z4591 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1818,(R Z5452 u91 91),Z1818,Z1818⟩,⟨Z2656,(R (R Z6852 u44 44) u68 68),Z2656,Z2656⟩,Z3715⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4087 u107 107),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1114,(R (R Z5003 u102 102) u107 107),Z1114,Z1114⟩,⟨Z2041,(R (R Z5669 u56 56) u120 120),Z2041,Z2041⟩,⟨(R u57 Z3020 57),Z7170,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4275 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1366 u28 28),(R Z5167 u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2289 u107 107),(R (R Z5829 u56 56) u120 120),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3352,(R (R Z7527 u28 28) u44 44),Z3352,Z3352⟩⟩,⟨⟨(R u80 Z689 80),Z4450,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u1 Z1666 1),(R (R (R Z5337 u56 56) u90 90) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u80 Z2495 80),(R Z6742 u68 68),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3570,(R Z7719 u44 44),Z3570,Z3570⟩⟩,⟨⟨Z926,Z4660,Z926,Z926⟩,⟨Z1850,(R (R Z5476 u91 91) u107 107),Z1850,Z1850⟩,⟨(R u114 Z2695 114),Z6918,(R u114 Z2695 114),(R u114 Z2695 114)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3858,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z992 u28 28),(R Z4904 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1914,(R Z5534 u102 102),Z1914,Z1914⟩,⟨(R Z2771 u125 125),(R Z6996 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z294,(R (R Z4148 u84 84) u102 102),Z294,Z294⟩,⟨(R u7 Z1148 7),(R (R Z5048 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2095 57),(R (R (R Z5714 u56 56) u102 102) u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7278,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z512,(R Z4330 u91 91),Z512,Z512⟩,⟨(R Z1498 u125 125),(R (R (R Z5219 u56 56) u91 91) u120 120),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2348,Z6059,Z2348,Z2348⟩,⟨Z3417,(R Z7590 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u71 Z746 71),(R Z4514 u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1725,(R (R Z5388 u90 90) u107 107),Z1725,Z1725⟩,⟨(R u114 Z2592 114),(R Z6809 u68 68),(R u114 Z2592 114),(R u114 Z2592 114)⟩,⟨Z3627,(R Z7757 u28 28),Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3881,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1062,(R Z4940 u90 90),Z1062,Z1062⟩,⟨Z1945,(R (R Z5581 u56 56) u120 120),Z1945,Z1945⟩,⟨(R u127 Z2865 127),Z7062,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4192 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1203,(R (R (R Z5093 u84 84) u91 91) u107 107),Z1203,Z1203⟩,⟨(R Z2162 u44 44),(R (R (R Z5750 u56 56) u102 102) u120 120),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3246 127),(R Z7355 u28 28),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z615,(R (R (R Z4360 u56 56) u91 91) u120 120),Z615,Z615⟩,⟨(R Z1577 u63 63),(R (R Z5274 u56 56) u120 120),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u126 Z2393 126),Z6469,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3465,(R Z7627 u44 44),Z3465,Z3465⟩⟩,⟨⟨(R u80 Z804 80),(R Z4556 u107 107),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1776,(R Z5423 u91 91),Z1776,Z1776⟩,⟨Z2632,(R Z6837 u68 68),Z2632,Z2632⟩,⟨Z3675,(R Z7823 u44 44),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4067,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1092,Z4983,Z1092,Z1092⟩,⟨(R u71 Z2010 71),Z5630,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2948 57),Z7153,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4254 u90 90) u91 91),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R (R (R Z5145 u56 56) u84 84) u102 102) u120 120),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R Z2212 u44 44),(R (R (R Z5793 u56 56) u107 107) u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3306 126),Z7499,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z652,(R (R Z4410 u56 56) u120 120),Z652,Z652⟩,⟨(R u80 Z1640 80),(R (R Z5310 u56 56) u120 120),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2454,Z6683,Z2454,Z2454⟩,⟨Z3528,Z7677,Z3528,Z3528⟩⟩,⟨⟨(R u65 Z854 65),(R Z4608 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1825,(R (R Z5460 u91 91) u102 102),Z1825,Z1825⟩,⟨Z2662,(R (R Z6870 u44 44) u68 68),Z2662,Z2662⟩,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4095,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1121,(R (R (R Z5009 u56 56) u102 102) u120 120),Z1121,Z1121⟩,⟨Z2052,(R Z5678 u107 107),Z2052,Z2052⟩,⟨(R u57 Z3033 57),Z7209,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z440,(R Z4286 u90 90),Z440,Z440⟩,⟨Z1461,(R Z5173 u84 84),Z1461,Z1461⟩,⟨Z2316,(R (R Z5835 u56 56) u120 120),Z2316,Z2316⟩,⟨Z3359,(R Z7542 u44 44),Z3359,Z3359⟩⟩,⟨⟨Z696,Z4462,Z696,Z696⟩,⟨(R u1 Z1678 1),(R Z5356 u90 90),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u80 Z2500 80),(R Z6755 u68 68),(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3579,(R Z7735 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z943,Z4665,Z943,Z943⟩,⟨Z1858,(R Z5483 u91 91),Z1858,Z1858⟩,⟨Z2719,Z6950,Z2719,Z2719⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3862,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1038,(R Z4914 u84 84),Z1038,Z1038⟩,⟨(R Z1922 u102 102),Z5547,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u62 Z2792 62),Z7003,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4155 u84 84) u107 107),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u71 Z1163 71),(R (R Z5058 u84 84) u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2115 121),(R Z5725 u102 102),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 Z3191 62),Z7314,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R (R Z4335 u91 91) u107 107),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R u126 Z1536 126),Z5233,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u62 Z2358 62),(R Z6131 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3427,(R Z7594 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u80 Z788 80),(R Z4523 u102 102),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u114 Z1741 114),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R u114 Z2602 114),(R (R Z6814 u44 44) u68 68),(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3641,(R (R Z7764 u28 28) u44 44),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3939 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1072,(R (R (R Z4949 u56 56) u90 90) u120 120),Z1072,Z1072⟩,⟨Z1950,(R (R Z5595 u56 56) u120 120),Z1950,Z1950⟩,⟨(R Z2874 u120 120),(R Z7097 u28 28),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4212 u102 102),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1229 u84 84),(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2177,Z5764,Z2177,Z2177⟩,⟨(R u127 Z3256 127),Z7364,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z628,Z4371,Z628,Z628⟩,⟨(R u127 Z1589 127),(R (R (R Z5282 u56 56) u107 107) u120 120),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2405,(R Z6543 u28 28),Z2405,Z2405⟩,⟨Z3495,(R Z7643 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u1 Z817 1),Z4564,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1787,(R Z5429 u91 91),Z1787,Z1787⟩,⟨Z2638,(R (R Z6842 u28 28) u68 68),Z2638,Z2638⟩,⟨Z3691,(R Z7828 u44 44),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4075,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1100 u30 30),(R Z4991 u102 102),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u71 Z2018 71),(R (R Z5647 u56 56) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2961 121),Z7158,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4262 u90 90),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5154 u56 56) u84 84) u120 120),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u76 Z2281 76),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3323,(R Z7512 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R Z677 u30 30),Z4422,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u80 Z1646 80),(R (R Z5317 u90 90) u91 91),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),(R Z6719 u68 68),(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,⟨Z3545,(R (R Z7693 u28 28) u44 44),Z3545,Z3545⟩⟩,⟨⟨Z869,Z4623,Z869,Z869⟩,⟨Z1834,(R Z5465 u91 91),Z1834,Z1834⟩,⟨Z2666,(R (R Z6879 u44 44) u68 68),Z2666,Z2666⟩,Z3741⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4108,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1126,Z5017,Z1126,Z1126⟩,⟨Z2061,Z5685,Z2061,Z2061⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7232,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z459,(R (R (R Z4303 u56 56) u90 90) u120 120),Z459,Z459⟩,⟨(R Z1472 u30 30),(R (R (R Z5187 u56 56) u84 84) u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2323,Z5848,Z2323,Z2323⟩,⟨Z3376,(R Z7562 u44 44),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z719 7),(R Z4478 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1694 65),(R (R Z5365 u90 90) u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2521 57),(R Z6772 u68 68),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3595,(R Z7741 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R (R Z4699 u56 56) u120 120),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R Z1868 u68 68),(R Z5489 u91 91),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2741,Z6965,Z2741,Z2741⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1047,(R Z4922 u91 91),Z1047,Z1047⟩,⟨Z1928,(R (R (R Z5556 u56 56) u107 107) u120 120),Z1928,Z1928⟩,⟨(R u126 (R u114 Z2816 114) 126),(R Z7018 u44 44),(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4170 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1171 71),(R Z5068 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2128 121),(R Z5733 u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3203 126),(R Z7333 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R Z4340 u91 91),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R Z1547 u90 90),Z5256,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u62 Z2365 62),Z6245,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3443,(R Z7608 u44 44),Z3443,Z3443⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R Z4528 u102 102),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨(R u114 Z1754 114),(R Z5401 u90 90),(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨(R (R u114 Z2610 114) u122 122),(R Z6822 u68 68),(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,⟨Z3647,Z7776,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4051 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1076,(R Z4956 u91 91),Z1076,Z1076⟩,⟨(R u7 Z1986 7),(R (R (R Z5605 u56 56) u102 102) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2939 57),Z7112,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4224,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5112 u56 56) u84 84) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2186 u122 122),(R (R Z5771 u56 56) u120 120),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u127 (R Z3260 u125 125) 127),Z7386,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨Z635,Z4382,Z635,Z635⟩,⟨Z1606,(R (R Z5289 u56 56) u120 120),Z1606,Z1606⟩,⟨Z2423,(R (R Z6555 u28 28) u44 44),Z2423,Z2423⟩,⟨Z3503,Z7654,Z3503,Z3503⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4580 u56 56) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1814,(R Z5446 u91 91),Z1814,Z1814⟩,⟨Z2646,(R (R Z6846 u28 28) u68 68),Z2646,Z2646⟩,⟨Z3708,(R Z7845 u44 44),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4082,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1105,Z4998,Z1105,Z1105⟩,⟨(R u71 Z2023 71),(R Z5655 u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7163 u44 44),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4268 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1362 u28 28),(R (R Z5160 u84 84) u107 107),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2285,Z5818,Z2285,Z2285⟩,⟨Z3337,Z7520,Z3337,Z3337⟩⟩,⟨⟨(R u80 Z681 80),Z4438,(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R u80 Z1652 80),(R (R Z5323 u90 90) u91 91),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2485,(R (R Z6727 u44 44) u68 68),Z2485,Z2485⟩,⟨Z3564,(R Z7708 u44 44),Z3564,Z3564⟩⟩,⟨⟨(R u114 Z909 114),(R (R Z4640 u56 56) u120 120),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1845,(R (R (R Z5470 u56 56) u91 91) u120 120),Z1845,Z1845⟩,⟨Z2686,(R Z6897 u44 44),Z2686,Z2686⟩,Z3759⟩⟩,⟨⟨⟨Z265,Z4114,Z265,Z265⟩,⟨(R u7 Z1132 7),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2079 u102 102) u120 120),Z5700,(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7250 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4314 u91 91),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1481,(R (R Z5197 u90 90) u102 102),Z1481,Z1481⟩,⟨Z2334,(R (R Z5869 u56 56) u120 120),Z2334,Z2334⟩,⟨Z3384,(R Z7578 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z725 7),Z4488,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1701 65),(R (R Z5371 u90 90) u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 (R u114 Z2538 114) 121),(R Z6794 u68 68),(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,⟨Z3613,(R Z7748 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z974,Z4704,Z974,Z974⟩,⟨Z1873,(R Z5499 u91 91),Z1873,Z1873⟩,⟨Z2751,Z6976,Z2751,Z2751⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3840,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z983,(R (R Z4722 u56 56) u120 120),Z983,Z983⟩,⟨Z1908,(R (R (R Z5506 u56 56) u91 91) u120 120),Z1908,Z1908⟩,⟨(R Z2767 u125 125),(R Z6988 u44 44),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z271,(R Z4142 u84 84),Z271,Z271⟩,⟨(R u7 Z1143 7),(R (R Z5039 u56 56) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2086 57),(R Z5710 u102 102),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3119 u122 122),(R Z7255 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z484,(R Z4323 u91 91),Z484,Z484⟩,⟨(R Z1495 u125 125),(R (R Z5213 u91 91) u107 107),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2345 u125 125),(R Z6001 u68 68),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3412,Z7586,Z3412,Z3412⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4505,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1713,(R (R Z5383 u90 90) u107 107),Z1713,Z1713⟩,⟨(R u121 Z2550 121),(R Z6804 u68 68),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3618,(R Z7753 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3877,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1056,(R (R Z4934 u56 56) u120 120),Z1056,Z1056⟩,⟨Z1937,(R (R Z5569 u56 56) u120 120),Z1937,Z1937⟩,⟨(R (R Z2850 u56 56) u63 63),(R Z7032 u44 44),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1183,(R (R (R Z5079 u84 84) u90 90) u107 107),Z1183,Z1183⟩,⟨(R Z2157 u44 44),(R Z5745 u102 102),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u127 Z3243 127),Z7342,(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨Z602,(R Z4356 u91 91),Z602,Z602⟩,⟨Z1564,(R Z5266 u102 102),Z1564,Z1564⟩,⟨(R u126 Z2384 126),(R Z6387 u44 44),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3454,(R Z7623 u44 44),Z3454,Z3454⟩⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R (R (R Z4544 u56 56) u102 102) u120 120),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨Z1768,(R (R Z5420 u91 91) u102 102),Z1768,Z1768⟩,⟨Z2620,(R Z6832 u68 68),Z2620,Z2620⟩,⟨Z3663,(R Z7808 u44 44),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4062 u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1086,Z4975,Z1086,Z1086⟩,⟨(R u7 Z1995 7),Z5625,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2945 57),Z7139,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4243 u56 56) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1248 57),(R (R Z5138 u84 84) u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2207,(R (R Z5786 u56 56) u120 120),Z2207,Z2207⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7494,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z649,Z4391,Z649,Z649⟩,⟨(R u80 Z1635 80),(R (R Z5304 u56 56) u120 120),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u127 Z2441 127),(R Z6639 u44 44),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3521,Z7673,Z3521,Z3521⟩⟩,⟨⟨(R u65 Z849 65),(R Z4594 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1819,(R (R Z5454 u91 91) u102 102),Z1819,Z1819⟩,⟨Z2657,(R (R Z6859 u44 44) u68 68),Z2657,Z2657⟩,Z3716⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4088 u107 107),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1115,(R Z5004 u102 102),Z1115,Z1115⟩,⟨Z2043,Z5670,Z2043,Z2043⟩,⟨(R u57 Z3021 57),(R Z7178 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4278 u90 90) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u76 Z1439 76),(R Z5168 u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2295,Z5830,Z2295,Z2295⟩,⟨Z3353,(R Z7529 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u80 Z691 80),(R (R Z4458 u56 56) u120 120),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u1 Z1672 1),(R (R Z5341 u90 90) u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2497,(R Z6743 u68 68),Z2497,Z2497⟩,⟨Z3572,(R Z7723 u44 44),Z3572,Z3572⟩⟩,⟨⟨Z935,(R (R Z4662 u56 56) u120 120),Z935,Z935⟩,⟨Z1852,(R (R (R (R Z5478 u56 56) u91 91) u107 107) u120 120),Z1852,Z1852⟩,⟨Z2700,Z6920,Z2700,Z2700⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3859,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z994 u28 28),(R (R Z4906 u84 84) u91 91),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R Z1919 u102 102),(R Z5535 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2772,(R (R Z6997 u28 28) u44 44),Z2772,Z2772⟩⟩,⟨⟨(R Z295 u102 102),(R Z4150 u84 84),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u7 Z1149 7),(R (R Z5051 u56 56) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2097 57),(R Z5715 u102 102),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7283 u44 44),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4331 u91 91),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1499 u125 125),(R Z5220 u91 91),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u62 Z2351 62),(R Z6063 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3422,(R Z7591 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z751 71),(R Z4515 u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1730,(R Z5390 u90 90),Z1730,Z1730⟩,⟨(R u114 Z2596 114),(R Z6811 u68 68),(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3632,(R (R Z7759 u28 28) u44 44),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3903 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1064,(R (R Z4941 u90 90) u102 102),Z1064,Z1064⟩,⟨Z1946,Z5582,Z1946,Z1946⟩,⟨(R u127 Z2866 127),Z7088,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4195 u91 91),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1205 u56 56),(R (R Z5095 u84 84) u91 91),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2164,(R (R (R Z5758 u56 56) u107 107) u120 120),Z2164,Z2164⟩,⟨(R u127 Z3247 127),(R Z7356 u28 28),(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨Z620,(R Z4362 u91 91),Z620,Z620⟩,⟨(R Z1579 u63 63),Z5275,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2396 u102 102),Z6471,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3489,(R Z7628 u44 44),Z3489,Z3489⟩⟩,⟨⟨(R u80 Z808 80),Z4558,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1777,(R Z5424 u91 91),Z1777,Z1777⟩,⟨Z2634,(R (R Z6839 u28 28) u68 68),Z2634,Z2634⟩,⟨Z3677,Z7825,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z88,Z4070,Z88,Z88⟩,⟨Z1095,Z4984,Z1095,Z1095⟩,⟨(R u71 Z2012 71),Z5634,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2955 121),(R Z7154 u44 44),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4255 u90 90) u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5146 u84 84) u102 102),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2213 u44 44),(R Z5794 u107 107),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3317,Z7503,Z3317,Z3317⟩⟩,⟨⟨Z657,(R (R Z4412 u56 56) u120 120),Z657,Z657⟩,⟨(R u80 Z1642 80),(R (R Z5313 u90 90) u91 91),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z6691 u44 44),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3530,(R Z7690 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4610 u56 56) u107 107) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1828,(R (R (R (R Z5461 u56 56) u91 91) u102 102) u120 120),Z1828,Z1828⟩,⟨Z2663,(R Z6873 u68 68),Z2663,Z2663⟩,Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4096,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1123,(R Z5010 u102 102),Z1123,Z1123⟩,⟨(R Z2053 u56 56),Z5680,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3034 57),(R Z7217 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z446,(R Z4294 u90 90),Z446,Z446⟩,⟨Z1464,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1464,Z1464⟩,⟨Z2318,(R (R Z5844 u56 56) u120 120),Z2318,Z2318⟩,⟨Z3372,Z7546,Z3372,Z3372⟩⟩,⟨⟨Z703,Z4464,Z703,Z703⟩,⟨Z1680,(R (R (R Z5360 u56 56) u90 90) u120 120),Z1680,Z1680⟩,⟨Z2501,(R Z6758 u68 68),Z2501,Z2501⟩,⟨Z3589,(R Z7736 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R (R Z964 u84 84) u91 91),Z4666,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1861,(R Z5484 u91 91),Z1861,Z1861⟩,⟨Z2725,(R Z6955 u44 44),Z2725,Z2725⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3863,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1041,(R Z4917 u84 84),Z1041,Z1041⟩,⟨Z1923,(R (R Z5548 u56 56) u120 120),Z1923,Z1923⟩,⟨(R (R Z2795 u50 50) u56 56),Z7010,(R (R Z2795 u50 50) u56 56),(R (R Z2795 u50 50) u56 56)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4158 u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1165 71),(R (R Z5062 u84 84) u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2117 121),(R Z5728 u102 102),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7320,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R (R Z4336 u91 91) u107 107),(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨(R u126 Z1541 126),Z5243,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 Z2360 62),(R Z6155 u44 44),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3428,(R Z7595 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R Z4524 u102 102),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨(R u114 Z1746 114),(R Z5395 u90 90),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u114 Z2605 114),(R Z6816 u68 68),(R u114 Z2605 114),(R u114 Z2605 114)⟩,⟨Z3642,(R Z7766 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3963 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1073,(R Z4952 u91 91),Z1073,Z1073⟩,⟨Z1977,(R Z5600 u102 102),Z1977,Z1977⟩,⟨(R u57 Z2935 57),Z7100,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4215,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5100 u84 84) u91 91),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2180,(R (R Z5765 u56 56) u120 120),Z2180,Z2180⟩,⟨(R u127 Z3257 127),Z7377,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z629,Z4374,Z629,Z629⟩,⟨(R u127 Z1594 127),(R Z5283 u107 107),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2406,(R Z6545 u28 28),Z2406,Z2406⟩,⟨Z3498,(R Z7646 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u1 Z821 1),Z4570,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1788,(R Z5433 u91 91),Z1788,Z1788⟩,⟨Z2639,(R (R Z6843 u28 28) u68 68),Z2639,Z2639⟩,⟨Z3694,(R Z7838 u44 44),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4076,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1101 u30 30),Z4992,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2019 71),Z5648,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2962 121),(R Z7159 u44 44),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4263 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1355,(R Z5155 u84 84),Z1355,Z1355⟩,⟨Z2282,(R Z5809 u107 107),Z2282,Z2282⟩,⟨Z3324,Z7513,Z3324,Z3324⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),Z4430,(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨(R u80 Z1649 80),(R (R (R Z5318 u90 90) u91 91) u107 107),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R (R (R Z2480 u16 16) u44 44) u64 64),(R Z6720 u68 68),(R (R (R Z2480 u16 16) u44 44) u64 64),(R (R (R Z2480 u16 16) u44 44) u64 64)⟩,⟨Z3546,(R Z7694 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z875,Z4630,Z875,Z875⟩,⟨Z1837,(R Z5466 u91 91),Z1837,Z1837⟩,⟨Z2674,(R (R Z6880 u44 44) u68 68),Z2674,Z2674⟩,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4110 u56 56) u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1127,(R (R Z5018 u56 56) u120 120),Z1127,Z1127⟩,⟨Z2074,Z5689,Z2074,Z2074⟩,⟨Z3071,Z7242,Z3071,Z3071⟩⟩,⟨⟨Z460,(R (R (R Z4304 u56 56) u90 90) u120 120),Z460,Z460⟩,⟨Z1474,(R Z5188 u84 84),Z1474,Z1474⟩,⟨Z2325,(R (R Z5850 u56 56) u120 120),Z2325,Z2325⟩,⟨Z3378,(R Z7568 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z720 7),Z4482,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1695 65),(R (R Z5366 u90 90) u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2522 57),(R Z6773 u68 68),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3596,(R Z7743 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R Z969 u91 91),(R (R Z4700 u56 56) u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1869 u68 68),(R Z5490 u91 91),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2744,(R Z6972 u28 28),Z2744,Z2744⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3873,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1049,(R Z4926 u102 102),Z1049,Z1049⟩,⟨Z1930,Z5559,Z1930,Z1930⟩,⟨Z2825,Z7022,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z317 7),(R Z4176 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),(R Z5069 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2131 u107 107),(R Z5734 u102 102),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u126 Z3207 126),Z7335,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4342 u91 91),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1553,(R Z5260 u102 102),Z1553,Z1553⟩,⟨(R u62 Z2367 62),(R Z6279 u44 44),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3445,Z7613,Z3445,Z3445⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R Z4538 u102 102),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R u114 Z1758 114),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R (R u114 Z2611 114) u122 122),(R Z6823 u68 68),(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,⟨Z3651,Z7782,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4052 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1077,(R Z4958 u91 91),Z1077,Z1077⟩,⟨(R u7 Z1987 7),(R Z5606 u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2940 57),(R Z7118 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z334,Z4227,Z334,Z334⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5113 u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2187 u122 122),Z5772,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7393 u44 44),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨Z641,Z4383,Z641,Z641⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5293,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2429,(R Z6559 u28 28),Z2429,Z2429⟩,⟨Z3505,Z7661,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z840 65),Z4581,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1815 u107 107),(R Z5447 u91 91),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2647,(R (R Z6847 u28 28) u68 68),Z2647,Z2647⟩,⟨Z3710,Z7848,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4083,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1107,(R (R Z4999 u56 56) u120 120),Z1107,Z1107⟩,⟨Z2024,(R Z5656 u102 102),Z2024,Z2024⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7164,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4271 u90 90) u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1363 u28 28),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u76 Z2286 76),Z5819,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3339,(R Z7524 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u80 Z682 80),Z4439,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1654,(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),Z1654,Z1654⟩,⟨(R u80 Z2487 80),(R (R Z6738 u28 28) u68 68),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3566,Z7712,Z3566,Z3566⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4642,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1846,(R Z5471 u91 91),Z1846,Z1846⟩,⟨(R (R Z2689 u50 50) u56 56),Z6905,(R (R Z2689 u50 50) u56 56),(R (R Z2689 u50 50) u56 56)⟩,Z3760⟩⟩,⟨⟨⟨Z267,Z4116,Z267,Z267⟩,⟨(R u7 Z1135 7),(R Z5027 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2080 u102 102) u120 120),(R (R Z5702 u56 56) u120 120),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z7251 u28 28),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z473,(R Z4315 u91 91),Z473,Z473⟩,⟨Z1484,(R Z5204 u90 90),Z1484,Z1484⟩,⟨Z2336,(R Z5955 u68 68),Z2336,Z2336⟩,⟨Z3385,Z7581,Z3385,Z3385⟩⟩,⟨⟨(R Z728 u16 16),Z4494,(R Z728 u16 16),(R Z728 u16 16)⟩,⟨(R u65 Z1703 65),(R Z5375 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u114 Z2541 114) 121),(R Z6795 u68 68),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3614,(R Z7749 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z976,(R (R Z4711 u56 56) u120 120),Z976,Z976⟩,⟨Z1876,(R (R (R Z5500 u56 56) u91 91) u120 120),Z1876,Z1876⟩,⟨Z2755,Z6977,Z2755,Z2755⟩,Z3833⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30377 ok30377)
