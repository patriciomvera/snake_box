import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s22651 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116553870049320) (lf 57349) (lf 57349)) (node (lf 29140078338053) (lf 123158724870216) (lf 29140078338053) (lf 29140078338053)) (node (lf 1513262256791076880) (lf 1071961172301643838) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 3318163)) (node (node (lf 106507) (lf 1035951066443415592) (lf 106507) (lf 106507)) (node (lf 8781505959783715651750) (lf 139653412798566) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 52233044189267) (lf 3473719)) (node (node (lf 10403094675) (lf 1144037459110920236) (lf 10403094675) (lf 10403094675)) (node (lf 17114341567) (lf 1144037459111002208) (lf 17114341567) (lf 17114341567)) (lf 57731139018789) (lf 3391851)) (node (node (lf 88521223397525) (lf 900819987743703094) (lf 88521223397525) (lf 88521223397525)) (node (lf 1035941177416278150) (lf 828753600967917590) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 974931) (lf 864776894657396764))) (node (node (node (lf 1204359) (lf 136347495333928) (lf 1204359) (lf 1204359)) (node (lf 127005875364007) (lf 1117002666804428872) (lf 127005875364007) (lf 127005875364007)) (lf 5839151171) (lf 3326221)) (node (node (lf 79174300680324) (lf 864791188308672556) (lf 79174300680324) (lf 79174300680324)) (node (lf 3557187603) (lf 8486511196778003169364) (lf 3557187603) (lf 3557187603)) (lf 6510321755) (lf 3260743)) (node (node (lf 14295408787) (lf 105559827677236) (lf 14295408787) (lf 14295408787)) (node (lf 1441187619047604256) (lf 6125057697579801018376) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 131407143526567) (lf 3187075)) (node (node (lf 6375596055) (lf 954863183674900534) (lf 6375596055) (lf 6375596055)) (node (lf 4899512329) (lf 1071944679627227168) (lf 4899512329) (lf 4899512329)) (lf 958565) (lf 900805692213329948))) (node (node (node (lf 4630618117) (lf 13422362664) (lf 4630618117) (lf 4630618117)) (node (lf 10920940892388331929636) (lf 14227783764) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 102762974726246480931749908) (lf 3326231)) (node (node (lf 1433759) (lf 1035937872303685676) (lf 1433759) (lf 1433759)) (node (lf 11437512784544503480342) (lf 1117012562409111638) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 140202833862875) (lf 3359063)) (node (node (lf 10805764233) (lf 17046683700) (lf 10805764233) (lf 10805764233)) (node (lf 13624713411) (lf 855758702970912776) (lf 13624713411) (lf 13624713411)) (lf 57731273269289) (lf 1116978478823964700)) (node (node (lf 10625756950164884652048) (lf 8486511180285328752694) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12175256455500754599946) (lf 999889284209819684) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16712130743) (lf 900805694092541980))) (node (node (node (lf 188423) (lf 1008922871206674472) (lf 188423) (lf 188423)) (node (lf 4228259887) (lf 14630551642) (lf 4228259887) (lf 4228259887)) (lf 103367511432038389123694614) (lf 3309867)) (node (node (lf 10805715085) (lf 116555346772012) (lf 10805715085) (lf 10805715085)) (node (lf 12819259563) (lf 9150593986731289870426) (lf 12819259563) (lf 12819259563)) (lf 53332689952801) (lf 3318163)) (node (node (lf 10404368998033136959498) (lf 1117012562409111604) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 117111478853765) (lf 828753600296828940) (lf 117111478853765) (lf 117111478853765)) (lf 13503516619794991923246) (lf 15033524320)) (node (node (lf 2617548835) (lf 139650862661696) (lf 2617548835) (lf 2617548835)) (node (lf 7449731147) (lf 8191246172719034187814) (lf 7449731147) (lf 7449731147)) (lf 69826438225983) (lf 1008892084881113116)))) (node (node (node (node (lf 548869) (lf 126450682658856) (lf 548869) (lf 548869)) (node (lf 1351842) (lf 136352864600136) (lf 1351842) (lf 1351842)) (node (lf 14027448521) (lf 936857581124190278) (lf 14027448521) (lf 14027448521)) (lf 3383707)) (node (node (lf 1155211) (lf 136347495727144) (lf 1155211) (lf 1155211)) (node (lf 35737416605737) (lf 981901273039814740) (lf 35737416605737) (lf 35737416605737)) (lf 104576584825608357357961290) (lf 3408193)) (node (node (lf 12013723795) (lf 139646433263660) (lf 12013723795) (lf 12013723795)) (node (lf 140200686117023) (lf 1144050653250650218) (lf 140200686117023) (lf 140200686117023)) (lf 13134604253569890156580) (lf 3309935)) (node (node (lf 87971467575444) (lf 119858981978166) (lf 87971467575444) (lf 87971467575444)) (node (lf 4899528773) (lf 8781541974282720559126) (lf 4899528773) (lf 4899528773)) (lf 811091) (lf 981870486713860124))) (node (node (node (lf 1335435) (lf 100061329932328) (lf 1335435) (lf 1335435)) (node (lf 1035927981531652230) (lf 981894677043822664) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 14295916739) (lf 3260687)) (node (node (lf 385041) (lf 1008906378532012076) (lf 385041) (lf 385041)) (node (lf 1466531) (lf 1035944469373681748) (lf 1466531) (lf 1466531)) (lf 6510321693) (lf 3195211)) (node (node (lf 117108525670533) (lf 981894675969933364) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115288670369) (lf 8191093033839028895752) (lf 106115288670369) (lf 106115288670369)) (lf 131407143297191) (lf 3416479)) (node (node (lf 12819112095) (lf 100062269718582) (lf 12819112095) (lf 12819112095)) (node (lf 57729796874249) (lf 8191102056431446442020) (lf 57729796874249) (lf 57729796874249)) (lf 8523817079) (lf 85768618278940))) (node (node (node (lf 9463472261) (lf 1117002666804314152) (lf 9463472261) (lf 9463472261)) (node (lf 95668988559498) (lf 126458065109076) (lf 95668988559498) (lf 95668988559498)) (lf 117112082825364) (lf 3391773)) (node (node (lf 1187857) (lf 14630469676) (lf 1187857) (lf 1187857)) (node (lf 105015642841255) (lf 123152416637014) (lf 105015642841255) (lf 105015642841255)) (lf 140202699612367) (lf 3277145)) (node (node (lf 12416458901) (lf 1035944469373550644) (lf 12416458901) (lf 12416458901)) (node (lf 14161600707) (lf 7674737322161552801800) (lf 14161600707) (lf 14161600707)) (lf 66527500509225) (lf 6711214087)) (node (node (lf 12953329823) (lf 100062672486454) (lf 12953329823) (lf 12953329823)) (node (lf 981897982089117834) (lf 855785095410728998) (lf 981897982089117834) (lf 981897982089117834)) (lf 2039929) (lf 123155772080156))) (node (node (node (lf 1237127) (lf 1144030862041055272) (lf 1237127) (lf 1237127)) (node (lf 4228243495) (lf 139652607492186) (lf 4228243495) (lf 4228243495)) (lf 6510272585) (lf 3522861)) (node (node (lf 11879456905) (lf 6711590956) (lf 11879456905) (lf 11879456905)) (node (lf 12752142506) (lf 1117012562409193562) (lf 12752142506) (lf 12752142506)) (lf 15101313232) (lf 3391845)) (node (node (lf 14698143899) (lf 1117015860944044084) (lf 14698143899) (lf 14698143899)) (node (lf 116561454579844) (lf 936849886958714892) (lf 116561454579844) (lf 116561454579844)) (lf 17114718415) (lf 16644137080)) (node (node (lf 15235063971) (lf 9150539929242110165056) (lf 15235063971) (lf 15235063971)) (node (lf 14027448523) (lf 8781650069469870669862) (lf 14027448523) (lf 14027448523)) (lf 140204310388959) (lf 981870487385358364)))) (node (node (node (node (lf 286739) (lf 105557411659816) (lf 286739) (lf 286739)) (node (lf 1351812) (lf 954873078876897352) (lf 1351812) (lf 1351812)) (node (lf 14027399313) (lf 1071978764487688286) (lf 14027399313) (lf 14027399313)) (lf 3260681)) (node (node (lf 1155085) (lf 100059182432300) (lf 1155085) (lf 1155085)) (node (lf 11215908654132681342992) (lf 1117009263874195540) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 122610245066907) (lf 3178821)) (node (node (lf 7748434236364146507923) (lf 954863182198259764) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 17114325167) (lf 6051198663690790535176) (lf 17114325167) (lf 17114325167)) (lf 61029942616103) (lf 3391859)) (node (node (lf 2214846491) (lf 12214681654) (lf 2214846491) (lf 2214846491)) (node (lf 57729796874311) (lf 828753601236353050) (lf 57729796874311) (lf 57729796874311)) (lf 2023651) (lf 85765396987932))) (node (node (node (lf 1597603) (lf 100062672109608) (lf 1597603) (lf 1597603)) (node (lf 57727112241189) (lf 1008916274808094792) (lf 57727112241189) (lf 57727112241189)) (lf 981901281160872082) (lf 3195157)) (node (node (lf 1187979) (lf 105558888153132) (lf 1187979) (lf 1187979)) (node (lf 11363716796102272647188) (lf 1035944469642133588) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 53332690034775) (lf 3244369)) (node (node (lf 10256777031044682629126) (lf 14227767348) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 869299194036617376) (lf 7305658325498614562824) (lf 869299194036617376) (lf 869299194036617376)) (lf 1108012517094375590) (lf 3539325)) (node (node (lf 14966579355) (lf 1144014369366655030) (lf 14966579355) (lf 14966579355)) (node (lf 114912455614601) (lf 828759099465662500) (lf 114912455614601) (lf 114912455614601)) (lf 8523800679) (lf 819740899860201500))) (node (node (node (lf 10000375941) (lf 14630469672) (lf 10000375941) (lf 10000375941)) (node (lf 26941055082509) (lf 14630469718) (lf 26941055082509) (lf 26941055082509)) (lf 5839151127) (lf 3178785)) (node (node (lf 5435957261) (lf 868396) (lf 5435957261) (lf 5435957261)) (node (lf 9076653869361651925158) (lf 136347495727190) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1144037465621479582) (lf 3440987)) (node (node (lf 87970997764232) (lf 119852807929908) (lf 87970997764232) (lf 87970997764232)) (node (lf 8338874188302428700867) (lf 936823496263729160) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 13355992209000575549514) (lf 136348770959412)) (node (node (lf 15100813469) (lf 116561118134336) (lf 15100813469) (lf 15100813469)) (node (lf 981897982089117834) (lf 936849888703545382) (lf 981897982089117834) (lf 981897982089117834)) (lf 16712122552) (lf 136349911810076))) (node (node (node (lf 9740061023700435124228) (lf 136347495612456) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12819243183) (lf 136354475212896) (lf 12819243183) (lf 12819243183)) (lf 8120967253) (lf 3375413)) (node (node (lf 14027202705) (lf 1008926169741606956) (lf 14027202705) (lf 14027202705)) (node (lf 104465551409306) (lf 1144034160576118874) (lf 104465551409306) (lf 104465551409306)) (lf 15101198496) (lf 3539301)) (node (node (lf 18143888236565) (lf 136347495776308) (lf 18143888236565) (lf 18143888236565)) (node (lf 98530627489893313900199942) (lf 6051225691885624573972) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1144045712428351662) (lf 9328951382)) (node (node (lf 12013887651) (lf 9150566950839874437184) (lf 12013887651) (lf 12013887651)) (node (lf 13893198023) (lf 999895881279586352) (lf 13893198023) (lf 13893198023)) (lf 140204243271902) (lf 1008892085149630492)))) (node (node (node (node (lf 1138821) (lf 119852807651368) (lf 1138821) (lf 1138821)) (node (lf 56628540203047) (lf 981894675970048072) (lf 56628540203047) (lf 56628540203047)) (lf 5839167571) (lf 3195149)) (node (node (lf 9887652990688889487364) (lf 119852807651372) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 105564995960976) (lf 981901274113589332) (lf 105564995960976) (lf 105564995960976)) (lf 122060489244826) (lf 3342661)) (node (node (lf 10182836931262867980292) (lf 100062269456436) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9371810785588483047582) (lf 693629116385280008) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 108203214782563847118798886) (lf 3408249)) (node (node (lf 2080595991) (lf 8043735279319965663286) (lf 2080595991) (lf 2080595991)) (node (lf 57729259986953) (lf 7674593220167616217120) (lf 57729259986953) (lf 57729259986953)) (lf 1859763) (lf 85768618213404))) (node (node (node (lf 2483101701) (lf 1008911876090232872) (lf 2483101701) (lf 2483101701)) (node (lf 26940786647049) (lf 1117002666804543560) (lf 26940786647049) (lf 26940786647049)) (lf 6241820741) (lf 3211543)) (node (node (lf 1302667) (lf 13422362668) (lf 1302667) (lf 1302667)) (node (lf 11437260579116744491030) (lf 1008926169741606998) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 69825364451415) (lf 3277139)) (node (node (lf 819742003734659206) (lf 819252) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 5033730115) (lf 8781397851398063046664) (lf 5033730115) (lf 5033730115)) (lf 57731273498697) (lf 3441023)) (node (node (lf 1318945) (lf 981884781439172662) (lf 1318945) (lf 1318945)) (node (lf 110514207752328) (lf 1071957877390688292) (lf 110514207752328) (lf 110514207752328)) (lf 7986798647) (lf 864776897073512476))) (node (node (node (lf 13221666949) (lf 868392) (lf 13221666949) (lf 13221666949)) (node (lf 1351106279510409228) (lf 868438) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 5839052823) (lf 3326241)) (node (node (lf 3288604689) (lf 981901273039798316) (lf 3288604689) (lf 3288604689)) (node (lf 136902151184567) (lf 1144050653250650198) (lf 136902151184567) (lf 136902151184567)) (lf 6510338141) (lf 3162463)) (node (node (lf 101165808386184) (lf 7114244148) (lf 101165808386184) (lf 101165808386184)) (node (lf 11953940559313576148996) (lf 6051225687487578062860) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1957999) (lf 1008916277022687304)) (node (node (lf 15100813457) (lf 12885721152) (lf 15100813457) (lf 15100813457)) (node (lf 6376005711) (lf 7305766428382346068006) (lf 6376005711) (lf 6376005711)) (lf 1007707) (lf 954848889621086236))) (node (node (node (lf 9740205152083120300038) (lf 1035947767908483112) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 16040452267) (lf 16643981412) (lf 16040452267) (lf 16040452267)) (lf 1549304248285167688) (lf 3522869)) (node (node (lf 5570207763) (lf 123152013983788) (lf 5570207763) (lf 5570207763)) (node (lf 69823216672815) (lf 1144037459110953056) (lf 69823216672815) (lf 69823216672815)) (lf 6913024035) (lf 3457383)) (node (node (lf 51129505521685) (lf 864791190724673590) (lf 51129505521685) (lf 51129505521685)) (node (lf 127007486189767) (lf 738671709728833556) (lf 127007486189767) (lf 127007486189767)) (lf 1712305) (lf 123154631311456)) (node (node (lf 55528894275619) (lf 1144019866924908608) (lf 55528894275619) (lf 55528894275619)) (node (lf 16040714439) (lf 891817186803892286) (lf 16040714439) (lf 16040714439)) (lf 3162371) (lf 100059182366760))))) (node (node (node (node (node (lf 90117) (lf 5771722792) (lf 90117) (lf 90117)) (node (lf 55528894341157) (lf 13422592072) (lf 55528894341157) (lf 55528894341157)) (node (lf 12396644407632502259728) (lf 7674737355146901635140) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3326211)) (node (node (lf 221195) (lf 123152416636968) (lf 221195) (lf 221195)) (node (lf 1450033) (lf 16643981418) (lf 1450033) (lf 1450033)) (lf 51133398212635) (lf 3522871)) (node (node (lf 12013707411) (lf 126450683117612) (lf 12013707411) (lf 12013707411)) (node (lf 106115691372703) (lf 1117019159478976612) (lf 106115691372703) (lf 106115691372703)) (lf 13134604255219359170628) (lf 3441003)) (node (node (lf 88521223397517) (lf 8486403093894271664182) (lf 88521223397517) (lf 88521223397517)) (node (lf 1035941177349128326) (lf 7305658333195195957270) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 974899) (lf 900805692213231644))) (node (node (node (lf 1335431) (lf 139646432870440) (lf 1335431) (lf 1335431)) (node (lf 819750800901554310) (lf 1144024264971305032) (lf 819750800901554310) (lf 819750800901554310)) (lf 6107586627) (lf 3162383)) (node (node (lf 85771571798154) (lf 12214255660) (lf 85771571798154) (lf 85771571798154)) (node (lf 1499315) (lf 1008922871877861460) (lf 1499315) (lf 1499315)) (lf 6241869909) (lf 3293511)) (node (node (lf 117108525670547) (lf 13422362676) (lf 117108525670547) (lf 117108525670547)) (node (lf 175926222913568) (lf 6493992579054663139336) (lf 175926222913568) (lf 175926222913568)) (lf 127008828350631) (lf 3219847)) (node (node (lf 6375858207) (lf 9371900852629469298742) (lf 6375858207) (lf 6375858207)) (node (lf 57729259970569) (lf 6494001601647080685604) (lf 57729259970569) (lf 57729259970569)) (lf 958549) (lf 10469408796))) (node (node (node (lf 2483200005) (lf 1008916274136809512) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 119860995244116) (lf 1400875) (lf 1400875)) (lf 117112149942421) (lf 3162395)) (node (node (lf 1695903) (lf 1117002666804314156) (lf 1695903) (lf 1695903)) (node (lf 101717107957927) (lf 1144034160575987798) (lf 101717107957927) (lf 101717107957927)) (lf 123710025195679) (lf 3408215)) (node (node (lf 12416458903) (lf 116554004594740) (lf 12416458903) (lf 12416458903)) (node (lf 14161584323) (lf 7305793433487435923464) (lf 14161584323) (lf 14161584323)) (lf 66527500738633) (lf 1105960)) (node (node (lf 87046201075363972919820304) (lf 1008906379203444790) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12175328513094792527882) (lf 828755801064947750) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 17114783975) (lf 116558702215196))) (node (node (node (lf 319495) (lf 116554944118824) (lf 319495) (lf 319495)) (node (lf 7449485359) (lf 126458467762266) (lf 7449485359) (lf 7449485359)) (lf 6510272597) (lf 3375405)) (node (node (lf 11879456909) (lf 1144030862041055276) (lf 11879456909) (lf 11879456909)) (node (lf 12819259547) (lf 9371954915616207143002) (lf 12819259547) (lf 12819259547)) (lf 6510321697) (lf 3342687)) (node (node (lf 10671595675) (lf 1144034160575987764) (lf 10671595675) (lf 10671595675)) (node (lf 116561655931074) (lf 747674510937079820) (lf 116561655931074) (lf 116561655931074)) (lf 17114718439) (lf 819211)) (node (node (lf 2885984291) (lf 954868679890862144) (lf 2885984291) (lf 2885984291)) (node (lf 6375989319) (lf 891803992664358950) (lf 6375989319) (lf 6375989319)) (lf 14093884496544902529118) (lf 85768618557468)))) (node (node (node (node (lf 155655) (lf 136347495268392) (lf 155655) (lf 155655)) (node (lf 11074289796) (lf 139651399532616) (lf 11074289796) (lf 11074289796)) (node (lf 15101206735) (lf 999907975907491910) (lf 15101206735) (lf 15101206735)) (lf 3178761)) (node (node (lf 1269899) (lf 139646433263656) (lf 1269899) (lf 1269899)) (node (lf 35737416605713) (lf 1008922871206690900) (lf 35737416605713) (lf 35737416605713)) (lf 104576584825608357357961242) (lf 3440961)) (node (node (lf 14161207443) (lf 136347495776300) (lf 14161207443) (lf 14161207443)) (node (lf 12819292335) (lf 101166076616740) (lf 12819292335) (lf 12819292335)) (lf 13134604255219358924836) (lf 3342703)) (node (node (lf 87971467575436) (lf 123157516910646) (lf 87971467575436) (lf 87971467575436)) (node (lf 57729259987013) (lf 999881587628425238) (lf 57729259987013) (lf 57729259987013)) (lf 811059) (lf 1008892084880736284))) (node (node (node (lf 1597579) (lf 981884780365135912) (lf 1597579) (lf 1597579)) (node (lf 8486322024707295297670) (lf 9371927884122838220872) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 14295916691) (lf 3293455)) (node (node (lf 647185) (lf 100062269456428) (lf 647185) (lf 647185)) (node (lf 1466515) (lf 116555346903124) (lf 1466515) (lf 1466515)) (lf 6241820701) (lf 3244363)) (node (node (lf 954848892909928580) (lf 1008916274136809524) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115624272048) (lf 738665112659066888) (lf 106115624272048) (lf 106115624272048)) (lf 1108016365720846534) (lf 3441021)) (node (node (lf 14966595743) (lf 1035927976699150390) (lf 14966595743) (lf 14966595743)) (node (lf 7047028745) (lf 747687705076613156) (lf 7047028745) (lf 7047028745)) (lf 8121147495) (lf 1035913683047710748))) (node (node (node (lf 10000343173) (lf 1144024264971190312) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131685) (lf 14227947604) (lf 26941055131685) (lf 26941055131685)) (lf 117112082825364) (lf 3440925)) (node (node (lf 1140957193) (lf 15033172012) (lf 1140957193) (lf 1140957193)) (node (lf 105015642841239) (lf 1117015860944044118) (lf 105015642841239) (lf 105015642841239)) (lf 140202699612319) (lf 3342681)) (node (node (lf 12416360585) (lf 116555346772020) (lf 12416360585) (lf 12416360585)) (node (lf 15235342531) (lf 891787499989942280) (lf 15235342531) (lf 15235342531)) (lf 13282196222757368004680) (lf 360459)) (node (node (lf 15100813471) (lf 1144014369366769718) (lf 15100813471) (lf 15100813471)) (node (lf 113263322349706) (lf 882806693175001126) (lf 113263322349706) (lf 113263322349706)) (lf 1693419988264583272) (lf 10469802012))) (node (node (node (lf 1368199) (lf 119852807929896) (lf 1368199) (lf 1368199)) (node (lf 7449600047) (lf 15033204832) (lf 7449600047) (lf 7449600047)) (lf 8120967255) (lf 3178801)) (node (node (lf 14026940553) (lf 7114244140) (lf 14026940553) (lf 14026940553)) (node (lf 12752142490) (lf 1144034160576069722) (lf 12752142490) (lf 12752142490)) (lf 15101313184) (lf 3424613)) (node (node (lf 14698111123) (lf 126450683117620) (lf 14698111123) (lf 14698111123)) (node (lf 116561655931012) (lf 855760901994168332) (lf 116561655931012) (lf 116561655931012)) (lf 17114718383) (lf 17046790270)) (node (node (lf 11476983971) (lf 981890277923536960) (lf 11476983971) (lf 11476983971)) (node (lf 14027448519) (lf 792726999885283370) (lf 14027448519) (lf 14027448519)) (lf 140204310388927) (lf 8486484144393913319452)))) (node (node (node (node (lf 548883) (lf 109955995041832) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 8486457146985404858440) (lf 1368103) (lf 1368103)) (lf 15101206673) (lf 3293449)) (node (node (lf 24740957921293) (lf 105557411659820) (lf 24740957921293) (lf 24740957921293)) (node (lf 11215908654132681310224) (lf 1144030862041071700) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 122610245001371) (lf 3195205)) (node (node (lf 1220629) (lf 100061329932340) (lf 1220629) (lf 1220629)) (node (lf 17114325151) (lf 6124985639985762959368) (lf 17114325151) (lf 17114325151)) (lf 57731273252903) (lf 3424627)) (node (node (lf 2214846487) (lf 136351656640566) (lf 2214846487) (lf 2214846487)) (node (lf 44535120453641) (lf 6125057710773940551712) (lf 44535120453641) (lf 44535120453641)) (lf 2023635) (lf 10469343260))) (node (node (node (lf 7158066364012550996100) (lf 1144014369366392872) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786663433) (lf 9150593976835685220424) (lf 26940786663433) (lf 26940786663433)) (lf 1744981) (lf 3227925)) (node (node (lf 1302673) (lf 105559827677228) (lf 1302673) (lf 1302673)) (node (lf 1387172460461588500) (lf 9371981933915436531796) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 69825498701915) (lf 3260753)) (node (node (lf 10256777044239291965446) (lf 704564) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 106115221553312) (lf 7674593206973476683784) (lf 106115221553312) (lf 106115221553312)) (lf 1108016365720617126) (lf 3359103)) (node (node (lf 12819095703) (lf 8265123229802647207990) (lf 12819095703) (lf 12819095703)) (node (lf 114912455598217) (lf 792723701350400036) (lf 114912455598217) (lf 114912455598217)) (lf 8523800663) (lf 8043600157037493141532))) (node (node (node (lf 11074117765) (lf 15033172008) (lf 11074117765) (lf 11074117765)) (node (lf 1351106279510458404) (lf 15033172054) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 6376054855) (lf 3211553)) (node (node (lf 2214731785) (lf 16643981356) (lf 2214731785) (lf 2214731785)) (node (lf 9076626847213796245654) (lf 139646433263702) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1144037465621381278) (lf 3473755)) (node (node (lf 101165808402580) (lf 123151745466420) (lf 101165808402580) (lf 101165808402580)) (node (lf 1613893) (lf 999873891047030792) (lf 1613893) (lf 1613893)) (lf 13355992209000575549482) (lf 1116992772475125814)) (node (node (lf 123705863938193) (lf 12885606464) (lf 123705863938193) (lf 123705863938193)) (node (lf 1695823) (lf 999900283486847014) (lf 1695823) (lf 1695823)) (lf 2039992) (lf 139648446742556))) (node (node (node (lf 9740205138888510980100) (lf 139646433148968) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16040468655) (lf 139653010145376) (lf 16040468655) (lf 16040468655)) (lf 8120868937) (lf 3391797)) (node (node (lf 1204243) (lf 119853881704492) (lf 1204243) (lf 1204243)) (node (lf 1564735) (lf 9372063002007264231514) (lf 1564735) (lf 1564735)) (lf 6913040483) (lf 3359079)) (node (node (lf 18143888236557) (lf 139646433312820) (lf 18143888236557) (lf 18143888236557)) (node (lf 98531217785703672605851654) (lf 6051252713483388846100) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1958097) (lf 119856096378970)) (node (node (lf 15235113123) (lf 1008911876358930496) (lf 15235113123) (lf 15235113123)) (node (lf 14966972619) (lf 1071965575314260038) (lf 14966972619) (lf 14966972619)) (lf 140204243271870) (lf 1008892085552283676)))) (node (node (node (node (lf 1204357) (lf 123151745187880) (lf 1204357) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 1008916274136924232) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 6107603027) (lf 3244301)) (node (node (lf 86321394720901) (lf 123151745187884) (lf 86321394720901) (lf 86321394720901)) (node (lf 1466419) (lf 9150566961834990714964) (lf 1466419) (lf 1466419)) (lf 122060489179290) (lf 3162439)) (node (node (lf 10182981046450943836164) (lf 1116992771199516724) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35738356162593) (lf 6051252706886319079432) (lf 35738356162593) (lf 35738356162593)) (lf 108203214755541699262988326) (lf 3424633)) (node (node (lf 4228112411) (lf 8265096208204882935862) (lf 4228112411) (lf 4228112411)) (node (lf 5436416069) (lf 747685506053357600) (lf 5436416069) (lf 5436416069)) (lf 1728691) (lf 1116978477548273692))) (node (node (node (lf 4630585349) (lf 105559827677224) (lf 4630585349) (lf 4630585349)) (node (lf 57727649128485) (lf 1144024264971419720) (lf 57727649128485) (lf 57727649128485)) (lf 6241820693) (lf 3227927)) (node (node (lf 1433739) (lf 109956934729772) (lf 1433739) (lf 1433739)) (node (lf 11437512784544503578662) (lf 119853479051350) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 105784551419033653416149022) (lf 3424597)) (node (node (lf 10805764245) (lf 15435874356) (lf 10805764245) (lf 10805764245)) (node (lf 5570601027) (lf 828759097586614280) (lf 5570601027) (lf 5570601027)) (lf 57731273498665) (lf 3506559)) (node (node (lf 35736342749213) (lf 9150566945342316298294) (lf 35736342749213) (lf 35736342749213)) (node (lf 114362699792520) (lf 882795693897973796) (lf 114362699792520) (lf 114362699792520)) (lf 7986667575) (lf 109961632350236))) (node (node (node (lf 13221798021) (lf 16643981352) (lf 13221798021) (lf 13221798021)) (node (lf 1433647) (lf 16643981398) (lf 1433647) (lf 1433647)) (lf 52232641470487) (lf 3309863)) (node (node (lf 5436088337) (lf 1008922871206674476) (lf 5436088337) (lf 5436088337)) (node (lf 16711622839) (lf 1008926170010091610) (lf 16711622839) (lf 16711622839)) (lf 53332690051105) (lf 3211615)) (node (node (lf 1269787) (lf 136347495612468) (lf 1269787) (lf 1269787)) (node (lf 97926681115941660810297348) (lf 6051252709085342334988) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 69826438324327) (lf 109960491728968)) (node (node (lf 15101075617) (lf 126456722931776) (lf 15101075617) (lf 15101075617)) (node (lf 7449747535) (lf 855775195645329446) (lf 7449747535) (lf 7449747535)) (lf 1007709) (lf 8486457122796149047324))) (node (node (node (lf 13490004101) (lf 1117012562409111592) (lf 13490004101) (lf 13490004101)) (node (lf 12819226791) (lf 17046683748) (lf 12819226791) (lf 12819226791)) (lf 1549304248956272712) (lf 3359031)) (node (node (lf 1812127763) (lf 1035951066443415596) (lf 1812127763) (lf 1812127763)) (node (lf 12953575607) (lf 1035951066711900256) (lf 12953575607) (lf 12953575607)) (lf 15504007363) (lf 3228009)) (node (node (lf 10477894764999764770828) (lf 109963377180726) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 927851487757353094) (lf 6494001592850987663380) (lf 927851487757353094) (lf 927851487757353094)) (lf 15973613744) (lf 1117015862219309152)) (node (node (lf 29140078370853) (lf 116561655005256) (lf 29140078370853) (lf 29140078370853)) (node (lf 16040845519) (lf 8781541996272953114686) (lf 16040845519) (lf 16040845519)) (lf 3195139) (lf 105557411594280))))) (node (node (node (node (node (lf 155653) (lf 119852807585832) (lf 155653) (lf 155653)) (node (lf 55528894275589) (lf 126457259802696) (lf 55528894275589) (lf 55528894275589)) (node (lf 1513262256791027728) (lf 891820485338775620) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 3449251)) (node (node (lf 352267) (lf 1117015860944044072) (lf 352267) (lf 352267)) (node (lf 35737416622125) (lf 17046683754) (lf 35737416622125) (lf 35737416622125)) (lf 52232909840411) (lf 3350935)) (node (node (lf 14161191059) (lf 7114358828) (lf 14161191059) (lf 14161191059)) (node (lf 140200686117047) (lf 1144040757645852772) (lf 140200686117047) (lf 140200686117047)) (lf 13134604255219359170596) (lf 3457387)) (node (node (lf 86322065875085) (lf 116560447045686) (lf 86322065875085) (lf 86322065875085)) (node (lf 1646665) (lf 855766399552307222) (lf 1646665) (lf 1646665)) (lf 1007715) (lf 10469310492))) (node (node (node (lf 1597575) (lf 12214255656) (lf 1597575) (lf 1597575)) (node (lf 1035923583015338118) (lf 8265123239698251857992) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 102157552558725185994768402) (lf 3211535)) (node (node (lf 85771370446980) (lf 954863182198259756) (lf 85771370446980) (lf 85771370446980)) (node (lf 12282388643) (lf 9150593983432754987092) (lf 12282388643) (lf 12282388643)) (lf 6241869853) (lf 3342663)) (node (node (lf 14295474325) (lf 954873077803057204) (lf 14295474325) (lf 14295474325)) (node (lf 106115691389105) (lf 828752500516749320) (lf 106115691389105) (lf 106115691389105)) (lf 135805726941383) (lf 3375485)) (node (node (lf 10805829787) (lf 981884780365398070) (lf 10805829787) (lf 10805829787)) (node (lf 7047094345) (lf 828753601907441700) (lf 7047094345) (lf 7047094345)) (lf 958517) (lf 954848888547082268))) (node (node (node (lf 4630683653) (lf 109957874253864) (lf 4630683653) (lf 4630683653)) (node (lf 10994466657705893576714) (lf 123159530176596) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 14295908548) (lf 3195163)) (node (node (lf 1695919) (lf 14227767340) (lf 1695919) (lf 1695919)) (node (lf 105015777091751) (lf 123152013983830) (lf 105015777091751) (lf 105015777091751)) (lf 140202833862863) (lf 3178841)) (node (node (lf 12416376969) (lf 1008922871206674484) (lf 12416376969) (lf 12416376969)) (node (lf 15235326147) (lf 7674728314962298044424) (lf 15235326147) (lf 15235326147)) (lf 66527500738601) (lf 1138728)) (node (node (lf 10625756967207516225552) (lf 9150593966940080570422) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 99740291233317385788735498) (lf 828759099599880230) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 17114783927) (lf 10469687324))) (node (node (node (lf 581639) (lf 1035944469373550632) (lf 581639) (lf 581639)) (node (lf 4228243499) (lf 14630600794) (lf 4228243499) (lf 4228243499)) (lf 5839167561) (lf 3440941)) (node (node (lf 14026940557) (lf 119852807929900) (lf 14026940557) (lf 14026940557)) (node (lf 12819194011) (lf 1035947767908565082) (lf 12819194011) (lf 12819194011)) (lf 6510223393) (lf 3514795)) (node (node (lf 14698127515) (lf 123152013983796) (lf 14698127515) (lf 14698127515)) (node (lf 954873085387358340) (lf 765688909446594572) (lf 954873085387358340) (lf 954873085387358340)) (lf 16040911055) (lf 1138788)) (node (node (lf 11476967587) (lf 8043735284817523802176) (lf 11476967587) (lf 11476967587)) (node (lf 7449731143) (lf 936839988938145830) (lf 7449731143) (lf 7449731143)) (lf 14093884496544902529086) (lf 85769021210652)))) (node (node (node (node (lf 155659) (lf 139646432804904) (lf 155659) (lf 155659)) (node (lf 11074289796) (lf 954873077937373256) (lf 11074289796) (lf 11074289796)) (node (lf 15101206729) (lf 8781650087062056714310) (lf 15101206729) (lf 15101206729)) (lf 3211529)) (node (node (lf 1400971) (lf 1117019159478976552) (lf 1400971) (lf 1400971)) (node (lf 91880723694654925561987088) (lf 116554944135252) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 104576584825608357357895706) (lf 3522881)) (node (node (lf 12013756563) (lf 1144050653250650156) (lf 12013756563) (lf 12013756563)) (node (lf 12819292319) (lf 101166210785318) (lf 12819292319) (lf 12819292319)) (lf 1892455) (lf 3482023)) (node (node (lf 86321998758028) (lf 12214632502) (lf 86321998758028) (lf 86321998758028)) (node (lf 40136939708425) (lf 6051252716781923729434) (lf 40136939708425) (lf 40136939708425)) (lf 679987) (lf 85768618180636))) (node (node (node (lf 1335443) (lf 100062269456424) (lf 1335443) (lf 1335443)) (node (lf 26940786663461) (lf 1008916274405441608) (lf 26940786663461) (lf 26940786663461)) (lf 14698569923) (lf 3326223)) (node (node (lf 647199) (lf 1116992771199516716) (lf 647199) (lf 647199)) (node (lf 1387172460461703204) (lf 1117009263874310228) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 12839366271999406669852) (lf 3178833)) (node (node (lf 1237015) (lf 109957874253876) (lf 1237015) (lf 1237015)) (node (lf 106115624272032) (lf 6494001586253917896712) (lf 106115624272032) (lf 106115624272032)) (lf 1108016365720846502) (lf 3473789)) (node (node (lf 10671579287) (lf 100062672371766) (lf 10671579287) (lf 10671579287)) (node (lf 114912455614661) (lf 828755800930730020) (lf 114912455614661) (lf 114912455614661)) (lf 8121147479) (lf 100066027552796))) (node (node (node (lf 11074084997) (lf 14227767336) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131661) (lf 136353669906516) (lf 26941055131661) (lf 26941055131661)) (lf 14295793812) (lf 3490077)) (node (node (lf 2214731789) (lf 819244) (lf 2214731789) (lf 2214731789)) (node (lf 105015642742935) (lf 1144037459110920278) (lf 105015642742935) (lf 105015642742935)) (lf 1144037465621479630) (lf 3359067)) (node (node (lf 12416458889) (lf 1117009263874179124) (lf 12416458889) (lf 12416458889)) (node (lf 14161633475) (lf 8781541966586139164680) (lf 14161633475) (lf 14161633475)) (lf 13282196222757367775272) (lf 425995)) (node (node (lf 123708011454623) (lf 1116992771199942710) (lf 123708011454623) (lf 123708011454623)) (node (lf 119860593516682) (lf 891813892429758502) (lf 119860593516682) (lf 119860593516682)) (lf 2040054) (lf 126454307012636))) (node (node (node (lf 1630343) (lf 123151745466408) (lf 1630343) (lf 1630343)) (node (lf 11879702699) (lf 126458870415456) (lf 11879702699) (lf 11879702699)) (lf 8120885321) (lf 3244337)) (node (node (lf 11879587985) (lf 136347495612460) (lf 11879587985) (lf 11879587985)) (node (lf 12752076954) (lf 9150621008329054142554) (lf 12752076954) (lf 12752076954)) (lf 123709957996704) (lf 3457381)) (node (node (lf 8043492070650799079562) (lf 136347495727156) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1630279) (lf 891789699013197836) (lf 1630279) (lf 1630279)) (lf 140203773452495) (lf 1008922873824018516)) (node (node (lf 12013854883) (lf 981890278594658368) (lf 12013854883) (lf 12013854883)) (node (lf 14966989007) (lf 101166881767472) (lf 14966989007) (lf 14966989007)) (lf 140204310257855) (lf 981870487788011548)))) (node (node (node (node (lf 77978150488493595035746308) (lf 426024) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540153895) (lf 954873079279550536) (lf 56628540153895) (lf 56628540153895)) (lf 1008921229322158224) (lf 3326217)) (node (node (lf 80999653353768227677749252) (lf 109955995041836) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12953460911) (lf 8265123246295321624660) (lf 12953460911) (lf 12953460911)) (lf 120410684874907) (lf 3227973)) (node (node (lf 29139004465171) (lf 981884780365135924) (lf 29139004465171) (lf 29139004465171)) (node (lf 140200551833775) (lf 6493920521460625080328) (lf 140200551833775) (lf 140200551833775)) (lf 61029808365607) (lf 3252619)) (node (node (lf 4228128799) (lf 139650191573046) (lf 4228128799) (lf 4228128799)) (node (lf 7047028807) (lf 738678306798600224) (lf 7047028807) (lf 7047028807)) (lf 2023603) (lf 954848888547016732))) (node (node (node (lf 872488965) (lf 12885426216) (lf 872488965) (lf 872488965)) (node (lf 57727649128487) (lf 9371954905720602493000) (lf 57727649128487) (lf 57727649128487)) (lf 51132995625029) (lf 3277077)) (node (node (lf 1433745) (lf 1035933474257109036) (lf 1433745) (lf 1433745)) (node (lf 1499191) (lf 1117009263874359380) (lf 1499191) (lf 1499191)) (lf 69825498701911) (lf 3293521)) (node (node (lf 12282159251) (lf 14630469684) (lf 12282159251) (lf 12282159251)) (node (lf 1597507) (lf 8191102041038283653128) (lf 1597507) (lf 1597507)) (lf 9076870067985174806694) (lf 3383707)) (node (node (lf 14966579351) (lf 981884781036519478) (lf 14966579351) (lf 14966579351)) (node (lf 114362699792580) (lf 909828290805055524) (lf 114362699792580) (lf 114362699792580)) (lf 8523800631) (lf 8264961085922410414108))) (node (node (node (lf 13221601413) (lf 819240) (lf 13221601413) (lf 13221601413)) (node (lf 1351106279510458380) (lf 819286) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 6376054807) (lf 3244321)) (node (node (lf 3288473609) (lf 17046683692) (lf 3288473609) (lf 3288473609)) (node (lf 9076653868811560468630) (lf 136347495776342) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1144036915530023070) (lf 3490139)) (node (node (lf 101165137297544) (lf 6711590964) (lf 101165137297544) (lf 101165137297544)) (node (lf 55531042054213) (lf 1071931485487693832) (lf 55531042054213) (lf 55531042054213)) (lf 13355992207350703931434) (lf 1116998270033264704)) (node (node (lf 123708011454621) (lf 119859653066816) (lf 123708011454621) (lf 123708011454621)) (node (lf 5436465227) (lf 101166210678822) (lf 5436465227) (lf 5436465227)) (lf 1040507) (lf 954848888681562140))) (node (node (node (lf 79791760605864921497911300) (lf 1008926169741606952) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11745452199) (lf 15435874404) (lf 11745452199) (lf 11745452199)) (lf 8120967241) (lf 3424565)) (node (node (lf 1543675923) (lf 1117012562409111596) (lf 1543675923) (lf 1543675923)) (node (lf 69823350956087) (lf 1035951066443448416) (lf 69823350956087) (lf 69823350956087)) (lf 7181475939) (lf 3408231)) (node (node (lf 15944730714125) (lf 1144050653250650164) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217821732469624815622) (lf 6125057704176870785044) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1958065) (lf 1117012563684425818)) (node (node (lf 8338730055520019054755) (lf 1035933474257403968) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 16040714443) (lf 7305793463174249873470) (lf 16040714443) (lf 16040714443)) (lf 140204243140798) (lf 9150593952646429409308)))) (node (node (node (node (lf 1335429) (lf 6711312424) (lf 1335429) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 109957874368584) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 5704933443) (lf 3260685)) (node (node (lf 702640716170477700) (lf 136347495333932) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3691421747) (lf 9371927890719907987540) (lf 3691421747) (lf 3691421747)) (lf 120410617757850) (lf 3211591)) (node (node (lf 10182981059645083369476) (lf 12885426228) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 175926223028272) (lf 6125039683181291503624) (lf 175926223028272) (lf 175926223028272)) (lf 108203214782563297027211302) (lf 3449251)) (node (node (lf 6375596059) (lf 954863183272247350) (lf 6375596059) (lf 6375596059)) (node (lf 44535120437257) (lf 891800694129475616) (lf 44535120437257) (lf 44535120437257)) (lf 135255098540210) (lf 1144000075715149852))) (node (node (node (lf 1409392645) (lf 1035933474257109032) (lf 1409392645) (lf 1409392645)) (node (lf 57727112224777) (lf 9150620998433449492552) (lf 57727112224777) (lf 57727112224777)) (lf 5704818709) (lf 3277079)) (node (node (lf 1695883) (lf 1008916274136809516) (lf 1695883) (lf 1695883)) (node (lf 11437512784544503578646) (lf 1035947767908483158) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 105785658228184424395685918) (lf 3490133)) (node (node (lf 10134659209) (lf 868404) (lf 10134659209) (lf 10134659209)) (node (lf 5033746499) (lf 792708308187611144) (lf 5033746499) (lf 5033746499)) (lf 66527500755017) (lf 3539327)) (node (node (lf 53330676293661) (lf 9371927874227233570870) (lf 53330676293661) (lf 53330676293661)) (node (lf 114362699776136) (lf 891802893152731172) (lf 114362699776136) (lf 114362699776136)) (lf 17114800375) (lf 7822320292945868685340))) (node (node (node (lf 7231862348606289805445) (lf 17046683688) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3288719403) (lf 17046683734) (lf 3288719403) (lf 3288719403)) (lf 47834326425623) (lf 3457321)) (node (node (lf 5436219409) (lf 116554944118828) (lf 5436219409) (lf 5436219409)) (node (lf 16711688377) (lf 8486511200076538052698) (lf 16711688377) (lf 16711688377)) (lf 6510338129) (lf 3244383)) (node (node (lf 10404098780955983101962) (lf 139646433148980) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 11953940565910847266820) (lf 720652913172807692) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 69826438291535) (lf 1035937874786959432)) (node (node (lf 8265006124671624773776) (lf 12885770304) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5302214727) (lf 8781505954281794551846) (lf 5302214727) (lf 5302214727)) (lf 208915397509212) (lf 9150539909450900865052))) (node (node (node (lf 13490069641) (lf 1144034160575987752) (lf 13490069641) (lf 13490069641)) (node (lf 16040452263) (lf 15435907174) (lf 16040452263) (lf 16040452263)) (lf 1549304248956256328) (lf 3408183)) (node (node (lf 5570224147) (lf 123152416636972) (lf 5570224147) (lf 5570224147)) (node (lf 12953575599) (lf 9150621011627589025888) (lf 12953575599) (lf 12953575599)) (lf 15504007331) (lf 3309929)) (node (node (lf 10478164982626875818004) (lf 900819986804178998) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 8486430125394151096454) (lf 828753600833699860) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1007735) (lf 85764860084252)) (node (node (lf 55528357437477) (lf 13422477384) (lf 55528357437477) (lf 55528357437477)) (node (lf 12396644407632502259728) (lf 909831585313407038) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3227907) (lf 109955994976296))))) (node (node (node (node (node (lf 286725) (lf 123151745122344) (lf 286725) (lf 286725)) (node (lf 11074289796) (lf 13422641224) (lf 11074289796) (lf 11074289796)) (node (lf 123709085573321) (lf 936856481612562500) (lf 123709085573321) (lf 123709085573321)) (lf 3547567)) (node (node (lf 614411) (lf 126450683117608) (lf 614411) (lf 614411)) (node (lf 35737416622121) (lf 139654620758136) (lf 35737416622121) (lf 35737416622121)) (lf 50033349713947) (lf 3375425)) (node (node (lf 10403111059) (lf 136347495727148) (lf 10403111059) (lf 10403111059)) (node (lf 140200686117039) (lf 139646433312868) (lf 140200686117039) (lf 140200686117039)) (lf 107598678058756990325784612) (lf 3285391)) (node (node (lf 88521223348365) (lf 12214517814) (lf 88521223348365) (lf 88521223348365)) (node (lf 44535120453701) (lf 891795196571336726) (lf 44535120453701) (lf 44535120453701)) (lf 1007667) (lf 954848888546983964))) (node (node (node (lf 1204363) (lf 954863182198259752) (lf 1204363) (lf 1204363)) (node (lf 1035927981061849222) (lf 981894676641169480) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 14698586323) (lf 3244303)) (node (node (lf 253969) (lf 100061329932332) (lf 253969) (lf 253969)) (node (lf 12282388627) (lf 9371954912317672259668) (lf 12282388627) (lf 12282388627)) (lf 6510321749) (lf 3162443)) (node (node (lf 14295408773) (lf 109956934729780) (lf 14295408773) (lf 14295408773)) (node (lf 106115691389089) (lf 7674584199774221926408) (lf 106115691389089) (lf 106115691389089)) (lf 135805726941351) (lf 3391869)) (node (node (lf 10805829783) (lf 1008906378532274230) (lf 10805829783) (lf 10805829783)) (node (lf 5436416009) (lf 7674593222366639472676) (lf 5436416009) (lf 5436416009)) (lf 2023543) (lf 981870486713958428))) (node (node (node (lf 4630814725) (lf 1035937872303685672) (lf 4630814725) (lf 4630814725)) (node (lf 11745452195) (lf 14227898452) (lf 11745452195) (lf 11745452195)) (lf 14295908500) (lf 3244315)) (node (node (lf 7600842271574581133446) (lf 704556) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015777091735) (lf 1035951066443415638) (lf 105015777091735) (lf 105015777091735)) (lf 140202833862815) (lf 3227993)) (node (node (lf 10805747849) (lf 116554944118836) (lf 10805747849) (lf 10805747849)) (node (lf 13624729795) (lf 882780300735184904) (lf 13624729795) (lf 13624729795)) (lf 57731139051561) (lf 5771689991)) (node (node (lf 123705863954589) (lf 1035927976699265078) (lf 123705863954589) (lf 123705863954589)) (node (lf 120410416439491) (lf 792724800862027814) (lf 120410416439491) (lf 120410416439491)) (lf 16577781943) (lf 119857237147676))) (node (node (node (lf 1122439) (lf 1117009263874179112) (lf 1122439) (lf 1122439)) (node (lf 7449468971) (lf 136354072559706) (lf 7449468971) (lf 7449468971)) (lf 8120885333) (lf 3457325)) (node (node (lf 10805715081) (lf 123151745466412) (lf 10805715081) (lf 10805715081)) (node (lf 12013887643) (lf 119853881786458) (lf 12013887643) (lf 12013887643)) (lf 123710025113761) (lf 3375461)) (node (node (lf 10671579283) (lf 123152416636980) (lf 10671579283) (lf 10671579283)) (node (lf 109964384813188) (lf 792710507210866700) (lf 109964384813188) (lf 109964384813188)) (lf 16040911023) (lf 868363)) (node (node (lf 12013838499) (lf 8265096213702441074752) (lf 12013838499) (lf 12013838499)) (node (lf 7449862223) (lf 999890383721447462) (lf 7449862223) (lf 7449862223)) (lf 14093884496544902398014) (lf 1116978477548617756)))) (node (node (node (node (lf 548875) (lf 100059182432296) (lf 548875) (lf 548875)) (node (lf 11074289796) (lf 8265096218100487585864) (lf 11074289796) (lf 11074289796)) (node (lf 123709085524113) (lf 1071965570348154950) (lf 123709085524113) (lf 123709085524113)) (lf 3227913)) (node (node (lf 1663115) (lf 139646433312808) (lf 1663115) (lf 1663115)) (node (lf 11215841098488869093392) (lf 116555346788436) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 104576584816600607743361050) (lf 3547567)) (node (node (lf 14161240211) (lf 12214255668) (lf 14161240211) (lf 14161240211)) (node (lf 17114325175) (lf 101166210834470) (lf 17114325175) (lf 17114325175)) (lf 61029942616135) (lf 3359091)) (node (node (lf 87971467526284) (lf 126456051843126) (lf 87971467526284) (lf 87971467526284)) (node (lf 5436416071) (lf 720660609754202138) (lf 5436416071) (lf 5436416071)) (lf 111830139851395718072385586) (lf 1144000075715117084))) (node (node (node (lf 1597587) (lf 1035927976698888232) (lf 1597587) (lf 1597587)) (node (lf 22542605918217) (lf 8486511190180933402696) (lf 22542605918217) (lf 22542605918217)) (lf 14698569875) (lf 3178773)) (node (node (lf 81605370723245044590002182) (lf 12885426220) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1387172460461703188) (lf 1144030862041186388) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 1826911) (lf 3211601)) (node (node (lf 10256632915856606773254) (lf 1035937872303685684) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115624206496) (lf 828753600028393480) (lf 106115624206496) (lf 106115624206496)) (lf 1071983720075411622) (lf 3506557)) (node (node (lf 12819095707) (lf 1116992771199778870) (lf 12819095707) (lf 12819095707)) (node (lf 110514274869385) (lf 765702103586127908) (lf 110514274869385) (lf 110514274869385)) (lf 8121147447) (lf 7822239228152575868956))) (node (node (node (lf 13221568645) (lf 704552) (lf 13221568645) (lf 13221568645)) (node (lf 24741897609229) (lf 139652204838996) (lf 24741897609229) (lf 24741897609229)) (lf 5839151175) (lf 3522845)) (node (node (lf 3288473613) (lf 15435874348) (lf 3288473613) (lf 3288473613)) (node (lf 135802505322647) (lf 126450683117654) (lf 135802505322647) (lf 135802505322647)) (lf 1008928926708908190) (lf 3391835)) (node (node (lf 828750302433935496) (lf 1144030862041055284) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 15235375299) (lf 909801898499457032) (lf 15235375299) (lf 15235375299)) (lf 61030076604459) (lf 9328836660)) (node (node (lf 12953329821) (lf 109964048269376) (lf 12953329821) (lf 12953329821)) (node (lf 119860392116362) (lf 909828290939273254) (lf 119860392116362) (lf 119860392116362)) (lf 16712122552) (lf 10469851164))) (node (node (node (lf 1122313) (lf 6711590952) (lf 1122313) (lf 1122313)) (node (lf 11879702695) (lf 15033253984) (lf 11879702695) (lf 11879702695)) (lf 6510256201) (lf 3309873)) (node (node (lf 14027071633) (lf 139646433148972) (lf 14027071633) (lf 14027071633)) (node (lf 11946770586) (lf 1117012562409242714) (lf 11946770586) (lf 11946770586)) (lf 123709957996704) (lf 3506533)) (node (node (lf 1286173) (lf 139646433263668) (lf 1286173) (lf 1286173)) (node (lf 56630687899719) (lf 1071933684510949388) (lf 56630687899719) (lf 56630687899719)) (lf 140203773452463) (lf 1008922874092453972)) (node (node (lf 15235080355) (lf 8486484164185122619456) (lf 15235080355) (lf 15235080355)) (node (lf 16040730831) (lf 891809490222497840) (lf 16040730831) (lf 16040730831)) (lf 140203773386943) (lf 9150566931048665137180)))) (node (node (node (node (lf 1106053) (lf 5771788328) (lf 1106053) (lf 1106053)) (node (lf 56628540137507) (lf 9150539933640156676168) (lf 56628540137507) (lf 56628540137507)) (lf 1728595) (lf 3178765)) (node (node (lf 9887580933094851559428) (lf 426028) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12953460881) (lf 981901273710936148) (lf 12953460881) (lf 12953460881)) (lf 122060489244874) (lf 3260741)) (node (node (lf 46732801187861) (lf 1008906378532012084) (lf 46732801187861) (lf 46732801187861)) (node (lf 140200551833759) (lf 675614717875765256) (lf 140200551833759) (lf 140200551833759)) (lf 61029808136231) (lf 3375481)) (node (node (lf 6375612447) (lf 954863182332723254) (lf 6375612447) (lf 6375612447)) (node (lf 4899528713) (lf 828753601639006240) (lf 4899528713) (lf 4899528713)) (lf 1859795) (lf 85767678689308))) (node (node (node (lf 1409359877) (lf 981890277923356712) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241161) (lf 1035937872303915080) (lf 57727112241161) (lf 57727112241161)) (lf 51132995624981) (lf 3162391)) (node (node (lf 1695889) (lf 1116998268757737516) (lf 1695889) (lf 1695889)) (node (lf 34638307581975) (lf 1144030862041235540) (lf 34638307581975) (lf 34638307581975)) (lf 69825498701903) (lf 3342673)) (node (node (lf 12282224791) (lf 15033172020) (lf 12282224791) (lf 12282224791)) (node (lf 4765294659) (lf 747672311913824264) (lf 4765294659) (lf 4765294659)) (lf 66527500755045) (lf 3408255)) (node (node (lf 14966841503) (lf 8486484158687564480566) (lf 14966841503) (lf 14966841503)) (node (lf 936859236700815496) (lf 101166076461092) (lf 936859236700815496) (lf 936859236700815496)) (lf 7986798679) (lf 105563585773596))) (node (node (node (lf 11074183301) (lf 15435874344) (lf 11074183301) (lf 11074183301)) (node (lf 1351104630041640972) (lf 15435874390) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 7986667591) (lf 3277089)) (node (node (lf 5435957257) (lf 116554004594732) (lf 5435957257) (lf 5435957257)) (node (lf 12953526455) (lf 139646433312854) (lf 12953526455) (lf 12953526455)) (lf 1843297) (lf 3293533)) (node (node (lf 101165808402568) (lf 126450683002932) (lf 101165808402568) (lf 101165808402568)) (node (lf 11953868501719538221060) (lf 6051198665889813790732) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 109412288176132714901618730) (lf 13422878792)) (node (node (lf 12953329809) (lf 123158187999296) (lf 12953329809) (lf 12953329809)) (node (lf 5436465223) (lf 1071957877524906022) (lf 5436465223) (lf 5436465223)) (lf 1007723) (lf 8265096193911231774748))) (node (node (node (lf 9740205152082650513412) (lf 119853479051304) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12819226795) (lf 868452) (lf 12819226795) (lf 12819226795)) (lf 1549291054145634376) (lf 3473717)) (node (node (lf 1812111379) (lf 1144034160575987756) (lf 1812111379) (lf 1812111379)) (node (lf 69823350956063) (lf 1117015860944076896) (lf 69823350956063) (lf 69823350956063)) (lf 7181492323) (lf 3424615)) (node (node (lf 18143888187405) (lf 8043645207327418089526) (lf 18143888187405) (lf 18143888187405)) (node (lf 127007083520195) (lf 6493992585651732906004) (lf 127007083520195) (lf 127007083520195)) (lf 16040730801) (lf 123154362876000)) (node (node (lf 29139809902627) (lf 105560230625344) (lf 29139809902627) (lf 29139809902627)) (node (lf 14966972615) (lf 882809987549134910) (lf 14966972615) (lf 14966972615)) (lf 140203706269886) (lf 1144000075715608604)))) (node (node (node (node (lf 1597573) (lf 126450682724392) (lf 1597573) (lf 1597573)) (node (lf 127005875298467) (lf 109958277021768) (lf 127005875298467) (lf 127005875298467)) (lf 6107619411) (lf 3293453)) (node (node (lf 702640716170477700) (lf 139646432870444) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3557187619) (lf 1008922871475208276) (lf 3557187619) (lf 3557187619)) (lf 999919527894007962) (lf 3227975)) (node (node (lf 10537312403) (lf 981890277923356724) (lf 10537312403) (lf 10537312403)) (node (lf 175926223028256) (lf 720650714149552136) (lf 175926223028256) (lf 175926223028256)) (lf 131407143526599) (lf 3539321)) (node (node (lf 4228112407) (lf 8486457137089800208438) (lf 4228112407) (lf 4228112407)) (node (lf 7047028805) (lf 999887085186564128) (lf 7047028805) (lf 7047028805)) (lf 991349) (lf 864776894657495068))) (node (node (node (lf 2483134469) (lf 1144019866924613672) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128457) (lf 1117002666804592712) (lf 57727649128457) (lf 57727649128457)) (lf 51132995510293) (lf 3293463)) (node (node (lf 1695879) (lf 109957874253868) (lf 1695879) (lf 1695879)) (node (lf 11437512780695877238806) (lf 119853881704534) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 123710025195727) (lf 3539285)) (node (node (lf 12416376981) (lf 16643981364) (lf 12416376981) (lf 12416376981)) (node (lf 13356277955) (lf 101164197412872) (lf 13356277955) (lf 13356277955)) (lf 66527500754985) (lf 85771235917852)) (node (node (lf 10625612834976808796176) (lf 1008906378800791606) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1663051) (lf 936838889426518052) (lf 1663051) (lf 1663051)) (lf 16712130791) (lf 8265042150715703230492))) (node (node (node (lf 73735) (lf 116554004594728) (lf 73735) (lf 73735)) (node (lf 3288719399) (lf 123159932829786) (lf 3288719399) (lf 3288719399)) (lf 52232641372183) (lf 3162411)) (node (node (lf 9731940489) (lf 1035944469373550636) (lf 9731940489) (lf 9731940489)) (node (lf 136352328261814) (lf 1008926170412744794) (lf 136352328261814) (lf 136352328261814)) (lf 6510338081) (lf 3277151)) (node (node (lf 85232590831888008332066826) (lf 119853479051316) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 117111478853827) (lf 738667311682322444) (lf 117111478853827) (lf 117111478853827)) (lf 69826438291503) (lf 14228217940)) (node (node (lf 1335331) (lf 136352327729216) (lf 1335331) (lf 1335331)) (node (lf 6375989323) (lf 882796793409601574) (lf 6375989323) (lf 6375989323)) (lf 2089087) (lf 981870486714236956))) (node (node (node (lf 900799099506311300) (lf 123152013983784) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040583343) (lf 136354877866086) (lf 16040583343) (lf 16040583343)) (lf 1794139) (lf 3424567)) (node (node (lf 10134659219) (lf 1117015860944044076) (lf 10134659219) (lf 10134659219)) (node (lf 12953575583) (lf 1117015860944126048) (lf 12953575583) (lf 12953575583)) (lf 126459072495778) (lf 3359083)) (node (node (lf 10478164982626875817996) (lf 8265042165009354391606) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1035937878814244998) (lf 738672809240461334) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 974947) (lf 85765396955164)) (node (node (lf 55528894308389) (lf 119860189937736) (lf 55528894308389) (lf 55528894308389)) (node (lf 1513254010252492816) (lf 999903577860980798) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3260675) (lf 360488))))))
set_option maxRecDepth 524288 in
private def p22651 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x103e2ec840e8bcb17542f2450b8b42142a281c5a10a0514162d085048def1c7438946eb8e3a1bda33fc71d0cfd1b9638e86ea8daf1ca436b46498e5219222fec7150bf91b1e38a86fa8d4f1c5436346338e2a18ca10ec721043917e639085f88d1f1c84353468d8d1e1a3233cc68f0cf119a634786688c9f1a3c32746d58dca1b5235ec6e50d791936372864c8e0b1c3438246f98e1a1be2376c70d0dd9163e39a858e8dff1cd437f46f38e6a1bca342c6850e151b8e34286e28d971a1436546b78d0a1ada34cc6850d311b8637087088dfb1b8437e44258e0e109236fc7070dbd1b2638386c88caf1c1c32b45fb8e4617ea349c7230d25177639885dc8e1f1cbc2ee46d78e4e177235cc72d0bb9180e39585dc8b1f1c3c2c744ad8dae12b2212c6b90849005630180148bff17fc00a45fd8bfa00522fdc5fb002917e62fc8014992303ec0308c9099ef064467b4cc98bb233222f3c5d50bcd31560468c5498a702346294c2180da3082052c0890149088e03582228797023c1e543cf811e0f3a113c06b044d08960358224845301ac1144249811a09221bec06d06f904e6034813881470224051407f80ce01fa087c08b021d05b6045816c86ff01b41bf438180da0e0267dc5bf0b9930d61a38c34845701ac1154cf984fe32b267bc08301ee05c40ae4cf584ae33ce33b86678e1a199a616c4e71859027e04480e1013d33c6356840085230984148438380da0e0a677c1ab09a5190e390864299db02040678251007e025231bc6370e423352675c08b03623372674c4e507f9339e080803299cb07fc60c4ce3834e031a670c135022118a605980b709a9121e033804d00fd120e2438483183502be31480ae99bf03c41f580c699bb03c466dc3ed018d328e65180988c6b1c1c31a4cd9863606fa66bc69b0c150f3604783cc99ab1ab42014cd38d3a1aa639186a88cdf02bc337813099a3038c66843d1811e0f42668c06b04de031a667c39d07f933361f684d4993b16ec60d43cd87d20f32643c0350131189e05786270c1e01d2316c62d015d1c4627084d08c47183c358421d8c4602ba108c2110439196e39487110b1d0046069823304be004231fc05f00760e8c039429386360a4a10dc4e10805004602f863f0dc2196c10d8011000e321a31fc05f0c2618fc64e4c8b815e322c0e24c8f802a02bc64785fa8cc31b8433046958e2a1a52352c6850d49328e65180ae8c4b189405744d1815e100c26886229997183c30d4cc98942107c258848a998f12c457c4245810a091265dc59f19753316144832299871adc342862086f701b41f5833f06f5027604480e3013933060ed84f0997f172c65ec5dd0e321ca4393465d8cee1c3432e4cbb8b52172a65cc7370d9f1ca4367471b8e3a1c6a315c62b015d32de20684f0996b075419745e78b6612d42f34cb389e632c629b8c188c6318c4391860c995f106c60d4cad87de031a650c0df1941197e390865e99571954307c7150c1d32a604783cc994f16941568c770b95028604480a08c331c8c30c466b8cd60a3a60dc58f0bba306c38746098c12179a652c59f0c1231e204ec0530139328e31187210c2d328604480490139327e31380ae8d3f1c5434f4c9d80e200140974c9b811e0fa40634c998cde02ba31dc7150c7519be31d87150c4d1806300866e992f1c8431b4c7f815e31fc3054c958d361942649c089013d32460cc812e8c8b1c8c322469b8e421a6a647c7230c49323632881c0991731fc3284c8981660a62643c12f00e2321631b87210c15320e39186309867023c6194c818e6e1c0639487008423196c05786010c550826104801d042119ae057866b18ff1c843114c2580da0cfc1bf4207803e00c41034733809e3092304c7330c121c9639285dc98fb0fdc26a46838ac617ca303c6070d0507be0f681ef0b3931ee16e85ce98f316a46354c778e3219ce394867298eb0a0c18e4c738b820b6c2e74c7183ce00ca637c5b50bcd31b6343867b8e6a19ea635c5d50bcd19d623588e88c0b19d418f86050d1531a639987350ce1319e1578c378bba30dc33a4c65853a085415d47138e26163a35dc71d0d75318e2de85f2864b0c942bd46cd8e6a1b32630c1d509e1317e302867f05791b0639a86c098bb0bac17682a90491316e3258c598e3a19d262bc297052a031a27fc02d005e13fa62ac1f304f20922629c275049131462da82f50575313e17582ef011a079413b8248989b0fdc6154c4b86020baa624c08f07e20d1c1e84c41909a29342a28a46969331045a883951691311e0598c45816e133a621c3f7036a133a620c3a5071e2d2a61fc06d06f530f6004800500020f5c1c7845906e204c461dc6a10c7b1c1c31e40bd817a02fc0194c398bba1bac61bc71d0e55079e0f381e90b3930d603683f106f530ce1f983d0986301b42e685bf070530be1fd80c6985b0fb4615c1ab099d17462df85d098530f5420046d98e421b62613c5bd0b9d134639086ac8793023c1a083c8899b134406184cc984b019c07583b300fd308e03383eb07620df21e4c3e9079130861f583b106f5307e2ee831d0e4e1ca43444c1d8bba1b3460dc7350e4930662cf85cb0a0a305e38c86e98e521ba2207c4a10915101e203840f018d305639a8732821f043c0b6442b885210ac019422b83d609d41154c1389421764258841f0911) (q (ReplayFast.packedGroup 6 0x4c2711c365079138860bb8e1f819a025a1b2cd6d06c9387631986469a2b00f40668d149c370adc0084e1984a20262371c4bb0dc61902200c6b70801385e33c82b298ef172c63b82ae96870e541cf8b429c2b0e841d58c049c1b38541cb8e1507560e841c2806d1c1a301270ac38500da019c01280171c2a0e541cf83671685385670a83851c19385603680671c272d2c1c48b46842308b41084cf1843a33c2708c583055d383e1d383ab18112cf6350869f0c7a327c00681308a672cf459b452f8a6616442974d1582ee3452706c025002e0d9a05fc0bf004a0f2a705c33d0781369e0cc8da69c1319cc1564e078406142a68ac0971a2a046a702c03b00e60d661ac8e038d26183216cc5c105b2173a683c29d1a0d0e3619b838c9c0305246b64c1198de0ab2606cdc50559302e349835697d316f42e64be198162f9c5f0850f17d1302e6088c0b0a223032608c5130a2e30426ffc2f50df637f618e8dfb8d1a1cf259ec22d16792c8e11a8b22974f0c041974b27974e08dc5934df9846608bc5d8425f845e2d42108c25f042137de19b838906e137d63f1846b0fe1321e1fe8c870d6137ce00f8025005600c421584488d570f541e083570d2a1aaa6f8c34107a137be2e285f28c5701840d0862a9bdb124c6244deb821604e26f4c0df00fd379e1fa834f079537961df849a9bc71ae438285509bc31c6437485029bbf158c2e185f08e6b0ee439a83bc9bbb13d42814ddb8b8a0c142fa4dd98352363a6ebc18b19c606226eac4a1096612226e9c2f5063d029602a80a49ba32f0c5e7854f17ad373e3018c59055937362dc84f71835372e17986838b861a0a6e4c4cf0bed371e2828dc58dda19da6e1c29d055d3706092818c9b7302240458db89b7f044c0c64b5796e605cc5ab4dbd89ea14126ddc08f0116130424d4db983aa062a6dbc08f011636da35fc6790d7d36de213849c9b5b1ae4376850298bf317c39c4ccb8cf236b23b0c03500e6332c383475f8ec211c43af4db5839e0cb26d9c089011636c60e8818a9b5f1bdc39c4dad8e3e172a0f9c1f103e616726d5c59d03e60bba6d4c08504ba18aa6d3c0fb0cdd369611f8bd49b4716c42f24da181da367e0d480c69b3b03b40d580c6982f305c2e54cb989ea14225c4cd8f018e022c1774b839972122a160cb87171214445c142b98572160c1604d9b806a025a6ccc4850781365e2a783c29b2b03ec0ae4d9384e20a626c8c62307fd333e0228cce9b1f023413b80c69b1b10f423b4631874210f403986310235362e2fd860c8cdf01843374d8980b600ca6c3c1e3049e09126c2c4fb0b8e16726c1c3e50a1e0dca6c0c1ad020e04e264cc193193204ca6bfc5531afb0bcc12182e89af731643454d7985f60a8c1744d7789e614126bac6f30dcd35ce2e085ce9ae309dc18c436b884e11121b1c363003e0daa6b7c29d0cf20ab26b6c427088d35ae213844a9ad30a7417a82bc9acf1ae438285548cc71bfc3314d6586a611126b1c16509311236259848c9ac3109c24b4d5f837213aa247c4a3091d35762b58569018e074c20984ec9ab715ac06341d383a6071c0634d59824a111a6abc1e50491355604380851aa505fe0de817e9aa713d42aa448f8836123a6a8c08901c2031a6a7c0551925353602b820c9a5b03bc6964cdb835603bc66d4d4b8076035411f83a300e90e3601d838d06e6335c0394d498036324a010c08b098a1304063802102d9351e248810e9a8b01540504d4387da134a292c02f020604141c1851f0a4a16721a5c34b069216721bec3eb06f935062b485f099e733cc1294d3f87b2087269ec035073a34ca69dc3a71a7301cc69bc6150d6e100a69ac175012d338e02880a080d301a46714d339a1a01ca698c4f30a1134be06284149a5b139c0ee4d2b87b60872694c0511925349e18c82a305dd349617f80c69a4709c40db8cdc9a4306dc6174d1f866e0dc268ec0ff027133e60d9806919f1346e286837c9a330fdc1c14c2f84fe30ba68bc3f707013456319861a9a270cfc688c3f7187d343e321815e80e300d40384d0d8c1a186404b44058d6e1012685c41918dd34261f58c3e9a0f0ab433986890639341627281c09a0704c431e85fe9a030fac20a4cff867e30fa67ec33f06c9337e0188366991b08746464ccf887a046a652c6350bfd328e19f8382841f079c1074c878c1e01d2637c58f0ce11cd61f583828e6317bc13f83188e5f30e4284472d81c20282395c0e501411ca62ee87278d1a0c7a1a2c34506861672391c19d04391c861ed83fe8e3b0aec38ac67b0ce1027e0288187013d1c4e0408ca28423018c10846098baa1822386c0d7199d086e1ec821a85270984149470b8baa3292384c06d19bd00460c980108e0f020464346fb8baa31ba03ac05f00e901c602f807080ef017c03b407380be01ca03cc05f00f1155e2eb85568aab175c2aa45538bae154a2a8c5d70aa112362ec848c8913176424445078b42141a284c5a10a110576041815c8133020404c415f8106057a0b0c08302c10dd6032837486e701941b94095810202521e1c08707850dc6032837082630184098413380c204ca097c061025d0f0604383c0812f020404b42b18b4a0ac2157c5a5055d0ace2d282b28883168c22042ad8b4a0ab21e2c0870789172e2cf85ca8bc717542f1448f8bb2123a245c5d90915) (ReplayFast.packedGroup 6 0x1c3c30182430c9a3164723815b02fa22bc24a8dc3114522be0dc84eb115d0c861df8321119939460ff880c8643168c46788d50f26156c2558de283e33c7444b81f112720efc72887a309560c847688f21127d3b462d18ea9902a07f47544321895625042eb85a3077e2474732870f0dae0bd4121864d0d12391c0ad8321126e3bbc4998465124539462d189410f4612ac76841f19e36243c78e89390b8e3ac41df87a3095607c46f38d0a892b171c0478ee71af2125472881f31d6600ca78dcf1b112d3c862df8c7a9e3f12d42f14f1d817a392278dc93b077e3c6c27b85510e061b9449c8e3710293c6e4a0855b1275342e758852f1a161dfc6bc4d0b8b8e3ac4295852f069e08841e580b707d222d614c857a916305a418984990b2617d2450c1170bae168c45b88b5114222c46e185af09ee0a7468548c39e36119c23288c29e3723b423988ba9d2b0a742dc858e9acf1c046a942598d1a19a433c83231d2a096263ac5a50bba1a3433c82ad0b160a6c6b3855104861564174857b05e631d274ac17705652a7e74a8a9e9e3337141594f1788d6250a78ac46708e6286a789c4f50bae168c14e85b51df619dc33886ed0b1e10d465c4f118efe38ea787c2b3055e16342c184410a02172a190c1bd02fe09341904cb18b7232c2786c5b90b4214dc65f4eb59d6a3a32785cdc311553c266e1898c9d5724fc49c85bd1d5617c2783c93b12723afe2d58ebe9e0b291c77e89849e0717242cf8a470406310475348018b52172c2a288009e030a0c2bd4eff8fa60f1c3e64efd84063bee14e82ac9df3168c2eb86030dca177433c87cb1def080c72b843d19713bd654282030baa385e70b85dc9de7175c5438a7f1de31ae438283c69ddf10342744eed94f233ec53a4eeb8bae177433c8eea9c9f168c2ee8679022e393c1598473040613a42068a029dd729ec72bc2030565393e08b84710566080c53548af919606f445743c789ee156c2a841f18b4625047688de30ab214aa05ece4f1ca2395c3bf808f1ca605940c580c501860f1c05e8499031a31740f88593027605240e782d306313ba662c84ab0f26080c21d82b29adf35bc2ee4ee785460bec1754ee583b613aa727c02d005e393a770cee10f863b8e2548a449dc3129c25587c88f8b1f4423387c49dbf11ac3ea4edd837a1ca2769ca450ddf11ac52046bd8dde1bc433c86bd1da60ac276dc3e909d1357e6af831e9db3119c5294ed788ce254a76ac46314b53b4e2c684409da324e449d8ecf8ab6378a766c471126d3b2e33d82ba9d9310bc0b584989d8f07fc6bb4ec588ce1f8a761c59518953b061f483ca9d7f14dc2e54ebd861e3aee2e285f49d7329e475bc47114d53ad6233847309d2103450f4ad195a22bda759c2a31b093ac61a383f107953abe1da804f07751c9e63c87270e793ab60b68d269c7f38fc2fa47e188ce1f82755c5591bc53aa62a28ea78bae13d4752cc390a09378e2eb84f51bc514f62a4853d110d3a8e56f846b157d3a862d984b90c1133860908ce09d3f030c18c4ce7811e1114223834119cd2aee25a8aba9d3b0d042224e9b8b3e16844b64e9981d601fa74bc4190ded3a562358a8c95a3118c568488f8a8a223a749c5b505ea1792748cc1d091d3a3e2338473143d3a362388e8b88ce2b22744c1ad020e05b2737c5d51cdd3a1e38c85ca9d0b2c2457785d51d051d9e3b387029c231b5c301871918b238442e54e83983a39f2740c5bf0a5539fe33882ac941b11ac23a8a0c9cfb106c6ea4e7b8b7a3502548ca1708d22a4273cc4b9158d33962a28ce49cef11ac4aa4e759c66055a739c29d1b99155e27b855b0aad25ce33c82ae92b325cc2f389589ce306940634e6f8dae1c6465d4c9980c232626b3c5d71acd316e62d82b29cdb16847324e6b837a05f2734c5bd0be92886080812a88df11bc23884631441399e0d281dc9ccb175c27a8d669cc711c4231895a990f035c6434e2f81ae38ba6f0c5371bc11aae19c86aa9cc3034c0e0402183620082292c3f90a4930be0448c2e9c3300fc70c4e15872e38526d0c0d1012d34f61388da0891b128424642c381a234f210dc0db04350a4e06c829283db07b4161479187aa1e4272fc1b11b5139760718d4e9c4300f47104e5b85ea1bea398c1b70e6134b60d58d2c8e0f032c3834de9809237a272cc1b11a8d395e7228e510141395665483cb084e0d042254e5399520f2c1a68d629ca3007400f8e4f849203141e54e4d8be217dc2c982e50931392e0b2849a9c930594723c4990b360bba722c0b5016e1d36124803107951d2e3a5874c9c870fec13c80c69c8304942254e3f8b2a0ba271ec20304ad38b608982b28ecf1c6c2e5476382ca38b23a5c763010202143a582030ece095c3318d549c770a8c1684e39860a37ba71bc53b03fa35da137c26f04510b0e16182269c6b16642984375866e0dd2719cd1d02b1383e07280a28f8f128c25587c696932d241cb8e0e9c630d544204c2f80ce037c6174e2f874e33a2105c1e5041538b621384989c5716741a28c5389fa00ca3c8c33907811dfe0f58c528efb1df43bf879103fe1e623bfc1fb03fa1ea23bec77d0f1a080c3bf4de18b5613cc6f085ca84230a7460d41e183c20842200c1c1080219626d4c49302d919860c980d90cdd091612286611b5138a62238e278b261732712c1a108be))) (q (ReplayFast.packedGroup 6 0x171c71548e18226111a46eca7309521f4a381c1bd1ba5123e49b84a90f4507c62d28d6e82fb07c40be8a4a869f0bd460f42138512307a0bec21303e205f44988c4919520f3c1a083f5069e3a04062803107d20ed412485a51cf6175c1df8a4f11ba292427b85b1078e123c470870305e60ba414d8ab091bb23745718aa910ca151c5094ae38b4a175c7784ab18dee120452148dd8b4a175c46e8ef10b4a2aa43d288de91c3156c1e38c811b4523762d28aaf0f4a238a400c0b711691d9e5588a428da3316477d46cf933212844cd453585ae38ea109c6cf11c207c40be8c4919520f3c0628031005e007c1a78249149a35e449889850b5e0a741fa8d79016e028406180c5077e1d9c29a859505d20bbc179816d042619cc15781130da1084e33e82bb042614ba3b3cc410b961c643398f0511ba238c3b388de8d9f1b3c0f889d08d9f1b3c40081f102fa32a41fa85f705e63b6c1fa83e90b4a175c5218ab11e02307a400c17d15c620023b3c5a90a6e1d9c1e34afd85460bc257dc2f51a0d27a660b8ddc900305f40f886cf077e32a41f4880113d2279c23589e29003291c5268a43156216942eb87250c061bfc38d8c75040620044714ab189422912367c1f11261123e1e38c810bc507c60f8817d1562123a351c2891a0d123e0f8817d19520fa46a08595091e13b41e780311952031412480c3005e0bbc0e8816c891f07c46ef86a302fa32a46a085950b4e0f3c01880c504920efc177815b1d722a0c247853708e22bea247c5cb0e321b3c2478a648d4705f43518ae3879a13a2558ce7b195123860be88e08ff7080c0ff87fa91c30c042fb8e3f07ea15ac47083d08d4707c40be83bf19520f3c0628d411cf600c42ca824905de056c351873b88e23b62351caab0bae168c7488a668643128c5304259987237720f8c17d19520f3c062803104920fa412c84ed0186076c01781d103e109660be83bf04b20c8454245578dc21a8a190c5d51556168c5378e8314c909660be83cf069e32a41fa8c490aae3a04062803104920efc1908afd15561cec12c85d71556168c7418a6c8e77168c63c432186422502368c1cf031d0c862eb83cf069e32a41fa8c491d022aac06180c50b460efc534841b06420b644ca8e731501155e0be8aab077e155c6588a6e8aaf0efc0be8c4919520fa41fa83cf068200c4062824919662b8c55580c30b461cec2ab8d790da2299c3e68e7d14e11b4627a85d71556168c2d48ab108361b4460d829d1315342e27a85d70b4608444544ab188e2297a2abc03104920d3c1a68c490aae3acc18c82e90b2a14d611185348e771cec2388ab095c72b8c49f89350da224da571cae312d932ce5398471150d32c62d184711d092b3625184a715bd096620d85d70b4613dc2ad85b1078e096438187370dee2b342f24c799d9e298a57eca6114d629d425985b104b21cdc2f143218bae168c190870f04861b54247815b1a4e0bb22abc3bf0bae168c2ab8c7919623bc457e4cb18bae168c7414c798bae3bc45764557877e175c2d1847118f2106c35c870f0e0a1b541e38e790911096627b841b0bae168c36787010cb6123c12c855698f3175c7788adc8bc7156c2d885e28f9b175c60e473b95d2128c3e646d389722b12368c41b09ea16a42eb85a31cfa12cc36886d30daa1bdc382873b0536354c6be8c7895ef07f460c4ae388e22592566c2f305360ba2558c3b508e628b2555c4a3094e297a4d0c4a3094e2b8a4a5c46715992386018824884b3090c12c47cd8bae168c57b8e8315d11e961018ea6864339b453d425982b60a6c17741f182da3ab4176417d82fa07c46ef8ebd0642359c3e682590f2a1e943ec87db0f5e1f7410184f519611f36470894b15562ac44d08ab5040616e46594259926229346ef8a47118a29244c285b90f9907c60be8a4b1e3a05f43e18d0b03e205f452388c50406293412c89d105b2261414e8d5d1dca3b8a6aec5d70b4a373a12cc4f50bae213410185a50512096437885dd0a0a3b8c2a38eef13f5342e0f8817d118a291c52785a90f9922be38186e51aed1f3610184f51832150c4fd8f031dde3b8a0f8c93102fb07c4190817d1d6a2a0a0bec1f11ace0c840be88af1aba1f4475e8ddf017e023c68584f504061f326b3ce491ca60fd472647cd8f9a32c43d64d0b9a161f2a6aec8d3017e023c6ae85d7017e023c75e8ddf0f26233c45188c31e1a129c4654d5d8f32342e4618eb6915f0c846ef83bf115d230e4588e491aba3932457c93f12721e8c7838e490e32090c6b348a1817e023c2fb8e3f07ea15ac72280c6864316f47348e7b0be20f2c6f3834d09320b8c2ce417d8956175c0f88ebd0b460efc19081170e1e180c3268c5902fa395c7844551853a264a0bec11709563af46ef85a31e1639946f182430ab2391c71f85f102b60c042de817d114206e47358dc3118622a420684ee864312ac2eb8ddf0b461b5c38c8f071d5507c678e81f10f9e12ac2d18a77127a045c77a88d083e30c840f88f1d115e0efc72787cb04061f4c77c87cb09ea0efc7748f130e061eb42a885591a15393e3e587cd1dfe1c0c3728e370f0922be0f88321115e393c10181170956175c2d18e169c9f12ac2eb85a3077e1ae438283c71c9e3bb2457c1170956168c7754321919a3c740f88321017e1e4c08b84ab0bae168c76483bf1cca) (q (ReplayFast.packedGroup 6 0x2f450684d31ae202dc16d80a105a604ec0c5449b9b56300a0bec17d093502f60b280bd09353aa60b28d63093a283475442598bae096254bc4a709422a5a77ccc0d1b792b9e2ec85d715cd307660e8cc88a33085428c47cd8f9a332277ac3f3099d3bce1018dce9cab12740928e549d4f3bec0fd8844993b0a7420f8c9c8863300c177802d006210c40f94dd78b423a9a193c5d70e1d0bfe0b282ff064e375c05b8e4509a6392a6e4c0c504f23722778c68919893bb6641869c9dd71b342454a658bb2175c5324ee98bba19e446489891df607ec4284ee39d5212726b8c2ef1ae20baa76dc02d006210c2142c28b050a02ba76cc2891bfd3b5e25389309ce70c047394b098baa175c5844ed187e60f2a767ced712893b2614e8c6695573b5453847678b2a17ca396caab0ecd06360c4872d031938366bc877f0b8a0bea0b1ce4f02c63832761c5d90bae2b7a706c30f1d7a37bc2b484ce95e3175c57847579c1a1d5a67accf5055936fe2ec85d715312b8625384a315c12a46144831c94672b8420d8aa4941b02e46df4025804a36fc754802488df28cc2378a0d15213a1674282e883eb008c0fa8247018d28ce7618f1514653b0e5458aa508da283a75cc08b0052300a519ca3308ca2b2a75ac9611d5b11ac4a84eab8b5e16b44894ea987e6134a74ec08b011a0bb2622c301088e164c73485f3188a0fec6154c45831e06246a28163188931d618785c518ea0ba40a18f109d2323d466488ec9d0b0aa415580329ce70bb4175808d0b2a39ca633c5a518cd3a0e7618e689d030c041964e7d8bb21c943668cc913a539ee2ec85d715dd39e625089889ce70c0462e82ed1cdb09e42f94e6b8b5a16bc4d34c7585460c3c2e28c7505a931561748c550b3939a618085f49b470d041e54d7f89ee156c6bf8da29ccb11ac52845359bfa179217dc2fb0a69394e0fd82ac9beb14c42968dd587f230fa6dfc0c1036e31722aace9305ea37f2246c2f306450f1e25085d70e4a1b3435c8705096612346ea815b0b1216042aa860904860f1a191c5c1054637d212ac6650d160c7419182f303720ba40c7824301220952578c5d50bb22bc212bc5a50c061ae462c86670562095c0488dbe9c9f0a8c18782ea9c9b0a8c18782e89c9307ec77d4df585d21dfc6fa4e479af20bec7884e2d997638ae60c87190b1638226b7c58318190d36012834c9acb080c6b748a1894229923f6c4a909421fb2325c125089900960be88a1004a192c571c2dd0ba5193e6b28508804b0094537864f15051f3e7168d6c8c9f11ac52c464b804a24f40be8763004a29bc3e784270932056c57184a90c9638ac4ee464b8b4a192c3278c590bba161c1574e2b895239aa50fc46b08ea287a244c41f09110096012834c8f4b080c3d24abb89662aea457c4a114c100960be8427004a3ac474e83cb07d222bc6b685d302960eea6fac2db1c75378e10181ff100d35f653384a114e1357610181f09967171c27e859c98f3080c0ff880a98eb1dfc1744c0385de0bac13b82489563257c2508964879f29cc2508a68804b00941a6c17d079e0d3474e47978b521e5a451c20310091e5e2d68ac2892b1634326448f89421e221e3c2f305d902fe1d2839f072a300a012c3c7127e16941e3817d084e00942eb83bf091e29e427a80bf0c0639b41218d79115a0a7440581ff0c9902fe0be8025078e3b24213849902d21e5c53c848f017e080c27a85a5084e175c1df86031de6193424a85508f4b180c326cc590dca0ac46598508891f1d8c4508ca8878f0f1c0128897091e24e42cf8ea8878f0094247817d0c9a02fc2138ec90bae0efc63a83c7092a26342cf88a30f4a151441243c78bae167c35c8705078e180c62c8a751cda090c6bc8ab098eb167c3018c5911c2370a558c98f1dfa233a326c427093205a43cb8a7b0b3e23543d2854510b9123e0be87630c9a2284247464d82fa228432648dd868201641b3464d8c9a05f4213849902d21e5c3b18c1711ba16a4558464d82fa109c24c81690f2e02fc764876311421932457c427088a0d041b380591ad92286213844506823b6c1e5464d89521934539479786022282326cc170952232c10183bf0c9a29b424a898b053a0ab433b86ed1ab9193629b88af078d00960be842709321d8c3268797004a32a23cbc17d0ec619343e8864d13be05f42138499004a193449f8a71084e12640ad8c788c9b05f43b1864d18ea1e5a6b3c46d1589349e0fd887e98eb109c24c802518ea305c21384451ada0d4c089877d19cf3c6465c4c75982e12a446582031ada35740898f188f2f05f421384990ec60094247464d82fa1d8c673842709320094326859f0bae180c37284271bea11146ae835308d632e410187968c9b339c0be85d7084e1264012864d13b2167c30186e5088a0d4c3fd8cb88c9b167c0be84270932056c2eb83bf0c061c3c36b86e50c9a1a2463a8de30ab2349c6aec427088a0d4c6ee8cb90a8a080c4034d27837a39ac1918113050639541f4857a98eb29ac213849902b631d2673cce702fa1d8c3d14ce782fa109c24c859f02b6175c012870f0c9a24dc63a891c804b3b6c1e58031004a007c6734cb386a6044c2254cb19b8e0aca654c7d1095229c263cc5d70b4a1c3c3268c7591c239aa61cc0d903c1305e53584a90f952b8e0898d6c956313d467287849427) (ReplayFast.packedGroup 6 0x95e12a802511460a0c0ad8256850712842ec847f0b420bec141820311da107c2dd42fb8b1213d43778ad4850712842ec847f0b42180c36886be84af009412a88a3094217642d082ef0486095c27a8283040622b464e88ec84af242c12b89cc8507228c25085d9004a16843018c5905063bec45642838aa236aa12ac2550eda00944f38e7b11ea2bbc56084f50506258410184b5078e26ec6bc82430efe0bec2e38aed0ab6154c2f143c789ea16841e38d7d0c050a0e012876d13ce23d43518af30406312c1808e0d05d226ec14e81cf05050956012876d04aa05944b088f5040604944dc425584aa1db401285a105d6126c1798ac1096a16cc6be860884ab17b412a46a38eda00944f3896084ab095401286a302ca058c57946a38eda0094727849b15e509563b680250d4605944b08e7b11ea2bbc4f8887b13762b043b184f505120f1c12a46a38eda0094175849b05e6258447a89f110f626ec3b186a293cf059424d47638bce25822f6c1250ed9126e17584270ec63aa42f6849a937b16b42d789a48a131b9428449b9804a2bbc47a89f110f60a2412a86e5137926862a28af692a71db41588471149d07c678981f08edb00943b68a70928b0a742da86f68507090c172832f050633cc15648a3804a24fa3e6c2b10b363aa23b6c0251daa1db22a9cc810aa51db60128a4c85630ac4535876d056211c4523476d85620094556802515a11cb666183fc8ccf03741ff424584ba0912158c72d056239cc0b286671d8638342d0876d1cd61f345648953134e2ae427a829d094632ba3e6c2b11c1a199c73981650e5a119c3b6cec30b42009457f8acb12d228cc57089c509ea228a396c2b11ce605943338ec31c1a16840128aa3154a236c5458a95133613d4735841f0e5a2512377ce7b0b4216ec27a8c1d15dd16ee301870f1bfa1b5466489ba8863168446b899708622a2217fc4a11b9d0ac6333802505fe0ac437785bb1d16175c3b6876f0406119c473476f887210ec673476d8b42180c2338c5911ce3bf44d346ef8cce24da158c02515fe23fc565896904060ac44e285bb9c9e05940b142b1883213d42eb85a1053a16ec158821085ff2a8c55289e70eda1dbc46d89451516175c27a82030b5a306429b85431542283c34185631bbe0bcc1898311061e266c17f8d0709920a0c37780c68ccf199c2388667094e168401287cd1cf624fc3018c590dca118c56a8ef711d91f360128a83004a199c49f81651c9e129c2d085d709ea180c62c87cd040623b463d88ac8f9b00940b28e4f1df6264a377c4110af5199e01286ef1499094e333824304a51afe4e689af0f9a26ea220c6bf088102f67398ea8804b00945358025017a29ba489c0af0dbe12ea396c203087f0a7460842b189ea175c2d084190b1e1b9c3388cb9087e0ac2326c9a1154d0c8e2d9841f09722e0c63540bd817a00945f4864d06460bcc5398913126e1cb44dc88cb14a6080c2d984b918d61cdc37489bd9e0a32e24dcc0bd004a297a489ca730b42297c7508a528c9b00944658025017a13d42eb85a1126e262c101829d1df619c452f864d14a522be2dd8c6f1df5228e6fe860285ff168454a89451516266c17f841f0b760a74637464d883e16ec2c742ff91b63bf44cd40bd82ca02f473982fe886312846b242d984062a12012c43105b200944898be90c9a228c77f8c1b15762a5c2d28db491473bfc55d8ab105ba073c60d832d128e0bcc2d186088c9b2bc45698aeb160e25bc4e5841f0942169414e8dcd1e422c12012c431183600921e3c29d0b4237f420b864c804b10c401289bd12261cb41e345e783fe228a1e3c3c70baa168416c86d70c061cdc62c89b9096622bc2f349b993723bf447943c78baa168416c84f50c0639441e38483118e392c4c34e518baa1684774425784060a7412b49bd804a10c45f48913183626f2725c2030da126f657882d91ca2168454e860309ea26f4725846314b9394656b8463156d392e54989a3083e37f614e85bb0ded2a7625384a1153926f656189bd153a31ee14e85bb1d2d244e2188be905ff059475485930b360bac17782ff0b9d009663d8025122536d630488af85e622ba489c935127a17542d084f5078e120c499402588620b6463d89130b422fa40b28ea90b36109c75c82eb05e600947258ed7095e182263dcbe91281306e63d85931ab12a16728889e8bcf179c37d89ac915f0b746da4431817a10c44578be913b229ec55d8a55127216cc2d2860905e60bd4191898c88632fa405e84311bf927861aa8a4e891b080c14482528863278425085a115e21b5c39b84310966396c24684f5078e120c63989868907128439286cd0dae1cdc2d985e719923c1c24144318942168457886b90dda1c9436685dd0cf2250452e8a8511aa080c6648efb1972056c4ca835305461704325843093c32bc44f084b3094216844ee89d309ea16cc20f86091cfa306c783c2f302b60a6c1754dfd97d202f44ea8dfd14d13c161a9864a9bfb29444648935096a080c67a898906460bcc42885e7051237f22c0c4b309420ba417782f302b618242c0840e891b29644c8848d0bcd3c0e1a985089e03189435487909dff16cc2da89a89b57080c12b4cf59cb631a66348efa922716cc2da891285b7080c67a42d389ea154a05ecbe902ca3aa42c9859b18060bbc00e877f031a)))) (q (q (ReplayFast.packedGroup 6 0x232e06f80a0918f191430645278a4e1672457c1d5031d22b625784ea8a63171c29848a9895e357a451c1251ad9220e25988ca8ef3023c3bc486b836e0baa402c0c50f9b02dc14c47a5808236823bcc34100650036098800d04391dde07a81308c0b1814156476d830606140ac47638b6a35a238acefb0e2a35a2393c5c7054e1672387c03700e519a63348b251bf22e92120c1fb04810a9e15282a68e1701543954705836a055a2b8c0b5016e15c236ac90111ee12c447746698daa19a2153c2a700651bbe1f6841480232d4c5c58b9f17e200445f346e584fa089236ac239045a2cba368cb3f17da08cc5ea46cf8b360b4235fc1d109dd1a8e25a84b310d519a65e28df91675199633f8738820b040c082859c8c9b19345e282371675193e6348e928c9b08d411f8b2e85fb0bf469245ed840632c22ddc3f70775126e2d7849a8b1b3a3c50a846d151d16262a288128b03080c7164551828e0eda284c0b501660c62253c4e909e213140e94495975a2ee42a78bb48917102c2098b888863128c525441b861e1a0a207c5d50bae2ada17fc41b083227aa17dc301065e15d42f942db8e723a4a159c40b09e10ac6775872484af1aa4357417d8b42095a0b1c3110ad617ca094c4c50bed02461888e6d05d100960488a6b004a024405ec46b14a90096048802514f1024601280910b360a6c15482ab054602f40b1896715fe23f44e18203055a19e438f817d0b5e1de43bb85cb0a86111c2228129146105f605e809102c6259c47e82a313860ac45518b010baa35743e68acc82c702442cd8d5902fa1db415880bd01220a8c0b182b30c9a0b6c24582030946236a16dc5a909ea1dbc28442b38566236c45488f10b5e106c68542b38bae13646ae899a82fb1db405e80910546226c48b85af056502f6048859b1ab202f43b684711495058e3e68090825304a41af8032817b058c04882a30536166c0be80bd081e0b6c25384f50bae154425089bd093611ac4d242db881e02440be859b017a058c14d82db0bae168410182ff05f505f60be843102c613d42eb809105460a6c2cd840f092a128425385518b421e92207c3c702c505f6218816301220a8c158817d0aa22a74250840e8aa305f40b1809105360b6c2eb85a11de505f60b1802502f910c604887cd0b3605947548d630992395205ec1650179058e0b1802511a5058e45180910b361db414d8203055a19dc3768cb906a63902048c163012229ba12acd6f0a0902462a880910b52095427a8ce502c6214a048c55104aa058c27a809111ce16b467288068123058c53982550aa213d42eb843102c60244735849b1315154e27d8c528aa3058c0128a70886309540b1843111fa080c3b682b1160216a47168545110513662eb85a109b11426672886089b3180c62c86e51ded122e54a88f104061dba218c2b109ea1db412a8163086216a4672886108ce21b2218c94b154d0ace21f881a84ab24dc0b1c25502c61284218846b05661364259848b11d51366159825508d610c40b184a10bb2254c4758d5d15ae02444d642b384aa10c40b184a1056612cc24584a788d6231a245c5a90bb2168410186090c061c3c1798c590daa0bac156815b0b1a122a159c25508d610c40b184a10bb2254c46385a10406180c62c86e5056632e4193c113064d120e35b8658887f13d44d0443184aa0f1e235893282c7095401283c713ce3ad40b185a908d63a8c27a8ce510d5058e1e389e702c609542358ac3024a311432543c782c6095417d825512a616a42ea82b10b4205947548ee705d60bbc20b83c708d611c416d8997151e080c27a843e878f0594121843082fb11ac731894282c7058c4f38e6504a9058e12a816302fa0bee2358471151105f612a816505d60bcc0be42db88d611c446b417d82fa129c23584e309b21c9c4f1417d82ca16a42d08609095e05f20b1c16304aa254c4f382db11e6239427a85ad19ca201216dc95313ce058c1e38255012211ac5614091840639340928c750486063c048844d1c7a0b6c1a986650b1614220b1c02505f6058c0128eb504aa0594177824305d610c61798ed70bbe17542d086d70d721c2c39b8705095e25646f28d5282c70f1c4a989e702c6258a207c40f08e22362207c5d50406103c25386cf13ca136467a440f9aba11c44cc43c78aa609541e385a90baa10c44f38483081e3a8c27a8e790937080c2d0843f082e126a218c553078e177c12a85510862236423388e48863175420784a708d610c22a9c02505f60f1c2ef80251d6a15460b28d71141a05f224dc203053a0ab433b86ed0c9d0f1e1e3895304aa279c24ac4950bb623244de8203024a3a8c27a849b082e16342258353181a32e224dc5a1087e262224ac40f090711ac472440f88d63a8c4d285d71ab90f1e4a9802505f7279c75a42838b42080c30186e518b20acc15681130b163c0c225425784060a74457425584aa12842ec847f0eda00942d082570506180c39286cd05f612cc2c08243078e056c748840f0406105c2c48494878f16842ec86d70e6e0bac1798ea118d623b42c18daa85f7009412a8257050612842ec876d05f6056c01284a10bb211fc2d087250d9a33240b18ad8864f0d4c22642fb8b42393c177890d048617743348e3d01223702141c4a10bb216844b8895b09ea0c9c36a8c131992120c0ad8e4f12e9) (q (ReplayFast.packedGroup 6 0x2132055c4770d8a1a9c34d865506e202b405581c094df0f8c26f845306e22eb423b4a3b8d3a18341b880ab00e508f611e850100ee380c1ad49a592c232ac665463181ee18c22c2c3df1b31140e30185850a05212e080816c8f2f04040d2816c84bf212c2a28a3a846f0fd46f8423184be08c458d823709c22c9a11bcba9046e2ca2118ca6f047a08c459a84e11665097e12f8b95178213845df425f84be1e5c1178b9b09c22f9a3cbcb1f09c22d4a12fc25f17c9093e3cb824f0b5a16bc4d285a7061e17ca283cdc50a0d093e3cb85ad0b56158c55e424b849e2d9c5af824b16c92cee0d88ef491b7236c59d80c69a7318cc08d4c37986e392215ec2bd08aa1bea683c54510d92fae0db84d285a316642c882d097670f640d1821c84ff09fc6cf49ad820226b25d7c0d91a0d093e5d78beb049e2eca5d7c251049a2eba693c0db1a7d349619c8d96897b138425e4d0b88d611c44f14225870a30d203ac39300e907be0f78224954b03ac5524d0784c6327a682c3d703260e3c22c8d05001e2cb2682c38f0326116447e4bf187e62fc2679c3f309260f42674c5ef0c51339605b8c3e99c311fc1e845278a42149a66fc77f05e11c460cb871099af0f541fe4ccb81a601ca47ec8fd06e132f635884029973035c3134cb1836604e2034c0ed00d1308e19c83c2954b0ec45528c22995f0c6c0e2471187b21c42006c6b10d5a18ec0064cad80ce03a40634c9d832a098410e4c8b810a099464f4c818696308263dc347184131d61a28d8898df1ab410d407581ae01d2634c0dd08051d3613c83f50e99317e1d78b8c95232a446bd8e5286d300c41b446e5866e360a1ffc3d707fd14a61fc86e50a5200c41c14a0d87ae2832629c3d9188b13746084c2f80a204aa60fc9cd0a9e1abc35483c2983b016c1b44c1b8c2a1adc7174c1380de055a608c0d71a752e8e1fc8382972728442338a1c967f330c1ff4b2d8cde23f4592c01306e12c7658e8bb717aa08bc59f4b1d963a08dc1188b24963b2e9411e8b2e8da3072c275464d8c9a1b4258dcb93046e2c6a537c23d04622c72299c533165a29ba41dc8110ff620ea596c533047608f41188b2c94df08fc537486b90d6134a5c6c04f00fd2dce0e88cb696e3167c60f4adf822e3c3a3a2cadf0eca15143a24ab7956e396a5adc5950b3214aa5abc4a91db92b7e56f8768969b2d5c5b84b2396b62e340ba8b7295bf31cc56f423f846e08fc11e8ba28ec3032c3b04b218a262d3257ec5951c692b7e05d80b9011a022c2e68ae30b2a16f418c82f095970234045830f15f929be5918b2092e705cc0e048a19bba27a4378858312e51fce2a28aca8fdb228453742a18fda1fcc2528ade822b0a8408a82ae8b1738242c5850697e3124c6154bed981618325e3c5af19963bea5dcc0d71a71226e40d896503fa226a5dacde31a4e23e25d8c58b05592eb634d86c4973f335c4cb4b8f997a3afa5c4c1d509d52e0e30c8e20967b045c49f419f833e1dda47ac0d711e92cee2098afe960304b40aa4aff83b213c24acc04512b119762e382d48a3316e428c42418cba090257bc1ab034a3a0a576c2e71cb23152570c1011cbd2b660fe8dbc95a3080c12a4acd803a337a565c1ff04a923661fd88d890d706c44354a13854e284a299c5810a662caa2c0c581046608bc5d94581975608e45e340af80be035412e80ae8663109c151816b19c10c162d48580839307241828def0662075c47248cb8092232a564c059088919b6336828e8d9f164c367435980760ce41ac8ac3819601d2560c3eb07012ae655c8bb717da08b45ea4ab9957208ec1188bc495732ec411a8ba4956f37ec6e94ab189d203bc2754aad8b4612ac36b4aa79a122a9600f807e92db05dc0ba8b8e901722244108203101524660fd81fd12d92246448891903f622aa448c1ff03fa2242551c23f00f12a8601c8072812b00d404a4a9d81f604c254bc0fb02bd2a5623f816c951709846454a8988b211da1bdc3ad06f50dce19e83dd06e52a1601a807292fb16bc2d6897c94e70fa46d14a5f803600bc1b342758d321882026c04d0419088e06d8d0483d707ac13a822294670fc41a38382941f0ec403f4a0d871e33a22abc5570ac127c60308063057d17f631d85fd08421dda4f5c4c1093109f613e822884ab27ac2bf825493d738ac2e545bf8b7e234c4f3c7ff0a8a23324e6c3d507fd16fe3ff85cd0b7e233c29d88cc938710341de46db9b5e31aa181c4bb02be191436d41c983920c0c19847158b6a1c524dec485172126e62da8c5f0df526b60c2816c8c4f017c31348c7806e03dc0b880d302be231c03949a1834211543bb499b87c637da4ccc3d708b237da08ec639190604724cbc3dd067a0dc24b8c3ad1a25259e07b819102bd258e1d08d3292c3137c0cb8e6092b7041c72f4631806e18c24acc3370712147621e835688bb147415f845d0b1d254e08b8dc2837f034c0df8cab00e5252e749866518a1245e6ba851a921b171c298859905a91b9629486e4921706dc61740cf819e3862480c5a51d3508462d2821091fb018459e48f783261dda47ac39d007601ca479c0831b4d23c60268c7091df168436b48eb8b8615bc2f948e781de32b2048c5f304f20244176810d02d923962b48d5a91b713146a048d984e63672184c309060e031a276c4c109d9235e045808f0939) (ReplayFast.packedGroup 6 0x16243ab859f0eba1e0c3ad87f30d7612a442146bb8fe6167c03586bb16ae0bcc34188468d7701ac45e8d5d0d751e0e03585370b5634ec2548ba88ebb00946c5475b80d624ac6c7892e8eaf28742c4c1050eb634f43ab85890fe61e0c3d089ff1b3a1d742e1868302c60c3c46d874512f91d766ce806b11821d7414185931b411e8603585370b562ed45d4458980d6249c49487a10b5a12942c48ba88eb704143ad8757144e34f43e084a5140236745bb8a370b8636860b188da9b3b131c3684d8f9b962d5a6c5c7a10fe61e0a6bec53f146d126e27a849a963f171416b8b1e9aa31b9c37f82d2976b1d5c4ff4aff95fe031a4bec06b12fa2ea2500c06b176a2ea24ffc4a513fd1eee3dd84a91401204e26385f48ffb1ff44094d3f8e5613c269ec12503a2063c278870b08991ff610187fc9a7724ac56888bc9473287451c48c3899217da0e6c297118504a614b8295039a239409480c6945b23942f94a1d943a28b2253c3011d3a07541978295094d230e45d88e50251129e5c484a7098e230a033c4c100cd28a62d68ba889b3038c051410593f613645148a00802f005c0824d23802e37f2596c017165910be00b842e8f8b005c3e24a5f802e297a638c01718e1348600b8da09427005c5094ceb802e35f258fc017163d154e00b855291b7005c46d4c9b802e326a63ac01718e909fe00b827e8e4f005c39341c9802e0722672c0171d090c2600b830891cf005c47348e5802e239246cc01711b11de600b877885fb005c17e448b802e122a153c017054d337600b8dd899b7005c6ce4c85802e363a62bc0171a792ffe00b8d5083a7005c0e94bfb802e336a56fc0171a41284600b8d2292ff005c67548c3802e337245dc01718ad031e00b80c6880f005c2034033802e00ca215c01708551aee4bf841b145d13665f48a0909b2280c508806b17f61b5c301871918b21aec3dd8adf124513665018a091b66230c5ff892308ce163426c88ba9187005c26088c29803130475e44a7802e129a5ffc4a313fd2fee25587ba943b11ac50e4bdd83fe13cc14e8e951cfd2ed62d68a1c971715144204b7b8a8a14dc4234b778a7e2112035c06b0baa282a035cbe900d528a623189fc80d701ac2eb858d147d287e0ef8d8a8e8712bc6f3406b97d21d0c0358757898234fc274406b8bae01ac51f474d802e13046dd8d3b0be313042f847438bb2175c514406d86021a0a035ca1f1461019e7348593060217dc71f874d092d005e3a180170ead00465ff801117ce0adc5c5401780da01ac03383bb002e15e42994b1596f62c541178b7696b30f5c1b84b0388fe057a011cc0117ba144c5fd4017802e008c1064a3d990a2a720f9c02d03e6109c0b6488d85ce1672424c849111a2c0c2a38a3c911b150429d8a3890932124444853911190416082844318e12d36025807e91372ed444d4b2396462d32596c08b1ce12c8e591817702e22d6247ec33f075e3392007cb2d001e23f24d8c5ad1361330e1ea83fd19860262705c43d14dd297e6d0844893cb107c4f2435b887a01141ad442f885e10b401947c58b2e297a3e1c7c50f8521b6233847110d934d601e8d348ebf1d7c3b44ba187b6100a5cdcba1173a145c5cd4e0989e206ac2744551996e10342a84d3b8bea13ac69d84e89c07169425581171c2d0fd61fa83ca822305ac21781109bfb0234721472381061c8a6fdc455153929265028a4906aa29d2369c6d315f1288e25984b1144537e618082e89bcf0d346b042d985b2208c0fe81ff113d379652684ab0fa125764ae8467129d378e22c89969b9f021412e8c9e99a7366466989969b9b16542cc852c9b930c544754bbf977e0c7a12cc5a104b137062cf8e109b6b0b7c0a94daf805e007c0954dab8caa18ec54e4071819601c26d3c1b91159297e0888552889707fc77c426994be112a132c26904ca2f0a6d2cde7092d32c60848cb0936316bc2d489b09b4304840938032942704d45094c5d9d3a31724b9c19112e534ee0778d3a918f06444634d0581b63412506c0db141916062d98f1e847f08fc2c040af810a02ba551c0d51545199e1ed8666928b17544a24a2b818228aa0bfc4a902fd367e1198da49b330f747054cd181123342542c0cb15092b0e01a8ac29337114c4cd496782e2259a3cbc1810f2d32ce0728d4e83e317540f8409186220242478c06711e107d615481f4928b16944a24a2b860e3722458c4cb11610a961528cb28a7b150c29e4a19943228ac25a8a248dc71b8c3bb4d9781c2353a6c4c3ad1a012cee2498b3a98e3015c6384973819a25ca54ec1991539025612680949afb06bc6c74d7584f2355a372c38b0dc909ee13d82289adf389c6ac4d69896a358a6a0c4c91a8135961de8ca30775358e0de8ab69abf049c1b084489ab70d7c2224d538b3e39ba69fc36b14e6358228cc4f30a3134ee1f7827e9a4b17dc2bb832e997f13c43998150942316842d18a1083d707ac653c22904f60ba2636c16518052f9678c8d76977f31b415d4bad8b5e2ea62cf8cbe963f2c7c7344b6783fe1ae213ac04106ae09d404b46b98b4a1ae42ee86ed0cf22ec42824b6585a214b25afc1b509a52cd60db85ef03160fec599c16509a92ca60c981c0898b170c262856d0be12c9e29b85ab194d2c7e196832b11b217ca58dc3e11a492af655e885486970d2c61f4abd9c62))) (q (ReplayFast.packedGroup 6 0x1b6208849f0b3e13142a2806d0c06316472481d91cee259226ac94708ce2552262c41103b210bc0368d5d09871d5c43f442f903611ac40b406d80da10ba24fc05d104a15144c6442f8baa175c447875a885716b42d789aa85a31644168441188221e0a20dc4c105c617d2208c54908da213a1e7c4a513110dde02e882486cf129453043618ce219ec62842d788da11cc54642d58aa614b2118c2c70b8a08c446d42d18b2e13046d285f0859b16b42d58956859306d416a42c7862a15ac6f742c5818a0e0a153c86d10850a862528a6284bf1f843eb42318b8a0c5c409422194ea35fc53b421f9ada15bc1b541f3885e127a0ecc1db196d017602e81a9835207620f2c6d315b5076653a853f10a906a629b854510ad059e29e8b7b0a7a35f4422405d80ba054616b85c71c8d050e0a9815700963a6209bc4a310a102962f3881880bb106c12f8745014a04dc0db805d0ac6130a02ec745028606dc2e3805c828710342048411100104de052825f08361d1409b814302ce087c2908529059a0b140a883b503520d7c690815282cf050c12f841b014a04dc2b385650e8a059c29183bb0a622bf42a9807d026a04843e080c682cf097c20d80a5026e147c18681518286097c20d80a5026e159477785670ab2377c29385c70e8a031c03e82a3004a379c1de859d021e110c0b38151058e05620b3caf105e6167c0dc82ef0486059c39b85e50c520f3c39441678e021b5c60b82d30541050e3a2825f0836029409b8565108d04de0a18167016604dc0d488b50b8e1d140ec82c9058a055c0a98c8100f604842a9852a83b31d14296852f0b2e13f427d83ad14bd059e0a185c70e8a218402ec57b00ba1d140a188610af6171c262852d18ae32b42cb84fd09f60ef46af8a131a4205420a1c5c70e8a08841b3852c814b097c20d87450d0602940b385650ace07640da84d5121a148c10f85210856050c41f41678d061d141688221043e050c2bd8c890e8a088410f81430af6171c02e4143881a218426681b1084e12741b58d6d1abe04843bc40a584be106c3a281670ae6029409b84d51d5e0ed4486835f043e14843d040a584be106c0b385730aca3bbc2b385c70e8a031c03e83bb077a0ddc294851f09aa0d8450987a1054e1b3c22181430e8a031c03e83bd05d2009405281f303ca19742358231109d197644d8b230f1615143f840a5804a0292291c07b06c20ee226ac3770a5219742cd8d5f054d059e12f841b0f9a088426a80b3116a097c20d84d5026e1f3410f85c70e8a148c5ad852b0b2e13ec6af8d210aa6059c3e2452384be106c26a8eef026e02cc3e6821f0e8a0ddc1d883ad1a4205443258a5f1cce166c66f44d58f9a171c3a284d50af6017602e83670a55017610f822106ee0de42918d2119a232b43d0820906c201723e6c5c70e8a14b46e6859705aa357c09a855289ab171c3a28861044214b42978dcd09aa165c16a813f0f9920fe3a283b51d5e0d7c39347cd875a11223d0c42b0e4d13562e38b64898715943d0441b907e097c3a2841b0442130c0db84d50ac615940ec44d584be106c110883f09860c3c3a281b710c215ec3e681d88987106c110883f04be171c3a2868309aa159426144d584be106c11084d5016e102445a44d58d06097c41f8745083608840ec85c700d5106e41f825f0e8a131426a81b70836158c3d0c56703b1106e41f84d5036e106c12f84c50e8a15ec138830f03b1135612f84c50b8e20fc3a2868305a2159c261c06b03b3134c26a80c703b2130a168c4c50b8e14b46e682d10f420b540a18cb68837097c262883f081a106a430c4090822031a423c411061520fe12f8eef107d210e42f846b10c120fe2e48c411d6e119c2388d0690032fac0db8315018d1e862e3868316be0b52185c30b061a031a293c5a90a4d18a641f854513f1150e40885451241149e2d68ad30a8a21ca23ac33f1ba90d9e27e83668837171c20d84d317d601aa1b3c59709f60d2a12fc25f08ea17245c58a3886973484223425f8f420d9c1a585270ac6097a293c7a106ce150c1a5856510021d142ef82a30b8e149c213862909aa2b7c03545438b8e37d442185308697171c1a582210a56150c421c429067e11121b3c59709f61eec1b3844490031d1427584e91002159c0e588e6900313a42058ab109d6171c3a2834b0442072c06347a18f421e0a2a1cd09100230fa1a5c52f1b9a14b427d834b1a120314400425f84be15242a147c1835e1f122a1c54311151eee56484468f4315242a1847310c51e0e5c58a028ebb0d3424b44c58aca0de4297447588ea150c6b34407898a3724203427f83b209fa203cd9d080e2bfa261c4f109d6130c203456f86be34822b6c56f0ada031a3adc5d50bae2c1a3abc46b10dd1aee17e8ce48b131ca46d38608898f286425984b9143509a60338a0a820b12cc55b406b854606d40d88cdf05a9019e5f48a090b1204141808067004a01ac2e28ddb1c723b9c5768d7880d7162408283010d06019c13480250f7601ac2cf86030e363afc35d875684d316240828067004a1eec1808e9d0b3e01ac45f860318b224b458f8ea71301019e1808e9d00ce39cc26381cd196a043c0b6884b04d1131e18084c715ee17dc2ba832e8eaf167c0358b8f13051aee035892f1aba23020e4c5c51bb60b5c6a084cb117607222c4ca09139e) (q (ReplayFast.packedGroup 6 0x20322b8c941060b08843cf86e300ba0c142b887fe8dc708843cf889700ba32ec38c86e9102a2b6449e452380ba1b8c291805d19761c642ea88ee844329ec3cf81510f3e233402e8cbb0e2e305438c87010ce6215449c8e53053608823cfc06d0f3e1edc3dc87bc8f6f1e7c3e0879f0b521edc182843f12791ede2b8879f90aa1edc3cf47c59b8a381a371c3770dc51e7e4b789cb0f3e24223e0c8d515a22502291c7f30a451ef6406888b15a2208a3dcc7ff060a20523dbccbb0e3219cc46689391c9226323dac7330f63052c22645718fe6225a281c36b0a05120e241821a89b3136470780a30ae215ea3d6c0d119851e8e2ea85d715ad14a660085288e771cec7694441822e11044a947a18362031a3cfc1fb178d05560ac8155034e04e235dc2470d751b8e2ea8cbb0e3223bc42a46d183421b8a0e5c1cb0da206d465f478b828e0eea3c1c3ef07da17da2c6c58d16811de645d857511851dce6a88dbc8edf16e410a853b122e38da183c30711d51d6e3e884a514cd189e0fe86268eaf06f45df42a7854e2214438846310cd1d363fa87dd08c61f9a2ddc5bb1ac91cbe2d0872e80eb00e403a45ab8b5a16ac567473f8baa176457947279806212c38fc0c104921c6a18cc2e906321c6e17481af05dd1b6e1ca8bf48da71c1473a4675818a3a7a32ec5110a1e2f621a8c5930b220d4205fc0bf0cba301c1c78c048cbb0e6c1c48c088c5329744c382f513a5189e2d08ea48bfb331c57545e59dc612622edc57909e1172e2428b4e8b5f16bc1d5839f074a2d12296ce15168614b208ec0f5023a1dda2dfcb11045a2c4a2d7c5af07420e6c5a845af968e0e9c6034309861234922c6cb17056e2cda1c9c393165d159e65c862701962da2289c5670a22144c5f94567979a143c5eb45538aa62cc42878b3887272f341c98bd08aa7144459045518b1a2b5455a8465147d131e2638a19144628d2298c0d3038914b670a8e128a0711342068eef0aa2382463e44fb8f261294464449b9b6e1cfc252877288e716b4529441b894a1f221e7c78b094a21d208acd850aa61c9a00ac0151322045400a898c822b13ec281801500da0f3c24d811508e62dcc4bd43cf8b92106c29685a70b5a26c43a683cf0f6114b64f4835306d615ba295c7b5094a26ca281c015131611ac4c344fb802a175c2cf86030e3601b42e585ad0ace3aaa00ac015127a01b42d785cb0e3219cc4688e49002a2162271c5cb0e321c6c374850289ab37a459744c3955e119c569442b885611cc23689428857249c233892486df035c03940438faa1f6c1b787bc802b01b4021801509aa16bc2eb89e9085610e45d4442b8bae10ac2918bac8857250c236892516e61096766842a802b16bc2e587190ce6172400a8dc30556044c2128a4712a63b1216bc2d71725106e0928424808716bc021806d0b961c6433985d70b3e130c27d852d1a7a106c36b44c38b5e01b42e5871f0d1a1c6433985d70a6214ac2618cc51c922eb427189648a63175c2d784f513d2306400a8bad06a6226c250836b1d5914b608985be89f716bc03689e9002a0d4c2268531124611b4499441b9ada0d9a05ec0bd14d50cee20d859c85ff0bfc296404380860cec03685d709f62eb2021c33b008514c665b81471385010e03685af0b961c642cf8043022635b4226835313d214c42ed40438b5e172c38c86730bae167c0218dc313d21e7c36b8353094a0dac48f45db8bae1b5a19dc33b0bb6044c2d7806d0b961c643398dc31239176e2e4842583a236d46c081888677275c68585af00da3a1c32583530dd237744ec4115933a24443f988268087370c49040158b5e172c38c86731b862f1c02187170cf60a744f887010bae167c27a8d5513d207e42ed8aad175a196c08a84a5067617fc00a84250d3211b41ab45db8086172c38c87010bae167c27a8d5513d207e432d80f90676329466745c783fe3bea2dfcdc31271165e3fd883b03fa224a2b7c3cf0f59159e4d48ad1114d0c361bf834908890c0e065830280d70c34035416782ce21222b2c0d11a69037606e8ba0812b032c04a44bd87b212f220dc5950835087e6db821e85970b2c65842bd8b660af22b1c0fd0bf9140e2d085028a930f5460f45458baa1b6a11ec03904790036030800c8123030404843038082258a0fac19d060500a601481f48a87036464e453f832e349a25ec19709790da600e83688a7b169474a44718f46129449a425f84be11c476f441b8b36106c4f5453780da2ea2298c7b9094a27b2296c9e513c50d9e1b387ca8a5719d447c45298f8e1f0c2528a428a4f1e1425288508a471e8c25589308a43111c6ad8d2083cb2aec0f2451f8b5e16ac4e3449f82d21272215cf171d9d0c861908a468823127c52342ab9d6e2a7a0d4c5ab085501b603681a882230aac088406d80da10445b9802500d913f63e984ab149d13ee4e884ab0f6d131642984a90f09127e25587ca8937261425587ac86ef2134255878483b324c4233893280db01b44f3841106ee151424d8939182e392465b867303721a2466281d913b1126e02e898c86ef0ddc42a8859102a176c101849b0ede2132036c5bf0b92017403682df0412167c24f84c50a8a13ec49e85430bae0a245b882f305ea1a0c4b744fb9c9207ec33c8b0b0bb9131642a805d00da172416f849f041220546ae82031615) (ReplayFast.packedGroup 6 0xe4403a85e3178501d607180df002e2f4405a807d1aae2cbc3348075174901f630a86b700f90f9600b8bd107b20e4406483e5080501f61c8801717a20f6403e43e581c22e5c06f8b2f002e2f441c880c90132038c5e2825d1c8a2f0a034cbd300d20f945e783470cca2d8407183f48ccb2f4c03483e5179e0d1c29f8b2f01d20fd65e2826307ea2f5a29fc01717a20f641c880c91a6e0e4454243e5802e2f441ec839107561ac4357860f0d520f945e280e301d203bc5b043e58722005c5e8826104ba2f245e183e516c214fc5e584d111fa2cba29fc791090a0b945c844d19b3e2b0a1f2c39101be2cbc5518bd487570e4400b8bd100fb03241fe4069802e2f445e983d900d22d8406f80e301c22f1403e8b2f172e005c5e883910192026602f86b10d5a183c29f800300e501f61c8801718d22f42034c01717a22f4c1ec8391019202040348b8100c2068426840698102005c5e88bd307b2032405b80b5016201f45cb80e700d22cbc02f83ab0e462ecc5c88bc9165e00d45e2839101922a143068619013101f6040801717a22f4c1ec8391016a0eac29f805f00022cbc0748bc500fa2f3c3d683e184a209345d28d57178501f602f8b2f00fa30d21d5c391002e2f440648cd48723005c5e880b7070a0e6c1c78bcb19fe2f32078cb7d01cb07a45e7407197a22f341c88bd4802f03c407280eb178a2d8459780171b3e01c200bc0eb165e005c1f0837b07550f865978399979a0e645ea43ab97960e8e1d18bd4851b0eac5ea41e982de05cc5c881011b51005e0788bc501ca2d840758b2f002e2f5c306861903cf1d84067824d174a06ee6ba8bc2820f137c5e940ef950a2cba00bc017179603c45e2826301d62cbc02f80e516c200d404080ef172e03241d08ccb0c16041c5e983e7032e0872083c0eb01ca2d840778b97002e2f2c59780350742332c0838b9102e60c0a083c60d0c32182c0788bc501d62cbc02f80e516c200d404080ef172e032408385431792026604c824d05ca2f0a083c3e507c22f346f68bce802f03c45e2826301d62cbc02f80e516c200d404080ef172e03241bd8bcd07ca0e5c665860b0c1a184c2a1821d0c3218045e481970322064c5e98b911702005c5d28ced04a206ec334828c802f03ac0778159020e03ac07780b3016238cc16582cf18ea0d140f481e7002e124476d46638d5a38ba2fec0251dc1179e0ca821c8bc7097411e434f8baa0d3a262c1170989167e229859e8b4700dc608459f8712266c35086c908f5165e670815e89c71684271458992162cd22c3c47f099915fe405857f123231e444e457f91122464483457d8b6a0aec33286fa84833924144824084bf097c3a6452d955629321c3c6b7070d14ae2cb883b124207ec45944a5894a1ff20f2c52b03ca2b4a1bec5af06fa14b2169c66305a515c61018d308ac7169470b425787fe095c3c843ff87aa1c321c3c38707fd1526347879087c7325c34d845f07c62c94712453d807601cc47a80d3173114ae0f285fc845f2f045a9822f17cd14a638f816d1805148e05a8d2e8a172f341f18bd285a312cc168411f823e077227ecdaf0e6913ee2d2881c89c7168c2d28946898b1af428544a583fe07f444a449b83fe375a052c0a50bce07f444c448f92d2398c4a6440b8b8a0c3c71d43f987ee0fe42fb42fd88160bf2238cb630a2e2db2208cbf90a2e2f6a1e7c4f30a790f1e3478cd486cf0d4c28143238a5612a4191433b879e12a4247432389421eca12ac5e704a90b4625a87de83b317542ec887c817b076405e81d9064610441b3851f05a20764191841106ce147c02e8cbb0e2e305419d8a768647076449c851f03b20c8c53d876504610c8e01081d913b21f2c191898d00ba354a191c5d51d920bd40898117148e29546b68a6109720c8c0b88ab686771d0c2088367084e126c2f18a75054a3acc1a542d194f6171416843319b8619c4193cc150cf60af20ecc1d90a3e0c9c19d87f3098a1fcc02e84e3087e0d4c0898d6b14ca0cc219dc327078d0cc602e8ba90b5a213a193c1d90a3e017419d847115a20cc42e282d109f60c9a198c05d0fa61dac19384a5066229a2238c05d127a25042eb8470864f138c193843e88e31714168893308e228a219dc1d90a3e01746a9833b15a213f2198c2a300ba109c6b6833106d61eec0898353022a37844508a7c89fb1fcc3ff433b80ba16a4238893d13d20d4c1b541d98a3e01740ec8ee1084a0cec12c87f3087e10f4426433b9d1a292a0ecc51f0b920cec0ec852909f9076628f805d0b9207643e187f3087e045c426433b8a46147a168c42705a20cea28fc021002914662358852878f0f1c49b44e38b3e138c2bf857d1b590afe14e8dc3057e044c58044a7918a12ac3c9443f9b8215f42c38c76885f13cc3b7441b8a761462184c4a108350c162ea8588855701842b142979ab211ba11ec0db0e21088619c8548839b16945ee41a9874608f2010c1a900da009401041a9844201b425380218442383401081cd044206a43f98ad1100e11ac40141a9885e0c0449e8683035210fc44b41cd8442383401082210602305c3418e73052e073415542978a3e2b9c5d441cd86023a740b4877906563804197402184420c047398e9d060a0a5414b81cd0042030c57b830909dd0c1618081db065d08863cf8221060a15c402e8ad10fe6))))) (q (q (q (ReplayFast.packedGroup 6 0x2d45ff80ed16c22f140038b7d00b6191c0348039172206740ba80f702b901a602d861b016602d405b8bff16c2039c3838b2e80b702cc05a80b717fe2d8407380ef165d001e07380ed000e00045e98797172206743268003016602d405b8bff16c202040738b2f006a03b45e2801717a200045e983d90722159c130825d17920b845e140078002000c2cd8499002e2f440008bd307b2000c1718bc905ce068c5e1800716c2037c07180e1165e2f145cb80af09c20c6c32b8530800f000c1718bc905ce2f0c0008bd30346005c5e883d90192001c5e280e9165e017c0778c8a800f000c1738bc305c62f24132800117a6068c00b8bd10192093402d8b2f01ce2e5c2708007195d016e00b8bd100022f4c1ec80c900be00d4389403f8dbe1acc20140098e5a1e92003c00117a6005c5e88391090500060018391002e2f44064805b172e0a4c0008bcb00122cbc29e803b0c16183430886430c32195c0348b91000e1e940df81c116c2135c0718c47178a11fc18d815f179203ec128400780022f2c1c8801700b60024597853d0c2a1adc308865700062e5c1498bd1019200fc5b080e3178a001c62384d701ba07145eb831b19d22f22003c03f16c2016c5cb8069172205c45be800302060004003836b185d01a60008bcb0722005c02d8009165e14f4305868f000e000c5e880b3021a05b472f8068807f00045e58391002e016c0048b2f0a7a182c3478007172e000c5e880b302e6083c5c88bcf021a05b423f8790800f00045e5800300b62e5c1498391002e2f44064816f000e03a406f8bc516c21e9430e86210cae1adc3338bd70b122f2418d84e50385001e0038b9102de00045e5800300b62e5c1498391002e2f440648b2f0a7a00ec161860b0c2206fc5b086430cae038c0e08bc509ae0c6c6238bc908fe0b2c0af80fb1701001e0b780011796000c02d8b97052616642ca859b0722005c5e880c9000e2cbc02f853d0586183c5b080e300fa2f144468ded17862f3c1ea8dce800f05bc0008bcb00b62e5c1c8801717a2032407480df178a2d843d280390c3e188430086b70cce2f5c2c48bc906360a42000c0cf165e037c5b080e9178a000c02d8b9705260e4400b8bd1019202cc272803f02e6083c5c88bcf00720f543d682e70002001c1228bc2807f033c597800300b62e5c149801717a2088c32c86b7059e00fc19f8a0d17990b3e00b8bd100b62e5c00182930446194c30c80cf165e037c5b080c9012d0a4e0ca8193179209461658b80807f037c5b080030b2a166c058803f007a2e945be810311e1033e02d806f019e055a107c17707c904264638b90819f000c0598109054604e202dc251179602c405b80b519b62f140598bff16c2039c5978391150a183430c80030b2a166c0678ba500b6083a128c0b1016e02d466d8bc501662ffc5b080e7165e000c2ca859b0722005c5e8829317220b0c3b0817504a22df45d28057041d0a4e05980b5016e2ffc5b080b119b62f140738b2f072200e43b0406988fe01a201cc0030b3216542cd824d007103c63cb847f092601a63c88bce807322345e1400387c22f2c0788b2f01ca2d840708b97002e2f4427280e3178a017c0348391019202cc0588293179a0f5c1fa8bd704c603746828c110d5a2e0400180370072150c10e8e3316fa2e945e4819101fe0b3c5c8834518e212444d643f5802e2f441498bcd07ae03945b080f1165e03845cb80e3178a01a41c880b707ea332c00184d1179217bc2788bea89a3017c2a1866287eb005c5e88293179a0f5c0728b6101e22cbc0708c1b172d0a4e1f08bcb01e22cbc0728b6101c22e5c00b8bd109ca038c5e2806907220cfc68c850d17aa193455186130c2a180437e86b70526153406e8bc900ba00845eb85ef0a110f860788b2f01ca2d840708b97002e2f44272839106a601f429e86150d6e0ffc5e783bd1869039605880b700d202d40728b9719b62f140788b2f07220f843b040e581e22cbc01a80690722005c5e884e51996183430a86190d6e0e4400b8bd1019202cc710809707fa2df41ea80e487cb07a45be40f180d200261c8801717a2032405980df01ce2d845cb84e500122f2c078816f02ee05cc5be8b9103d2212c1e3cbcf08fe0f541e3879081e3037c5b0801717a200245e580e7172e13941c880c90f4a10143104009801223f45e64009802e2f441eb80e7172e037c5b080690722283435886af0d3e1aa430c8e2116fa03c40048371070f116411ec13d170103c606f8b6101ce2e5c7108b7d019202cc04b80f102de06ee0b9847f10962e42078c0c90166388404b8d9901e101f606f8b2f179a038c5e2801717a203245ea8d4b070e185203ac9cd179d01a600b8bd1016e02cc05a8bd307b201a42708b9701ce2ffc0768b2f16c22f141c8801717a203246c884d080d32f4c0348bcd00ea2d8411e8b9701ce2cbc01a80ed178a01f400b8bd107b20e4406483fd190e1abc33486190e0e09340dd43ab82762e0211ec08100ca005c5e88391047a005c5e883d90a7e2cbc0748bc504ba2f0c1d586af0c3202d40678d57174903be1c880ee80fb2f5c03e8bc501d22cbc0768b970722005c5e8821b0d6203be3078a8480fb0204032801717a20e4413180dd047a1ac45cb860f01ce03ba03ac069179a2f4c1f28bd3179e021c0708b9701c62f14032801717a2) (q (ReplayFast.packedGroup 6 0x114c08a8960800b00143a28bd4800b002406f8bd1000a13943c58b96807f0fec063400997a200245e5800509ca2e5c01f8bd30356016400083f7018e33bc65185c3023d00160048bcb17a2037c002813b170203b41eb83d5179a2f3c1d7808f17aa000c32685d300da2212076c03f17a600140d580091796016400080ed08b22f3419f83f71a322f5467785c30e8a031c08fc56d060e047c16a40ed800a00245e58059019e04cc5e680ed03322e440c08a20826700fc5e981ab00122f2c02c8bd101be000419f83af07ee2f54597874501ae031c12d88f3172204040c08e670d7600ca076cbd101be0e1461e80990c1603b41b78b2e81db051c002c00917962f4406f8385172e00141d7813d179a2e0422c83d7032602643568a0c81331a6c64b8371002604c2002cbd1172e036c01f8bd301be0e14597800505862d84542807902ae18540da86b703d2335c5e74005965e2f445cb80df070a05bc03c8b61000a055a03cc0db150a183430c8d9a800b05bc597803f17a62f4406f8385030a2e440c882230caa194c3078645199600140af847f18860eea01fcbd101be00fc0b78079170204f459780ed01322e5a076c079075502661c2848312c101e601f816f17a20f6426e80df070a068422a80ed165e01e464b809902622e5c00289a481db00fc0b78bd100122f2c06f8385075e2f3413c8038807f2f441ec84dd01be00fc5cb813b170202640788079870a01e204cc4550342325c36c8dfb09762e4423f879680f3035c1ec84dd19a900fe5e880091796037c01f8b8103720e140ab83af179a0f8c637403f97a2137406f8385027a2cbc10d819701b61ac435980990c1e195c5428079154214c45b08287174a02745e2400997a2037c1c280ed17a613741ec81bf172e00245c0813d165e003647a86150d6e1c32004c19701b60f6426e8455007e12f425d847f00122e4431b8dfa80130404004816d07fa06bc358800d179218ec17c8132801305bc0c2800916c100fe06d803e837f2f440768bd307b2137409d8b8108aa06fc0d08b910f2e11fc25d81470dba2cbc30788f4837f03b45e98bd102762e046fd863d0c2223d4078c147165d03b61488b97028e000406780df06a60a445cb813b17022f4459783b7048a23d41fb860b192e1a3c0788b9119220ad40df8c270ebe36bc0768d1885230d4c06f8291170204f41de429197a2139406d80df070a0a441498b91020206c472f83c702d90a4e148829317a213944b98b6105870004694429397a2037c27280db070a101432c429183262f440b782230ca6191430c87a516c206146ca8b9084f3036c27083e30ca22ca2128cd2916c109160b7818705862d82107c63f17a903be14e83611b85037e067846f01be2f2c0008c2701de04945e88b4d037f133423f8b2f11ea182c3478791179e0fcc677870509a503be0778bd282f72d3459740ef8b92037c5e5800101de2e5c26f859f19f62f341bf83810b9e007c06185c100fe39d2077c14702762cbc5c083a108aa27f206fc00100b203bc5e6817b17a6114c06f417b819e11bc0778bcd024a2f441c789fd070e11645c0813b028735cc3694125984e0fb46a18cef036a050a090ca211721045664a899681bf27f41cb80de81df033c02c8cfc81cb2e340ab40cf822610cc0678bd101de04545e681211702068c0df8b2f01ae039419f820f024a055c49587bf0372070c23b86c50d92325c3088a9d150a2a8462d817a838711540e1420f822a2f34072833f019e2f4407784dd038734445e940e5837e2cbc0678bd101de04545e68bcb06d6039c47a86150d6e0ffc07241bf81de00045a641a380020e6c1d38bcb165e016403f4121819e2f4409083a7024f04f45974121819e2f440778115179a049c5e984dd024a30d409041279a260dac6214121979e2f4c6b08a251d1226f208ac0cf17a20e3c07789fd08a611645e98b81024e048409d81b51a3a2e5c27287590346109c1518115145e019c2698a3507f62f5c2ad8a308347102c266415d941a2e5a077c125070a033c5e88433000203bc5e683b507760f5c6a78147027a2d845cb8b8101a2139454486a7197903be2e98125019e2f4407783bd028e2e5c27280bd14e103be0928bd5070a033c5e8800108860d7c6a783af16c22cbc0688a850c2a1adc0778ba30e422f5a077cb2f006a1d14290800106f20a940768c5317a503b636981ab19de031c18381dc81cf139426e8b97189a2f4a072cc35179d038e47a833917d9033e00080cf1796038c68086ef17a62f341c4845313f9038e0678bcb01c62f3c19c843300020e140928d2916c201041ab86910d321a6c30a8a85165e0ec409e8bcd1bc62e02071c0cf06d60f32070c5791789033e0008d8901c20ecc5ea806d0ba6033c2bb864d10b503860008d89082a0fbc06740df80fe2cba067cbd50ba614bc289806d14fd03261cb8084816b2a745c840af872e1164042cb9f150901f622c89fc80d315dc5e2405b86f62f3201cc147172d005e13c8bc2800f034459f809680070f6c1ec8bd711b22f4a000c0e516c2037c59780e3178a00045e98007172e005c5e883910072000c5e1403980be02142f1400381ca2d8406f8b2f00be038c5e2800117a6001c5cb8197002e2f4427083d9000616642ca859b019222341708b911792020c18d8a8a800f00045e980b70166) (ReplayFast.packedGroup 6 0x9c3cb836b028e2cbc23f8035179a00041f58b2d0256096c00284d700a2015c5b08ba501022a14065860b1226197c1f38d87002e2f5a041c07d025a00d45e68005000213bc0ab804b141d01f6045812d00c200d45e68027179600e400083f70362397c42580c7179e11fc12d808700fa2e5c0ab8193009601fc1d88bd107aa036c780407d804e2f2c00284d709ce051c5e88257165d016601d8cca806b009c5e58389007200046948b61006a2f3c02c8b81027a2cbc1818a850192182c229868f02762f4c6cc8b97036a06ea02cc035179e0f7402c4035800200e46948b61006a2f441b6800509ae01f45c0845900b2142c2738b9701062b845c840839b5625ca03ec02717960e2401c813d165e2a14305869b13362f4c4ad809680b300e40138bcb0712001426b84591a3e1a8436480bd08f500d60138bcb0712001426b83d701a200341fe8b2f0d6204f434f89991701009e01c800509ae00040138bcd00ca00d45e88cb316c2020402c8bcf07ba020c03e8b2f150a032c064860b0c22114c22c865717a62e041f684e7036a2e5c36989731722022c063830b04b6179c5e4407d8106009c5e6803517a20ecc09e807d1701020e0138bcd006a2f441cb80ce80b300d45e88027179a1ccc5978397006a2f443998b2f007232cc5b08027179a0164542860b0c22325c32b86c9010610cc09580ff02022e045c884591539020e01c800509ae2a2423b8b8108a603fc09d8bd31cbe037a01ac027179a00e400083d7071e00d435886ad0c1e34a45b08a85165e04f40a38b81172e11640c98098806b009c5e6838f07ae020c01a8b2e81bf2e444b98b968107009c5e6814702b900d600284d701ae0ff2013c33f004e2cbc1d7813d1702070c01a8bd1034627f201ac027165e0cfc6104027804e0dec5e8402781da2d840138003874e2a1430a86b70c22195c3068619019600e400284d707fa0f641ed83d517a62f5c5e78e5f011e079c5c88bc512e6000c5cb40278072000412880ff170204045c8819901060184013833f0002037c1c283af075a2cbc5ea8bd101962a1401a860b02e6325c5cb8dfb17a606ac1fb8525018e2f5c12d8d2a81bf03fc5c0810117220664079800509ae070c098863b0c7a19543088973172e051c06f8b2e801b001426b800c807300e45b080ed8002338a067c733165d010662f8b2e8073001406784f101da2e440678b9700722cbc0208bcb000a022c065816f09ae00041bd8bcd072e2a1430686110c32195c0e08961032a2f4c5e483ed19d6284404acbc3012a2f12076c0cf172e00e4597800509ae25cc32a860f01bf0a3454240cf807201045e5816f000a06045c883ab0332033c2738bd31bf618e43228a9708fe12141e48bce819f2cbc5e88bd5006b00d41d48008807300e406f8bd1000a01045e580cf02de135c0dc84ef01ca2f341c783d7047a064c594845901321942072c3af1a25037e0208bcb00020ecc09e814701c9033e06680b48083010406580cd00722cba020c0cf1702010409380979722001426b83a1150a184432b897302762e5a020c0cf170205bc04b8bcd071201040048126812f06045cb808b008205bc00284d70002025c30b861d0d1e195c0e080ad032e06545e98bc907ee37b46758adf179e374461140cf800a01040b784d7012e187432b8b29016b07445cb400f881a30d2004ca8501963432002c005019e00245cb81470ba615e432682a6801300245e580df000a041c076811f0772174c067813d1702064c5e68459009600245e5833700ca03b45b080cd0082020405a800501be0e1415381150242340c07d8b911676003c070412183be07dc1068ba4823f2d84066804102de0e141d88d33165d0456212848e81db03b4002400f83262f3422c8bd30a160f8c26f800f0ca20a1c0e24107800a033c05a8daf1d8102d600280b516c203b6028872a816b2f543a280b5027a002406f83b9165e2f2c5e78339000a0e141818a850196182c3b08e050d1e14045d280570276082c5cb8bc302e6093458d8b91178a2f5c0d682730e1102d65e780091796037c1c28bd5016a0144025805716c22cbc5d28b1d0a020d6205acbd50e8a2e04004800501be033c05a845508b22f4c5e683ed076203b40ab8bfb1a5a33bc18384fc81db2cbc0048bcb02de0c0c5b0818702ad02d65c08bcf00122f2c00280df070a02d41d88bcd132e1a7435086190c7a2a745c880ed02de06040c28b9716c2010470f40ed81be0e1400283b1179a265c350863d153a2e440a38b9701be0e144cb86a10d92334c23f80bd109611ec0d88106816b2e040048bcb01be0e140678b2f007602d404e860b192e2a74090409d965e01dc542864d163a02745b040b580122f2c01d80df070a05bc1818b61030e06145cb8b91147a332a004c00501be0e141d983ad165e2f340048b8108b229cc5e78085132e2d843508cb30c7a061405a4009800a29cc00080df000a2f543a2813b172e0eb45e683b3165e0e145e780ed035a04540b7800917a60fb406384d3058e360208ac1ad19662d8404284531b022f4c2058d4281db2f3c06780df000a04ec5cb83ad179a0ecc5978385172203b46598b61010a05cc229825f02862f4a076c00101be00145ea874502762e5c1d68bcd179e0ecc597838502de00245e983ed036a031c36984cf09a60c54367849c8013))) (q (ReplayFast.packedGroup 6 0x2f4c000804d17ae242c56f8b610116345407b8b90809b00245e981b7000201341f68c851786099c0078bcf0a9e000c5be8bcb087a2f541cf8081179a0ec42268a1481031b94287855680130134067804d0012016e1cb805a8013000c5be804d0e162d840bb8008809b000c5be8bd109ca01342d18b2e809b2f440008bd3008e2d840448adf17ae01f406d84e5009a2f340078bcf067a2f546c1869f011d0136000808915be2f5c0db800f179e0fdc02680c7190a096c1388bc3178a037435a82210dc22f2c2b0833f075e346a03ec38507360e3c5e58d13179901360078001121606dc6428dd0808f000c5be8177000d0106354879108fe019c26640398c2a1adc4e640139c4a117c32086a51a3d003e001803916c2003c024804d00262f2c1d78040802701f40b7804d068e0fc40098b91008e2f4c0ce800316fa03dc667862f0c86165a03ec03916c2003c02480011925013601c8b61001e01240008c93008e2f4c5e684530a16003c0018b7d00262e4407b816f004e2f2c0268bd109ba07d423f8bd5046e144c29786bf158d003e0238bd3077e2cbc007807d01aa03845e8404787e6000c5be8013172203dc01c8b610002011c5e580a30142232c0b7801f165e333c31883d10c5e029c23f8d0e80af0504597404780722d840008d44802700e45b0800100262f4c023816f1a92397a023c04717a2004c5e983f3092637c45e5800316fa02045c080f5199e18bc34d899900ad02060098bd300722d844ad80810ed9023e3588a0c810300e44658b608027011c5e8803916c21374040808f03062e5c0cb80db0382196435b80130435023e01c8b61077e011c5e88ca100f9020601c8b61077e011c5e8807d02de328203ecb2f01ae003a023c03916c2011c0b78e0e808f00e45b08e0f00722d8403e8bd307d2060c5cb83cb09be000c5be833506820d1c5e58bcd087a0e2422980aa8073000c5be8081172e05dc01c800717a6011c5c8807d89260f32023c081172e000c5be8177000e03dc0c8807d0c66333c0238bcb0ca60f243228b028103023c0018b7d01022cbc0658097179a0e5c542809d172205d43188095000e00ec5e5409d81020efc04e8bd3092630b41df8081013a2f4c2498b2f012e2f341cb83f301962f44003816f12b630ac0788b80812f0efc040809d17a62cbc1a3822501bd02060408347184202041f8800316fa2f440038175172205045c080971bda2f4a04bc0d107b2115404b40ad8002317a040c003179a02045e5804d17a20e3c0764081979a05045c0838917aa2f3419b800316fa10f4032803d0102000407a845901fe2f4c0d581071bee0dd405685130eee04746818d230c72190414f8bc30d261b2c0f1835b164e11e2083c43d007a302c34e40ff934230ec4cd40ed979a000c5be8bd1000e03440b78175172205045c080f117e22f4c26e80ec81e3135c0768bd30926397c0178c3281db0f5c1f18cd480730efc04e800316fa03340cb817709be001c0e0804d0caa2f2c34f899b0071027659780cb001f2f3c0018b7d165e00dc0078c5317a101e60018b7d034e06b40848b96801f000c5be8b2f006e00041f4800f082a0e14039860b0d3629cc5e5899b1d622f32007c3e9165e368c0018b7d006e2f2c1d080730c161a6c4cd800f1799013e5cf80728013001c067800316fa00f4004404186820d946244013871e08945e6400797a203440018b7d007a001c5e5839b087a1e9413a861b002634e2003cbd100062df401e8041179e0f5400383a517a9010604e833f17a2000c5be803d00822f4c26e83d918222cbc624804f075e0d92020c09d044a2f440208b9700f22cbc1d78c3480830274112833f0002010406fc08f150a3124679847f012a2e4204ecbd100062df401e8bcd071e0f5c003409982822e0204bc08100062df400080f5034219bc3bb825b0c722cb430c8e21172d02560018b7d02ea03dc305860d0c8618640af800316fa05d4000819d03362f4c5e483f319ba315c04a408380062df447b8b830c71011e0018b7d02e203dc0238ccf165e01345e5407d80062df43238cf680af31245e6404d8682013c1d98e22808f000c5be819104462f4406989610c622f4c5e5897107922f3423f8397118d00ee23f83c8807331ec5e6403581b23362013c99b1dda333a006c00316fa06d40d581b117022e5c5c881711651001647a862307fd000e00280031702003409d84f0801b00d45e683eb001a30fc01a8bcd004e00e41a484451b5d003620680048007009c5e58039000a135c000800302022e4402b8047165e00ec0068bd1013a182c3088c970cae37ec5e984e71a522e5c4b98b60801b011c5978003006a2f340138bcb001a0f6c2928bd6808f000c02b810117220014013802f005a00d45e68bcb028e2e5c03e8bd109de036c5ea85251a322f5c286804d0e422e9435880470a0218ec34a86c706ba2a74233854a80fb000c017803518422f3202bc02700a32f2c00bc39f17a9000e0138bcb0002000c1c283a102f5000e0968035179a009c01c80050006304c597804b025611142c9859b190213c2001c039000a000400b8bd309ce2f440a38b2f0006094200bc0171722001426b84551bf6190431e86cb0c2211dc21980f100722a146178b60802f01840138bcb00fa2f4c22a81a10106051c597801717a20f6400640178072) (q (ReplayFast.packedGroup 6 0x11c6f581391b02111c079849d08a62f4c2278457165e0e5c0018b7d006e003c5e7833d00ca00245cb8087161a2c3c2668c2d184e2f4408a80d700e6182c306869b0bf2320c1b984f9053e046c2c7865b08c6119c338867d057e2712023c009172e004c0d38017179a114c5e98027165e0e5c0018b7d006e05bc0078bcf067a01940438135006a1b3c01c8b610112060c5c880f7007a2f441db80d7068601cc50f8032807b350c18a8bfa807300245cb8013034e003c5e78bcd067a0f740008007150a0fb46168d430c16337423f85ef0d1e37441e24035979a114c5e9816f00122e5c00981a7006a2d840038c2d1a86235c1638bfa806b000c0048b97179a114c5e98017165e0e5c5be803702de003c5e783dd03062e4424e80f7185a2f4406b80730c1a185464186b70236118c1fe4027801202d200bc009172e0504009cbcd170211645c0800f179e2f340098097132d004e0018b7d01ea003c5e7833d07ba000434e86a10d5218f41e18e25153a067c5e98b911792022c56f82e51ba100360078bcf11ea035c01c400b89ce1bba004c00b008e2d84006800900be1352004c00900162f4427080db001e2f3c1ef8197010e33c4005804716c2004c5e5800d00122f4427080db001e2f3c1ef8197002e009c23a8bd704c62f1472e816f0801009e0058bd1179a0e3c0078bcf067a1a7c0058bd100922d6200bc00b00122f4427080db001e2f3c3588c2880270034005804716c200245e884e1001e2f3c00284d4801b00240058bd109c2036c0078bcf07be000c5be8385001a2f2c022833907fa1ac434a851c801b00345e683850016011c5b0800917a213840cb800316fa00041d78b2f010200d2006c385001e2f3c19e800900162f4427080db07be0ff435880490d3e2d62005c00b1796003c5e7800316fa00240138b910026003401e801713f9004e0078bcf010e002c5e5800907be065c009804d165e000c5be843d06720e141d88a6f179900f62298d81179a0fac684838106923aca013c0f702e212146678e1d12cd004e00480010026009c597803d00922a9c5e6404988a6002201ec3b108a62f32013c0a904b6000c5be800b179601140078bcf00120f7c01e8059070a01cc305802700922f32013c38500062df400083eb17aa26843a28b81004e031a02cc00b17960e8c005806f04b6000c5e580090372000402c8bcd07d6342401580c7004e053a02cc00316fa011405480730c16003c5e783df06da01261c683e3170201245e285770a262f52013c00f179e06b44de8078802702a40058bcb00262cbc01383a313f9009e0018b7d00162f2c0228009070a01cc30886c909be3632009c00f179e002c5e583390012000c5be8013070a0ec47058bcc8027004c5c08049178a096c0058bcb00062df401380f71722022c0d68709179a0e244fe402780262e040248bc5004e2f0c133857717ad009e0098b8100922f1412d800b179600240018b7d011a15dc5eb826b179206cc3848bcd004e000c5be816f02ee32845b040498002098412e826317922f0c5eb808d19f1004e0058bcb00062df400488f7007a2cbc0418b611bd2000c5be80f5001e2f3c1ef83850762004c5e6403d8c7a1844054800b041e2f2a005c00b0e66016c597400b801600240cb800316fa137c0678035806e332c6558e608017000c5be816f02ee32cc5b04009801e2f3c5e9800907ba0f545e68bd1001625c45e5400b97a6003c5e7800907ba2f34005800316fa00d4597803719961834349843d06720d5a01acbd3001e2f3c00483dd179a0f545e8800b00062df41d88d13179610f400681b51a2e34242e8802f1be62f5450b805d0271003600181b902a5002e1c28d1300a100265e98009001601f45e8400b80120a34597800b0e662f2a005c017001300f45eb8009179206545e9800f179e021c0018b7d0002002c597803701a6332c04e861104ca195c6918059001a06c45b084e517222f440b886310e162f2a005c03d17ae00245e48bd30372000c0008049001600d41328d23036a054a005cbd300062df4030800b00ca2e045e680e5179610f4047404981b603640344035807a2f5c0048bc9032a003c5e7808700020874328805916c2012401a816f192500d60ca800f179e021c10e8651006a088c034cbc50aee2f4202cc19500062df40bb8047006a01a201ec009179206540078bcf010e000c5be826b00b22f2c04a8b61007a033402380a3019e027602f809c814702545b0804700b22f2c5e98971179a025e1ca8bd4812b01645e58bd3012a01f404b409580122f241358195001e2f3c043800316fa0254597805f006e034c04ecc7f1995025602c8bcb00122f241358bd301ca2f340328095012f1c2c5e84095832a003c5e780870002036c2728c8d010305bc6a7405980122f241358195001e2f3c043800316fa10f40268b2f00b201840058b811a2a2d84040808f801e2f3c19c800316fa01141ab86910d2e1a3c31a83c1023611fc0b781711d122e4202cc00f179e021c0048bc9032a09ac0268b2f00062df402c808116c203345c1862481030e146f44059801e2f3c043800917920654135804d165e016406d80cd17a22d84024872a80b3003c5e78087032a09ac19c800316fa10f40228c9f0d2a0d5a026c05f0742034c63f8058801306e4001815900062df40048bcb087a) (ReplayFast.packedGroup 6 0x12cc25c89a680af080c6e38efa802b29a400a8be914cd008657b8ba6802b008400a8a61126a017412a4037966e2d2c28b8b54800300041978e9d006e15d42fb40378992132c45d40018b8a16f400085c3029235b40e78329029a00bc104802100d2216c02b803704bd0006195832d1d3a04a4000400795ea21fc10a89be800316f4003885b0b86171402d8001010608542de80070b8a264a003c5c30b8a16f4003846b0b86171402d8083010a000410a898a810b170c2e285bd0a32001a041c5bd0b86020a003c05b000e020e0108a7e800f00844d7800710e102061f687a080fb14ec7634079813e34fa03bc2431af101d63e889df037a29c201fc1ab007d01ce2138ccc80e30fdc618406f8f8a3bf2036c53b17c901a611581ed194d019e5a48c250b5d017e22285fc80b709ec137832a807b168427d400980b601a402d800908ce01bc02f40098042019c02d800900da005401e8a5900e20b5c3b88ba9080e16aa038c0710e9e10ac5d48407059901c612c849b087e10f442f403d8b920054033805b001201b4038855115ae2a3c01e871916e62ab43f240719aa625742618a9304b210f421f406780b617642eb87a3005e019a037c40f005e36fa02fc5ad001214da02dc0250179002602d80bd00de00245b9842a8013016c05e806f0b9201c402f85a900b602f40e8806f196e0b5c00487f3157901c65b9855080bf01bc02d805f005e130c52e846712ba1fcc434405f80be01be02d80699a7a02f202fc32100be10c4033cabf08ce2a6202fc06d00be10e4251824f13d1017e05e805b148211b45b989fa80b702f42fe88a30bfa016c2fe864b0fda11cc1a9800914d5016e250846b1146294202cc02d0246040c3934057962a16fc11c823316e9010e3ec80430fb61ebc217879480ab0a7467a82f51bfe08b42be40538bba1cbc33c8bb080a30a7438e8dc2809f13cc2e381ff0a76371a026c6e903fe162a024cf190ae1011e2558440807b017465d4039861e0a8c62a8d471c9d00be4588039007a13b46dd802e808311c45b7403d807200f46dd856904fd00e626080390be100f626085f50073164c3ae4037967a293201acbfd170a2d045b580af17f100be20988e4805724f42ad8974804f267c43289491c92237a00ccbef17c62e1c5ce8bf91c362d2a00bc891101e1fe4101882c80270b64445890903f625ba007c76705e100363be889b037a14aa005c57f176d002603689e8800f085400040058b4a30da001c1790c0500060058b2f00020e140018b7d006e00340028bcb075a2f4406b80730c2a1adc0078074800b00041c2800316fa002c5978037001e2f3c19c843d01c62f445ea81a9174a00143068a85004e2d82002c00316fa10f40058b2f001e2f3c19c8001006e0e146054001801600340048b970006000400b8c3f005600bc1a4800517a2004c00c8bd30356139c6168d43000e07740e481548027004c0284019800a2f440068017187e007c0058b2f00322a143958b608033003c5e783df001a005c61f802f00262f2c19c8009172e182c34783c10b0a11fc5c88067034a05b40e884c6800b003c5e780131796002c597839d11ea0014305860d09ae1a3c02080670f22288c5e9401780262f2c0058b2f001a003c5e783eb07ee2f445e9839d11ea00144fe860b09621522009c00316fa002c5978037001a0cfc1bd8c3f17a20f4c1fb8c4517a5002e00680ad00162f44006800f179e000c5be8bcb008a0ce41cd843d06ae1aac34b847f0d922f54036847d09ae039a005c73300122e5c04c800316fa2f2c21e800f179e0ce4022800d076200245cb800117aa0e7c1ab8691192e26840058bd2801b00245cb801302822cbc1cc800316fa00dc00c801702de00340078bcf179a0cf40328009172e021c042899714762d843528c83030618545c8807701ee17ec08c81f7174a009e029872a803301c40048b9717a2004c00c80d700ad00660078bcf001a2f344cb86a50c2a00245cb801300062df43878056802f00340098bcd00122e5c0078bcf00062df400b8bd102822cbc1c9803701ae013a00bc00d00122e5c009800f179e2f3419e800316fa0504597803701920e5c5b08a3b19661a4c4ac8bca801b00245cb8013034e2f34001801708a62f4c013800d17a230b46a18d6d184e097c2058009172e069c0018b7d000204e46c0801b172205d46498b60801b2f340098009172e005c0a08b2f072e000c5be8037001a035c5e580730c1a186401a8d811722159400c4035979a004c0048b97002e0504597839700062df401b80d700e6182c30686190d1e00345e58135003200245cb8013034e2f340078bcf00062df42b28b91152a3662013cbcd08a62f4c0048b970026003c5e783dd09ae139c5e8838f00ae000c5be8037177100666cb8b60802f005c597816f00122e5c5e68003072e114c5e98027003605540e880190d9e00d200cc01900122e5c00981a7007200f45b08bd100aa00345e54027979a114c5e98017165e00245cb802703a22f341cb8009172e004c0d380071bd6004c085800316fa00dc0b78009172e069c0078bcf179a0cf403280870d9e00e45b08089030600f45c88bd101ee035c00680731796182c1a185f903be00ca003c16f00122e5c14b8c27024a133400385e503062d82013c017179a009c0b78009172e004c0d3800f0006)))) (q (q (ReplayFast.packedGroup 6 0x271c17a8b0480b3035c2a38a4903fa2eea01cc5cd0b2a364c60182e50496151c2328aa8804f00e45fc838917ed008652b80210bfa1ed42e9402195c631cc39980010b9a174c2c9814b0892138c0108a810baa177433c802708c624dc47d8efd1381008600089f5138e2c1417a8020807f11541604039873e1b6a016c63d010900864e3890313ea03244b5400b876a02fc06b4001810205d40058001001f019c06b40018002053c040800b0b7a00940a9810b0bae24040ba83bb1aca0fe4179830102e5002e04080010b7a042c0a7802d0b26111c005857b01d2052c01f800f0531002e0a78001005a16f42ca80250bd217ac2ba8de705d20bac02c877f004205b2000c1750072002c00082fa801701ac2e7800b011305740b5800880d7173416f40398b8a0c3c75e806b1bde053c0128038810305d40a7808101121714163830f05463af466f802500d6022c24881ee811302040ba808902c608a2044c08102ea08ac2ca8ca6810302242b983130166030405c85f701023172010c0210182355c12482a9016a0b7c0b74089829e022405d80c50ad60c4463185f7099e042c291808d0162003e2b583110bee318c163814f04da003c104815905be2cec24a40b182c6053c016856b06220a04123821e811b0c040008ba70f0622ea044cbe90111022e0b6810f021a05f2044c14f004a022443080d702ea05740858153001214e40ac8dd68113053c045808d011202c43a28acb01ca00940ee8be90216051c09e813b028605042eb829d0952319c0de896d16b905f627f859c82071cd408141758b861734341830112021a0c179814f0216175c0128174829f00bc00a8be90266107c09b8135029e002408584f50bb205f4118809082f704d4101813682eb054c0b9c13100ea1ca20b8c16b02b905be55c812082d714ec090415f822e04b2004c00914f1002e004800a80eb002403a402b801200aa0aec00914fd0566004857e82af00246f2415580122c220a9c0091951053e0048768828f00243a8414380121d4a0a0c0090e8104f6004877a827700243aa41398012293209bc00911a504d6004893e8267002452d41318012277a096c0090fa104ae004879a8253002448d4127801223fa092c009116d048e0048a868243002442d411f801223b208ec00910e104660048820822b14e406b410b80122a0a084c4270029041e04c84df19e9040e1be80d681ff0ddc6368137109903de24b801481eb35b447140f3802a220c36a40e788ca035a072c30105d9038e5f4878f008e106443940a5814a29ea024c203009102f62b18ec9002d02964f080d680d3036403440958396113200ac0e315c6039405e80a5123e02944bb80150baa038c04a85cd19f620dc2c989ef1ab20bfc0e640bd814a038c57189ec814b24d40718a6117d229a405e80d1017a038c5308be914d202540b780a50132193c57d8cf50e2a036426d819707ce098c03080ac81a317542d280e6817b038c639898881330a7417a8604812f0bd43388673182a1a244548e5a812b005406880bd012e2ba463989b519f62b942dc8877042a257c14e85a50fd2025417a80ef177e05e41824097926a025405e809910f631cc5f4882b19f629a40ec88790a4e025a04cc0bd01321fbc0ff80d101e603d406b80150baa177c577875b1c0613d454d83670e5d03d604c80bd0eea03442a382310e7e1d6c5b340f38132168405e89bb0b8e316405e80f11cf6180a078c0bd0eb502662d0809518e62fa467d8a690baa03c44db87eb05420262078cbe914d21754639804f0a7615bc5b340ed86aa035a068c0e301a22fa4072891514d2025449b87a71ad22542072cc7301c5034653080e318e6038c5f48a690baa169404a80ed0cee19c433c86730dda305433d86890bba0c8c19d829d1cb63144068821501ca33ec56e40ed9312038c5f48a69012a171c3c488750d46358a073c097013103965f48a690e0620ac67d807d136d025604a89d481c700245334095817a2b8c53340838d0a1b84041809500c60ae2070c0d901bf065c03440dd85ea0a7419840998dae177439b8098812f16842ee86790dae1cdc33e85b109e608447498dc305ea1d8c72d8729069e03e42af855d08b6025a06dc07d03fe303206bc923140609a406d89cf01ae281c06e855b19f6281206eca071172080c327897b0546210414480dd0b0614d417982e904860b4c24640dd85122a4415682f30cee094c17440db81b6210406e8a050a76280a06ecf2101ad036e06b8a03094a082416e8bb681af002450440918a3e264a01fc0011d0100b62de873b0a5900061808af71d3a075c51683010002075c0e781db15ee00fc2ca8df9189628ac0b6802d049100fe1808e9d1cd217cc048803e819b1764158400b8412002a01bc553006d008e066802281ab05ac0f940d18f920b443e940b58b8a02d204cce931cb60f9c17a829d0d1a19e4303831d063e3bec62880d9032e0262067ce491af63312066c65d0821032e10186b881930a7454840c7842a16dc14e8efb0cee19c437c867b08b902d618b82c91d7502be3a58d02815b1d2c64640ab8e9630e2054c74b175d029e3a5891281471d2c155409f8e96323a04ec74b050902663a581e0812f1d2c33040958e9618aa047c74b1931021e3a5866e810b1d2c2ff40838e9618b2034c74b0cd5017633a8bea80b7) (q (ReplayFast.packedGroup 6 0x10e0ad8cc900850116612830c807f303c03d8b54805b389c0024029948200ac016803f148a17f401189d11ad206f441385d5133a00a4452403f8002008c4a7802b134627440168a45037a21a401189d1019e238a016c00517d200b4434800500562fa401689a3129e33ec523804f156500b64988a41005a00fc431802313a20154257829d05ea13ac0dc8dd3064e1a1a01fc02d109a008c4e880970b8d00b64c2802b98e60012014c8ef1de1009e64d803c80472b8c0024021800a0164042401599f60012004c5d3000b005409b8027001216840108023026612e4002841f019a175439286c10b6600a423080fb0d9a122401582f705ea04d403085a10bba19e41018e5700a60ab40228339053e00b40974027804e04246ac8137004600242ea8021007e009a014c015005100160028130805304dc01185d5001200a40bd808c8053008c00280010042002401481b900ea32dc02e807e8053175400485a1000a17743468029026100ae00081230056001409885d5004200242d08213023a175401080090b42009c750803f82120a0c09a402b8baa001401080090b42049408f812b0e5216cc5ab81b90c1222b40934005800204dc00280730216056409a800909ea009c67385ed06a600fc02f4005804a00840158155000900ae0a8802a800b001409a403d821203da015c00902ba05ac01e81590002057400484f30a0a1bc433c86e70de600ac77d809080570464015841b025100f6000815d0012042c0b8803d0ab6048a01ec00902b201dc3b94005826e00140484027802a04d40ac8021007a009c2b1403d82be04e200fc29d0b6a2efa006c52b1136004c00b800d0209007601e8725017a305441188111d26203a00ac0250046026c021801d0b3600540258ed1003e063403c8db0803b010c75c82eb05de300c13b801d031a01e40c581c703a6122c02484e8813704d409b80090baa080c69e813909460256029843d0ac502260808a9480e72b8c039813901122b8c08b813481130224571812c8113044c6dc8b89011232d404a841305f9025608988af03aa2e240448333196a36e404a809b15be0c9204ac113115e07540c48b89014202dc0d880011665022614a81d5031225fc6304073822600047728cc1088e0254039408196a6172c58c4007810233ec003408186a604840048001010202240aa808d804204d4029c5a100a5022600481ff02690206040840d00490206004805f80be0482003c0890102023400380a5015e02c425a80b31ad235bc3c2853b00aa1eaa059cae313b614ec57188348163214c29d8a6c815f001c000885d0a762a02052c00714ae14ec42740078b9a169c5718e27011a02046b780a5000e274c52b8ac510de25543f182f5042a0a743ab40a58002222c4fc896f15f21fdc0de80cf1211001e15a80a513e624dc00388e101dd02964ec84b51ad237fc3c687a90476041a02cc0a5015e0454440805914ad02be43f805910dd0296000806700be295c5828af5096a2b8c4fa8ed912050236639808d131a14ec412408d98e6263a045c109088d020620681670ba62b8c2e68e290b8205242758081010b021408a806710590216417805f138d02062578be9010204540338854810302044fa896b160a0154443408180be215a03fc135026e048c2ea80ca80f70e5c06b406b8742035a033c54101ad017e2a380d680bb0e2c06b405988d2035a00ac4990029012e24e8014809312fc00a404382ca0052020c5b918c900fe000850280670184057402f80021362002c005024100a66628120804f1754011c001024500860ab802701e236dc2138023054a00841a54023826a024414e802301e2055c0a98d6d02260abc3388c150052025c098402983b63b9425786fb05e6176c19740278012054c078802f02ae109c0ae80270a06111c1a98113026e012409a402782ba002406b853902ba002427980f102ae04dc09a82030a0a1bc433c87ce8047054c078802f024500862168eb280372b8c67d8aa518e6000401085cd0ba6165400d840d0812009c0a281eb0066008c01c802910d62f8201cc9d310e60bd44144033800201745f0884f0053114c01f40278b9a164c399840d00be102407585d3029633ec5528c7300f60514104859500023ae443581eb17c200a40f2853b004d00a62c88593022200e40148033069a0d4201cc1690931009e5f08593000213cc01c834d093e009a01cc59100020d341a884f317c200a401980d5004f2bc431380f2803703ac6398cfb0042174c0a587330b9a164c2248ae3154a035c03f84871bd2053400e801b044e012c2a08b9b0082016401c8027004a010a02cc22701ae15040208b9b0b9a164c2248067031e010e06b8541000201640358043149e05dc17a801716f101ae232862880cf17342c9844909c6035c2d385950002009c6c9818f18060b94294824b094e0164182801301ea029444f8909098a1e7202cc9d108ca274a025c0eb18e6174c0a587330b9a164c22484e300fe00740a68de90b4e1654571800100962af402c818f01fe019c182883480b32af4000818f00ce016441a406790d220cc071882280b30bd4412404b81d601fc00d801d082a1bbc1f48497004a14a201cc0010cea1052010c857154a2b8c639873301d6000452b8021081a232c06b807f090e0074025844d119e00e4013805913ea) (ReplayFast.packedGroup 6 0x1bc07380110006200c02686f508350046076811509e6000442e81ff00c5003e001894505b5003640a8939000225040158005010a00544878e930e721bac20d893a80130bd46e180ef0ce219cc60a867b0d123a4c72d8763063a0c7c00183e704c6068406c80ab010607c42b04007802a00340658cb7016e00b42228007159a3532003c00d002202dc06780af014a002406584f1005a1114003837b09d60124007803f04fa02c4299801900f62c5c2c684591051003e00680af014a053c00740118196176a007c00500250036016800d019e111a006c011001e0004012804500560084006820900910046007802d015e000422380a50b2a00446b280c3004a022405940118022003c0168447015e02942228007004a006c0608309007600042c38081022616542ec80b9189e15e43bf823f10ba001400e401b815e16540528001016500460168445088e04040578009000e003c01d837b0002161c2ca8025005e2a5406081af006a1c6c0168445000e0dec22380af014a002400080cb0efe355c2bc853300220064229801a801f003c01e8a33004e0ee41af8ec10775009e007803d016e00b446e8444801f00c401385bb001d00c6000886b0b2a02ba011c04305d5007e0ff801f0c9d001600a8005000629d2002c00310ae000c03f8005000624ec00fc2f500060a742e381ff00aa19c404c8afb07ce19ec0cb826301b2314404182350896158200bc81f00e620241018efd01a2026467a84db012e2202005c015138d00160018015131d000e01580030ab60014418853b1391001600188250006156c2ae855f0a1a002c0028209002e175400f80cd196e17f44e48b671279007e05f8533003e15e41de401f867e017a00bc0bf018a008c02580bb01960824159805b045d00160578593000a111c0658009019e22441048bbd172a2dfc59580d308b2023a002c5590a1a005c0028891006500161038c1d0009005e113803106d20016002810280171564286801f0006002c05785930412005c22380cf0091002e286803706c6002a01bc0d503d5002e2ac850d003e0144002806b006d0016002800a80a3301428b8bde80672eac28b8bbc803f2b041c080b50af5000e001855b1279000e00f80030a2e144401984f3053a16942d8850d0baa01442f082b700ca196c361846100b10196043841700b2024c20f80bd170e00240454051803e014439b829d0cfa0af402c40638a0e3bea028c033003e16c414e85d50b4a13cc32d86731b86044c0438059083e022a00fc003042a018c028803309e60a742d2855d0abe16c42ea82f501be1d8c07080690d12196c22d80d680070144019829d0b4a15742af85d501220bd4628806501de007c33e867f0a7619cc3458efb063a000c06440918ab60242049c059083e106404d808b009600242278451170d021e04d841900b10146019829d0b4a175477e82030cee19c462c86ed0cf60f3c2b88d77082e0d4c2888c510c0610d4222809a8067156c05082f501c60a742d2855d0abe16c42ea805100c6145410b809d0ec6027c62c86f71df6370c10080a71bfe0c74344864908b6068407e80a30eee021c01986470c72107421181611906046c368809302fd029e07185b10abe1574028809f18b23bec10080630a2a085c04e87630baa0a742d286f701fa370c14580a7156e068422d8086814f064c05180a8813f16c42af855d01c6018c28a8217013a1d8c17a85a50baa1a2c39c831f063a396c1458603032e0a742d284db013e370c338858f08b61204053409f82f202b204ec2f5053a16942ea867d0c0e19fc339865b0e7a1a2c77d8dc301f2396c18f831d0402065c145809d013e1b5c36f84210846136c25d405185ea0a7454885a50baa0144628801f0afa19f433f81970d160c7414586d702f2136c3a480ac81c7156c4824069863e01a418e40e1956e01a46ff40d7853a016417a855d0abe16c406b80e10a76144415d874701bd03862ae80590b620bd406b855f00ca08544274069832601a206fc6070cfe1cf43458c6b063e038418e406589e60a7417a85b1003e0aec2be81970cfa1a0433f86730df21a2c2e3851b063a019403440d789e60a7477e80570ce2144476540cb819602da004c13f001103560f68008819f052c00440cd829a0022065c1490011032627980c903f2081406c80cb04060bd414e85b50b4a1754066806313e2014433e865b051e180406884db086e120425640cd81b2037c06440cb832e0a742da85a50baa0f9c25b8e930e6e1ce4339865b0cfe370c3b180a30caa2ca2064c4f305ea0a742da85a519ea396c2be89b90a8a2adc0fc8203040a1cdc10c819301b219cc6e180a30cd9031600483af0f6102fe113822900620b1205ecc351a2e03da05dc3f700470e0c651842908890036011800c8073008c4ec401b804600e2002c01b00090076011801c8173008c18c40b79c52001205ac023100902ce0118d708163008c39840af8b9a0012052c5c10009028601189f68137008c4e8409180462772046c02310690216011891c80ff008c4ed407980461e0203bc02312f101d6011883880e7008c41e4071804622ca030c02313f1017e0028023100a30c2014c0290fb10176014878680b3008c4e9405380022172013c0c3016e03141f6802680970014084844506be33ec0388a3300790126595807b1779))) (q (q (ReplayFast.packedGroup 3 0x3bec10a82410ce2019c366867b015e2dcc0208ad30b2a2be41798022801f002442a800f001200ac4c6400f80060024006829d042a252c01c4009800e0034004800f002201f437380db182a1bfc14d8d7f1495004600380091099003e00480070002293a004c02b000200244ca85d50022003400781ff08760252008c00d001e07fc036400f801200ac4124009801a00240278052801300340278003002213cc00680190036003c20c8059001210dc068400f800617542dc829d0b4a011c32d800f00f21cdc02c8b730b0201d200dc5010c9e023200cc4f30036015c00c401b801e023200cc41910050046006811501da) (ReplayFast.packedGroup 2 0x4402e805300021754001878d0956045c015801c8023001c0078009001a00a40088799022e01c4000890911d2037401588aa80230024006802b0022263414481fb00022bec53d4011805600340fd800900021694030807700b2175400180c709ee0282007c02b001e014c004800d0002242403080131396)) (q (ReplayFast.packedGroup 1 0x221c004829d0aaa193c116894a801700ac00680070016007c001898e801700ac0018017105d0026001800a800f000c00a807e8007001c004800d001e) (ReplayFast.packedGroup 0 0x150002000c540802b001a001c00180050016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22651 : (runProg 6 (evenMask 217) (s22651,get4 s22651 0) p22651).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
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
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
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
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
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
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h38 h44 h64 h76 h84 h90 h93 h102 h107 h116 h118 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u108 := (R u44 Z2242 44)
  have u54 := (R u118 Z2772 118)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u117 := (R u126 (R u120 (R u118 Z2800 118) 120) 126)
  have u114 := (R u126 (R u120 (R u118 Z2809 118) 120) 126)
  have u86 := (R u126 (R u120 (R u118 Z2813 118) 120) 126)
  have good : Claims4 f s22651 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5063 u84 84) u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z881,(R (R Z5656 u38 38) u102 102),Z881,Z881⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z7796 u116 116),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,Z3326⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5173 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1177,(R (R Z5746 u38 38) u102 102),Z1177,Z1177⟩,Z2296,Z3577⟩,⟨⟨(R u65 Z418 65),(R Z5297 u86 86),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u93 Z1583 93),(R Z5849 u117 117),(R u93 Z1583 93),(R u93 Z1583 93)⟩,Z2576,Z3803⟩,⟨⟨Z679,(R Z5448 u114 114),Z679,Z679⟩,⟨(R Z1816 u107 107),(R Z7217 u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R u57 Z2940 57),(R Z4908 u84 84)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z5086 u84 84) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z961,(R Z5678 u107 107),Z961,Z961⟩,(R u57 Z2097 57),Z3380⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z5209 u86 86),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u57 Z1245 57),Z5769,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u62 Z2351 62),Z3647⟩,⟨⟨(R u76 Z470 76),(R (R Z5346 u90 90) u114 114),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1630 u30 30) u64 64),Z6793,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,Z2652,Z3866⟩,⟨⟨(R u7 Z723 7),(R Z5469 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u44 Z1833 44),(R Z7488 u116 116),(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R u62 (R u57 Z2970 57) 62),(R Z4940 u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5127 u38 38) u84 84) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z992 u28 28),(R (R (R Z5708 u38 38) u102 102) u107 107),(R Z992 u28 28),(R Z992 u28 28)⟩,Z2161,Z3430⟩,⟨⟨(R u71 Z330 71),(R Z5253 u86 86),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1366 u28 28),(R Z5794 u107 107),(R Z1366 u28 28),(R Z1366 u28 28)⟩,Z2430,Z3716⟩,⟨⟨(R u76 Z577 76),(R (R (R Z5372 u38 38) u90 90) u102 102),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u65 Z1692 65),(R Z6854 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2676,Z4116⟩,⟨⟨(R Z780 u12 12),Z5489,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1893 u38 38),(R Z7564 u116 116),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u121 Z3048 121),(R Z4996 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5150 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z5726 u38 38) u102 102) u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2215,Z3524⟩,⟨⟨(R u71 Z362 71),(R (R Z5273 u86 86) u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u93 Z1484 93),Z5821,(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2463,Z3756⟩,⟨⟨(R Z625 u29 29),(R Z5395 u90 90),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1753,(R Z6961 u28 28),Z1753,Z1753⟩,(R Z2848 u56 56),(R (R Z4528 u38 38) u102 102)⟩,⟨⟨(R u1 Z814 1),(R (R Z5607 u38 38) u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1993 7),Z7615,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3231,(R Z5022 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5068 u84 84) u86 86),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114),(R (R Z5661 u38 38) u102 102),(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114),(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114)⟩,⟨(R u120 Z2062 120),(R Z7825 u116 116),(R u120 Z2062 120),(R u120 Z2062 120)⟩,Z3341⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5181 u84 84) u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1193,(R Z5753 u107 107),Z1193,Z1193⟩,Z2316,Z3615⟩,⟨⟨(R u65 Z427 65),(R (R Z5302 u86 86) u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1589,(R Z5871 u117 117),Z1589,Z1589⟩,(R Z2585 u54 54),Z3824⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5456 u38 38) u102 102),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u44 Z1820 44),Z7277,(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u57 Z2945 57),(R Z4913 u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5093 u84 84) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z968 u84 84),(R Z5683 u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,(R u121 Z2117 121),Z3386⟩,⟨⟨(R u7 Z305 7),(R Z5215 u86 86),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5774 u114 114),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,(R u62 Z2364 62),Z3663⟩,⟨⟨Z484,(R Z5355 u90 90),Z484,Z484⟩,⟨Z1649,Z6803,Z1649,Z1649⟩,Z2658,Z3875⟩,⟨⟨(R u71 Z739 71),(R (R Z5475 u107 107) u114 114),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1837,Z7498,Z1837,Z1837⟩,(R u57 Z3019 57),(R (R Z4946 u90 90) u114 114)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5136 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1072 u86 86) u117 117),(R (R Z5712 u38 38) u102 102),(R (R Z1072 u86 86) u117 117),(R (R Z1072 u86 86) u117 117)⟩,(R (R Z2186 u108 108) u122 122),Z3452⟩,⟨⟨Z334,(R (R (R Z5260 u38 38) u86 86) u102 102),Z334,Z334⟩,⟨Z1378,(R (R Z5798 u107 107) u117 117),Z1378,Z1378⟩,Z2441,Z3729⟩,⟨⟨(R u76 Z584 76),(R Z5377 u90 90),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u65 Z1700 65),Z6864,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2686,(R (R Z4165 u84 84) u114 114)⟩,⟨⟨(R u76 Z790 76),(R (R Z5495 u114 114) u117 117),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1919 u102 102),(R Z7588 u28 28),(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z3071,(R (R Z5005 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5156 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5731 u38 38) u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u44 Z2247 44),Z3534⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5279 u86 86) u107 107) u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5826 u114 114),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,(R (R (R Z2501 u108 108) u110 110) u128 128),Z3776⟩,⟨⟨(R u93 Z641 93),(R Z5401 u90 90),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z6996 u28 28),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,(R u120 Z2859 120),(R (R Z4548 u38 38) u102 102)⟩,⟨⟨(R u65 Z847 65),Z5615,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2007 71),Z7631,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3254,(R Z5030 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5075 u84 84) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R (R Z916 u84 84) u86 86) u90 90) u114 114),(R Z5666 u114 114),(R (R (R (R Z916 u84 84) u86 86) u90 90) u114 114),(R (R (R (R Z916 u84 84) u86 86) u90 90) u114 114)⟩,⟨(R u120 Z2075 120),(R Z7852 u116 116),(R u120 Z2075 120),(R u120 Z2075 120)⟩,Z3355⟩,⟨⟨Z247,(R (R Z5193 u86 86) u90 90),Z247,Z247⟩,⟨(R Z1206 u56 56),(R Z5759 u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,Z2334,Z3632⟩,⟨⟨Z436,(R Z5317 u90 90),Z436,Z436⟩,⟨(R u93 Z1594 93),Z6734,(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2620,Z3835⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5460 u38 38) u102 102) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1824,(R Z7322 u28 28),Z1824,Z1824⟩,(R u121 Z2955 121),(R (R Z4921 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5098 u84 84) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z974,(R Z5689 u117 117),Z974,Z974⟩,(R Z2131 u107 107),Z3413⟩,⟨⟨(R u71 Z318 71),(R (R Z5238 u86 86) u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1312 u28 28),(R Z5779 u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,Z2402,Z3691⟩,⟨⟨(R Z515 u12 12),(R (R (R Z5363 u38 38) u90 90) u102 102),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1657 u128 128),Z6811,(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R Z2663 u116 116),Z3879⟩,⟨⟨(R u71 Z746 71),(R Z5480 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1851,(R Z7512 u28 28),Z1851,Z1851⟩,(R u57 Z3029 57),(R Z4957 u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5140 u38 38) u84 84) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1088,(R (R (R Z5717 u38 38) u102 102) u107 107),Z1088,Z1088⟩,(R u44 Z2193 44),Z3469⟩,⟨⟨(R u7 Z338 7),(R (R (R (R Z5264 u38 38) u86 86) u102 102) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1389,(R (R Z5805 u107 107) u114 114),Z1389,Z1389⟩,(R Z2450 u107 107),Z3737⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R (R Z5382 u90 90) u107 107),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨Z1706,(R Z6876 u116 116),Z1706,Z1706⟩,(R Z2740 u54 54),(R Z4308 u90 90)⟩,⟨⟨(R u76 Z797 76),(R (R Z5598 u38 38) u102 102),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1923 u117 117),(R Z7592 u28 28),(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R Z5010 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5163 u84 84) u107 107),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u71 Z1163 71),(R (R Z5736 u38 38) u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u44 Z2254 44),Z3563⟩,⟨⟨(R u71 Z370 71),(R Z5285 u86 86),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5834 u117 117),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R (R (R Z2506 u108 108) u110 110) u128 128),Z3783⟩,⟨⟨Z653,(R (R Z5413 u90 90) u117 117),Z653,Z653⟩,⟨Z1787,Z7054,Z1787,Z1787⟩,(R Z2877 u117 117),(R (R Z4600 u107 107) u114 114)⟩,⟨⟨(R u65 Z854 65),Z5630,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2016 71),(R Z7730 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R Z3258 u125 125) u128 128),(R Z5036 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5080 u84 84) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z935,(R Z5672 u107 107),Z935,Z935⟩,(R u57 Z2086 57),Z3373⟩,⟨⟨(R Z270 u38 38),(R (R Z5200 u86 86) u90 90),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R Z1229 u84 84) u86 86),(R Z5764 u117 117),(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,(R (R Z2344 u110 110) u125 125),Z3641⟩,⟨⟨(R Z461 u12 12),(R (R Z5321 u90 90) u114 114),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1604,(R Z6777 u116 116),Z1604,Z1604⟩,Z2635,Z3859⟩,⟨⟨(R u7 Z716 7),Z5465,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1828,Z7418,Z1828,Z1828⟩,(R u121 Z2962 121),(R (R Z4931 u86 86) u114 114)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5120 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z982,(R Z5696 u114 114),Z982,Z982⟩,(R u44 Z2147 44),Z3424⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5247 u38 38) u86 86) u102 102),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1362 u28 28),(R Z5789 u107 107),(R Z1362 u28 28),(R Z1362 u28 28)⟩,Z2413,Z3703⟩,⟨⟨(R Z545 u107 107),(R (R (R (R Z5367 u38 38) u90 90) u102 102) u114 114),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u1 Z1666 1),Z6817,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2669,Z3883⟩,⟨⟨Z758,(R Z5484 u117 117),Z758,Z758⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z7530 u28 28),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,(R u57 Z3033 57),(R Z4985 u114 114)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R (R Z5144 u38 38) u84 84) u102 102) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R (R Z5721 u38 38) u102 102) u107 107) u117 117),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R u44 Z2198 44),Z3475⟩,⟨⟨(R u7 Z342 7),(R Z5269 u86 86),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1427,(R Z5816 u107 107),Z1427,Z1427⟩,(R u44 Z2455 44),Z3750⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R (R (R Z5386 u90 90) u107 107) u117 117),(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨(R Z1735 u38 38),Z6918,(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2825,Z4488⟩,⟨⟨(R u76 Z802 76),(R (R (R Z5602 u38 38) u102 102) u114 114),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u7 Z1986 7),Z7598,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u62 (R u57 Z3130 57) 62),(R Z5015 u114 114)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z5167 u84 84),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u71 Z1171 71),(R (R (R Z5741 u38 38) u102 102) u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u44 (R Z2266 u12 12) 44),Z3570⟩,⟨⟨(R u1 Z396 1),(R (R Z5292 u86 86) u114 114),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1571,(R Z5842 u114 114),Z1571,Z1571⟩,(R u57 Z2522 57),Z3789⟩,⟨⟨Z665,(R Z5437 u114 114),Z665,Z665⟩,⟨Z1797,(R Z7093 u116 116),Z1797,Z1797⟩,(R u120 (R u118 Z2920 118) 120),(R Z4660 u117 117)⟩,⟨⟨Z873,(R Z5642 u114 114),Z873,Z873⟩,⟨(R u71 Z2022 71),(R Z7780 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3317,(R (R Z5058 u84 84) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5064 u84 84) u86 86) u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z882,(R (R (R Z5657 u38 38) u102 102) u114 114),Z882,Z882⟩,⟨(R Z2055 u56 56),Z7798,(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3327⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5174 u84 84) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1182,(R (R (R Z5748 u38 38) u102 102) u117 117),Z1182,Z1182⟩,Z2304,Z3579⟩,⟨⟨(R u65 Z421 65),(R (R Z5298 u86 86) u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1585,(R Z5855 u114 114),Z1585,Z1585⟩,(R Z2581 u54 54),Z3805⟩,⟨⟨Z680,Z5449,Z680,Z680⟩,⟨(R Z1817 u107 107),Z7220,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u57 Z2941 57),(R Z4909 u84 84)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z5087 u84 84) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z964 u84 84),(R Z5679 u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,(R u57 Z2100 57),Z3382⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R (R Z5211 u38 38) u86 86) u102 102),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5770 u117 117),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,(R u62 Z2354 62),Z3649⟩,⟨⟨Z473,(R (R (R Z5352 u38 38) u90 90) u102 102),Z473,Z473⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6795,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2655,Z3868⟩,⟨⟨(R u7 Z725 7),Z5472,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1834,Z7490,Z1834,Z1834⟩,(R u62 (R u57 Z2971 57) 62),(R (R (R Z4941 u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5131 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1023,(R (R Z5709 u38 38) u102 102),Z1023,Z1023⟩,Z2171,Z3441⟩,⟨⟨(R u71 Z331 71),(R Z5256 u86 86),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1369,(R Z5795 u107 107),Z1369,Z1369⟩,Z2431,Z3718⟩,⟨⟨(R u76 Z578 76),(R (R Z5373 u90 90) u107 107),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u65 Z1694 65),Z6856,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2680,(R (R (R Z4146 u38 38) u84 84) u102 102)⟩,⟨⟨Z782,(R Z5490 u117 117),Z782,Z782⟩,⟨(R Z1894 u38 38),(R Z7568 u28 28),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u121 Z3055 121),(R (R Z5002 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5151 u84 84) u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5727 u38 38) u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u44 Z2243 44),Z3527⟩,⟨⟨(R u71 Z363 71),(R Z5276 u86 86),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u93 Z1485 93),Z5822,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u44 Z2467 44),Z3757⟩,⟨⟨(R u93 Z628 93),(R Z5396 u90 90),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R Z1759 u102 102) u114 114),(R Z6969 u116 116),(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,(R u120 Z2856 120),(R (R (R Z4531 u38 38) u102 102) u114 114)⟩,⟨⟨(R u1 Z817 1),(R Z5608 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1995 7),(R Z7616 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z3232 u64 64),(R (R Z5023 u107 107) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5071 u84 84) u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R (R Z913 u84 84) u86 86) u114 114),(R (R Z5662 u38 38) u102 102),(R (R (R Z913 u84 84) u86 86) u114 114),(R (R (R Z913 u84 84) u86 86) u114 114)⟩,⟨(R u120 Z2064 120),(R Z7830 u116 116),(R u120 Z2064 120),(R u120 Z2064 120)⟩,Z3351⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5182 u84 84) u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1196,(R Z5754 u107 107),Z1196,Z1196⟩,Z2318,Z3616⟩,⟨⟨(R u65 Z428 65),(R (R Z5308 u86 86) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u93 Z1590 93),(R Z6363 u28 28),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R Z2586 u54 54),Z3825⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5457 u38 38) u102 102),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1821,(R Z7290 u116 116),Z1821,Z1821⟩,(R u57 Z2946 57),(R Z4914 u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5094 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z969,Z5686,Z969,Z969⟩,(R u121 Z2119 121),Z3388⟩,⟨⟨(R u7 Z306 7),(R (R Z5216 u86 86) u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5775 u114 114) u117 117),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,(R u62 Z2367 62),Z3665⟩,⟨⟨(R Z491 u90 90),(R Z5356 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z6804 u116 116),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R Z2660 u116 116),Z3876⟩,⟨⟨(R u71 Z740 71),(R Z5476 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u44 Z1838 44),(R Z7499 u116 116),(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R u57 Z3020 57),(R Z4947 u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5137 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1077,(R (R (R Z5713 u38 38) u102 102) u117 117),Z1077,Z1077⟩,(R (R Z2187 u110 110) u122 122),Z3454⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5261 u38 38) u86 86) u102 102),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1379,(R Z5800 u107 107),Z1379,Z1379⟩,Z2443,Z3732⟩,⟨⟨(R u76 Z586 76),(R (R Z5378 u90 90) u117 117),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u65 Z1701 65),(R Z6867 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2687 u56 56),(R (R (R Z4211 u38 38) u86 86) u102 102)⟩,⟨⟨(R u76 Z791 76),(R Z5498 u114 114),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z7589 u28 28),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,(R (R Z3093 u28 28) u64 64),(R (R (R Z5006 u38 38) u102 102) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5157 u84 84) u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5732 u38 38) u102 102) u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u44 Z2248 44),Z3545⟩,⟨⟨(R u71 Z367 71),(R (R (R Z5281 u86 86) u107 107) u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5827 u114 114),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,(R (R (R Z2503 u108 108) u110 110) u128 128),Z3778⟩,⟨⟨(R u93 Z644 93),(R (R Z5403 u90 90) u114 114),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R Z1764 u102 102) u114 114),(R Z7007 u116 116),(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,(R u120 Z2860 120),(R (R Z4552 u38 38) u102 102)⟩,⟨⟨(R u65 Z849 65),(R Z5617 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2010 71),(R Z7641 u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3255,Z5031⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5076 u84 84) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z917,Z5667,Z917,Z917⟩,(R u120 Z2076 120),Z3357⟩,⟨⟨Z261,(R (R Z5195 u86 86) u90 90),Z261,Z261⟩,⟨(R Z1207 u56 56),(R Z5760 u107 107),(R Z1207 u56 56),(R Z1207 u56 56)⟩,Z2336,Z3633⟩,⟨⟨Z440,(R (R Z5318 u90 90) u107 107),Z440,Z440⟩,⟨(R u93 Z1595 93),Z6735,(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2623,Z3837⟩,⟨⟨(R u7 Z710 7),(R (R Z5462 u38 38) u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1825,Z7398,Z1825,Z1825⟩,(R u121 Z2956 121),(R (R (R Z4926 u38 38) u86 86) u102 102)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5101 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z976,Z5691,Z976,Z976⟩,Z2136,Z3415⟩,⟨⟨(R u71 Z320 71),(R (R Z5241 u86 86) u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5782,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,Z2404,Z3692⟩,⟨⟨(R Z518 u12 12),(R (R (R (R Z5364 u38 38) u90 90) u102 102) u107 107),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1658 u94 94) u128 128),Z6813,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,(R Z2664 u116 116),Z3880⟩,⟨⟨(R u71 Z748 71),Z5481,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1857,(R Z7520 u116 116),Z1857,Z1857⟩,(R u57 Z3030 57),Z4958⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5141 u38 38) u84 84) u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z5718 u38 38) u102 102) u107 107),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u44 Z2194 44),Z3470⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5266 u38 38) u86 86) u102 102),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1391,(R (R Z5806 u107 107) u114 114),Z1391,Z1391⟩,(R Z2452 u107 107),Z3738⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R (R Z5383 u90 90) u107 107),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨Z1712,(R Z6881 u116 116),Z1712,Z1712⟩,(R Z2741 u54 54),Z4364⟩,⟨⟨Z799,(R (R (R Z5599 u38 38) u102 102) u107 107),Z799,Z799⟩,⟨Z1977,(R Z7594 u28 28),Z1977,Z1977⟩,(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),(R (R Z5011 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5164 u84 84) u107 107),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u71 Z1165 71),(R (R Z5737 u38 38) u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u44 Z2256 44),Z3564⟩,⟨⟨Z387,(R (R Z5288 u86 86) u117 117),Z387,Z387⟩,⟨Z1553,Z5837,Z1553,Z1553⟩,(R u57 Z2509 57),Z3784⟩,⟨⟨Z654,(R (R Z5414 u90 90) u117 117),Z654,Z654⟩,⟨Z1788,Z7068,Z1788,Z1788⟩,(R u120 (R u118 Z2907 118) 120),(R Z4628 u114 114)⟩,⟨⟨(R u65 Z856 65),(R Z5632 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2018 71),(R Z7753 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R Z3259 u125 125) u128 128),(R Z5038 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5081 u84 84) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z938,(R Z5673 u107 107),Z938,Z938⟩,(R u57 Z2089 57),Z3375⟩,⟨⟨Z284,(R (R Z5201 u86 86) u90 90),Z284,Z284⟩,⟨Z1235,Z5766,Z1235,Z1235⟩,(R (R Z2345 u110 110) u125 125),Z3642⟩,⟨⟨(R Z462 u12 12),(R Z5325 u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1614,Z6779,Z1614,Z1614⟩,Z2637,Z3860⟩,⟨⟨(R u7 Z719 7),Z5466,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u44 Z1829 44),(R Z7421 u116 116),(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R u121 Z2963 121),(R Z4935 u86 86)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5121 u84 84) u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z983,(R Z5697 u114 114),Z983,Z983⟩,(R u44 Z2149 44),Z3425⟩,⟨⟨(R u71 Z325 71),(R (R Z5249 u86 86) u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1363 u28 28),(R (R Z5790 u107 107) u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2423,Z3710⟩,⟨⟨(R u76 Z573 76),(R (R (R Z5368 u38 38) u90 90) u102 102),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u1 Z1668 1),(R Z6829 u28 28),(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2670,Z3885⟩,⟨⟨Z761,Z5486,Z761,Z761⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z7544 u116 116),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,(R u57 Z3034 57),(R (R Z4991 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5146 u38 38) u84 84) u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1129,(R (R (R Z5723 u38 38) u102 102) u107 107),Z1129,Z1129⟩,Z2202,Z3505⟩,⟨⟨(R u7 Z343 7),(R Z5270 u86 86),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u76 Z1430 76),(R Z5817 u114 114),(R u76 Z1430 76),(R u76 Z1430 76)⟩,Z2458,Z3752⟩,⟨⟨Z599,(R (R Z5388 u90 90) u107 107),Z599,Z599⟩,⟨Z1736,Z6932,Z1736,Z1736⟩,Z2836,(R Z4492 u114 114)⟩,⟨⟨(R u76 Z803 76),(R (R Z5603 u38 38) u102 102),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u7 Z1987 7),(R Z7603 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u62 Z3182 62),Z5016⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z5170 u84 84),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u71 Z1172 71),(R (R (R Z5742 u38 38) u102 102) u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u44 (R Z2267 u12 12) 44),Z3572⟩,⟨⟨(R u1 Z398 1),(R Z5293 u86 86),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u93 Z1580 93),(R Z5843 u117 117),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u121 Z2547 121),Z3795⟩,⟨⟨(R Z673 u30 30),(R (R Z5443 u38 38) u102 102),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R Z1813 u107 107),Z7096,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R (R u120 (R Z2929 u116 116) 120) u128 128),Z4668⟩,⟨⟨Z875,(R (R Z5653 u38 38) u102 102),Z875,Z875⟩,⟨(R u71 Z2023 71),Z7781,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3319,(R (R Z5060 u84 84) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5065 u84 84) u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z884,(R (R Z5658 u38 38) u102 102),Z884,Z884⟩,⟨(R (R Z2056 u38 38) u56 56),(R Z7801 u116 116),(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,Z3333⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5176 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1184,(R (R (R Z5749 u38 38) u102 102) u117 117),Z1184,Z1184⟩,Z2310,Z3613⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5299 u86 86) u114 114) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1586,(R Z5856 u114 114),Z1586,Z1586⟩,(R Z2582 u54 54),Z3806⟩,⟨⟨Z683,(R (R Z5454 u38 38) u102 102),Z683,Z683⟩,⟨Z1818,(R Z7263 u116 116),Z1818,Z1818⟩,(R u57 Z2942 57),(R (R (R Z4910 u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z5091 u38 38) u84 84) u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z966 u84 84),Z5680,(R Z966 u84 84),(R Z966 u84 84)⟩,Z2105,Z3384⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z5212 u86 86),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u121 Z1276 121),Z5772,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u62 Z2358 62),Z3651⟩,⟨⟨(R u76 Z479 76),(R Z5353 u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1637,(R Z6796 u28 28),Z1637,Z1637⟩,Z2656,Z3873⟩,⟨⟨(R u71 Z733 71),(R Z5473 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u44 Z1835 44),(R Z7491 u28 28),(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R u62 (R u57 Z2972 57) 62),(R Z4942 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5132 u84 84) u114 114),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1044 u29 29),(R (R Z5710 u38 38) u102 102),(R Z1044 u29 29),(R Z1044 u29 29)⟩,(R (R (R Z2183 u108 108) u110 110) u122 122),Z3443⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5258 u38 38) u86 86) u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1372,(R (R Z5796 u107 107) u114 114),Z1372,Z1372⟩,Z2435,Z3725⟩,⟨⟨(R u76 Z580 76),(R Z5375 u90 90),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u65 Z1695 65),Z6858,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2681,(R (R (R Z4148 u38 38) u84 84) u102 102)⟩,⟨⟨(R Z783 u12 12),Z5492,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1897,(R Z7578 u28 28),Z1897,Z1897⟩,(R u121 Z3057 121),(R (R (R Z5003 u38 38) u102 102) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5152 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5728 u38 38) u102 102) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u44 Z2244 44),Z3530⟩,⟨⟨(R u71 Z364 71),(R (R Z5277 u86 86) u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u93 Z1487 93),(R Z5823 u114 114),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u44 Z2472 44),Z3763⟩,⟨⟨(R u93 Z635 93),(R (R Z5397 u90 90) u114 114),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R Z1760 u102 102),(R Z6980 u116 116),(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u120 Z2857 120),(R (R (R Z4532 u38 38) u102 102) u114 114)⟩,⟨⟨(R u65 Z843 65),Z5609,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1996 7),(R Z7625 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z3233 u64 64),(R (R Z5025 u107 107) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5072 u84 84) u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z5663 u107 107),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u120 Z2073 120),Z7831,(R u120 Z2073 120),(R u120 Z2073 120)⟩,Z3352⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5185 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1203,(R (R Z5755 u107 107) u114 114),Z1203,Z1203⟩,Z2319,Z3619⟩,⟨⟨(R u65 Z430 65),(R Z5312 u86 86),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u93 Z1591 93),(R Z6409 u28 28),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2613,Z3830⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R (R Z5458 u38 38) u102 102) u114 114),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1822,Z7293,Z1822,Z1822⟩,(R u57 Z2947 57),(R (R Z4915 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5096 u84 84) u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z971,(R Z5687 u114 114),Z971,Z971⟩,(R u121 Z2126 121),Z3390⟩,⟨⟨(R u7 Z315 7),(R Z5220 u86 86),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5777 u114 114),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,(R Z2370 u38 38),Z3689⟩,⟨⟨Z493,(R (R Z5357 u90 90) u114 114),Z493,Z493⟩,⟨(R (R Z1655 u94 94) u128 128),Z6807,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,(R Z2661 u116 116),Z3877⟩,⟨⟨(R u71 Z742 71),(R (R Z5477 u107 107) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1845,(R Z7502 u28 28),Z1845,Z1845⟩,(R u57 Z3021 57),(R (R Z4955 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5138 u38 38) u84 84) u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1079,(R (R Z5715 u38 38) u102 102),Z1079,Z1079⟩,(R (R (R Z2188 u108 108) u110 110) u122 122),Z3456⟩,⟨⟨(R u7 Z336 7),(R (R (R (R Z5262 u38 38) u86 86) u102 102) u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1384,(R Z5801 u107 107),Z1384,Z1384⟩,(R Z2448 u107 107),Z3733⟩,⟨⟨(R u76 Z589 76),(R Z5380 u90 90),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u65 Z1703 65),Z6868,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2691 u56 56),(R (R (R Z4271 u38 38) u90 90) u102 102)⟩,⟨⟨Z794,(R Z5504 u117 117),Z794,Z794⟩,⟨(R (R Z1921 u102 102) u117 117),(R Z7590 u28 28),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),(R (R Z5007 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5158 u84 84) u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1158 71),(R (R Z5733 u38 38) u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u44 Z2250 44),Z3547⟩,⟨⟨(R u71 Z368 71),(R (R Z5283 u86 86) u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5830,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,(R (R Z2504 u110 110) u128 128),Z3780⟩,⟨⟨Z647,(R (R Z5406 u90 90) u114 114),Z647,Z647⟩,⟨Z1765,(R Z7020 u116 116),Z1765,Z1765⟩,Z2868,Z4562⟩,⟨⟨(R u65 Z851 65),(R Z5626 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2012 71),(R (R Z7695 u28 28) u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3256,(R Z5032 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R (R Z5077 u38 38) u84 84) u90 90) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z926,(R Z5668 u117 117),Z926,Z926⟩,(R Z2078 u102 102),Z3359⟩,⟨⟨Z268,(R (R Z5196 u86 86) u90 90),Z268,Z268⟩,⟨(R u120 Z1217 120),Z5761,(R u120 Z1217 120),(R u120 Z1217 120)⟩,Z2339,Z3635⟩,⟨⟨Z446,(R Z5319 u90 90),Z446,Z446⟩,⟨Z1597,Z6737,Z1597,Z1597⟩,Z2626,Z3854⟩,⟨⟨(R u7 Z713 7),(R (R Z5463 u38 38) u102 102),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u44 Z1826 44),(R Z7409 u116 116),(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R u121 Z2957 121),(R Z4927 u86 86)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5116 u38 38) u84 84) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z977,Z5692,Z977,Z977⟩,Z2141,Z3417⟩,⟨⟨(R u71 Z321 71),(R Z5242 u86 86),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1341,(R Z5784 u117 117),Z1341,Z1341⟩,Z2407,Z3694⟩,⟨⟨(R u76 Z522 76),(R (R (R Z5365 u38 38) u90 90) u102 102),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1659,Z6815,Z1659,Z1659⟩,Z2665,Z3881⟩,⟨⟨(R u71 Z749 71),(R Z5482 u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z7525 u28 28),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,(R u57 Z3031 57),Z4959⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R (R Z5142 u38 38) u84 84) u102 102) u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R (R (R Z5719 u38 38) u102 102) u107 107) u114 114),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R u44 Z2196 44),Z3471⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5267 u38 38) u86 86) u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1393,(R (R Z5812 u107 107) u117 117),Z1393,Z1393⟩,(R Z2453 u107 107),Z3739⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R (R (R Z5384 u90 90) u107 107) u114 114),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1726,(R Z6883 u116 116),Z1726,Z1726⟩,(R Z2744 u54 54),Z4464⟩,⟨⟨Z800,(R (R Z5600 u38 38) u102 102),Z800,Z800⟩,⟨(R u7 Z1981 7),(R (R Z7595 u28 28) u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u62 (R u57 Z3125 57) 62),(R Z5012 u107 107)⟩⟩,⟨⟨⟨Z164,(R Z5165 u84 84),Z164,Z164⟩,⟨(R u71 Z1167 71),(R (R (R Z5738 u38 38) u102 102) u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u44 Z2259 44),Z3566⟩,⟨⟨(R u1 Z389 1),(R Z5290 u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1560,(R Z5838 u114 114),Z1560,Z1560⟩,(R u57 Z2512 57),Z3786⟩,⟨⟨Z657,(R Z5417 u90 90),Z657,Z657⟩,⟨Z1789,Z7082,Z1789,Z1789⟩,(R u120 (R u118 Z2908 118) 120),Z4644⟩,⟨⟨Z859,(R Z5638 u114 114),Z859,Z859⟩,⟨(R u71 Z2019 71),Z7769,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z3260 u125 125) u128 128),Z5040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5082 u84 84) u90 90) u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z940,(R (R Z5674 u107 107) u114 114),Z940,Z940⟩,(R u57 Z2091 57),Z3376⟩,⟨⟨(R Z294 u86 86),(R (R Z5206 u86 86) u90 90),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u57 Z1239 57),Z5767,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R Z2346 u110 110) u125 125),Z3644⟩,⟨⟨(R Z464 u12 12),(R (R (R Z5341 u38 38) u90 90) u102 102),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6780,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2639,Z3861⟩,⟨⟨(R u7 Z720 7),(R Z5467 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1831,(R Z7472 u116 116),Z1831,Z1831⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4936 u86 86)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5122 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z986,Z5700,Z986,Z986⟩,(R u44 Z2151 44),Z3427⟩,⟨⟨(R u71 Z326 71),(R Z5251 u86 86),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1364 u28 28),(R Z5791 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2426,Z3713⟩,⟨⟨(R u76 Z574 76),(R (R (R (R Z5369 u38 38) u90 90) u102 102) u117 117),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u1 Z1672 1),(R Z6837 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2674,Z3886⟩,⟨⟨Z774,Z5487,Z774,Z774⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z7550 u116 116),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,(R u121 Z3045 121),Z4992⟩⟩,⟨⟨⟨Z87,(R (R (R Z5147 u38 38) u84 84) u102 102),Z87,Z87⟩,⟨(R u7 Z1132 7),(R (R (R Z5724 u38 38) u102 102) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2204,Z3512⟩,⟨⟨(R u7 Z344 7),(R (R Z5271 u86 86) u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u76 Z1439 76),Z5818,(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R u44 Z2459 44),Z3753⟩,⟨⟨(R Z620 u29 29),(R (R Z5389 u90 90) u107 107),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R Z1738 u38 38),(R Z6944 u116 116),(R Z1738 u38 38),(R Z1738 u38 38)⟩,Z2842,Z4496⟩,⟨⟨Z808,(R (R (R Z5604 u38 38) u102 102) u117 117),Z808,Z808⟩,⟨(R u7 Z1990 7),Z7604,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),Z5019⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z5171 u84 84),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u71 Z1174 71),(R (R (R Z5743 u38 38) u102 102) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u44 (R Z2268 u12 12) 44),Z3574⟩,⟨⟨(R u1 Z402 1),(R (R Z5294 u86 86) u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u93 Z1581 93),Z5845,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u121 Z2548 121),Z3799⟩,⟨⟨(R Z675 u30 30),(R Z5445 u107 107),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1814,(R Z7097 u28 28),Z1814,Z1814⟩,(R u57 Z2938 57),(R (R Z4904 u84 84) u86 86)⟩,⟨⟨Z877,(R (R (R Z5654 u38 38) u102 102) u107 107),Z877,Z877⟩,⟨(R Z2052 u38 38),(R Z7785 u116 116),(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3321,(R (R Z5061 u84 84) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5066 u84 84) u86 86),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z5659 u38 38) u102 102) u117 117),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z2061,(R Z7810 u116 116),Z2061,Z2061⟩,Z3339⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5178 u84 84) u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1187,(R (R Z5752 u38 38) u102 102),Z1187,Z1187⟩,Z2313,Z3614⟩,⟨⟨(R u65 Z424 65),(R (R Z5301 u86 86) u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1588,(R (R Z5859 u114 114) u117 117),Z1588,Z1588⟩,Z2584,Z3823⟩,⟨⟨Z689,(R (R (R Z5455 u38 38) u102 102) u107 107),Z689,Z689⟩,⟨Z1819,(R Z7276 u116 116),Z1819,Z1819⟩,(R u57 Z2944 57),(R Z4911 u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5092 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z967 u84 84),(R Z5681 u114 114),(R Z967 u84 84),(R Z967 u84 84)⟩,(R u121 Z2115 121),Z3385⟩,⟨⟨(R u7 Z304 7),(R (R Z5213 u86 86) u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1277 121),Z5773,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u62 Z2360 62),Z3661⟩,⟨⟨(R u76 Z481 76),(R (R Z5354 u90 90) u107 107),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1638,Z6801,Z1638,Z1638⟩,Z2657,Z3874⟩,⟨⟨(R u71 Z736 71),(R Z5474 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u44 Z1836 44),Z7496,(R u44 Z1836 44),(R u44 Z1836 44)⟩,Z3018,(R Z4944 u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5133 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1060 93),(R (R (R Z5711 u38 38) u102 102) u114 114),(R u93 Z1060 93),(R u93 Z1060 93)⟩,(R (R (R Z2185 u108 108) u110 110) u122 122),Z3445⟩,⟨⟨(R u71 Z333 71),(R (R (R (R Z5259 u38 38) u86 86) u102 102) u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1373,(R Z5797 u107 107),Z1373,Z1373⟩,Z2437,Z3727⟩,⟨⟨(R u76 Z583 76),(R (R Z5376 u90 90) u114 114),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u65 Z1698 65),(R Z6861 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2682,(R (R Z4153 u84 84) u107 107)⟩,⟨⟨Z788,(R Z5494 u114 114),Z788,Z788⟩,⟨Z1908,(R Z7586 u116 116),Z1908,Z1908⟩,(R u121 Z3059 121),(R (R Z5004 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5155 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5730 u38 38) u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u44 Z2245 44),Z3531⟩,⟨⟨(R u71 Z365 71),(R (R Z5278 u86 86) u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u93 Z1490 93),(R (R Z5824 u114 114) u117 117),(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2489,Z3775⟩,⟨⟨(R u93 Z637 93),(R (R Z5399 u90 90) u117 117),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R (R Z1761 u102 102) u114 114),(R Z6990 u116 116),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,(R u120 Z2858 120),(R (R (R Z4539 u38 38) u102 102) u117 117)⟩,⟨⟨(R u65 Z845 65),Z5610,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1997 7),(R Z7630 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R Z3234 u64 64),(R Z5027 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5073 u84 84) u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R (R Z915 u86 86) u90 90) u114 114),Z5665,(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z915 u86 86) u90 90) u114 114)⟩,⟨Z2074,(R Z7832 u116 116),Z2074,Z2074⟩,Z3353⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5189 u84 84) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1205 u56 56),(R (R Z5757 u107 107) u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,Z2320,Z3620⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5316 u38 38) u90 90) u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u93 Z1592 93),(R Z6411 u28 28),(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2619,Z3833⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5459 u38 38) u102 102),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u44 Z1823 44),(R Z7305 u116 116),(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R u57 Z2948 57),(R Z4920 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5097 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z973,Z5688,Z973,Z973⟩,(R u121 Z2128 121),Z3412⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5236 u38 38) u86 86) u102 102),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5778 u114 114),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,Z2401,Z3690⟩,⟨⟨(R Z514 u12 12),(R Z5358 u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z6808 u28 28),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R Z2662 u116 116),Z3878⟩,⟨⟨(R u71 Z745 71),(R Z5479 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1848,(R Z7510 u116 116),Z1848,Z1848⟩,(R u57 Z3022 57),Z4956⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z5139 u38 38) u84 84) u102 102) u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1082,(R (R Z5716 u38 38) u102 102),Z1082,Z1082⟩,(R u44 Z2191 44),Z3458⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5263 u38 38) u86 86) u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1386,(R (R Z5802 u107 107) u114 114),Z1386,Z1386⟩,(R Z2449 u107 107),Z3735⟩,⟨⟨(R u76 Z593 76),(R Z5381 u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u65 Z1704 65),(R Z6872 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2735,(R (R Z4280 u90 90) u107 107)⟩,⟨⟨(R u76 Z796 76),(R (R Z5587 u38 38) u102 102),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z7591 u28 28),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z5008 u38 38) u102 102) u117 117)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5159 u84 84) u107 107) u114 114),Z141,Z141⟩,⟨(R u71 Z1161 71),(R (R (R Z5734 u38 38) u102 102) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u44 Z2253 44),Z3550⟩,⟨⟨(R u71 Z369 71),(R (R Z5284 u86 86) u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5833 u117 117),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,(R (R Z2505 u108 108) u128 128),Z3782⟩,⟨⟨Z652,(R (R Z5407 u90 90) u114 114),Z652,Z652⟩,⟨Z1773,(R Z7036 u116 116),Z1773,Z1773⟩,Z2869,Z4564⟩,⟨⟨(R u65 Z853 65),Z5627,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2013 71),(R Z7716 u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3257,Z5034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z932,Z5670,Z932,Z932⟩,Z2083,Z3372⟩,⟨⟨(R Z269 u38 38),(R (R (R (R Z5197 u38 38) u86 86) u90 90) u102 102),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u120 Z1228 120),(R Z5762 u114 114),(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R (R Z2342 u110 110) u125 125),Z3637⟩,⟨⟨Z459,(R Z5320 u90 90),Z459,Z459⟩,⟨Z1598,(R Z6762 u116 116),Z1598,Z1598⟩,Z2632,Z3858⟩,⟨⟨(R u7 Z714 7),(R Z5464 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u44 Z1827 44),(R Z7413 u28 28),(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u121 Z2961 121),(R (R Z4928 u86 86) u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5119 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z980,(R Z5693 u114 114),Z980,Z980⟩,Z2143,Z3422⟩,⟨⟨(R u71 Z322 71),(R Z5245 u86 86),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1358,(R Z5785 u117 117),Z1358,Z1358⟩,Z2409,Z3696⟩,⟨⟨(R u76 Z525 76),(R (R (R Z5366 u38 38) u90 90) u102 102),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u1 Z1663 1),(R Z6816 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2668,Z3882⟩,⟨⟨(R u71 Z751 71),Z5483,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1866 u108 108),(R (R Z7529 u28 28) u116 116),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u57 Z3032 57),(R (R Z4980 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5143 u38 38) u84 84) u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5720 u38 38) u102 102) u107 107),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R u44 Z2197 44),Z3472⟩,⟨⟨(R u7 Z341 7),(R (R Z5268 u86 86) u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u76 Z1426 76),(R (R Z5813 u107 107) u117 117),(R u76 Z1426 76),(R u76 Z1426 76)⟩,Z2454,Z3747⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R (R Z5385 u90 90) u107 107),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨(R Z1734 u38 38),Z6887,(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2745,(R (R Z4470 u38 38) u102 102)⟩,⟨⟨(R u76 Z801 76),(R (R Z5601 u38 38) u102 102),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u7 Z1984 7),(R Z7596 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u62 (R u57 Z3129 57) 62),Z5014⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z5166 u84 84) u114 114),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u71 Z1169 71),(R (R (R (R Z5739 u38 38) u102 102) u114 114) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u44 (R Z2264 u12 12) 44),Z3568⟩,⟨⟨(R u1 Z392 1),(R Z5291 u86 86),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1563,(R Z5841 u114 114),Z1563,Z1563⟩,(R u57 Z2518 57),Z3787⟩,⟨⟨Z663,Z5435,Z663,Z663⟩,⟨Z1794,Z7084,Z1794,Z1794⟩,(R u120 Z2914 120),(R Z4658 u117 117)⟩,⟨⟨Z866,(R (R Z5639 u114 114) u117 117),Z866,Z866⟩,⟨(R u71 Z2021 71),(R Z7774 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R Z3261 u125 125) u128 128),(R Z5046 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5083 u84 84) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z958,(R (R Z5676 u107 107) u117 117),Z958,Z958⟩,(R u57 Z2095 57),Z3378⟩,⟨⟨(R Z295 u102 102),(R (R Z5207 u86 86) u90 90),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u57 Z1244 57),(R Z5768 u114 114),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R Z2347 u125 125),Z3645⟩,⟨⟨(R u76 Z467 76),(R Z5344 u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6791 u116 116),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2651,Z3864⟩,⟨⟨(R u7 Z722 7),Z5468,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u44 Z1832 44),(R Z7486 u116 116),(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4939 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5126 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z989,(R Z5703 u117 117),Z989,Z989⟩,Z2154,Z3428⟩,⟨⟨(R u71 Z329 71),(R (R Z5252 u86 86) u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1365 u28 28),(R (R Z5792 u107 107) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2429,Z3715⟩,⟨⟨(R u76 Z575 76),(R (R (R Z5371 u38 38) u90 90) u102 102),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u65 Z1689 65),(R (R Z6846 u28 28) u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2675,(R Z4100 u114 114)⟩,⟨⟨(R Z779 u12 12),(R Z5488 u114 114),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1871,(R Z7559 u116 116),Z1871,Z1871⟩,(R u121 Z3046 121),Z4995⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5148 u84 84) u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5725 u38 38) u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2207,Z3517⟩,⟨⟨(R u71 Z361 71),(R Z5272 u86 86),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5819 u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u44 Z2461 44),Z3754⟩,⟨⟨Z621,(R (R Z5391 u90 90) u114 114),Z621,Z621⟩,⟨Z1740,(R Z6957 u116 116),Z1740,Z1740⟩,Z2843,(R (R Z4516 u38 38) u102 102)⟩,⟨⟨Z811,(R (R Z5606 u38 38) u102 102),Z811,Z811⟩,⟨(R u7 Z1992 7),(R Z7610 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3211,(R Z5021 u107 107)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5172 u84 84) u114 114),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1175 71),(R (R Z5745 u38 38) u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2295,Z3575⟩,⟨⟨(R u65 Z415 65),(R Z5296 u86 86),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u93 Z1582 93),(R Z5848 u117 117),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R (R Z2556 u114 114) u117 117),Z3801⟩,⟨⟨(R Z676 u30 30),Z5447,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R Z1815 u107 107),(R Z7213 u116 116),(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u57 Z2939 57),(R (R Z4905 u84 84) u90 90)⟩,⟨⟨Z879,(R (R Z5655 u38 38) u102 102),Z879,Z879⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z7794 u116 116),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,Z3323,(R (R (R (R Z5062 u38 38) u84 84) u86 86) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22651 ok22651)
