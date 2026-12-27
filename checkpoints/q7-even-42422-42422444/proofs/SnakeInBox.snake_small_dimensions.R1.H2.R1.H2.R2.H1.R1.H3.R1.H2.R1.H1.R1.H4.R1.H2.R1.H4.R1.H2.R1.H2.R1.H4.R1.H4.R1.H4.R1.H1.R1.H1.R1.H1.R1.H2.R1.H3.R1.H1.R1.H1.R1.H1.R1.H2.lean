import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s15144 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1103475378200330276) (lf 90117) (lf 90117)) (lf 11437512784544503578662) (lf 59930564976683) (lf 12885426228)) (node (node (lf 9887797105876965343236) (lf 666609717644263436) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 125907840344261) (lf 3260681) (lf 15301656676)) (node (lf 18143619768329) (lf 6376005711) (lf 3260743) (lf 9150593961442522431532)) (node (lf 11476983971) (lf 6510321755) (lf 14228185172) (lf 9150539933640156676168))) (node (node (node (lf 1335443) (lf 134703731900490) (lf 1335443) (lf 1335443)) (lf 105015911211163) (lf 1007699) (lf 15301640246)) (node (node (lf 5435957261) (lf 101165405241370) (lf 5435957261) (lf 5435957261)) (lf 48933703852103) (lf 3162391) (lf 1116994970222805032)) (node (lf 828750302635278484) (lf 14295916691) (lf 3277145) (lf 112157031759924)) (node (lf 125355869642914) (lf 15101321435) (lf 10201415704) (lf 9150593983432754987092))) (node (node (node (lf 13221568645) (lf 7453151213295266594824) (lf 13221568645) (lf 13221568645)) (lf 105565935583390) (lf 2007269) (lf 119859653066816)) (node (node (lf 10134659219) (lf 107764488208452) (lf 10134659219) (lf 10134659219)) (lf 99135754527527676485861384) (lf 3309863) (lf 1026943867054456872)) (node (lf 4228112411) (lf 14967005383) (lf 3359083) (lf 1117002666804314166)) (node (lf 1333122667058085924) (lf 15101296800) (lf 954846690732048408) (lf 1103490769484300296))) (node (node (node (lf 79790579942186610048679940) (lf 74773770665992) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 15235342531) (lf 893021) (lf 123158993305676)) (node (lf 116558434312338) (lf 1679437) (lf 3309887) (lf 7822320301741961707564)) (node (lf 53330676293657) (lf 66526963769369) (lf 3449251) (lf 7822320312737077985344)) (node (lf 4228243499) (lf 134155788370084) (lf 868392) (lf 134699570495500)))) (node (node (node (node (lf 155659) (lf 1103490771363348516) (lf 155659) (lf 155659)) (lf 12886417560) (lf 7315742821) (lf 15033172020)) (node (node (lf 94567664820356) (lf 101164465651724) (lf 94567664820356) (lf 94567664820356)) (lf 117111747289221) (lf 3244301) (lf 16643981414)) (node (lf 48930482233365) (lf 101553310987325458780586000) (lf 3490125) (lf 1116987273641803820)) (node (lf 1351717) (lf 6510321741) (lf 1008922873824018516) (lf 1026930673317609544))) (node (node (node (lf 872488965) (lf 134703328395332) (lf 872488965) (lf 872488965)) (lf 855787295844155546) (lf 679987) (lf 109963645616186)) (node (node (lf 9731940489) (lf 101166076461092) (lf 9731940489) (lf 9731940489)) (lf 48933166964745) (lf 3293463) (lf 1008916274136809512)) (node (lf 10404224882845061103626) (lf 1744981) (lf 3162463) (lf 1026937269984591924)) (node (lf 56628540153895) (lf 1827035) (lf 1026904284635398168) (lf 116555346919508))) (node (node (node (lf 11074183301) (lf 7305604282303086018568) (lf 11074183301) (lf 11074183301)) (lf 12953575609) (lf 7986798647) (lf 12885770304)) (node (node (lf 10403111059) (lf 108858631127110) (lf 10403111059) (lf 10403111059)) (lf 110514207752328) (lf 3457325) (lf 1117018059967332392)) (node (lf 6375858207) (lf 14899888278) (lf 3539307) (lf 1117004865827602486)) (node (lf 12483649698) (lf 7181492323) (lf 1008889886260592664) (lf 1103463281961631756))) (node (node (node (lf 79791760605869320014209030) (lf 5903624713299868942348) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (lf 46734143692867) (lf 1810621) (lf 119860995244116)) (node (lf 1237015) (lf 59928820162629) (lf 3440961) (lf 7822338316140471222316)) (node (lf 123708011454617) (lf 12691900407449987383320) (lf 3187075) (lf 8265096213702441074752)) (node (lf 1581201) (lf 13208400238713586335782) (lf 105564659515436) (lf 134702523662358)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1103503965503078436) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1531963) (lf 7315693613) (lf 16643981364)) (node (node (lf 81605370723245044590002182) (lf 891794095985967124) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 8412670172895966150788) (lf 3244303) (lf 116553870114856)) (node (lf 84122774184073) (lf 12396644407632368042000) (lf 3260753) (lf 6845546548)) (node (lf 55528357437477) (lf 14832853197) (lf 10200973336) (lf 954875278302806092))) (node (node (node (lf 1409392645) (lf 134703462809670) (lf 1409392645) (lf 1409392645)) (lf 12953559213) (lf 1859795) (lf 123157785346106)) (node (node (lf 1187977) (lf 891813892429758502) (lf 1187977) (lf 1187977)) (lf 44535120437257) (lf 3244315) (lf 112157300195368)) (node (lf 119857371898002) (lf 48933972254741) (lf 3342687) (lf 1026943867054456884)) (node (lf 88859811120685952352403462) (lf 1843297) (lf 1008889885857579032) (lf 1026943867188707424))) (node (node (node (lf 188423) (lf 891813890416492552) (lf 188423) (lf 188423)) (lf 4765294659) (lf 1693419988264583256) (lf 119860189937736)) (node (lf 46732801122323) (lf 58829979623499) (lf 3473717) (lf 918828887084269612)) (node (lf 14966595743) (lf 53332287332425) (lf 3482023) (lf 116555346772022)) (node (lf 11611234469) (lf 59930162520101) (lf 442408) (lf 1103472078054785036))) (node (node (node (lf 900799099506311300) (lf 828743704692031500) (lf 900799099506311300) (lf 900799099506311300)) (lf 97926090784102505085681668) (lf 3227907) (lf 14227947604)) (node (lf 10256632915856606773254) (lf 112713566560397) (lf 3178821) (lf 918828889097732140)) (node (lf 1008911880453079184) (lf 104576584825608357357961290) (lf 3416479) (lf 8043699260418551283784)) (node (lf 3959873587) (lf 66527500755017) (lf 119858310889516) (lf 1103472079396962336)))) (node (node (node (node (lf 1597573) (lf 134702523826218) (lf 1597573) (lf 1597573)) (lf 11585104749883086422042) (lf 974947) (lf 13690830902)) (node (node (lf 10604380294) (lf 81370840432660) (lf 10604380294) (lf 10604380294)) (lf 12027736546106405347334) (lf 3195157) (lf 6845546536)) (node (lf 101715631349909) (lf 12470404363979179180050) (lf 3490133) (lf 918844280247222324)) (node (lf 88255274378863047984037892) (lf 1008927827197329612) (lf 116558433779736) (lf 1026932872340865100))) (node (node (node (lf 4630814725) (lf 16442523736) (lf 4630814725) (lf 4630814725)) (lf 11732412989545260630046) (lf 958565) (lf 136351925076026)) (node (node (lf 1812111379) (lf 999900283486847014) (lf 1812111379) (lf 1812111379)) (lf 57730333810761) (lf 3277089) (lf 116555078336552)) (node (lf 2214846487) (lf 1098999269653364884) (lf 3424613) (lf 918844280247222326)) (node (lf 22542605918217) (lf 12986944728738600517712) (lf 8265042148516679974936) (lf 1103463281693196296))) (node (node (node (lf 1237127) (lf 891787498379329544) (lf 1237127) (lf 1237127)) (lf 13356277955) (lf 1007723) (lf 13422641224)) (node (lf 117108257235091) (lf 13691871426) (lf 3424567) (lf 1116987273641361452)) (node (lf 12819095703) (lf 48933972287513) (lf 3252619) (lf 1117015860944044086)) (node (lf 12684992653) (lf 107598678076773038304280612) (lf 14227767336) (lf 1103489670241091596))) (node (node (node (lf 352267) (lf 7453151215494289850380) (lf 352267) (lf 352267)) (lf 112713432342723) (lf 3449251) (lf 125359358771296)) (node (lf 1253401) (lf 120960038027404) (lf 3293509) (lf 954857685848326188)) (node (lf 6644080675) (lf 999920078253867210) (lf 3539325) (lf 9150503904843137646664)) (node (lf 1387172460461703204) (lf 66527500738601) (lf 11543593004) (lf 134700912476192))))) (node (node (node (node (node (lf 155653) (lf 134702523777060) (lf 155653) (lf 155653)) (lf 11437512784544503578646) (lf 13355992207901063921738) (lf 13422362676)) (node (node (lf 81000834017446539126980612) (lf 828753600296828940) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 125908377215173) (lf 3293449) (lf 15301689444)) (node (lf 48930482233367) (lf 5302214727) (lf 3457353) (lf 1026915280154820652)) (node (lf 12013854883) (lf 6241869909) (lf 14227767307) (lf 8412724213885960978504))) (node (node (node (lf 1597587) (lf 16443179088) (lf 1597587) (lf 1597587)) (lf 102816351084699) (lf 1007667) (lf 835638)) (node (node (lf 2214731785) (lf 828753601639006240) (lf 2214731785) (lf 2214731785)) (lf 57729796874311) (lf 3211543) (lf 1026926274868150312)) (node (lf 828746454143238280) (lf 1794259) (lf 3342681) (lf 112157300195380)) (node (lf 125355399856260) (lf 15101321435) (lf 136349643374616) (lf 1026937270118940756))) (node (node (node (lf 10000375941) (lf 666607517010395144) (lf 10000375941) (lf 10000375941)) (lf 21475369022) (lf 2007253) (lf 123158187999296)) (node (node (lf 10403094675) (lf 111063023091786) (lf 10403094675) (lf 10403094675)) (lf 110514274869385) (lf 3457321) (lf 123152148201512)) (node (lf 6375596059) (lf 14161600663) (lf 3391851) (lf 954875276826345526)) (node (lf 58827831877675) (lf 1859683) (lf 954846691000483864) (lf 134699301863432))) (node (node (node (lf 79791760533807327459983364) (lf 74773770731528) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 14161633475) (lf 1711434936395595868) (lf 125358016593996)) (node (lf 954846693886673028) (lf 44535388921925) (lf 3350935) (lf 8265042159511796252716)) (node (lf 10625756950164884619280) (lf 66526426767385) (lf 3473785) (lf 8265042170506912530496)) (node (lf 4228243495) (lf 1099004218327990436) (lf 16643981352) (lf 1103469879568367636)))) (node (node (node (node (lf 286731) (lf 1103492970386636836) (lf 286731) (lf 286731)) (lf 16644571321) (lf 7315742797) (lf 15301640244)) (node (node (lf 112159850864772) (lf 7453160227091591118868) (lf 112159850864772) (lf 112159850864772)) (lf 8412670172896167502018) (lf 3326221) (lf 16643981418)) (node (lf 48929945329673) (lf 12396576851988690042896) (lf 3178833) (lf 116553870131252)) (node (lf 29139809902627) (lf 6241820749) (lf 1117009264881107028) (lf 9150611991234194735176))) (node (node (node (lf 1409359877) (lf 134703328460868) (lf 1409359877) (lf 1409359877)) (lf 846779546229620890) (lf 111830139851395718072385586) (lf 112162668904506)) (node (node (lf 10805715085) (lf 828755801064947750) (lf 10805715085) (lf 10805715085)) (lf 57729259986953) (lf 3326231) (lf 109958008471592)) (node (lf 10404368998033136959498) (lf 48933972369429) (lf 3244383) (lf 116555078336564)) (node (lf 56628540203047) (lf 14967070879) (lf 83569729142808) (lf 1117009263874326612))) (node (node (node (lf 13221666949) (lf 828752500516749320) (lf 13221666949) (lf 13221666949)) (lf 106115691389089) (lf 2039929) (lf 136352327729216)) (node (node (lf 12013756563) (lf 108858631192646) (lf 12013756563) (lf 12013756563)) (lf 13490503816) (lf 3375413) (lf 136347495743528)) (node (lf 10805829787) (lf 14094483606) (lf 3244397) (lf 1008922871206674486)) (node (lf 1417261) (lf 15369789635) (lf 9150593950447406153752) (lf 1103464381473275916))) (node (node (node (lf 110511187435657) (lf 6051198665889813790732) (lf 110511187435657) (lf 110511187435657)) (lf 46734412161093) (lf 16376365244) (lf 123159530176596)) (node (lf 84022336846697872777953286) (lf 44535388872717) (lf 3506497) (lf 8265060173910305767468)) (node (lf 864779649745617040) (lf 1794139) (lf 3219847) (lf 9150539929242110165056)) (node (lf 12886311056) (lf 66527500755045) (lf 109962706092076) (lf 134700241584150)))) (node (node (node (node (lf 1106053) (lf 134701181108260) (lf 1106053) (lf 1106053)) (lf 34638576050203) (lf 7315497005) (lf 12482723894)) (node (node (lf 1187975) (lf 891794097059708948) (lf 1187975) (lf 1187975)) (lf 8412670172896167501956) (lf 3260687) (lf 136347495333928)) (node (lf 88520954929289) (lf 6107603027) (lf 3342673) (lf 136347495350324)) (node (lf 29139809902597) (lf 15101305045) (lf 10200989720) (lf 8412724216084984234060))) (node (node (node (lf 4630618117) (lf 134703731048522) (lf 4630618117) (lf 4630618117)) (lf 105565801365676) (lf 1728691) (lf 125356808634426)) (node (node (lf 1319057) (lf 909828290939273254) (lf 1319057) (lf 1319057)) (lf 57730333745221) (lf 3178785) (lf 1117004865827602472)) (node (lf 119859250970779) (lf 102762974726248130400632900) (lf 3490145) (lf 1117015860944044084)) (node (lf 11208507526) (lf 53332690018385) (lf 1026904284635496472) (lf 9150612004428334268512))) (node (node (node (lf 319495) (lf 101164197412872) (lf 319495) (lf 319495)) (lf 5033730115) (lf 1693419988130267224) (lf 123158724870216)) (node (lf 46732801155093) (lf 99739700883462732043010058) (lf 3522869) (lf 954857684640104492)) (node (lf 10671579287) (lf 66526963769429) (lf 3359091) (lf 1117009263874179126)) (node (lf 12684992683) (lf 57731139018789) (lf 12885426216) (lf 1103473177566429196))) (node (node (node (lf 900803498022609030) (lf 7010429357724455305228) (lf 900803498022609030) (lf 900803498022609030)) (lf 97926681079912863791333380) (lf 3252619) (lf 136353669906516)) (node (lf 10268893331) (lf 121509793800333) (lf 3195205) (lf 9150503889449974857772)) (node (lf 1008911880453030032) (lf 121510733439131) (lf 3441021) (lf 8412634141893413404744)) (node (lf 12550824099) (lf 66527500754985) (lf 123156845821996) (lf 134702523744288)))) (node (node (node (node (lf 1204359) (lf 134702926594110) (lf 1204359) (lf 1204359)) (lf 105016045559963) (lf 974931) (lf 14227767350)) (node (node (lf 1187857) (lf 828753600967917590) (lf 1187857) (lf 1187857)) (lf 109964519030918) (lf 3227925) (lf 136347495350312)) (node (lf 101715094446217) (lf 1745107) (lf 3539285) (lf 954873077803057204)) (node (lf 125905692565667) (lf 1826911) (lf 123155503644696) (lf 112157300408396))) (node (node (node (lf 9463472261) (lf 5460866824533992112136) (lf 9463472261) (lf 9463472261)) (lf 12953575611) (lf 958549) (lf 109964048269376)) (node (node (lf 5570207763) (lf 101166210678822) (lf 5570207763) (lf 5570207763)) (lf 48933703852041) (lf 3195173) (lf 116555346772008)) (node (lf 4228128799) (lf 1098995421161226388) (lf 3457381) (lf 954873077803057206)) (node (lf 57727112241189) (lf 15101313244) (lf 9150485864056349065240) (lf 1103469878763061256))) (node (node (node (lf 1368199) (lf 891787498916200456) (lf 1368199) (lf 1368199)) (lf 13624713411) (lf 1007707) (lf 136352864600136)) (node (lf 117108257235077) (lf 14631403723) (lf 3506487) (lf 918828887084285996)) (node (lf 14966579351) (lf 66526426865689) (lf 3375481) (lf 125351171489846)) (node (lf 103915460010125) (lf 107598678058756990325784612) (lf 15033172008) (lf 1103492968776024076))) (node (node (node (lf 614411) (lf 666609716033650700) (lf 614411) (lf 614411)) (lf 125907571876035) (lf 3178761) (lf 15033221216)) (node (lf 18143619768341) (lf 120960037978252) (lf 3342661) (lf 954857686116761644)) (node (lf 2886000675) (lf 999920078253867162) (lf 3383707) (lf 8265096218100487585864)) (node (lf 1387172460461703188) (lf 57731139051561) (lf 136350985551916) (lf 134700912541728))))) (node (node (node (node (node (lf 286725) (lf 1103486373316771876) (lf 286725) (lf 286725)) (lf 11437512780695877238806) (lf 13355992207901063921706) (lf 13690830900)) (node (node (lf 9887797121270128132100) (lf 882806691430170636) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 125907571875973) (lf 3326217) (lf 136354743648356)) (node (lf 48929945346057) (lf 6375989323) (lf 3162443) (lf 9150611975841031946284)) (node (lf 15235080355) (lf 6241869901) (lf 15301640199) (lf 1008916274539659336))) (node (node (node (lf 1597603) (lf 16443179096) (lf 1597603) (lf 1597603)) (lf 855787295844221098) (lf 811091) (lf 868406)) (node (node (lf 5435957257) (lf 828753601907441700) (lf 5435957257) (lf 5435957257)) (lf 44535120453641) (lf 3227927) (lf 105559961894952)) (node (lf 828750302635278472) (lf 1728659) (lf 3359067) (lf 1117004865827602484)) (node (lf 125355869642884) (lf 1843423) (lf 954846689523728408) (lf 1026937270387376212))) (node (node (node (lf 11074117765) (lf 666607518621007880) (lf 11074117765) (lf 11074117765)) (lf 175926223028256) (lf 8121147495) (lf 125357211287616)) (node (node (lf 12013707411) (lf 12348883032) (lf 12013707411) (lf 12013707411)) (lf 13490503876) (lf 3195179) (lf 1117015860944044072)) (node (lf 4228112407) (lf 14966907031) (lf 3441003) (lf 1008918473160097846)) (node (lf 90068884478223274941366282) (lf 6913040483) (lf 9150539907251877609496) (lf 134699301928968))) (node (node (node (lf 79791760605864921497911300) (lf 5534689831825006821388) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 15235375299) (lf 2007261) (lf 13691076684)) (node (lf 116558232961156) (lf 44535388921869) (lf 3375425) (lf 8412616112101741101100)) (node (lf 123705863954585) (lf 12691792317210304249880) (lf 3506553) (lf 9150485886046581620800)) (node (lf 1581229) (lf 134155788124324) (lf 11543150636) (lf 1103472078591655956)))) (node (node (node (node (lf 286739) (lf 134701180911652) (lf 286739) (lf 286739)) (lf 136352328261784) (lf 7315742765) (lf 835636)) (node (node (lf 385035) (lf 828753600833699860) (lf 385035) (lf 385035)) (lf 7822338331541218279556) (lf 3162383) (lf 918828887084204072)) (node (lf 48930482233353) (lf 12396644407632502292496) (lf 3211601) (lf 123151745204276)) (node (lf 55528894275619) (lf 15101305051) (lf 1117015861950873696) (lf 1117002666804559944))) (node (node (node (lf 2483101701) (lf 134703328591940) (lf 2483101701) (lf 2483101701)) (lf 12953559227) (lf 2007251) (lf 116560715481146)) (node (node (lf 1187981) (lf 855785095410728998) (lf 1187981) (lf 1187981)) (lf 48933703852101) (lf 3162395) (lf 1117002666804314152)) (node (lf 120407194820755) (lf 51132995625029) (lf 3277151) (lf 116555346772020)) (node (lf 88858040197222780681601030) (lf 14967070879) (lf 900803493190074392) (lf 1026940568922259546))) (node (node (node (lf 13221798021) (lf 828753600028393480) (lf 13221798021) (lf 13221798021)) (lf 106115557171361) (lf 13872496543863466164312) (lf 112163608428616)) (node (node (lf 14161240211) (lf 6980042832) (lf 14161240211) (lf 14161240211)) (lf 13490487432) (lf 3391797) (lf 136347495776296)) (node (lf 10805829783) (lf 14899789974) (lf 3309933) (lf 1026937269984591926)) (node (lf 59926403915789) (lf 15369789603) (lf 1026904284770107416) (lf 1103466580496564236))) (node (node (node (lf 684626317392527492) (lf 6124985642184786214924) (lf 684626317392527492) (lf 684626317392527492)) (lf 55531042054213) (lf 1827007) (lf 125358553464916)) (node (lf 10256524826167014998022) (lf 59928551661581) (lf 3522881) (lf 8412634126500250615852)) (node (lf 1008894837821472912) (lf 51133398278219) (lf 3375485) (lf 9150593972437638709312)) (node (lf 3691421747) (lf 57731273498697) (lf 112161729380396) (lf 1103472078994309146)))) (node (node (node (node (lf 1204357) (lf 134702523793446) (lf 1204357) (lf 1204357)) (lf 11585104751532957909034) (lf 13429720636300764741676) (lf 12885426230)) (node (node (lf 1302673) (lf 909808493958610964) (lf 1302673) (lf 1302673)) (lf 1630279) (lf 3293455) (lf 116553870131240)) (node (lf 101715094462601) (lf 6107586627) (lf 3277139) (lf 1116994970222805044)) (node (lf 55528894308389) (lf 15101305037) (lf 109961363914776) (lf 1008918473831350348))) (node (node (node (lf 2483200005) (lf 16442392656) (lf 2483200005) (lf 2483200005)) (lf 1564735) (lf 134155586912434) (lf 12483084346)) (node (node (lf 1204243) (lf 101166210482214) (lf 1204243) (lf 1204243)) (lf 48933166948361) (lf 3211553) (lf 1008922871206674472)) (node (lf 1302559) (lf 102762974726248130400632852) (lf 3514795) (lf 1117018059967332404)) (node (lf 1368198) (lf 53332689952801) (lf 1116976278525083672) (lf 1117018059967348836))) (node (node (node (lf 581639) (lf 7305766411889671651336) (lf 581639) (lf 581639)) (lf 5570601027) (lf 2040052) (lf 125357748158536)) (node (lf 46732801122309) (lf 99740291179273090748661770) (lf 3359031) (lf 1026915279751774252)) (node (lf 12819095707) (lf 53332287332377) (lf 3391859) (lf 1026943867054456886)) (node (lf 11611234445) (lf 59930162274341) (lf 13422362664) (lf 134702523580428))) (node (node (node (lf 106507) (lf 7231790286609372577804) (lf 106507) (lf 106507)) (lf 97926681115941660810297348) (lf 3260675) (lf 123159932829786)) (node (lf 10671562903) (lf 120960038027460) (lf 3227973) (lf 8265096202707324796972)) (node (lf 2617548835) (lf 122610245066907) (lf 3473789) (lf 918844281992085576)) (node (lf 12550824083) (lf 57731273269289) (lf 125355869110316) (lf 101165808181280)))) (node (node (node (node (lf 1335431) (lf 134703329247300) (lf 1335431) (lf 1335431)) (lf 103916399583387) (lf 974899) (lf 14630469686)) (node (node (lf 1140957193) (lf 909809594007109654) (lf 1140957193) (lf 1140957193)) (lf 1646665) (lf 3277077) (lf 1026922976333217832)) (node (lf 101715631349897) (lf 14698586323) (lf 3178841) (lf 1008916274136809524)) (node (lf 125905692565637) (lf 12913153249393756454942) (lf 125354526933016) (lf 8412724220483030745172))) (node (node (node (lf 10000343173) (lf 7305541231908302716936) (lf 10000343173) (lf 10000343173)) (lf 12953575583) (lf 958517) (lf 112163071557696)) (node (node (lf 1812127763) (lf 101166478983210) (lf 1812127763) (lf 1812127763)) (lf 57729796874249) (lf 3227943) (lf 1117009263874179112)) (node (lf 6375612447) (lf 9003002017000365523092) (lf 3506533) (lf 981894675969933366)) (node (lf 57727112241161) (lf 123709958095008) (lf 8265060162915189489688) (lf 134702523547656))) (node (node (node (lf 1630343) (lf 891787499989942280) (lf 1630343) (lf 1630343)) (lf 13624729795) (lf 1007675) (lf 116561923440716)) (node (lf 83572884127876) (lf 119860459299010) (lf 3359035) (lf 1026915279751790636)) (node (lf 14966841503) (lf 66526963769417) (lf 3408249) (lf 9150503897146556252218)) (node (lf 846771849111306380) (lf 107598678076771388835266596) (lf 15301640232) (lf 134699570298892))) (node (node (node (lf 1155085) (lf 666609716570521612) (lf 1155085) (lf 1155085)) (lf 117111747289283) (lf 3211529) (lf 15033253984)) (node (lf 13745439023113) (lf 5436465227) (lf 3162439) (lf 9150539918246993887276)) (node (lf 11208532131) (lf 999919527894007962) (lf 10201653272) (lf 8412670170690432434248)) (node (lf 1387172460461588500) (lf 66527500509225) (lf 442420) (lf 134700912672800))))) (node (node (node (node (node (lf 548869) (lf 1103489671851704356) (lf 548869) (lf 548869)) (lf 136902151184537) (lf 109412288167125515646877738) (lf 14227767348)) (node (node (lf 112711552835717) (lf 909828289194442764) (lf 112711552835717) (lf 112711552835717)) (lf 125908377247941) (lf 3195149) (lf 868454)) (node (lf 18143619751945) (lf 53331750395977) (lf 3244363) (lf 94565114363948)) (node (lf 15235113123) (lf 6510321749) (lf 9060532264) (lf 9150593976835685220424))) (node (node (node (lf 873787397950718084) (lf 16443179112) (lf 873787397950718084) (lf 873787397950718084)) (lf 855787295844221082) (lf 811059) (lf 16643981366)) (node (node (lf 5436088337) (lf 891813892295540772) (lf 5436088337) (lf 5436088337)) (lf 57730333745223) (lf 3277079) (lf 954873077803057192)) (node (lf 828750302635262088) (lf 14698569875) (lf 3391835) (lf 1008922871206674484)) (node (lf 56628003282983) (lf 15101321375) (lf 1008889885857480728) (lf 9150611997831264501844))) (node (node (node (lf 13221601413) (lf 7305586267904576503816) (lf 13221601413) (lf 13221601413)) (lf 21475368992) (lf 8121147447) (lf 12885737536)) (node (node (lf 14161191059) (lf 108857557385286) (lf 14161191059) (lf 14161191059)) (lf 110514207752328) (lf 3375405) (lf 125351171489832)) (node (lf 6375596055) (lf 14899888326) (lf 3457387) (lf 1026932871938015286)) (node (lf 11544125602) (lf 7181475939) (lf 8412724187497681911832) (lf 134699302060040))) (node (node (node (lf 79791760605869319544422404) (lf 5682263784414951669772) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 1613893) (lf 2007229) (lf 136353133035596)) (node (lf 116558434312324) (lf 42336231399437) (lf 3408193) (lf 9150485875051465343020)) (node (lf 123705863905425) (lf 12691900403601361141784) (lf 3539321) (lf 918839884214009920)) (node (lf 1417361) (lf 57731273252903) (lf 102266124582956) (lf 134702523645972)))) (node (node (node (node (lf 548883) (lf 134701180977188) (lf 548883) (lf 548883)) (lf 136352328261784) (lf 7315693645) (lf 868404)) (node (node (lf 647199) (lf 909828289731313684) (lf 647199) (lf 647199)) (lf 8412670170696942895236) (lf 3211535) (lf 1116987273641295912)) (node (lf 88520954929301) (lf 12396644407632502259728) (lf 3244369) (lf 125351036895284)) (node (lf 29140078370853) (lf 14832853205) (lf 10200875032) (lf 1117002666804592712))) (node (node (node (lf 4630585349) (lf 134703462613062) (lf 4630585349) (lf 4630585349)) (lf 12685107373) (lf 2007219) (lf 119859250413626)) (node (node (lf 10805715081) (lf 882806693175001126) (lf 10805715081) (lf 10805715081)) (lf 57729796874309) (lf 3195163) (lf 112157031759912)) (node (lf 102265185853586) (lf 51132995624981) (lf 3318163) (lf 1117009263874179124)) (node (lf 88859811084653856798556166) (lf 1826975) (lf 954846689523826712) (lf 119853881802842))) (node (node (node (lf 73735) (lf 7305658325498614562824) (lf 73735) (lf 73735)) (lf 12953526433) (lf 1693419988264583272) (lf 116561655005256)) (node (lf 1220629) (lf 1663051) (lf 3424565) (lf 94561624293420)) (node (lf 12819112095) (lf 122059885166742) (lf 3285391) (lf 116555078336566)) (node (lf 1351139264859242508) (lf 125359560868002) (lf 426024) (lf 1103469879031496716))) (node (node (node (lf 7379382255801213173892) (lf 6272559594774731063308) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 55531042086981) (lf 1818814) (lf 14227914836)) (node (lf 10256632915856673923078) (lf 100344827939109294114947140) (lf 3547567) (lf 918828888829296684)) (node (lf 1008911880453079192) (lf 52232909840411) (lf 3391869) (lf 1026926275002662976)) (node (lf 3959857203) (lf 57731273498665) (lf 116559775957036) (lf 134702523695130)))) (node (node (node (node (lf 1335429) (lf 101166210834470) (lf 1335429) (lf 1335429)) (lf 11585104751532957909018) (lf 1007735) (lf 13422362678)) (node (node (lf 1302663) (lf 909808494495481876) (lf 1302663) (lf 1302663)) (lf 12027628456416746422278) (lf 3178773) (lf 123151745204264)) (node (lf 88520954912905) (lf 6107586579) (lf 3391829) (lf 1116998268757737524)) (node (lf 55528894341157) (lf 14832804045) (lf 112160387203096) (lf 9150593979034708475980))) (node (node (node (lf 4630683653) (lf 16442523728) (lf 4630683653) (lf 4630683653)) (lf 35738356244535) (lf 991349) (lf 12483117114)) (node (node (lf 1543675923) (lf 101166210547750) (lf 1543675923) (lf 1543675923)) (lf 57729259970569) (lf 3244321) (lf 1026937269984591912)) (node (lf 2214846491) (lf 1098999269653364932) (lf 3391845) (lf 1116994970222805046)) (node (lf 11208507526) (lf 53332287299617) (lf 7822320290746845429784) (lf 1117018059967381604))) (node (node (node (lf 1122439) (lf 7305793433487435923464) (lf 1122439) (lf 1122439)) (lf 5033746499) (lf 16712106168) (lf 13422608456)) (node (lf 10182981044251920580612) (lf 119860459299010) (lf 3408183) (lf 94565113954348)) (node (lf 14966579355) (lf 66526426865737) (lf 3424627) (lf 123152148201526)) (node (lf 11611185293) (lf 107598678076773038304280644) (lf 13690830888) (lf 1103486371706159116))) (node (node (node (lf 221195) (lf 7305577262904345001996) (lf 221195) (lf 221195)) (lf 97926681115943860034904068) (lf 3318163) (lf 136354072559706)) (node (lf 711652314142883974) (lf 112713499443340) (lf 3260741) (lf 8412670155297269645356)) (node (lf 2885984291) (lf 122610245001371) (lf 3506557) (lf 918844282260521032)) (node (lf 29140480991253) (lf 66527500738633) (lf 11543560236) (lf 1103489671583268896)))) (node (node (node (node (lf 1597575) (lf 134703463465030) (lf 1597575) (lf 1597575)) (lf 105015911276699) (lf 1007715) (lf 15033172022)) (node (node (lf 2214731789) (lf 828753601236353050) (lf 2214731789) (lf 2214731789)) (lf 44535120453701) (lf 3326229) (lf 102261426962472)) (node (lf 720660063086346376) (lf 14295916739) (lf 3227993) (lf 1117002666804314164)) (node (lf 94569074278532) (lf 1576312652513787934) (lf 10201382936) (lf 1008922871609426004))) (node (node (node (lf 11074084997) (lf 7305577260705321746440) (lf 11074084997) (lf 11074084997)) (lf 12819325087) (lf 2040053) (lf 116561118134336)) (node (node (lf 5570256915) (lf 909834889216999492) (lf 5570256915) (lf 5570256915)) (lf 57730333745161) (lf 3260711) (lf 1117012562409111592)) (node (lf 2080595991) (lf 1098999269653250196) (lf 3457383) (lf 1008916274136809526)) (node (lf 57727112224777) (lf 15101313184) (lf 8265096191712208519192) (lf 1103489669972656136))) (node (node (node (lf 1122313) (lf 74772696924168) (lf 1122313) (lf 1122313)) (lf 14161600707) (lf 1007725) (lf 119860458373196)) (node (lf 954846693886673028) (lf 14631395522) (lf 3391803) (lf 7527172396562072010796)) (node (lf 1318945) (lf 53332287234073) (lf 3424633) (lf 1026922976467779642)) (node (lf 3154468903) (lf 134155788370116) (lf 835624) (lf 1103503963892465676))) (node (node (node (lf 9887652990688889487364) (lf 8191020978444014092300) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 117111747322053) (lf 3227913) (lf 136354475212896)) (node (lf 48929945346069) (lf 5436465223) (lf 3227975) (lf 1008900881645305900)) (node (lf 11476967587) (lf 1810525) (lf 13422878792) (lf 954873079011115080)) (node (lf 34638307581975) (lf 59930565173291) (lf 12482723892) (lf 1103473179177041956))))))
set_option maxRecDepth 524288 in
private def p15144 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x24d404049558576018c4a9c4850a260c3a4a8c3071185046e01e811a929f043c0b5449380b2124a4a6c39708d5252e0ae809892830c6c0c2493f876e0c22128c251052d24f61758080927711ec2508576926f0edc0b1491391da00420edc1db08d5225e19880d68237046c488456981da24ec09544978ad2125a246c48d002115ee08288968ad7096414d424b827e15aa104c24b041115e606080f68aef04fc05e80ec8aeb0f1446b45738a160c222b8c259051d15be25280ec8ad711ec2b4c4a101d915860578559822e12fe01e891081e312fc47680f08aaf04044894551817a03c22a7c0a51281130618084c08a9b078c49f407580ea24da2a3c07512791506024819e80cb013c0324061809e0182033c04f00cd018e027806280d3013c034440788b2101a202c4590809100e22c840286e3116c1b843db88720f6a1eec43907b904a603b8128835b014c0d6408380ea020a042c0750109071603c81c4825701dc095407f80ea01fa16ac07b05a90a5e02a82968533015414c41b180a606c2078c05101e103be02880ee81d7014407542d380f60b4a040c075010107ee21e81fa83fb10f40fe433588760cd20fcc43d03f1113e21b844e842b117410a421988ba086210bc45d042d114e21b8452866710ec19943d788720f5a1ecc43907b101b602c806c8a7315842ab44d98ac2136229ac5610a71147e2b8854c88e3156423845058ab2147a24dc559093506be2b481ae89df15a428244ed89de13b2269c4ef09a514ce29a85328a3314d428c45098a6a142229fc5510a8d14ee2a8853e8a07154428145318aa214ea215c57b085514be2bd854089c7138c298452389c6148a289c4e30a2513ee27184fa882b14bc20a43198a9e0c62296c54f0a5914862a785208973153c25c44f38ad613ca25dc56b0975118e2bc84628aa715dc231454d8ade118a2a5c57508c514562b984628857154c21544158a9a105223ac54b08290c6628a8318802311d4008447188e20042489c0bd00a2244a4a4c1371291248e054803b1221247e21e892291bf015c48f43e188820f820dac05b03690ce622183388537017414d40f780b203da037c05700dd01ce02b807287cb11041f243e388820f8a19fc443067d0cee221833a866f110c19b433d88860cf2038c05700e100fe01f88de8303016c0c04909829a01640878908929301dc05c81288993154426449338282014c0ff893281bb010c06e44e18a5e1382036c03d00d912b62b484ac8927053404c409189260242471c03f11c51276058809880db0444036448d8a9e12720d2c4fd08f500160278091091a15a423d8065000a06924a3c1e701312516023808a9287142c187494185620c2249fc14100ee24fa241c1ff090524fe05e81ff08e524f6014808291b70ed446d491d88fe143a0d7c48d012106960d281ae8aab15c42aa842a8a87013c0dc802d00c113061da830e8907013c241852f098206b400680050a85120e02784830952247249dc4a5096113d62ac84f4891f084c048848f0251236e048830f11b61232123c92d048d24e605681ea926f013c04e807f00c624d623f8488926702f407544df8ae2137a498c51309c6122a497c0ad03ae07aa485c0ad03ae242a496c55f09d124ae30785a101a619c2494c44f124f118c2ae85710add130e26885510985149e2b885268abf15842af45178ae2145a492c43d03de07ea491c1ef03f124860558900923f02bc089806c922f02a448b44bd8ab212f223fc55908fd03b602880ec88e7014423948f1807a23c2243c56b090d15b621584630ada154a262c56b09891246248809089ff156427f491d80c2000c075491b92360242252c5590949246e2528559092111ce048849108e612940784919808a067a250c5690941245e01d8088922b0184483c091120e11ea0d9c05b0365244e09f80ea9223015c03644af8ad612ba27ec56909f9123e257856b091d243e04a81ea921b02442488473094a03b2485c0450111242606080f6894f129c2a784be8a8703ac03084b5894215a423d4499896a15ac24c447788ee130224ac5710a850696260809108ee12520d0c1a1002e0692483c56909192406021808884ff016c0be81b2830b110c13f8397066d060e0c181850869137648084dc920b1574266c571099911e62af8479120713a412148e9848a080c27284d58af61352267c1fb08c623a42674451886e11422abc557085524062bd855a91ff02cc0f54455887e1152114c227045207cc0e348fd91ee10d247dc561099d23e60f4809891ef008401183ce830f061c0e343df88820f7a47ac01500460a3242fc25d05ad217612e82de90b3216442f82a310b5216642e8861054e2162479c23108d5217615c82a110b923c602b80af022e01ba477c50111db153c25348eb88c614e4474c5610ae5239e1ca82f8861b0bf418648e5815e0534089816c91c702bc02b811d00d914a62b4852891c3043c06080de82e70e5417d416f82e602540b74457887e115a46fc057016201c246ec30909fa236e2b4850a91b3118c121856f0ae2139a292c38508b60b44205837108c614942b6c57b0ad9235e21b844f07b223562ae85378ae214da469c42d072a11aa066c0cd0261234621b83fd06ba114a467c437088e1142190c31f0642009a0dbc45d03e208dc10a4181830206da226c4370899) (q (ReplayFast.packedGroup 6 0x23ac1ec494f83da279a1a7c391129e25e4216834f128d27ee22c83c70812272a4fcc909069927de1fe83f10d8d27d61cb8287066d27ce12d833693db006416f49eb886e10e439a49cf846e249a4e4c0230032038a00fc01f05bd091e12384509353083c401496388b20f24222855512c50cd6228855d099a145c19a496593ce114a4b1c55d089d211628f85150aba23ec422844e83fb07f42ae496185be098c42e8346929f08fc237493d887e11aa493c92d119d241647d81fa919b0d441a9865a8aff0d441a9878a885315742264085810a15fa19ac335085207ea1a7c05900ba0d3a465c92708a52326105882490b70d441a9871e8b6b0d4c1aa85b4891f0504247483d814a20f224bc3eb092d001e05280068293014c0a444a783c6129a0b8c0b302e1215e050893c8983029c2604075805201d22c5c2fd0b1508e60ab823890ab10244d4403b8076273a1bac15706e9086603b80790431214621e845d0a95213e1f781910822266a127c021002a068a0b8c24f02e121260808892908f0c8c1d4834690870ea41bd40498092039241fc0b3077d20f615d83b7061d02a605489628b1b00f4060811101bd162e12982e305a516260a680ab129d160601c82af07a609ca044c047011115f6479816a89c3103c1eb4497888a0f144e4844e88bf0f141f5844f0aba14dc2aa845f07ad0aa61c183130665093606789b684730ddc098419f833e0f8a042c2a90109084609c8207816e03b2094c13d02c5025e0a380ec810b210c0424093931e0a32009c05d002600744b28808810b015c02e883f10a2017402b885b00ae017402c8847053a025c049801f002603fc24b832906a20cc41ab8857051a15f4042839502e205b4103858c810b015c02e87c108d6015c02e8059108e02dc02d884f012e006c12688cb01da12a42708085109204bc464821110aa078c0ff8238810b015c02e8059108e02dc07684a3090e007c009828d05c2024c042883d03b20222042c0310252021410881cb0465125e02b805d00b2211c07f80cf0b12125c41e80930026022c4f685808afb015c02e8059108e03fc067857c892f015c02e8059108e02dc4b08849027e125c466458980ba01644c7834d074211542c4835d0b15233601880d69193025c00d88c89197015c02e8059108e025c00d8145027e215442488c9843604ba19ec4310679218e1cb833e90c3158c2294859838606da258c44f120a07ea001c1af096211ec00180608553017402b82a910b2218c150886085530aa4464486380ba015c42c886291930a9415588cc9087017442148c78636039a44cc01f0026110c220828e907f27644f5883e91230e5c4af4845883a07ea421c84305760af44654843918e0afc464483f9086017402b8891107d15f608f857c9087210c15288989087015c422884293e30f1c20483d893df10c41a5489383c6120a0fec4cd03f9224644982bf112127b61cb898493d7006c00980e493d31104235491b83fe078c48d4961812e25824f3c55d13cb13340fc49e3832a247a422c05d00ae2114151883e93c30b8414849df89e611f24eec05d00b20d2a4edc9bb03f1276602e805906360d2a078c0f10361226615588989367119c4d94007890214041528297000e018a4ebc03b015201ba283c4f50a0d275617889d384b60b5a2a8c13f0aa127460558088817b04fc05e80fb0ad1273e0548070939b0e941dd49cb8a9614be29f8402899714bc265459d8c161674069866c9393157429b83d6938f111422649c5878e0f5a28dc41b083a146a1bcc32306f226541a7427b84f60a14013456d88920f242b649c38a320cca4e0c55d099a24924dfc1fb09a6159c22849bd87b226ee29884d0937307b40fd49b7872626124dac3c707b1146e19a81fb09a6146a4d9c96503b925de4bb840493630c8c1d4837c926b134c4d845478052018c49a854691d3111c0f8823711d126464c883329363159c22749af85b20b7c1c8837a8293078c0a48490935b02cc4d5c14f0131261e059898691ab235422749a9878e0f724d3c2e505c621d24d2c437124e233a4d1c87d020a21924d0c02905ca02024cfc36f05a5243602480e2912f00dc44b456f816e02f443344b180a22432094c0b7027e15bc2588128923704e448d80ee933b0554110824093370f141ec40e787260cda070c0e7002a03824ccc2670665061618e8184932f0c7419b499584ba0a6a149c5350a890a2e14580190525264e0f684d303f1264628c8552931f0e3c18e8338880f102420344258a2e14dc1eb84250665263618e833c93170a0c4c4c31b0675261e0a88098930b0c6c19c44c78a5e131a4c1c28707c5260614183de92ff14642b2845092fb1574228497b879a0f2c013437b86460dea4bcc22f08d524b6496824492ef14fc2a54975846a09124b9c463082e11424b8c3a908dd25be493844c843307bc10c440780f601e4203496d8abe15124b5c92708a1101e1e3840692d302ac04c4967802a067a0b9c2db05be096c0b949658882068a4b1c03b0115258600d8130913b0c8c1bc488b82a60324097437586ea0332075c14503fe03aa041c0a100660bac041457b8af603f4085889c8af715ec445426184c2097c21a448f80f207842474933872a0bd2253c1ff1266129c0d6495f86360cda4aec14d02d5256e02c8159013125661d2846e92af) (ReplayFast.packedGroup 6 0xe3c235427384a60b5428382728dbb0d4c374453f889206a429f41918d921a4c0cb868e831f063c0c887348d9f1b3c387818f0db91b3e0ca81910d9d216e016806290af0ddc4e94855890214841b247ad8052018a10bc1f1042d122e27d848a8f4319ec2cf81610c8d1e56053893681c700f407147918f621e8c1a987b48eff0a8449f475184b60b62102c05100a60812396c2050efe014448946ef8dde106439646ef8ea2113a2bac4450ae9131e21e84c68d1b1bbc346478785fa0c2a377c4550de60fcc377477f840208140a280ec8ef7060c0d944af805602e4051812b095e018a2c0c2e30b011db61818257052d1dae19882708ecb21544c7453f83e208dc100400785fe001a108c0fb0421100e2048402859f0b3c29f4763881227123a0c43d13d515b622c856c88bf10e422f473f80a6246a38fc2b1005e018a37ec39313990a36025828c8d5324b4227423d847a0262257c4af08f917162e2871e89970f340cd83e0880b070c37e84cb0809089e0ae82268d4f1a9c1a983570f0a0fcc354473b8066215a064c153019203da380c02112cd17162e2835d0e761cfc1a987408383063c0e046fd831e247a373c43713f91b8637183530dc10d46373870106a21bf22ddc43712c50d7e1af85b706c21dea1afc35b06a616e21aac3550b760d7c3d047538416231238fc71f0ea5172e2e587650ed60d443b645cb8b960d5c1a987628ef3012c071417382e6239a3b4c2cb069e2442201c3c70805125e133849684db09bc13687788ec307b419c80cf099d1cb639683d88b4f0d6c2d347598eb20f62384c41108121c223acc53110c11b0e1f583f90d85131e22384c68e9706543a5453588b214d23a5c993137626d2397c19713b626d2391c45b08b21eb21f4c1a907d11bb602e809885df0ecc177426584ca1bb237fc04301c50d7e1af87808df707b4267429386b60a4a374c44712fe0aa236bc6d70826102c37d46d78f22103437446d18da21c8c36b441d91ae134c0fc8423083a25aa375c6ff0816103437546ff8f2a104c37f46a78e5e0fc41f986a686ab0d542dd473386a60d5c1ad85b88e5f1dfc1fe86b886b3111c222874e86ab0d541ac87868e3f1d641a887408b97172c3b4471b8e361c7c39983510e5d1c6e3a5885b06ba1c6a3a5c71d06ae1c9a2e5c35d0ec117163a583570e7d16ee2e585bb06a21712465c43711951c8e209872283e707cc11341f5863610d20f9c1f303ea009a267c43d099d235e2b3897291ab08ec1144187844a061c21a4855819e26fa427c18f13251e962238a008d771aec20b8423137d1d4646b855d084e2792396c41d13b507f60fe84528e070e5c19b43bd819e261216ec9bb1335098e2088702803f007c1de885d04c6282c16e4263872e0b7c13189f28e530e3c4cb4703832e151237cc197032a1a3a37bc67f070219da35dc4370d751bc621b896a8dab19041c086428da710dc4b746bb9402145420e8904877b007c1c78443077917d6204840d0be91a4633383890cfd198e33c83890cc517a64dc80cf0671152630483890c09151621e86f08a7f19a41c0866a8a7b102446a89c48a73270c29e401f803e258229ac8eb138914be026828e8993057c1df44c783da15544be43dd84de1092167c383070e19d2149c0d3066901f61ca83ba803f14bc1c883dd0a5e132403e801f05261bec3d287a90ea2065c4c986bb09a10a4e1c889cb059e14d4336840d078e065c2018293098d14d637b86fd0df210241e38a0512da100a264c07d0a5e0e4400f82cf0da61cb4395840d0792100c2a2853509920f7439444c98e56213c348407d8a5e0e4403e83dd88820ef610d846a865f0e1c30f421b9086086c237407d8a5e0e4400f832f0c1e17e434186870c4a10440cb83c51326134429884c907ba099c03e432f8722281c16786d508b210ec1978409078e100c2a28535077a17a43238615032e11240f689fb10aa0cb429c43bd88120f1c201854909da151429a843b13f60e1c38185f3077a11bc0af8974865f116421d85f50d02188420683c9089207b420185450a7e23ec29c854b065e07ea36ac2cf0c16179430686d5078e100c2a28535109e173a506c1ed089210aa4e5c46f127a086c42146d58812103436a46bb8a62213c35d499186a6194a0e7c43b132101f617d807d039d253e4a788ce8e07065c263c3c70812215413382fb00fa100c26381ce8bdb0e1c304452f803e0b3c0cf85ed0cba17bc338866f0c3619b4303840b032e0f24297419f833e0b622f6c01f141a17b433285f90d0e1894376868304de065c1e281ed13b60f722f6c2cf04ca272c38183c70bda18640cb852f83da14bc0fc49cb88b210ec33186810716272a381c38b0e05283621d82cf0c0a183c305838b13f514be29784d093970f244e54a05888a2812505c263068d264e0f681f88e0710ec4fd4265881209920cfc0250032067a368c40d08161b42378c99308c51bb63768411081e1bc2376c70308261e62132c40d08161bb20cfc26504b6067a4ffc9ff0cba0e2433549ff87160e1c3304045808a022a00fc01f108f27fc42349c786a60cd228dc3eb138d0cd628d83348f27102c20487929413102c2048662940f08ec2374a0587d6113a501c40f092d280621e896a93ff097416c434f858a0104165401f869e007c237823f128d27f6189896293cf))) (q (q (ReplayFast.packedGroup 6 0x21c07c8107839601d2043c43f1351011e0eb8107008e021c14e82b10516201a043c04700ba041c04381d703aa200403c8083009e006c22181e50e961f9401582c9002e261c0d9881312d220443ff82ab026a0c040ef89068593075c0f3808b1026011c02e8107010e075c041801b03ca0b6c18089871021011e083808703ae017c00d81e703ca20241528813008e0b24220834f095f1954253c3f90ba9011e15282ff03ae011c4a282db88860b8418580e50a1e1f9423f802b0555092e023844108860b6a083c1d71019021e0eb80a51019020e0f28083014602743f8892f0f9d020e08f80830036110422181e50396021c40688290ff224bc0e8804d020e1f7414789e10a8d021e041801b03ca072c04384c304961fdc25387d8849707441478465088210fc22181e50396013414882e105f212bc3e7824b0a8d12be220804d0346007422181d1051e0a44170801b03ca072c08380490a8e1f240158063090a144c1858735011e1f3416f836b095d1cd626087df02ae251a261c7d1098601d2216c04b01c9021e04184410886075c4038047010e0b6e12d87aa810f020c0eb8807008e07943f884c30036110c405808700c600ac07287e4810f0bf42428513107a203a041c1e5039600bc216808303ae203415884c300c611fc242850f010e1cd4405408783ca075c261806308f612b440681d51002006c2218513098220443ce82db010e039411c87e50fda2524236821310091e761b583770f3a1fb2261c43f09851e7609b8443095e1f943a5c04301c9020e0e581e5085a00bc133801b08ca110c17d80830fba1f4415881d1020e0a3c03184850a2613043ef87350fb60b5c1b583770f9a04dc25780490f911cd617187868107006c0f281cb023e00bc21f84a7101a020c244847f00c6130e07c89a8894f01d4083c44301f2041c48686de885b00bc21f87f10ff224bc15887cf0106122423f8063049703e410787f2803710fc0f2820b0986110c00d80f901c1006e216801b0042130c0608441049e200c06187ef094e26b43f980a30fd202d41258734894f1fa440d81b3102a06e40ba84a68e6b047c42d44c389860794393c43f1191130e216805f0036079401f86df0986251a36fc43f041e1f9a2b8c0a512a910be01f87e6885b07940f38015085e006c216809901ea0ebe1d78348823304643e2803f0f7114be21f820b0f7904a625c8128885f244415742ab887e018c03280f9037e26a2113c9310615047e0f3829d023e089c2178837105220bc155859d0f850776220846708860774147852e885f089c08f829d0ad620a2157c43f041e1ef2147c025003226ca113c11f106e0acc41a411f823e0abc1568838823f0a74113803b023e0a2c41682bd0f7d0a2e0238570823f047c15182bd0f81089e14e8465088210bc233844303ce1c9c14586df05f2077444c825b01320a3c00b81c9044e007a393c82d057220aa36fc4650882110c145804d05f2096c14746bd8d7a22a445d81b910a51af635e81bd0376212a35ec8a5037e21320b2c165077d19b62cf866f01a618322e0c5c10b1d170e1c385d88b83176c0b085d28b6b032c09745af881e1b7a2cec04100e1137646784dd036d15d6141895e88bf13fc3b6442788d20a0417d890b07c90cf61cb8287067a260a1bac4090e950d1e31883870c590b1e33983870cfd08461fc873483f30e1c336419b8c5e0e043184171879a066c4c1411f8f8e20dc1528830807f0d1c413811f007e1af40b841f7868a0b1a0b4c447126a264a08fc03f03ee05a41a38059887e082c413403f83ee00fc067811f024e10fc10580f500b223e208ac42703f100fe0fb834708ca10b401f8331104e20b408a83c104220b0c1a54211887e233433f83570ca500fe1a387fd11b200fc2ba83b7068e20da01fc3470ffa204c0fb80f9068e00fc14e8827022a1fac10884ab0a460d941db883683ef0d1c0fb81090ffa0dd422f80af0d7a02622bac44108861e7435a81950e4d117e1a381f702161f1a0fbc1f7087e168a0fbc43f088607dc2d785b508be16c20fbc3470b3a07dc22185a5032a170422185750812170a0fbc59d068e117c195833103ee171a46cc4650781167622084430b3906960d2876c832f10440cb445f88ca27320fbc3c5088a113c22f855d03ee14dc1ed48d785fe1ece46e876c8f570bc41484207828a081a3d3c0a50e3d14d620485348d53111c354457f8f4e15fc3d947a386ae1e8a3c1c7830afe1df23d1c35d0f3915c622084430ae11af62168151029a0d222e4c79f06c217022e3c35306b61722261c42d01ea0d240a8811e86eb10b44ee4347868e0dd422084498bba0fa61f585de86eb0d1c21f85e2868f0d1c1f783f9087e1a221a7c43f0cb50d1e1f48441087e0d1c1ab8684868f110421f868507d20d4c1f9835b068e0d3c02e83e906b60fcc220843f08861e442e68375074e02621a7c465088210fc22183bb0f210d1e2208655085a0d1c1a5815b00b2119422082cb069e237c1e085c700d602621f4c441087e110c1f484490f4e0fcc3d14449887e110c1f783f90f550fa6220843f08861adc35e83eb0d710dd623281670781088e22483e88383130c0e0418784460dd40c34861846e090a377c45d11b1065e0cb86ee884b10942144735832a1bba374c0af02d9141e1d7846e844f055c11342d58886) (ReplayFast.packedGroup 6 0x1bb443b405b801620ec046805b10da06f42c34095836a21b2048c04112210236000809880f700b400480b310d101864408001037a046c41d401b90760aec1d988810036018442d806910d606f413f886c80c30c0400d8952807f0ecc01f40058036001403140538a1e1302026c36b0739002e02b800109390026051810d00c50006004883b00020a7443d809510fa167415688748013000443d8005857a2202000c87d036a21b443d8001060221fc0ae887302b621940a8886902ae15bc026887705fa21e400d83b7020603ac255851306220b84030400190f604d40028869000221cc0ac815502ba21942b7887f00f603b425585130981000643d801b0002002c0028869036a21b4029813503c60024432815b023e21fa004c1b510da21ec00d81e3001101ee081887c801721ec00d81b510da01dc046886702a60554432800910e5001643d801b000206d443681350016052c0a7883b10ce21cc03b81e3000a01460de88808037029405381b08003013443b887b000220ec028886900f60b0c440887510fa0edc0d6804d10ee21ec0da886d00a604d400d811d012206bc296850b06120b8442f836b07560e7443f411d809a21dc12e81b510da078c439815502ba26ba00dc87b036a21b4029813510f2006c12983090a1e142c27a81af0b02077c435808390de05fc0e881c680f70144434804d10ee21ec0da886d012a0a6c4ca801904b2097c43c82f700de01ec4d380f901ea219439f887302aa0574433837d10fe0dbc3b84001800206d443681e30356069c43981d503ba0472000c1b510da21f40cc8881037a05240008082835b01dc43381550a0d01360d6804c83470a7c128404d90f60134432814d10d2056c43f83b510fa0efc0d182a101ea16e20d6c87b009a21940a9886700ee04d40da886d00a6053443480a702b221cc0f1815b10fe0a7408f41a3809a21940ad887f02b2068c43940af8a1e0c3a026c87d10f60bfc0da886d009a21a4005814b029e20ec4338873014a1532026c87b014e02bc08181b510da01340d681d683bb12d403441d5829e0564434810110c905260da886d037a075443f82bf00d211ec23f84a1029206b44394083833206d44368053026a245403b886702a6055404141d5836a21b409a815b02ba054443281d510e5020e041887283af07fc43941d5909221a20d8c86900a220ea0d6c13502b205540d68864823b053c0ac815510d2047443241ad8ade03b2078c88101e220ea0d1c09501f2066441d8911002e068c0d9886c8347066441d80f9012a21f40288869020621940a9886703c6014c03b8073053a04d443d80a7023d06660ba8869029a268a0bac10d10f904762ab886681e306cc0df817d10d502be02385130955021e13f886a80a306d4005c00b10d900361298580801702bc02b89ab10e6026424981e30296219443381ff0aa212a423b800b02ea04740d6400b810e21aa004c14500a207fc004849108e612f400681b08013002400580f080cb06cc3e482ff060221dc032887e82ef11b443f411f8602236a08ec1bb1101046e02b849c823301e40f08490820f0f9c44040fd85861672077c86f133a219a043c8e310e1020e43289a3090501fe1aa835f0e660d8c1ae85be80eb16642cd83530b4501961a08182807f0c042b8401d81ea048a00dc01b112a0b9c43d401b85d60b8c43c401383ca004c00e801b055e1eec08c80130f7a006e00d801d087e0794032820f023a1f8c01f87fa80cb2094217801b803a006c22181e70236038c08b87f280c30eac42f401d80360794032801d0886038c030401d803a01940f3807500da10bc412407582be0074032801b0886048401e80e480cb0794009852e80c310fc1078060808f0bfc1db82a1061d004e009801d83ca0192009c01d0026006c22181e703ca011c3a580750dbe25743f4816f076203f40168465104620941dd8571130e0bfc02e881e80eb011c0f384930886006c00e874b00be048a023c01d0036110c0f280470dfe018636f803f1049011e009804701f21fcc0518013003a075440c8177005a079c0e5806108fa121425d8513033201fc1708075103a092c410882305fa0c2c14e82a50516207a03fc945103a01d61e98826803b079400e87d500cb10fc105401d823e0074083404d827203ba00ec01d014a047c009802d087e07940e580f9041e0b2403f848908fe0194023c1bf104d007621f81e505b6047c0e580750fb9004e08f81dd014a011c04381d1051e020c0f281d7059203e4148801d0fb21c7c242851306160c0417f87df0026261a00ec1d7008e021c220804d034605f43e981dd003a079416480f9014a020c0f387e10926251c4d681bd0f9604d444987d68523110422182e10556013414842ab85c21f6417182d90fb5075e0ee8047010e074414780830036079c0f281cb069e0aac17581d701f201d20ebc43f03ad0aae052843f0886151c07c820f121a0aaa1a7c0a5088210fc221804d05220b842a380f9041e1de4155c6df01fa124c3f441dd808e021c0e8828f0882110c0f281cb069e0aac0ee804d053a0a4417087dd098702742a342ab823e011c3ee81e5069e072c04e82ab0a8d0d3e21f82db81f2083c41142ab808e0aac3ee42c9887e083c3ea42ab85c2011c04381d1051e0b6441982e71051075e107881c810f011c3e8811f03ca)) (q (ReplayFast.packedGroup 6 0xfbc030419b89b61154117800d0c7203fc34485e30a7e189a0bcc66708161a2a099c46903b20bea07fc00d0462115432540d188aa034206ac4390a690346006861080a311a4028400d837e08c400680d101aa03fc09986430ba62704468413381a2003406a81dd037e187c068800d01aa2494269856701fe077446885d081ff034406a81ef08ba00340d6846901fe04cc0ee81790c2e15d44a0819b07020e2432f419b9282133c30c840f0c4105e600680d101fe04cc0d681bf059e271c06a81dd0c3504ce07f80d1001a06fc0d682310daa04cc4e3863b0c7e034400680d5037e06b411886d5128207bc22e84cf0462191420784090ecd04ce0df81ad04621b5407f80d1001a11a409985750c7504ce4e3863e81ff06fc118864301a2003406a81bf03ba187a07ac437108903560df822f0c6206b411781bf0336034400680d501ea0d4c31640f5845e0cd431640d5863606b411781bf0336034400684690c5e116c06a835d0c5225042ba862b0c66103c3b0861281ab03d42ae84cd01aa07ea07ac8cf0c2503560f6861281a306fc234860901a20d741a986030c0e257c2ba860b128218141338a030c19034611785ff046218040f185fc801b003407f85fc801b03fc118861508d2033c4c280ff0c3606fc07f800d0c3d0186030891e811b102c32e400d845e06b400682350a0e04cc1a981b7089608c410588a10426074c45e400d86a600342ef844508f21142006c0ff035a18741a981b703de03fc006896507e6188a006c31301aa034c1a9838701a20a740db81ef086e072c0ca808d01ea1bbc12184e709d6137c28b85270a660854154837107720ba40068401082a13e207ac31306a60e1c22e8453119615742b284df0a2e149c299821505520dc41dc82e908020bf4139408d81fe033c225822f04620e6c2378593041603ac04680f5024103460d680ff0c3a075c06a80d1038a06b40df8469019e261416781b703de117407f831303be114c4b288cb0aba137c28b82190552099c1ea81e104d209ac31184530312157421b81cb088a16ec2aa83c302f20f8c2c2847108e9078632c85bb0cad077e0ef865707e617520efc3f107fa177a0ebc469019e261407f861a838b11a40678985037e071432983570cd5071623480cf130a0d4c1ae864e836f08bc30980ff837e08bc07f81b7038a0d4c31841c5836e03fc0d6822f037e066c318862f0bfe1b7422d8313129e1e9413383d5098e062431981bb87860f8a0dbc469045e03fc06789850c5905ee1e4822281ff06fc11880ff019e11a40bd89850c860d4c31f417b837e06b411880ff0daa1174223817b0c821804189894f0f4a131c228818907a20f0c2ae86450a2e26641f1417b88d208c407f80cf130a18fa07fc23703c208dc0f8845d088e033c21b81bf035a08c423481cb130a0b3c0eb84cd09be147c0db821703fe1aa412288e909d2139407f857709b2128c10084c503be05ec0e283ff08560cac2ec83f30376264c39541ff83e2111c11b844b021201d40ff820309b2240a0ffc15f019e03a4105812083af08dc0eb41e3846e078623c88ce83bb08dc0f881fb099a075e273824283ab0bb4261419d833a0f7a0e8c29b13dd06764bd819d07c906fe23489cc837b08dc10b41b18b6a23f409741af8c7e0e1c32141ad845e11a40d341ab874201f20d3c3230752069c421402793b2009a0d3c88b0691009e06c80db004d027e09b809e82a7103c0a94047814e011a0d1c2ff0345066604e87ac830310f420e417f881a1cba0bbc22d11a905d61fb89f682cf08b40f941638156251204fc09f02c505761c4826f06a610920acc4450de1054e1c583dc829f10e421d877c82930a041ef4145863a26dc1d0834912120efa09ac7010091047e223811d886e24a208ac1950229046622e81f10aa900ce01982710916020208ac43d0a96118c29884d3022a0f62083c4550415040e09c8162820308f4283809881e30a041f240ef85f60e4416f82f681d7090423740d7837e0f4c03389df04e9025608487950932225a047c305133d02360a78240810f145420f83d6810708c416a407b8186052c0984079815601de021808a80cb0d4c369406193760f6a028c2fb05f2096c16f404f82ce0efa00dc5c70b91002e18d89f4800b126c06b4003818604c2000c09500362194005883b000a21a408080010136013c4358543090a144c00181e310e621ec44082bd098205da027c00303be020a002c0b30001000e001808f00362194000809b001620ec059887b10d20c04032810110fe21b4236805110e5000e027886d0006002c0784003800a006c432800b1076000c07c810110e20824434404f8036002c41d89a300c2000e00288710492000c03c807701dd000e00d8865000202cc43481390136002c41d804f0005001600d88650002026c005883b10e60514059886902020014436805180a2224a002c873001620ec13f886b005a000400d8865016621a4080887b028a026c027818110de046423f800480370004005883b016621a40ba801a80b70ed41cf401b812a21ec02d887710fa0d1443f800b0035016e02d84fd10f6002c41d82a505fe041c14c405b90fa0004005883b00b621b423d887b057601ec043405b88f6002c41d8051000202cc434887b0136002c41d887d0576043403440019102025402d800107ce) (ReplayFast.packedGroup 6 0xe9c0b241758442061a06bc45912ed021e21c8086805b00b406b4065870e019202dc13d00b505ce17f877e82df0d440b0c6e1035a0d7437a4153800219940a9867082b310dc1e3853d065a10aa096c74d070e1d52093c0cf03c1040638683530e1501ae33783870cf500361c086608003003400081e7063601aa00dc28307c9003600081e70002077c006820902020a0411a81b1024e006c0968175041e06dc12281d3124e05841f9875a825b015c4f480ef00460b640968398824f00040ef800d0432082402b89e901de0c9407981ef073101ae140809912b60eba000c1df00021bf4139812f03be00044a08265024e085c18d84430ef6112c0d0820b04be056413f809900d609ea0acc20f04ea08dc111412783be00044a081c503020564223842308b2049c3b2860e82b3071413289a50301049e22d84590e460fac3d740018412077c13e812f0896049c077801b13fe07ac056820d02de067c00083f3088a1704136817280030384125866d02b2073c000888f05ce1c82093c1df04fa04bc225820b051201ac05982cd024a049c14280f301c90a2609781ea825b0c9c1d6812d06f90a06283809881df03c41408149121603ba104c3a512b220fc10483be84ff08fc283427d836a112c0d0812f121e082c08d827b8d7a1122125c24b0d1a10343cd427584ea1a741f5869e84eb0fe41f9875e841f083c1f583f90d4909ce4c0828313160f342a083e4830309940c0426f8eae0d4c3a7426d8bae102c2f042158c32102c31241fb842a112c0fd81758d8605d2135c63f071618f2134c32f0c35098e30c83890c3d092612485c30d69097e2e883f90c4106062e883f90d9e0604387424b8826102c38341cf849615742288417039e0d62125c517086e147c12584590f51074607981d084bb0f2418984c684a3102c38c424b839e10841994249870e176a123c5ed0c0d09162e083f30f41056635d866d02b224aa121c149050203be1e580ee84830ea444e401b80360fcc121824106c21692121c3530b4d09063cf83f30d6908f637583530dad08ee2f584130c9907461e581d082b311640ac41618d461b1c0b08445048d088e21b81c5036e088c1f9876f0dde1d7a111c69d0dde1a8a10cc1b70bba0fcc3404217842e0fac1fc86c306c216aa10bc1d306c205d20fdc35303f61e4210ac3eb07f21b0c1a986b8841f1dbc1f986a283f70fcc35b417582ea1b020e9c5a907e617320dbc44b036d071633183eb07f2074c357417587e61ec20a7c175095d038e3bc80e30599009e1cb831f029e009c144833e832f099428f41738fea1bc206fc0c301bd02ae10a864e8107085c328405d88aa196c32a80ab038a05cc32a805d0106180c2f584a7032d020e041865082e7083c0b9865503f6185c2f586530c060e04131420f838a195402e844311e60dfc0fd8617094e047a0e2c65b044609040e2822f041e088c12081c5045e1b942068788838b01740e2821900ba07143b9840b0f11088e02e86550482088c11e823a8447103c111864c8483195430182110ba908f611981c4844701840e24217870a19320bcc179042e0b941718884842f22fc175888682f3222446182e7118105ce37e805c825f07a4080405d8c9e115402e8173025d015e02b817882cf015c0b3410180ae0402109c05712f507ce02b81f28413015c4d541ff80ae261a0fcc057135906c602b894682ab015c4a5409980ae02620a7c057064104be32d805d029e195410a80ab03f614542af88cf0c2d017622a805d025e013e02b804e825f1654097865b0526180a097c37f04120e8c0fc404f874a256411f804f01310176109805d087e05541c88323075211bc097884706f905560d38212825f0554097832703610176109805d0722069a02ec64f042e088c32a81fb029e086428a855f00ba053c0ff878f03ba14d202ec1fb00ba1714353811e80bb146c3ba87850d560fe402e423b882216ba111c213071a069a10cc40f08121dda10bc38b0c9908561c38652839f073c20d86f080bb0e2c137805d0832106c29c84e082a7054c214421380ae084c0f481008427193c31486510c760c4c0a7865503f6180c32b8617078a08dc50684e50485083e20885ea82e7264432d40ab88121962044c395078205cc05589d113da0222104c3830ca108061ca89cc83ff1e04136878a83f7116432c41f986f603241bc41ef87520d220f1c27d0e0507861c7898c82bb0bfc14b40859276066202ec40f02b9015e042805d00ae0b2a0eec1dd03c21ed41fd878c83c30fd41f7878a83bb1ab436483ed0d9505f61e6817d07c1076e01e807083b307e433c41d7926602a2063c0c70091074e1c485da838b110c4a641bf847608b411241b7836e0fa42f141b787de0fe434441ad86ae0d4c371419d91de15da0cdc6970d360d4c34a4179833a132c13d408985f2022417a40ff8e121c1420687b681a306544f183ef05b901861178469001a034407f84550c7201843398985019e249426684e710c2189a099c52505a20bba030c455001a01840d6867706260344117863903de06fc34486f7087a1a2c2b6862680c3115400681ad08d2119c03081db0d16102c028866680c3115400680610d0a066c28c8179001a11540d68677037e19fc21388cd0552099c1f2406188aa0034344822f0c7203441e2840f0cce04cc2f18267032a)))) (q (q (q (ReplayFast.packedGroup 6 0x9ba013c0010022009c22c805703020474465841b0106033c4c7898b1312099c043873906ba1d1202bc00100720044013807500ae02243a2835d13161ce2044c98f08b2102c08e841b1316262413380878c3e116421b840b0aa614241ae81330e79015e22c80cf01b2020c205874506ba015c39c4083823a03d4222871080eb00040088459042a232a013c01104c6009a032c74306a61d12013c011004e000421b84590a2a157c227844508b21d6c38881150d31009e204840b0e8d006e33883870cf90046008801b0c1e111c000844f0aba13342fc884f0bc1006e03a80110002020c220806500360e5401389790c6d009e223844f0ace13b4430401b888e00440008065089e156c26a855d09be183c0b4818903da12c401c80750106009c338867d06a600d431b845d046e06f44e7801b0179020e0088683088e0004227855d099a183c0e285e080eb019403a800101d501d6008800100ea112c33e80ef0ce101d60088665002201d4000860f02d20624223844f0aba13344dc80cf0106262413385630a06112c33e865906ba0c1c16085e1041606e4046408385060f8c218833a80eb004403a8083002200043078447089e15742668799038a1ac2041c40f0d0501d62238001089e1574266860f1372033c03a81530cfa0d4c3384075888e0004227855d099a14dc2af831b131e26240ac8267023e021c39140658022192200dc35306261b7426382670375004603a8001003600e407c8011001602ec044808301e217bc2f98447089e156c26a855d08b20d4c03280bf0bcd03c6223844f0aba137c22c840d10b20d1c08f40bf89be08dc0de89cf026e02fa044c039003601d400080110176046404440bf89be111c0f881bd01e2080c05f83130ad1046603089e90722111c227856709da21842ff86350c5e07b437340bb8022006c01a81450106000405d800b088e116408c811d081a058400f84590bee179412e85f0803f0e4400f41458016020c223800108b2046408e840d0bdd04661bf82cf003f09041d4801e81df0d4c3a9403b80762132044c061001603e44f48391088e113c2ad84d50b06181c33785d90cd207b40b485bb0316064c0d48317030d004600d803901de020c223800108b203e404480110bea0472077c039009e00d40008039003601d4223844f0ace13b422c80f90112004408e840910c218ca01ac27f0361004612381d9006a0042044c447089e1574266831b072e0ce40a28890810706ac04440758036080403a801b0016112c22380010106113407785ca8107158c29d864702f6174a03ac039009e01d400081af08b2111c08e84090c8901d6000801b072e0c6c19c80cf00e9006e0418001003603ae1d28959046a1324354404f82ca0e9402780ea8107020c000826b08b2111c08c811c8107006c4db80cf000201d200dc459000205240b8801b047a27fc08f401b888e0004227855d099a0c6c00d835d0dd6056408f401b8636111c000844f0aba133421b8159032e047c041823b02d2062400d417182921164000817113fe047c205865d06a619820b8c4470002113c2ae84cd08b20c6c0ac811f081605c43304187862a1cb20b8c4590002111c227855d099a052418d8159023e102c01c835d02e219344c580d900ad05c622c8001088e113c2ae84cd06360564504811e82b30dfc2f485488293112c1058158828b033c13389b90a7a182a08cc40b0c7903c6223843709ba0ffc08c40bb829203c41e68919048502360da88b681070004368811e804f05c401389f480eb111c227855d099a26e430040398072168401c818706b619c40c3836106c600e433e8659118e099c1c989410aea19943438a030d0500e601c85930072061c1ad861b030e0d841b18039000201d404183930aea185a041c00b08b2098c3a2840b010501d60c383610072000437e84590eaa01d4204837f01070474222875680eb1d54204895f092e1d5a01cc187000200e403a80830b22111c227855d099a07b44dc8599065616ec2cf4035888e113c2ae84cd137205a42ad84d503da081401a40838b22111c00081ed049a12c203ac0390896061c000807508b2074c1bf8397023e102c2cb403988b2061c000835b017600e44e6837f072a023408f40398176061c1b1844708b200041c9844f0aba133401c89b70aea002c0a280cf010626e4128811e8073111c000844f0aba133429b88c7136e099c0678763007102ee0c3836106b619ac0c38361088e1164000844f0aba133405d81dd06fe0e5c08f840b0cc102ee1b08459039e0dfc1cb8793023d00d601a844f0aba125422c8437078e101c29e818d0aaa02ec12a848d112d074e223844f0aba14dc0e985b106ba0c6c2d683370506099c3b185b283a7111c227855d099a074a0eec36106c615d438e81d3877a26e20e7c361088e113c2ae84cd0a6e0c6c4c28337019e099c4dc87630e6107160ca8992836f102431041ad8bfa18842e883c7081206543ac4187889608340acc001118900e64dc860a8023111c226855d0a6e27c43b184950812156c26a84cd08b2280401c8010817b02f4101415382a61a0a01cc409119e156c22c844703da056450040118072101c1e38459088e07b44dc818d098e081412a80bb00220c641b684028303103420586da801b003432f414f829e077202dc30100b505ce053817282cb) (ReplayFast.packedGroup 6 0x66442d888300eb242c452405b916e22d4003829d00ea22e4056805b114502be3d384850a26020c2a7405b86020ecc02d80a70a5a14440418308815b22d403a88b9060222dc1d98015009a02b444d80af028e227c03d814b06d605b41ce81170a56213423f87a6815f01d445c88b7116a02b444d8301076600540a18577015e12ac45884e3073a0dac1b7885d116502b6026810f029a05b203ac07511461584026800704ce01d445180c7113622d400a884d0f4e11ec25084ef015a015203ac267000e013403a889b018f01b40fb4075916a22dc1db80a7000e0a7404180c7113e030c0ab823900ea04c2063c8b50106001c45b83b7014e0a74062c0150aee12ac2898310815f06740d14083809a0b841758077110501fe426801511da12040cc806900f3220c024c90b0d79001e00388af116e02bc42682b50092014c22b80830e3602f4356819501b62292024c05308ae22dc38d80cf00a6115c45b881700f201240b7804d026a240445281cd1105012600388af116e02bc42682b500a6115c03f8015039601241f181d10e9607544414049916e014c22b807f102a012406380c503a210d203cc01b0df61712039c1db1099001e0038053085901760cc874b1105001e2b588b100a6005406080c311ea226c44f82e10aee12ac4768513116e001c42688f1114605cc45a4007802a001c45a405380e622c4029825900ba0a6a029c0c9109a22d445b805d00a6226c0488329002a22bc39487a708f6128406c83b700f1036600a88550f4d032602e80af809a076a048c04d055a0aec457884d009601c2029c8b7116a039c45b88b500e622c402e8329002a0d1445c83b30b720d94087850500a6228a039c8b7116a01340488073076e0ecc45188b902a2043c0b6409186360a541a54079914615dc03d889e80e722dc45a82a100ba0ca400a85b906ca044429080071099017614e88b7116a0ca400a804d00ba250422b80771106024403985210902066442682c3022e1ca445183b700f101ce00a8072812322d4026894100ee220c050829d116e0ca400a88b105960bfc08b88a3076e0d9428280ae80f302a442f8179017a1e5a02ec94100ba22dc194804d0ed201344a28883053a0054161884d033212042908073817a0d9a02ec8b7116a005445782cd0e520b1442f88b305c616f41db83b3114622e40a886e880ab15dc44f4043854e22ea00ac0151169008e2be8916802b005407c8923002a03ec451805d111a24840218079109a008c07c804d00aa05342c488e101b205b202ec1011099008e00a80fb1146013440a802302022232011c0f900f22484179857d029a017200ac023002a015602e884c804701cc45780f9009a0242010c2e50f65005607d88a3029a01cc45780f9009a03dc2bc8015111a008445b810b109a0b0c0374021910603ec451810d014222c402a80fb1146053407c80c9113e03dc05a8023002a008402681f9115a123c45581c902ce05aa08ec0a1044e0202039c0f9009a047414e82b100e6213208ec88301f6228c08682eb01420c2c28684870e750436180810983fe22e207dc0f9009a04744268109113603ec25f888c80670bac0194109823a213402688b7021201b44464101821622da056c07b06d60ddc2c588b2809b013408f409b85fa22ca026c04d013607fc451409b8162213401488b7009a040445a83b70012043423e8481090e12e404f889f026622bc04d82e105ca02b2099c0b1109a22dc0148101001211f4243873b116901d6459836b05fa01d42c5412d85c20b943a888b28137026c0404127913e02b642b88b2809b013445a88b9076622da026c8b9015a220c02680b311450136096813d116a0c04080809b024e143c295830905c20b9417588b3115e01344e941278052040423f8126825b02c44264127801222da08fc0ad1105047608688b6820322d445b80e7857222ea068c2a3117502ae15b88ba80d70afc45d406180c20ea410d401b84920dfc00d81d913d201ac12389ff084e02ac13481a907ea0344117810101cd03461bf81a7059d006e12380bd058e01ac1bf893d08c2006c073822f068e0344124401b84d207b4035801b02fe0fbc124411986ee0b5a08ac1150321041637c8104822b04140c786f90db10416364818f0e0904060e0884e81eb103420240f18c4e1a240d485e281df0b0c1a640eb85fa0b8c2a740e78be60e1c2f740db849e012206cc23111a6039a03ac4ef0ae501860308232804f117403a400d804e003206bc31f03c5035610e8174805b0adc01640bf888607d205ec12f002102ee0e180d6811b147c26b853e81130c8c21a4087864a23f2041c7830f4615fa03ac43913cd013e02786cc80cb04844eb405780ae213202ec8b7020a226a02bc8b1054a22d2027c6b305a21afa013c389070a19d2008c0270022189201cc45d0a29009e01c804f00ae009c008806500ba09a2032c06500ae009c00882690002004401c828700ea062430f83810bfa187409381fc80eb0cf44c180d901b6084a032c05708c2009c0088001089606b402e812d020208440cd405d8c3e0d741c0861d030a185a02bc0110c3e015c008814906a6186a02bc0270016009c008800100ae01743aa80d504ce224202ec35d1282017202bc01108b200040db88ca804f004413184590022009c03a806508160044000811d088a)) (q (ReplayFast.packedGroup 6 0x242b588b51162034400c88b304ae13fc0ae88b48013002445a83b5014e0064459850f061900be01480051106002445a83b5003222cc00a8007007500a600488b5076a029c00c88b3060a000c446829d005222bc01b825305c60c2428784f50ed622da014c029116200144418009116a0ed40268049128900a614e80051106002445a83b5014e0064459804d04ae00bc457815d09fe00a2017c0191166095c00488b5076a029c18282e30612143c27f815c8053143c0204009803222cc00482fd1169002645b88b902be0024035884d116a00140178882801322dc45c8003111a0134019884d0056028c00484810972026401483b7116900ce001888d1172013401988ad007a02640ab889f0172056c44d813b116e057c00a88b5000a0edc04a888300f222bc01f88b08083026c4a2403f85860d14032403d814e22d2019c04d02aa22e2017c8b700060a7415089d7009622c200cc019000a220c001888d116e0bc44578331006e22d415682e1005e227c05c80150066229444b849f09f622ec1e98276806700144858882803300cc00c82d880670014441804d011500be026802f008622e2017c005110622d401788b707660e6c001888d01520bc44578863066201f43354031809a03f2017c8b700062234426802b002a00fc45a400f834a018a002c8b50142000c4468031002a22dc01788af055a0cc439d80330912003c002402f916e22d4001888d006200bc45982e505fa039c08e402f808e096445b88b5000622340188015007a00bc45c83b3060204742b882e1109a217c02082c3012500be023803d116e22d4001804d005e228c1db807f109a0104161806f00970d14090402f808e00f412c804d018e000c4468031002a066403382e110be04641b5802f113d011e45b88b50006223401888b105420bfc096811c807b0a74026859d010100be001888d017211ec256812b028207e44564029802a056c0a8889b0206228a003c7a7123a03aa001c003000e00bc46380291136030400188af116e163442682b5009500be014889b000622bc45b8007076200542408521118e163442682b5017a0da2014c003115e005401480c3113e00f4023884d005e24ec0294047805201340038003097e045c45188b5014e22bc041803d0186227c1d880c4807b000c45788b7056622ea014c003115e22dc0268029053a0ad4039402981d2000c0038047113e0154014884d007a231c07240299146000c45788b7000e0ec400a805f0052049424084b9013e03744414055808e227c45b8007076200540268577095623b4291848106ca0ca402585591099012e00a805c808f000c45780471172012c03d872901c2045c42688b5060202ba025c047077e001a023c04d0087055c04c4029805e0022010c043116d000e45a8003116222dc00a804d05fe0a84010850f0a1611fc01488b3008e220c0cc884d00da12fc08b889b114604e4056404785e201da010c0031162008402588b705420bfc00383b1008e2134052830905c20b2c1464047800622c445b804d097e045c02388a2809722dc15082ff009a096c4e488b30052143c025884d0b3a045c13c88a3128a016c0b9404b800e0ec4052806900b60c22014c8b70542117a010c8b1116e0a8417f800707620134014825b01ae22cc4a2888301420082014c329116222dc15082ff000e0ec400a83650a3a141427e850f0eda22cc02583a10051012e4fc83be80530b5c4ea82e1110602841844003809622dc00383b1002a01340428029109a0b0c03788f1085a0444194889b116a0efc04883650a3a05941d084a100060152014c8b500e2220c0148085116e001c1d8801500ea0b8417288b310be15c418083a1117101d600a88b7057606642428513090212e404e800707620c2418082fd117222cc11c889f013e04344514071916e005445a8071109a029415d807500d101c6025804d058601c2042c0070762005402680b50182030c44d889f027e02144418077116a012407684ab0a2601a42ce884c80d322d40268077116e001c1d880a50576026a024c015053a0b0c42680a50136143c23f804900d10216060889b0186227c00a80c9053a0b0c042884c8193030444d80c3113e04fc05a88b7000e0ec400a80ed094a23b425b8481013e228c478884d00d60662057c0070762005405740c781fa213204dc2e105e2026c184407f813a00540cc807f090204a445c4081916a213415d88b680f304e408180ad0965019e0cc809d12ad014e426801500ce066403c4007916a001c45b83b700a6228a003c053000d016e172888280a7014c084400780b622bc45b88b5000e0a7400a804d11460204161806d1162226c17f8139015a142c02340ad89fa128414b800f01d9020645a88a300a622e402d88af000e0a74426808100fe220a040c0a7002a013403b82e105e222cc17e830900eb143c23f885b00e901fe05380150052066423e8481090e12e404089a1013e0b840934053916a0c0445b83b30736016c457804b000e014c03f88a311c2226c06380ad01de2132056c29d0159031e0a38015094214a42bb839d113e0dac03d40ad814a0c041d9894280ff22d41cd805b115e012c003829d00a6005405380ad1136031c06f834d113e0b0c03f8576818f057c1cd80ef024902b645a8007053a0134036884d0982029c00a850f08fe) (ReplayFast.packedGroup 5 0xec029838907de009a036c06b00e20714036407180d6103c03283c500e20f642988209009601141c4885080e301941f7807080df01bc038c91f008901be1ba806d923e011a030c20900c101ae05e8684804702f40114069817a03c2007c0bd001d013e05e804e80cf02f40824065817a1a22031c0bd01fd018605e869080bf02f43a4405d817a1bca02dc0bd0e49016605e85e280af02f42fd4055817a1c5a029c0bd0e29013605e8712809702f43624049817a1d72023c0bd0e6d011605e86a0808302f4359403f817a1a3a01ec0bd0c2100ee05e8692803302f434540138032163c2bd88408023004c00840378026021a019c01301a900c60098182805f004c130402d802611aa015c013086900a622a80bd0ced00061f380008047151434d4021817a0452009c12f0026110421f84430342016410588ff1006236408a81fb0e4d006600c858e802325c4044821f1361003e38981a90d2500160978011020e115c2f1812f0022041c22b800f0d120014001400f82fa06ca005c12f00160e3c03082d480171154139800b033e04bc10480110416003a00fc40d0175003e007865b0cce254433f401d878a07140ca83ef137900662ec80d30b9d005600a82d8800300043444015803e0b7a007c68b0cee0b443334009879203d2003c1a9000500160d4862680070014451800305c2003c45788b5003200844594003802a00244268007053a000c446802b116a029403184850a2600643c388b2801f001c14e8003111a0024426802b001e11f4029400f8006223445b8331002a002442680191166094c003802b053a22ec01688a5009a13cc13882e105ce011444140078012213400788af0156003c45780191166001c17188b4800f0054001800f1312223445788b7066216dc004812301e6007400c88b3000e22e41828253109a00ac13884f109de0b4c047836b0262227a003c00f115e002442680070006223400a83450682048c45b833b06620ad42db400f8ad6001a004c007006222dc45a80191166000c4468015115e00dc12982ad05c60cc413884f70a4222ec0008366800f00244588005114600644598003111a005445a800711ca213402b802b014a003a003c8b5000a228c004814d11620064459804d102a0ec400381130046220c05082e501a2235a011c0a900460bcc0eb4007916a006445988b10606213402b8005114600644598003111a005401580a5000e018c45784850a260c24170802185ca058c441400991620064459889b001200843b640098006223405b8015009a14044768097040e22e40aa88ac800b01340028883005e22bc00482e11289002601788af0052))) (q (q (ReplayFast.packedGroup 3 0x84011800e803300b400d822b06e6006200dc23f0452055c2374019826203340658018800f1154003401991ee00aa005c0310365001e0da800703ca002610580690005001e01e806500320f2400380091282002c0a7806b00ce018c4de806e801310f403283c90412006c0048045003e00fa004c05700ca103400e8009008d0076032801d000a01aa003c065004e016c020804900be06d4003820b03ca01740048018804f0014032806b0e82103c013802103ca018402c8195009a014c02a845d0119009e035840f00ca1d04104802709a223ec298899b07de012c02283890071009e035840f00ca0f14104806d0c12) (ReplayFast.packedGroup 2 0x1440274001801a071c0df8005034206cc22a80210416229c4548001000500360da8005001a281c237823f0236041c0d0800e801b11b4006400f88ae1af402c400d801a009400b8225006607ca006c005034206d40128015041211a411681eb127202c417c82650752041c014800d08ae000c35e845b00ca)) (q (ReplayFast.packedGroup 1 0x10a001c4550011000600681b3038e06fc00281a103d624e405880b3000200bc14d8107006e00541e784550d7a00ac00880bf0686006409280e30026) (ReplayFast.packedGroup 0 0xe00d400084330016000c0bb8a0703d2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15144 : (runProg 6 (evenMask 217) (s15144,get4 s15144 0) p15144).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h14 h28 h30 h64 h69 h78 h84 h90 h91 h104 h107 h108 h116 h118 h120 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u120 Z3292 120) 126) 127)
  have u119 := (R (R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120) u128 128)
  have u88 := (R (R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120) u128 128)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u87 := (R u119 (R u88 (R u71 Z1165 71) 88) 119)
  have u24 := (R u88 Z1182 88)
  have u55 := (R u119 Z2825 119)
  have u117 := (R u127 (R u120 (R u119 Z2853 119) 120) 127)
  have u115 := (R u127 (R u120 (R u119 Z2856 119) 120) 127)
  have u103 := (R u127 (R u120 (R u119 Z2859 119) 120) 127)
  have good : Claims4 f s15144 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z6354,(R u1 Z4 1),(R u1 Z4 1)⟩,(R Z1363 u28 28),Z2729,(R (R (R Z4939 u14 14) u78 78) u90 90)⟩,⟨⟨(R Z269 u14 14),(R Z6899 u116 116),(R Z269 u14 14),(R Z269 u14 14)⟩,Z1750,Z3355,(R (R (R Z5042 u14 14) u78 78) u115 115)⟩,⟨Z551,(R u7 Z1986 7),Z3647,Z5296⟩,⟨(R u65 Z849 65),(R u62 Z2351 62),(R (R Z4082 u14 14) u78 78),Z5670⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z6546 u28 28),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1487,(R u57 Z2943 57),(R (R (R Z4960 u14 14) u78 78) u91 91)⟩,⟨⟨(R u7 Z338 7),(R (R Z7358 u28 28) u108 108),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1823,Z3422,(R Z5113 u84 84)⟩,⟨(R Z595 u108 108),(R u121 Z2119 121),Z3729,(R (R Z5368 u90 90) u115 115)⟩,⟨(R (R Z912 u84 84) u90 90),(R u107 Z2428 107),(R (R (R Z4747 u14 14) u78 78) u117 117),Z5772⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6742,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1600 u87 87) u91 91),(R u126 (R u121 Z2996 121) 126),(R (R Z4983 u14 14) u78 78)⟩,⟨⟨(R u65 Z415 65),(R (R Z7743 u28 28) u104 104),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1844,Z3505,(R Z5172 u84 84)⟩,⟨(R u7 Z719 7),(R u107 Z2226 107),Z3801,(R Z5452 u91 91)⟩,⟨(R (R Z992 u24 24) u28 28),(R (R (R Z2506 u104 104) u108 108) u128 128),(R Z4863 u115 115),Z6002⟩⟩,⟨⟨⟨Z162,(R (R Z6876 u104 104) u116 116),Z162,Z162⟩,(R u65 Z1701 65),(R u62 Z3191 62),(R (R Z5005 u14 14) u78 78)⟩,⟨(R (R Z489 u78 78) u90 90),Z1924,Z3611,Z5248⟩,⟨Z777,Z2261,Z3861,Z5588⟩,⟨(R u7 Z1143 7),(R (R Z2608 u116 116) u118 118),(R (R (R (R Z4917 u14 14) u78 78) u84 84) u117 117),(R Z6094 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z6374,(R u1 Z12 1),(R u1 Z12 1)⟩,(R (R (R Z1441 u84 84) u90 90) u91 91),(R u62 Z2777 62),(R (R (R Z4945 u14 14) u78 78) u90 90)⟩,⟨⟨(R (R Z294 u69 69) u78 78),(R (R Z6996 u28 28) u104 104),(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,Z1756,Z3375,(R (R (R Z5049 u14 14) u78 78) u115 115)⟩,⟨Z559,Z2052,Z3677,(R Z5308 u117 117)⟩,⟨Z864,(R u62 Z2362 62),Z4562,(R Z5694 u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6610 u104 104),(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1497 u125 125),(R u57 Z2947 57),(R (R Z4967 u14 14) u78 78)⟩,⟨⟨(R u71 Z361 71),(R (R Z7529 u28 28) u116 116),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1827,Z3428,(R Z5131 u84 84)⟩,⟨(R Z620 u14 14),Z2136,Z3750,(R Z5376 u90 90)⟩,⟨Z926,(R u127 (R u107 Z2439 107) 127),(R Z4762 u84 84),(R (R Z5779 u115 115) u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6772,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u88 Z1637 88),(R u57 Z3033 57),(R (R (R Z4987 u14 14) u78 78) u117 117)⟩,⟨⟨(R u65 Z424 65),(R (R Z7825 u104 104) u116 116),(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1867 u104 104) u116 116),Z3531,(R Z5181 u84 84)⟩,⟨(R u7 Z725 7),(R (R (R u107 Z2238 107) u108 108) u123 123),Z3809,(R Z5462 u91 91)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R u57 Z2518 57),(R Z4884 u115 115),Z6030⟩⟩,⟨⟨⟨Z166,Z6886,Z166,Z166⟩,Z1714,(R u126 Z3209 126),(R (R Z5013 u14 14) u78 78)⟩,⟨Z493,Z1936,Z3616,Z5258⟩,⟨Z803,(R Z2267 u43 43),Z3866,Z5610⟩,⟨(R u120 (R u88 Z1228 88) 120),(R Z2635 u55 55),(R (R Z4924 u14 14) u78 78),(R Z6194 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6390,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1447,(R u62 Z2790 62),(R (R (R Z4950 u14 14) u78 78) u90 90)⟩,⟨⟨(R u7 Z317 7),(R Z7154 u108 108),(R u7 Z317 7),(R u7 Z317 7)⟩,Z1763,Z3385,(R (R Z5078 u84 84) u90 90)⟩,⟨Z574,(R Z2056 u56 56),Z3692,(R (R (R Z5322 u90 90) u91 91) u115 115)⟩,⟨Z877,(R u126 Z2382 126),(R (R (R Z4735 u14 14) u78 78) u90 90),(R Z5713 u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6646 u116 116),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u126 Z1541 126),(R u121 Z2961 121),(R (R Z4972 u14 14) u78 78)⟩,⟨⟨(R u88 (R u71 Z366 71) 88),(R Z7590 u28 28),(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,Z1831,Z3445,(R (R Z5144 u84 84) u117 117)⟩,⟨(R (R Z647 u69 69) u78 78),Z2151,Z3757,(R Z5397 u90 90)⟩,⟨Z943,Z2454,(R Z4792 u90 90),(R Z5838 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z6841 u28 28),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u1 Z1663 1),(R (R Z3094 u28 28) u64 64),(R (R Z4994 u14 14) u78 78)⟩,⟨Z450,Z1879,Z3568,(R Z5197 u90 90)⟩,⟨(R u71 Z740 71),Z2253,Z3830,(R (R Z5469 u91 91) u117 117)⟩,⟨(R u88 Z1103 88),Z2567,(R (R (R (R Z4906 u14 14) u78 78) u84 84) u91 91),Z6046⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z6891 u28 28),(R Z190 u84 84),(R Z190 u84 84)⟩,Z1734,Z3321,(R (R (R Z5017 u14 14) u78 78) u117 117)⟩,⟨(R Z519 u43 43),Z1957,Z3632,(R Z5264 u117 117)⟩,⟨(R Z808 u78 78),Z2316,Z3875,Z5655⟩,⟨(R u57 Z1248 57),Z2674,(R (R Z4929 u14 14) u78 78),Z6294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6454 u28 28),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1472 u30 30),(R u57 Z2939 57),(R (R (R Z4955 u14 14) u78 78) u91 91)⟩,⟨⟨(R (R (R u71 (R Z333 u69 69) 71) u87 87) u103 103),(R (R Z7165 u104 104) u116 116),(R (R (R u71 (R Z333 u69 69) 71) u87 87) u103 103),(R (R (R u71 (R Z333 u69 69) 71) u87 87) u103 103)⟩,(R Z1790 u43 43),Z3413,(R (R (R Z5097 u84 84) u91 91) u115 115)⟩,⟨Z584,(R Z2105 u43 43),Z3713,(R Z5352 u90 90)⟩,⟨Z887,(R Z2396 u78 78),(R (R Z4741 u14 14) u78 78),(R Z5739 u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z6694 u108 108) u116 116),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1579 u63 63),(R u62 (R u57 Z2970 57) 62),(R (R Z4977 u14 14) u78 78)⟩,⟨⟨(R u1 Z392 1),(R Z7594 u28 28),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1835,Z3472,(R (R Z5152 u84 84) u115 115)⟩,⟨(R u7 Z710 7),(R Z2185 u108 108),Z3778,(R Z5443 u91 91)⟩,⟨Z973,(R Z2475 u64 64),Z4842,Z5958⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z6864 u104 104),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u65 Z1689 65),(R u62 (R u57 Z3129 57) 62),(R (R (R Z4998 u14 14) u78 78) u117 117)⟩,⟨Z470,(R (R (R Z1920 u69 69) u103 103) u117 117),Z3575,(R Z5206 u90 90)⟩,⟨(R u71 Z748 71),Z2257,Z3854,(R Z5492 u91 91)⟩,⟨(R u88 Z1116 88),Z2582,(R (R (R Z4911 u14 14) u78 78) u84 84),Z6070⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z6895,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1739,Z3333,(R (R Z5036 u14 14) u78 78)⟩,⟨Z546,(R (R Z1974 u104 104) u118 118),Z3639,(R Z5272 u115 115)⟩,⟨(R u1 Z821 1),(R Z2342 u125 125),Z3879,Z5661⟩,⟨(R (R Z1310 u28 28) u30 30),Z2681,(R (R (R Z4933 u14 14) u78 78) u117 117),(R Z6330 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6362 u28 28),(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1364 u28 28),(R Z2740 u55 55),(R (R (R Z4940 u14 14) u78 78) u90 90)⟩,⟨⟨Z270,(R Z6961 u28 28),Z270,Z270⟩,Z1752,Z3357,(R (R (R Z5043 u14 14) u78 78) u117 117)⟩,⟨Z553,(R u7 Z1990 7),Z3656,(R Z5299 u117 117)⟩,⟨(R u65 Z851 65),(R u62 Z2354 62),(R (R Z4083 u14 14) u78 78),Z5687⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z6550 u28 28) u104 104),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1490,(R u57 Z2944 57),(R (R (R (R Z4961 u14 14) u78 78) u91 91) u115 115)⟩,⟨⟨(R u7 Z339 7),(R Z7413 u28 28),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1824,Z3424,(R Z5121 u84 84)⟩,⟨(R Z596 u108 108),(R u121 (R u107 Z2121 107) 121),Z3732,(R (R Z5369 u90 90) u117 117)⟩,⟨(R (R Z914 u84 84) u90 90),(R u127 Z2430 127),(R (R Z4749 u14 14) u78 78),(R Z5774 u115 115)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6743 u104 104),(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R u126 (R u121 Z2997 121) 126),(R (R Z4984 u14 14) u78 78)⟩,⟨⟨(R u65 Z418 65),(R (R Z7754 u28 28) u104 104),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1848,Z3512,(R (R Z5173 u84 84) u115 115)⟩,⟨(R u7 Z720 7),(R u107 Z2230 107),Z3803,(R Z5454 u91 91)⟩,⟨Z1032,Z2507,(R Z4864 u117 117),(R Z6010 u104 104)⟩⟩,⟨⟨⟨Z163,(R (R Z6879 u108 108) u116 116),Z163,Z163⟩,(R u65 Z1703 65),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z5006 u14 14) u78 78)⟩,⟨(R Z490 u90 90),Z1925,Z3613,Z5251⟩,⟨(R Z780 u14 14),Z2262,Z3862,Z5591⟩,⟨(R u7 Z1146 7),(R Z2611 u118 118),(R (R (R Z4919 u14 14) u78 78) u84 84),Z6110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z6378,(R u1 Z13 1),(R u1 Z13 1)⟩,(R (R (R Z1442 u84 84) u90 90) u91 91),(R u62 Z2780 62),(R (R (R Z4946 u14 14) u78 78) u90 90)⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z7047,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,Z1759,Z3380,(R (R (R Z5052 u14 14) u78 78) u117 117)⟩,⟨Z561,(R Z2053 u56 56),Z3689,(R (R Z5317 u90 90) u91 91)⟩,⟨Z866,(R u62 Z2365 62),Z4582,Z5696⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6614 u108 108),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1498 u125 125),(R u57 Z2948 57),(R (R Z4968 u14 14) u78 78)⟩,⟨⟨(R u71 Z362 71),(R Z7568 u28 28),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1828,Z3430,(R (R Z5133 u84 84) u115 115)⟩,⟨(R Z621 u14 14),Z2140,Z3753,(R (R Z5377 u90 90) u115 115)⟩,⟨Z935,(R u107 Z2440 107),(R (R Z4763 u84 84) u115 115),(R Z5781 u115 115)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6796 u28 28),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1638,Z3071,(R (R Z4989 u14 14) u78 78)⟩,⟨⟨(R u65 Z430 65),(R (R Z7828 u108 108) u116 116),(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R (R Z1869 u104 104) u108 108) u116 116),Z3563,(R (R Z5185 u84 84) u115 115)⟩,⟨(R u71 Z733 71),(R (R (R u107 Z2239 107) u108 108) u123 123),Z3813,(R Z5466 u91 91)⟩,⟨Z1076,(R u121 Z2541 121),Z4887,Z6034⟩⟩,⟨⟨⟨Z185,Z6887,Z185,Z185⟩,Z1723,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R Z5014 u14 14) u78 78)⟩,⟨Z514,Z1937,Z3618,Z5261⟩,⟨(R Z805 u78 78),Z2295,Z3868,Z5615⟩,⟨(R u88 (R (R Z1229 u84 84) u87 87) 88),Z2668,(R (R Z4925 u14 14) u78 78),(R Z6226 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6394 u116 116),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1461,(R u62 Z2792 62),(R (R (R Z4952 u14 14) u78 78) u91 91)⟩,⟨⟨(R u71 Z319 71),(R Z7156 u116 116),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1764,Z3386,(R (R Z5086 u84 84) u90 90)⟩,⟨Z577,(R u57 Z2089 57),Z3696,(R (R Z5325 u90 90) u91 91)⟩,⟨Z878,(R u126 Z2386 126),(R (R (R Z4736 u14 14) u78 78) u91 91),Z5732⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6654 u104 104),(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z1547 u78 78) u90 90),(R u121 Z2963 121),(R (R Z4973 u14 14) u78 78)⟩,⟨⟨(R u88 (R u71 Z368 71) 88),(R Z7591 u28 28),(R u88 (R u71 Z368 71) 88),(R u88 (R u71 Z368 71) 88)⟩,Z1832,Z3469,(R Z5146 u84 84)⟩,⟨(R (R Z649 u69 69) u78 78),Z2157,Z3762,(R Z5401 u90 90)⟩,⟨(R (R (R Z964 u84 84) u87 87) u91 91),Z2459,(R Z4793 u90 90),Z5841⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z6846 u28 28) u116 116),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u1 Z1666 1),(R (R Z3097 u28 28) u64 64),(R (R Z4995 u14 14) u78 78)⟩,⟨Z456,Z1893,Z3570,(R Z5198 u90 90)⟩,⟨(R u71 Z742 71),Z2254,Z3833,(R Z5471 u91 91)⟩,⟨(R u88 Z1104 88),Z2576,(R (R (R Z4908 u14 14) u78 78) u84 84),Z6050⟩⟩,⟨⟨⟨(R Z192 u84 84),Z6892,(R Z192 u84 84),(R Z192 u84 84)⟩,Z1735,Z3322,(R (R Z5019 u14 14) u78 78)⟩,⟨(R u107 Z523 107),Z1968,Z3633,Z5266⟩,⟨(R Z810 u78 78),Z2328,Z3876,Z5657⟩,⟨(R u121 Z1279 121),Z2675,(R (R Z4930 u14 14) u78 78),(R Z6310 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6534 u28 28),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1476,(R u57 Z2940 57),(R (R (R Z4956 u14 14) u78 78) u91 91)⟩,⟨⟨Z334,(R Z7217 u28 28),Z334,Z334⟩,(R (R Z1814 u103 103) u115 115),Z3415,(R (R Z5100 u84 84) u91 91)⟩,⟨Z586,(R u121 (R u107 Z2112 107) 121),Z3715,(R Z5353 u90 90)⟩,⟨Z897,Z2401,(R (R Z4744 u14 14) u78 78),(R (R Z5743 u115 115) u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6713,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u127 Z1583 127),(R u62 (R u57 Z2971 57) 62),(R (R Z4979 u14 14) u78 78)⟩,⟨⟨(R u1 Z396 1),(R (R Z7595 u28 28) u116 116),(R u1 Z396 1),(R u1 Z396 1)⟩,Z1836,Z3489,(R (R Z5153 u84 84) u117 117)⟩,⟨(R u7 Z713 7),(R Z2186 u108 108),Z3780,(R Z5444 u91 91)⟩,⟨Z974,(R (R (R Z2501 u104 104) u108 108) u128 128),Z4847,Z5970⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z6865 u108 108),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u65 Z1692 65),(R u62 (R u57 Z3130 57) 62),(R (R Z5000 u14 14) u78 78)⟩,⟨Z481,(R (R (R Z1921 u69 69) u103 103) u117 117),Z3578,(R Z5211 u91 91)⟩,⟨(R u71 Z749 71),Z2258,Z3858,(R (R Z5494 u91 91) u115 115)⟩,⟨Z1119,Z2584,(R (R (R Z4914 u14 14) u78 78) u84 84),Z6078⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z6896 u104 104),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1741,Z3351,(R (R (R Z5037 u14 14) u78 78) u115 115)⟩,⟨Z547,(R (R Z1976 u104 104) u118 118),Z3641,(R Z5273 u117 117)⟩,⟨(R u1 Z823 1),(R Z2344 u125 125),Z3881,Z5665⟩,⟨(R (R Z1311 u28 28) u30 30),Z2682,(R (R Z4935 u14 14) u78 78),(R Z6334 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6366,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1365 u28 28),(R Z2741 u55 55),(R (R (R Z4941 u14 14) u78 78) u90 90)⟩,⟨⟨(R Z272 u14 14),(R Z6993 u28 28),(R Z272 u14 14),(R Z272 u14 14)⟩,Z1754,Z3359,(R (R Z5045 u14 14) u78 78)⟩,⟨Z555,(R u7 Z1992 7),Z3661,Z5301⟩,⟨(R u65 Z853 65),(R u62 Z2356 62),(R (R Z4097 u14 14) u78 78),(R Z5688 u115 115)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z6554 u28 28) u108 108),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1495 u125 125),(R u57 Z2945 57),(R (R (R (R Z4962 u14 14) u78 78) u91 91) u117 117)⟩,⟨⟨(R u7 Z341 7),(R Z7491 u28 28),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1825,Z3425,(R (R Z5122 u84 84) u115 115)⟩,⟨(R Z597 u108 108),(R u121 (R u107 Z2125 107) 121),Z3733,(R Z5371 u90 90)⟩,⟨(R (R Z916 u84 84) u90 90),(R u127 (R u107 Z2433 107) 127),(R Z4758 u84 84),(R Z5775 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6746 u116 116),(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u57 Z3020 57),(R (R Z4985 u14 14) u78 78)⟩,⟨⟨(R u65 Z421 65),(R (R (R Z7764 u28 28) u108 108) u116 116),(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R (R Z1865 u104 104) u108 108) u116 116),Z3519,(R Z5176 u84 84)⟩,⟨(R u7 Z722 7),(R u107 Z2233 107),Z3805,(R Z5457 u91 91)⟩,⟨Z1046,(R u57 Z2509 57),Z4866,(R Z6014 u108 108)⟩⟩,⟨⟨⟨Z164,Z6884,Z164,Z164⟩,(R u65 Z1704 65),(R u126 Z3205 126),(R (R (R Z5008 u14 14) u78 78) u117 117)⟩,⟨(R (R Z491 u78 78) u90 90),Z1928,Z3614,Z5252⟩,⟨Z791,(R Z2264 u43 43),Z3863,Z5596⟩,⟨(R u120 (R u88 Z1223 88) 120),(R (R Z2612 u116 116) u118 118),(R (R (R Z4921 u14 14) u78 78) u90 90),Z6114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z6382 u104 104),(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z1445 u84 84) u91 91),(R u62 Z2781 62),(R (R (R (R Z4947 u14 14) u78 78) u90 90) u115 115)⟩,⟨⟨(R u7 Z309 7),(R Z7097 u28 28),(R u7 Z309 7),(R u7 Z309 7)⟩,Z1760,Z3382,(R Z5062 u84 84)⟩,⟨Z564,(R Z2054 u56 56),Z3690,(R (R Z5320 u90 90) u91 91)⟩,⟨Z873,(R u126 Z2377 126),Z4666,(R Z5700 u115 115)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6622 u116 116),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u126 Z1530 126),(R u121 Z2952 121),(R (R Z4969 u14 14) u78 78)⟩,⟨⟨(R u88 (R u71 Z363 71) 88),(R Z7588 u28 28),(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,Z1829,Z3441,(R Z5136 u84 84)⟩,⟨Z638,Z2141,Z3754,(R (R Z5378 u90 90) u117 117)⟩,⟨Z938,(R u127 Z2443 127),(R Z4787 u90 90),(R Z5824 u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6808 u28 28),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1644,(R Z3092 u64 64),(R (R Z4991 u14 14) u78 78)⟩,⟨⟨(R u65 Z431 65),(R (R (R Z7844 u104 104) u108 108) u116 116),(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R (R Z1870 u104 104) u108 108) u116 116),Z3564,(R (R Z5188 u84 84) u117 117)⟩,⟨(R u71 Z736 71),(R (R (R u107 Z2240 107) u108 108) u123 123),Z3816,(R Z5467 u91 91)⟩,⟨Z1095,(R u121 Z2542 121),(R Z4889 u115 115),Z6038⟩⟩,⟨⟨⟨(R Z188 u84 84),Z6888,(R Z188 u84 84),(R Z188 u84 84)⟩,Z1726,(R u127 (R u119 Z3257 119) 127),(R (R Z5015 u14 14) u78 78)⟩,⟨(R Z515 u43 43),Z1943,Z3619,Z5262⟩,⟨(R Z806 u78 78),Z2300,Z3873,Z5636⟩,⟨(R u57 Z1239 57),Z2669,(R (R Z4926 u14 14) u78 78),Z6238⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6410 u28 28),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1469 u30 30),(R Z2795 u56 56),(R (R (R Z4953 u14 14) u78 78) u91 91)⟩,⟨⟨(R u71 Z320 71),(R Z7158 u104 104),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1765,Z3388,(R (R Z5092 u84 84) u91 91)⟩,⟨Z580,(R u57 Z2100 57),Z3703,(R Z5338 u90 90)⟩,⟨Z879,(R u126 Z2388 126),(R (R Z4739 u14 14) u78 78),(R Z5734 u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z6674 u104 104) u108 108),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1553,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R Z4974 u14 14) u78 78) u115 115)⟩,⟨⟨Z387,(R (R Z7592 u28 28) u104 104),Z387,Z387⟩,Z1833,Z3470,(R Z5150 u84 84)⟩,⟨Z705,Z2159,Z3763,(R Z5406 u90 90)⟩,⟨(R (R (R (R Z968 u84 84) u87 87) u91 91) u115 115),Z2463,(R Z4797 u90 90),(R Z5855 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6849,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u1 Z1668 1),(R (R (R (R Z3118 u108 108) u116 116) u123 123) u128 128),(R (R Z4996 u14 14) u78 78)⟩,⟨Z460,Z1894,Z3572,(R Z5202 u90 90)⟩,⟨(R u71 Z745 71),Z2255,Z3835,(R Z5488 u91 91)⟩,⟨(R u88 Z1105 88),Z2579,(R (R (R Z4909 u14 14) u78 78) u84 84),(R Z6062 u28 28)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z6893,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1736,Z3323,(R (R Z5029 u14 14) u78 78)⟩,⟨(R u107 Z526 107),(R (R Z1971 u104 104) u118 118),Z3635,Z5270⟩,⟨(R u1 Z814 1),Z2334,Z3877,(R Z5658 u115 115)⟩,⟨(R u121 Z1280 121),Z2676,(R (R Z4931 u14 14) u78 78),(R Z6311 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6538 u28 28),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1481,(R u57 Z2941 57),(R (R (R Z4958 u14 14) u78 78) u91 91)⟩,⟨⟨(R u7 Z335 7),(R Z7279 u108 108),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1818,Z3417,(R Z5109 u84 84)⟩,⟨Z589,(R u121 Z2115 121),Z3725,(R Z5356 u90 90)⟩,⟨Z909,(R Z2423 u43 43),(R (R Z4745 u14 14) u78 78),Z5768⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6724,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u127 Z1589 127),(R u62 (R u57 Z2972 57) 62),(R (R Z4980 u14 14) u78 78)⟩,⟨⟨(R u1 Z398 1),(R (R Z7648 u28 28) u108 108),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1837,Z3501,(R Z5155 u84 84)⟩,⟨(R u7 Z714 7),Z2187,Z3782,(R Z5446 u91 91)⟩,⟨Z980,(R (R Z2504 u104 104) u128 128),Z4852,(R Z5990 u28 28)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z6867 u116 116),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u65 Z1698 65),(R u62 (R u57 Z3131 57) 62),(R (R Z5002 u14 14) u78 78)⟩,⟨(R (R Z487 u78 78) u90 90),(R (R Z1922 u69 69) u117 117),Z3589,(R Z5216 u91 91)⟩,⟨(R u71 Z751 71),Z2259,Z3859,Z5540⟩,⟨(R Z1127 u118 118),Z2585,(R (R (R Z4915 u14 14) u78 78) u84 84),(R Z6082 u104 104)⟩⟩,⟨⟨⟨Z247,(R Z6897 u108 108),Z247,Z247⟩,Z1743,Z3352,(R (R (R Z5038 u14 14) u78 78) u117 117)⟩,⟨Z548,(R u7 Z1981 7),Z3642,Z5275⟩,⟨(R u65 Z840 65),(R Z2347 u125 125),(R (R Z3974 u14 14) u78 78),Z5666⟩,⟨(R (R Z1314 u28 28) u30 30),Z2686,(R (R (R (R Z4937 u14 14) u78 78) u90 90) u91 91),(R Z6342 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6370,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1439,Z2744,(R (R (R Z4942 u14 14) u78 78) u90 90)⟩,⟨⟨Z292,(R Z6995 u28 28),Z292,Z292⟩,Z1755,Z3373,(R (R (R (R Z5047 u14 14) u78 78) u115 115) u117 117)⟩,⟨Z557,Z2041,Z3665,(R (R Z5303 u115 115) u117 117)⟩,⟨(R u65 Z856 65),(R u62 Z2360 62),(R (R Z4170 u84 84) u115 115),Z5691⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z6562 u28 28) u116 116),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1496 u125 125),(R u57 Z2946 57),(R (R (R Z4964 u14 14) u78 78) u91 91)⟩,⟨⟨(R u7 Z343 7),(R Z7524 u28 28),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1826,Z3427,(R Z5128 u84 84)⟩,⟨(R Z598 u108 108),(R u121 Z2128 121),Z3735,(R Z5375 u90 90)⟩,⟨Z924,(R u107 Z2434 107),(R Z4761 u84 84),Z5777⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6757,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R u57 Z3022 57),(R (R (R Z4986 u14 14) u78 78) u115 115)⟩,⟨⟨(R u65 Z422 65),(R (R Z7823 u104 104) u108 108),(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R Z1866 u104 104) u108 108),Z3527,(R (R Z5178 u84 84) u115 115)⟩,⟨(R u7 Z723 7),(R (R (R u107 Z2236 107) u108 108) u123 123),Z3806,(R Z5458 u91 91)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R u57 Z2512 57),Z4883,(R Z6022 u116 116)⟩⟩,⟨⟨⟨Z165,Z6885,Z165,Z165⟩,Z1712,(R u126 Z3206 126),(R (R Z5010 u14 14) u78 78)⟩,⟨(R (R Z492 u78 78) u90 90),Z1931,Z3615,Z5256⟩,⟨Z802,(R Z2266 u43 43),Z3864,(R Z5604 u117 117)⟩,⟨(R u120 (R u88 Z1224 88) 120),Z2623,(R (R Z4923 u14 14) u78 78),(R Z6130 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z6386 u108 108),(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z1446 u84 84) u90 90),(R u62 Z2789 62),(R (R (R (R Z4948 u14 14) u78 78) u90 90) u117 117)⟩,⟨⟨(R u7 Z315 7),(R Z7131 u28 28),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1762,Z3384,(R Z5071 u84 84)⟩,⟨Z573,(R Z2055 u56 56),Z3691,(R (R Z5321 u90 90) u91 91)⟩,⟨Z875,(R u126 Z2380 126),(R (R (R Z4733 u14 14) u78 78) u84 84),(R Z5703 u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6634 u104 104),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u126 Z1535 126),(R u121 Z2953 121),(R (R Z4971 u14 14) u78 78)⟩,⟨⟨(R u71 Z365 71),(R Z7589 u28 28),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1830,Z3443,(R (R Z5143 u84 84) u115 115)⟩,⟨(R (R Z646 u69 69) u78 78),Z2143,Z3756,(R Z5380 u90 90)⟩,⟨Z940,(R u127 (R u107 Z2446 107) 127),(R Z4789 u90 90),(R (R Z5828 u115 115) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6811,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u88 Z1649 88),(R (R Z3093 u28 28) u64 64),(R (R Z4992 u14 14) u78 78)⟩,⟨Z440,Z1871,Z3566,(R (R Z5193 u90 90) u91 91)⟩,⟨(R u71 Z739 71),(R (R u107 Z2241 107) u123 123),Z3823,(R (R Z5468 u91 91) u115 115)⟩,⟨(R (R Z1102 u24 24) u30 30),(R (R Z2556 u115 115) u117 117),(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90),Z6042⟩⟩,⟨⟨⟨Z189,Z6889,Z189,Z189⟩,Z1729,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R (R Z5016 u14 14) u78 78) u115 115)⟩,⟨(R Z518 u43 43),Z1945,Z3620,(R Z5263 u115 115)⟩,⟨(R Z807 u78 78),Z2310,Z3874,(R Z5638 u115 115)⟩,⟨(R u57 Z1242 57),Z2670,(R (R Z4927 u14 14) u78 78),(R Z6254 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6411 u28 28),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1470 u30 30),(R u57 Z2938 57),(R (R (R Z4954 u14 14) u78 78) u91 91)⟩,⟨⟨(R u71 Z327 71),(R Z7159 u108 108),(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1787 u43 43),Z3412,(R (R Z5095 u84 84) u91 91)⟩,⟨Z583,(R u57 Z2102 57),Z3708,(R Z5350 u90 90)⟩,⟨Z882,(R u126 Z2391 126),(R (R Z4740 u14 14) u78 78),Z5736⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z6682 u104 104) u116 116),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1554,(R u62 (R u57 Z2966 57) 62),(R (R (R Z4975 u14 14) u78 78) u117 117)⟩,⟨⟨(R u1 Z389 1),(R (R Z7593 u28 28) u108 108),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1834,Z3471,(R Z5151 u84 84)⟩,⟨(R u7 Z707 7),(R Z2183 u108 108),Z3776,(R Z5429 u91 91)⟩,⟨(R (R (R Z969 u87 87) u91 91) u115 115),Z2472,Z4839,(R Z5858 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z6856,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u1 Z1672 1),(R (R (R Z3120 u108 108) u123 123) u128 128),(R (R (R Z4997 u14 14) u78 78) u115 115)⟩,⟨(R Z462 u14 14),(R (R Z1919 u69 69) u103 103),Z3574,(R (R Z5204 u90 90) u117 117)⟩,⟨(R u71 Z746 71),Z2256,Z3837,(R (R Z5489 u91 91) u115 115)⟩,⟨(R u88 Z1114 88),Z2581,(R (R (R Z4910 u14 14) u78 78) u84 84),Z6066⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z6894,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1738,Z3326,(R (R Z5034 u14 14) u78 78)⟩,⟨(R Z540 u91 91),(R (R Z1973 u104 104) u118 118),Z3637,Z5271⟩,⟨(R u1 Z817 1),Z2336,Z3878,(R Z5659 u117 117)⟩,⟨Z1296,Z2680,(R (R (R Z4932 u14 14) u78 78) u115 115),Z6318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6542 u28 28),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1485,(R u57 Z2942 57),(R (R (R Z4959 u14 14) u78 78) u91 91)⟩,⟨⟨(R u7 Z336 7),(R Z7322 u28 28),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1819,Z3420,(R (R Z5110 u84 84) u115 115)⟩,⟨(R Z594 u108 108),(R u121 Z2117 121),Z3727,(R Z5361 u90 90)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z2426 u43 43) u63 63),(R (R (R Z4746 u14 14) u78 78) u115 115),(R Z5769 u115 115)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6741,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u127 Z1595 127),(R u126 (R u121 Z2992 121) 126),(R (R Z4981 u14 14) u78 78)⟩,⟨⟨(R u1 Z405 1),(R Z7742 u28 28),(R u1 Z405 1),(R u1 Z405 1)⟩,Z1838,Z3503,(R Z5170 u84 84)⟩,⟨(R u7 Z716 7),(R Z2188 u108 108),Z3789,(R Z5447 u91 91)⟩,⟨Z986,(R (R (R Z2505 u104 104) u108 108) u128 128),Z4861,Z5998⟩⟩,⟨⟨⟨Z141,(R (R Z6874 u104 104) u108 108),Z141,Z141⟩,(R u65 Z1700 65),(R u62 Z3181 62),(R (R Z5004 u14 14) u78 78)⟩,⟨(R Z488 u78 78),(R (R (R Z1923 u69 69) u103 103) u117 117),Z3591,Z5247⟩,⟨Z758,Z2260,Z3860,(R Z5572 u115 115)⟩,⟨(R u7 Z1141 7),(R (R Z2607 u116 116) u118 118),(R (R (R (R Z4916 u14 14) u78 78) u84 84) u115 115),Z6090⟩⟩,⟨⟨⟨(R Z268 u14 14),Z6898,(R Z268 u14 14),(R Z268 u14 14)⟩,Z1749,Z3353,(R (R Z5040 u14 14) u78 78)⟩,⟨Z550,(R u7 Z1984 7),Z3645,(R Z5294 u117 117)⟩,⟨(R u65 Z843 65),Z2348,(R (R Z4074 u14 14) u78 78),(R Z5667 u115 115)⟩,⟨Z1358,Z2726,(R (R (R Z4938 u14 14) u78 78) u90 90),Z6350⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15144 ok15144)
