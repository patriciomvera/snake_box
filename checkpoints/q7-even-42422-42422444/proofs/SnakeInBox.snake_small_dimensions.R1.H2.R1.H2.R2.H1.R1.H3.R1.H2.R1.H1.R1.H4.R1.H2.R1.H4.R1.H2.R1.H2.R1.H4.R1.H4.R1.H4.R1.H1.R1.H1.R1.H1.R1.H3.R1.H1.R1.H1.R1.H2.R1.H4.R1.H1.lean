import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s33251 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 126450682724363) (lf 548883) (lf 548883)) (node (lf 11611234467) (lf 9371765739143089799212) (lf 11611234467) (lf 11611234467)) (node (lf 62128917192777) (lf 1144037459110920250) (lf 62128917192777) (lf 62128917192777)) (node (lf 202317723467824) (lf 118758665027626) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1187979) (lf 819740897712603164) (lf 1187979) (lf 1187979)) (node (lf 3691421747) (lf 4832313396) (lf 3691421747) (lf 3691421747)) (node (lf 53332287332425) (lf 131948912214088) (lf 53332287332425) (lf 53332287332425)) (node (lf 1720444884563640382) (lf 6125012668180596998164) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 2214780949) (lf 981870486714122268) (lf 2214780949) (lf 2214780949)) (node (lf 140200686117039) (lf 1080987063388209204) (lf 140200686117039) (lf 140200686117039)) (node (lf 140202699612319) (lf 1144050653250650196) (lf 140202699612319) (lf 140202699612319)) (node (lf 3350935) (lf 6272640672762163413028) (lf 3350935) (lf 3350935))) (node (node (lf 123708011454623) (lf 119852807700520) (lf 123708011454623) (lf 123708011454623)) (node (lf 963883583311200390) (lf 8412697182392592056374) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040911047) (lf 107761535320076) (lf 16040911047) (lf 16040911047)) (lf 3539321))) (node (node (node (lf 7158066364012550996100) (lf 9060286522) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130303739076749) (lf 8412580083304722071596) (lf 130303739076749) (lf 130303739076749)) (node (lf 981902380672499858) (lf 1116998268757803072) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2007219) (lf 12751339582) (lf 2007219) (lf 2007219))) (node (node (lf 2214731789) (lf 7527046286976412385308) (lf 2214731789) (lf 2214731789)) (node (lf 105015777091763) (lf 1008911876090232884) (lf 105015777091763) (lf 105015777091763)) (node (lf 16644833497) (lf 1117018059967332424) (lf 16644833497) (lf 16644833497)) (node (lf 3350935) (lf 101165002522644) (lf 3350935) (lf 3350935))) (node (node (lf 981871590588432522) (lf 8486466129995403804700) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115288670369) (lf 100061195747382) (lf 106115288670369) (lf 106115288670369)) (node (lf 1585320401457250336) (lf 8855473103149164445786) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3375445) (lf 882796791798988838) (lf 3375445) (lf 3375445))) (node (node (lf 6644097059) (lf 136347495497768) (lf 6644097059) (lf 6644097059)) (node (lf 13893214411) (lf 981890277923356730) (lf 13893214411) (lf 13893214411)) (node (lf 16644964580) (lf 9932767252) (lf 16644964580) (lf 16644964580)) (lf 131950455947275))) (node (node (node (lf 581639) (lf 112159514787912) (lf 581639) (lf 581639)) (node (lf 12819243183) (lf 981879282807242796) (lf 12819243183) (lf 12819243183)) (node (lf 122610110882003) (lf 1116998268757901376) (lf 122610110882003) (lf 122610110882003)) (node (lf 8523800663) (lf 14898937936) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013707411) (lf 1035913683047710748) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 112155823800372) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 999920078253867210) (lf 8412724216084984234060) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3211543) (lf 6272631657866327261206) (lf 3211543) (lf 3211543))) (node (node (lf 990879889489084564) (lf 963864884028997672) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14161600707) (lf 8855301946572114755638) (lf 14161600707) (lf 14161600707)) (node (lf 15369789603) (lf 9372063008604333998182) (lf 15369789603) (lf 15369789603)) (node (lf 3408225) (lf 7969885249331675054128) (lf 3408225) (lf 3408225))) (node (node (lf 88253503491431971867082756) (lf 1117010363385823272) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1495239061920055308) (lf 139646433034298) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1941677) (lf 12349292570) (lf 1941677) (lf 1941677)) (lf 123154362794024))) (node (node (node (lf 81000833945388945089052676) (lf 1117010364392734806) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 91882494582086001678942224) (lf 9150611975841031946284) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8191327264458147414166) (lf 8855464081656258527296) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2039929) (lf 828750301761896460) (lf 2039929) (lf 2039929))) (node (node (lf 10000416900) (lf 963856087936090140) (lf 10000416900) (lf 10000416900)) (node (lf 483357) (lf 139646433132596) (lf 483357) (lf 483357)) (node (lf 69825498701903) (lf 1144031961552699476) (lf 69825498701903) (lf 69825498701903)) (node (lf 3309867) (lf 828750302701420570) (lf 3309867) (lf 3309867))) (node (node (lf 14966595743) (lf 125351036878888) (lf 14966595743) (lf 14966595743)) (node (lf 125907840311429) (lf 9371864823832450269238) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676933) (lf 134702523777060) (lf 15906676933) (lf 15906676933)) (node (lf 3375473) (lf 882809985938522174) (lf 3375473) (lf 3375473))) (node (node (lf 88859811084653856798556166) (lf 981879282806980652) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6376005711) (lf 1008923970718318650) (lf 6376005711) (lf 6376005711)) (node (lf 140203907735783) (lf 12349374500) (lf 140203907735783) (lf 140203907735783)) (lf 105557411659783)))) (node (node (node (node (lf 1204357) (lf 136348770959412) (lf 1204357) (lf 1204357)) (node (lf 26941055131685) (lf 94563637608492) (lf 26941055131685) (lf 26941055131685)) (node (lf 101553901283135817486237712) (lf 1144040757645852730) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175177905) (lf 11811815472) (lf 16175177905) (lf 16175177905))) (node (node (lf 1695889) (lf 918820090991149084) (lf 1695889) (lf 1695889)) (node (lf 12282388627) (lf 119852807700532) (lf 12282388627) (lf 12282388627)) (node (lf 5973385289) (lf 1008923970718318664) (lf 5973385289) (lf 5973385289)) (node (lf 140204310388927) (lf 828750302298767380) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1261056276323024916) (lf 1116978477548503068) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 864796144030826654) (lf 1080989262411497524) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 8265145767599913156766) (lf 8412724221582542372950) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3227975) (lf 7969759141945038684196) (lf 3227975) (lf 3227975))) (node (node (lf 123708011454609) (lf 131948912001064) (lf 123708011454609) (lf 123708011454609)) (node (lf 8486466157489704943750) (lf 9150593966940080570422) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15503777959) (lf 118756651761676) (lf 15503777959) (lf 15503777959)) (lf 3359103))) (node (node (node (lf 2483200005) (lf 9328820282) (lf 2483200005) (lf 2483200005)) (node (lf 1062944631225090188) (lf 963864884029227052) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1531272257522515988) (lf 8043699256020504772672) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1859795) (lf 13153992772) (lf 1859795) (lf 1859795))) (node (node (lf 5436088337) (lf 8412490002516081475612) (lf 5436088337) (lf 5436088337)) (node (lf 105015777091735) (lf 1116998268757737524) (lf 105015777091735) (lf 105015777091735)) (node (lf 1558297154224275482) (lf 1144046255204073544) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3547567) (lf 7305793440084505690132) (lf 3547567) (lf 3547567))) (node (node (lf 15944730714125) (lf 8486511165991677591580) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115221553312) (lf 1026920777309962294) (lf 106115221553312) (lf 106115221553312)) (node (lf 123710025179297) (lf 8486529217773582450784) (lf 123710025179297) (lf 123710025179297)) (node (lf 3490133) (lf 828759099868315690) (lf 3490133) (lf 3490133))) (node (node (lf 15235063971) (lf 1035940071326973992) (lf 15235063971) (lf 15235063971)) (node (lf 14698537163) (lf 1080969471201902650) (lf 14698537163) (lf 14698537163)) (node (lf 16040878283) (lf 87970996813846) (lf 16040878283) (lf 16040878283)) (lf 85765799510027))) (node (node (node (lf 1138699) (lf 125353386082376) (lf 1138699) (lf 1138699)) (node (lf 16040452267) (lf 1116987273641623596) (lf 16040452267) (lf 16040452267)) (node (lf 135804653084887) (lf 8412679173491640680512) (lf 135804653084887) (lf 135804653084887)) (node (lf 7986667575) (lf 828743704692031500) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161207443) (lf 819740897981153308) (lf 14161207443) (lf 14161207443)) (node (lf 136902151184567) (lf 1026932871938015284) (lf 136902151184567) (lf 136902151184567)) (node (lf 999919527894007962) (lf 8486529206778466173004) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3408153) (lf 7305658333195195957270) (lf 3408153) (lf 3408153))) (node (node (lf 2214846487) (lf 1080958476085461032) (lf 2214846487) (lf 2214846487)) (node (lf 8338874188302428700867) (lf 100061195862070) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859779) (lf 16442982432) (lf 1859779) (lf 1859779)) (node (lf 3375461) (lf 999903583229689918) (lf 3375461) (lf 3375461))) (node (node (lf 94569074278532) (lf 1117015860944044072) (lf 94569074278532) (lf 94569074278532)) (node (lf 121509793849485) (lf 1008918473160097850) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906676941) (lf 90170691190816) (lf 15906676941) (lf 15906676941)) (lf 94561490010123))) (node (node (node (lf 112710479126669) (lf 1035951068658057312) (lf 112710479126669) (lf 112710479126669)) (node (lf 132504104607919) (lf 100060390408244) (lf 132504104607919) (lf 132504104607919)) (node (lf 9076798001593970114710) (lf 112155823800392) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 25233924184) (lf 828755799320117260) (lf 25233924184) (lf 25233924184))) (node (node (lf 3691175955) (lf 1035913683047759900) (lf 3691175955) (lf 3691175955)) (node (lf 434221) (lf 1035945568885194804) (lf 434221) (lf 434221)) (node (lf 123710025195735) (lf 1117012562409111636) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211569) (lf 792718202181648410) (lf 3211569) (lf 3211569))) (node (node (lf 12819095703) (lf 139646432870440) (lf 12819095703) (lf 12819095703)) (node (lf 125357547602052) (lf 1026920777310175286) (lf 125357547602052) (lf 125357547602052)) (node (lf 1892455) (lf 16443179088) (lf 1892455) (lf 1892455)) (node (lf 3482023) (lf 972885277557784644) (lf 3482023) (lf 3482023))) (node (node (lf 127005875364007) (lf 1080958476085526572) (lf 127005875364007) (lf 127005875364007)) (node (lf 7449862223) (lf 1117010363385823290) (lf 7449862223) (lf 7449862223)) (node (lf 16040911055) (lf 11006509092) (lf 16040911055) (lf 16040911055)) (lf 9328721972)))) (node (node (node (node (lf 1335431) (lf 100064886734902) (lf 1335431) (lf 1335431)) (node (lf 3020201997) (lf 1035922479140782124) (lf 3020201997) (lf 3020201997)) (node (lf 6107603027) (lf 918839882200711232) (lf 6107603027) (lf 6107603027)) (node (lf 974899) (lf 13289062470) (lf 974899) (lf 974899))) (node (node (lf 1302663) (lf 1026906483658653724) (lf 1302663) (lf 1302663)) (node (lf 1387137825643986964) (lf 131948912001076) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 8120967257) (lf 1008926169741606984) (lf 8120967257) (lf 8120967257)) (node (lf 140204243271870) (lf 828752501322055700) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1269787) (lf 9150503880653881835548) (lf 1269787) (lf 1269787)) (node (lf 1144019320927797406) (lf 1117019159478976564) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 9371950412022486253726) (lf 9371972927815693402198) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3490121) (lf 882806693040783396) (lf 3490121) (lf 3490121))) (node (node (lf 8265006124671624773776) (lf 1008911876090232872) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 48933703852101) (lf 9371981917422762115126) (lf 48933703852101) (lf 48933703852101)) (node (lf 16711999717) (lf 90169885884436) (lf 16711999717) (lf 16711999717)) (lf 3473791))) (node (node (node (lf 11074117765) (lf 125351036928011) (lf 11074117765) (lf 11074117765)) (node (lf 7449485359) (lf 918828887621337132) (lf 7449485359) (lf 7449485359)) (node (lf 52232775721031) (lf 9150503900445091135552) (lf 52232775721031) (lf 52232775721031)) (node (lf 2040053) (lf 111063962566726) (lf 2040053) (lf 2040053))) (node (node (lf 11879587985) (lf 864776894657495068) (lf 11879587985) (lf 11879587985)) (node (lf 105015642841255) (lf 117653516124212) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610379350219) (lf 1080976068271833164) (lf 122610379350219) (lf 122610379350219)) (node (lf 3244301) (lf 8191237155624174780436) (lf 3244301) (lf 3244301))) (node (node (lf 88521223397517) (lf 8855473069064303984668) (lf 88521223397517) (lf 88521223397517)) (node (lf 5033746499) (lf 864791188845625398) (lf 5033746499) (lf 5033746499)) (node (lf 123709958095008) (lf 9150621011627589025888) (lf 123709958095008) (lf 123709958095008)) (node (lf 3424599) (lf 101166881570864) (lf 3424599) (lf 3424599))) (node (node (lf 12013887651) (lf 117653516222504) (lf 12013887651) (lf 12013887651)) (node (lf 44535388921925) (lf 5637734458) (lf 44535388921925) (lf 44535388921925)) (node (lf 130857723248842) (lf 12349259798) (lf 130857723248842) (lf 130857723248842)) (lf 981870486713761803))) (node (node (node (lf 614411) (lf 123151745449991) (lf 614411) (lf 614411)) (node (lf 8781505959783715651750) (lf 8265123224305089069100) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 135804250415255) (lf 8412697187890150195264) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712130743) (lf 7969660049559096819724) (lf 16712130743) (lf 16712130743))) (node (node (lf 1220629) (lf 8264961085922410414108) (lf 1220629) (lf 1220629)) (node (lf 136352328261814) (lf 1144026463994478644) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305037) (lf 8855473095452583051340) (lf 15101305037) (lf 15101305037)) (node (lf 3195173) (lf 999900282413105174) (lf 3195173) (lf 3195173))) (node (node (lf 4228112411) (lf 3892740136) (lf 4228112411) (lf 4228112411)) (node (lf 55530505183301) (lf 1116992771199664182) (lf 55530505183301) (lf 55530505183301)) (node (lf 195719848542276) (lf 16443228222) (lf 195719848542276) (lf 195719848542276)) (node (lf 3506533) (lf 999906881764573252) (lf 3506533) (lf 3506533))) (node (node (lf 1026915284114751620) (lf 1144050653250650152) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 990904631520952460) (lf 117653516222522) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 69826572574823) (lf 104464342564896) (lf 69826572574823) (lf 69826572574823)) (lf 864785695783780396))) (node (node (node (lf 112711552835717) (lf 1035953267681312868) (lf 112711552835717) (lf 112711552835717)) (node (lf 132504104607889) (lf 981884780365135924) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526426882133) (lf 1035940071326974024) (lf 66526426882133) (lf 66526426882133)) (node (lf 1121531563521802424) (lf 882806691430170636) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 118208171532435) (lf 864776895194464284) (lf 118208171532435) (lf 118208171532435)) (node (lf 35738356244535) (lf 1008926169741606964) (lf 35738356244535) (lf 35738356244535)) (node (lf 140202833862871) (lf 1117015860944044116) (lf 140202833862871) (lf 140202833862871)) (node (lf 3473717) (lf 828759099197227040) (lf 3473717) (lf 3473717))) (node (node (lf 1318945) (lf 100061195714600) (lf 1318945) (lf 1318945)) (node (lf 56629748359235) (lf 1144014369366638646) (lf 56629748359235) (lf 56629748359235)) (node (lf 13208400242012121219142) (lf 1103500669115629636) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3506547) (lf 972886377069412422) (lf 3506547) (lf 3506547))) (node (node (lf 1035927981531652230) (lf 7084369473998944649260) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14966972615) (lf 1035947767908483130) (lf 14966972615) (lf 14966972615)) (node (lf 140203773452495) (lf 107763280150566) (lf 140203773452495) (lf 140203773452495)) (lf 117657073008692)))) (node (node (node (node (lf 1597579) (lf 1026920779659116598) (lf 1597579) (lf 1597579)) (node (lf 95119232770189) (lf 864785691287486508) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430134467) (lf 1008911876090298432) (lf 14430134467) (lf 14430134467)) (node (lf 1666396739890462770) (lf 14899675230) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1695903) (lf 6715389547731715719196) (lf 1695903) (lf 1695903)) (node (lf 65424633159703) (lf 918839882200645684) (lf 65424633159703) (lf 65424633159703)) (node (lf 15034163414) (lf 1026943867054456904) (lf 15034163414) (lf 15034163414)) (node (lf 3195139) (lf 7969732111551181389844) (lf 3195139) (lf 3195139))) (node (node (lf 711654513434574986) (lf 1035913683047972892) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 4362477601) (lf 1144050653250650164) (lf 4362477601) (lf 4362477601)) (node (lf 53332689952801) (lf 8486511200076538052698) (lf 53332689952801) (lf 53332689952801)) (node (lf 3490125) (lf 7969885242734605287460) (lf 3490125) (lf 3490125))) (node (node (lf 2617548835) (lf 112155286896680) (lf 2617548835) (lf 2617548835)) (node (lf 1663051) (lf 105557948629050) (lf 1663051) (lf 1663051)) (node (lf 136355549855972) (lf 104463537258516) (lf 136355549855972) (lf 136355549855972)) (lf 112159246352395))) (node (node (node (lf 13221798021) (lf 136347495383051) (lf 13221798021) (lf 13221798021)) (node (lf 7449468967) (lf 8855355984270085161004) (lf 7449468967) (lf 7449468967)) (node (lf 52232641372183) (lf 1008911876090396736) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147495) (lf 130855172161606) (lf 8121147495) (lf 8121147495))) (node (node (lf 3422740499) (lf 963856087936040988) (lf 3422740499) (lf 3422740499)) (node (lf 135802505322647) (lf 126450682888244) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245066955) (lf 8855401037858544992332) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244303) (lf 999880487445594132) (lf 3244303) (lf 3244303))) (node (node (lf 121506840682645) (lf 864785690750451752) (lf 121506840682645) (lf 121506840682645)) (node (lf 13624713411) (lf 8043645207327418089526) (lf 13624713411) (lf 13624713411)) (node (lf 6913040483) (lf 9372063005305799114848) (lf 6913040483) (lf 6913040483)) (node (lf 3440987) (lf 7305766433879904206896) (lf 3440987) (lf 3440987))) (node (node (lf 29140078370853) (lf 136347495596072) (lf 29140078370853) (lf 29140078370853)) (node (lf 1495239061920104516) (lf 125351037042746) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 130857051963562) (lf 10066984982) (lf 130857051963562) (lf 130857051963562)) (lf 3892641799))) (node (node (node (lf 1663115) (lf 131950455947348) (lf 1663115) (lf 1663115)) (node (lf 62126769446957) (lf 8412724198492798189612) (lf 62126769446957) (lf 62126769446957)) (node (lf 135804653068487) (lf 8412724209487914467392) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577781975) (lf 675616915288408076) (lf 16577781975) (lf 16577781975))) (node (node (lf 46732801187861) (lf 864776894657544220) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638576050203) (lf 125351037141044) (lf 34638576050203) (lf 34638576050203)) (node (lf 1826911) (lf 1008923970718318676) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 7969885235038023893014) (lf 3309863) (lf 3309863))) (node (node (lf 6375858207) (lf 5637570600) (lf 6375858207) (lf 6375858207)) (node (lf 55531042086981) (lf 8265060179407863906358) (lf 55531042086981) (lf 55531042086981)) (node (lf 195719848296484) (lf 2007120) (lf 195719848296484) (lf 195719848296484)) (node (lf 3424615) (lf 118759604551760) (lf 3424615) (lf 3424615))) (node (node (lf 56627600613411) (lf 94562832252972) (lf 56627600613411) (lf 56627600613411)) (node (lf 1062970472097415308) (lf 131948912214074) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175194343) (lf 10738073632) (lf 16175194343) (lf 16175194343)) (lf 100059182432267))) (node (node (node (lf 7527046280383705464964) (lf 1117024658043895920) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8855301943827497320592) (lf 1080963973643681844) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6510288983) (lf 117653516222536) (lf 6510288983) (lf 6510288983)) (node (lf 16376496348) (lf 882782498147827724) (lf 16376496348) (lf 16376496348))) (node (node (lf 963857191810515078) (lf 8855301932278463594524) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 96114251527134608588390430) (lf 1117012562409111604) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 122610245099727) (lf 1117018059967332436) (lf 122610245099727) (lf 122610245099727)) (node (lf 3408183) (lf 7969876233336327274528) (lf 3408183) (lf 3408183))) (node (node (lf 6510092321) (lf 4832313384) (lf 6510092321) (lf 6510092321)) (node (lf 98531217821735768159698950) (lf 8855401025763917086774) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911075) (lf 90169349013516) (lf 16040911075) (lf 16040911075)) (lf 3424633)) (node (node (lf 162730472685604) (lf 8264961094718503436332) (lf 162730472685604) (lf 162730472685604)) (node (lf 62127843434569) (lf 1026943867054456890) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856716849) (lf 96768432144426) (lf 62129856716849) (lf 62129856716849)) (lf 123151745187851))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 131948911951883) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745452195) (lf 864785690750566444) (lf 11745452195) (lf 11745452195)) (node (lf 53331750363153) (lf 1117018059967332410) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175194349) (lf 12349472816) (lf 16175194349) (lf 16175194349))) (node (node (lf 1187975) (lf 85765799608348) (lf 1187975) (lf 1187975)) (node (lf 3959857203) (lf 112155286782004) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769429) (lf 136347495596104) (lf 66526963769429) (lf 66526963769429)) (node (lf 1720444884563509310) (lf 828747003763834900) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 5972877333) (lf 1008892084880998428) (lf 5972877333) (lf 5972877333)) (node (lf 140200686117023) (lf 1117015860944044084) (lf 140200686117023) (lf 140200686117023)) (node (lf 140202699579599) (lf 8412697199984778100822) (lf 140202699579599) (lf 140202699579599)) (node (lf 3547567) (lf 7969741127546529169444) (lf 3547567) (lf 3547567))) (node (node (lf 106113677893777) (lf 123151745237032) (lf 106113677893777) (lf 106113677893777)) (node (lf 1035941177349128326) (lf 8855419040162426601526) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040911015) (lf 108861046964236) (lf 16040911015) (lf 16040911015)) (lf 3187075))) (node (node (node (lf 1409392645) (lf 9328721978) (lf 1409392645) (lf 1409392645)) (node (lf 792728653582860428) (lf 9371810775139363586092) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 46734814781461) (lf 1144019866924679232) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023651) (lf 118760007204926) (lf 2023651) (lf 2023651))) (node (node (lf 3288473613) (lf 774704903452196892) (lf 3288473613) (lf 3288473613)) (node (lf 101717107957927) (lf 1026926274868150324) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 1080990361923141704) (lf 1794139) (lf 1794139)) (node (lf 3449251) (lf 972878684514615316) (lf 3449251) (lf 3449251))) (node (node (lf 1286173) (lf 8855401011470265925660) (lf 1286173) (lf 1286173)) (node (lf 106115624272048) (lf 963870381587251254) (lf 106115624272048) (lf 106115624272048)) (node (lf 1585320401054597152) (lf 9371981937213971415130) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3391829) (lf 7969876236634862157862) (lf 3391829) (lf 3391829))) (node (node (lf 11208532131) (lf 112155823800360) (lf 11208532131) (lf 11208532131)) (node (lf 13758980291) (lf 1008911876090232890) (lf 13758980291) (lf 13758980291)) (node (lf 16040960203) (lf 118757188632596) (lf 16040960203) (lf 16040960203)) (lf 774704907143184412))) (node (node (node (lf 1237127) (lf 9060384840) (lf 1237127) (lf 1237127)) (node (lf 16040468655) (lf 1008900880974118956) (lf 16040468655) (lf 16040468655)) (node (lf 119311441748167) (lf 1144019866924777536) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523800631) (lf 15972810832) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161191059) (lf 1080949679992504348) (lf 14161191059) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 963882476215304244) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 999920078253867162) (lf 8486511192379956658252) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3227927) (lf 6493992586751244533782) (lf 3227927) (lf 3227927))) (node (node (lf 990879889489084556) (lf 981879282806915112) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15235342531) (lf 9150449851752004452406) (lf 15235342531) (lf 15235342531)) (node (lf 1892579) (lf 16442818572) (lf 1892579) (lf 1892579)) (node (lf 3440993) (lf 999895880608383024) (lf 3440993) (lf 3440993))) (node (node (lf 88255274414891845003001860) (lf 1035947767908483112) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 121509793849541) (lf 112155823800378) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175177957) (lf 108861986488346) (lf 16175177957) (lf 16175177957)) (lf 125353386082344))) (node (node (node (lf 81000834017446539126980612) (lf 1144031962157006934) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91882494649641645491191824) (lf 9371972904725949218860) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 9076798002144061571222) (lf 9371972915721065496640) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 206716307161176) (lf 7969714092754625363980) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 85771907383428) (lf 981870486714007580) (lf 85771907383428) (lf 85771907383428)) (node (lf 532533) (lf 981902372551442484) (lf 532533) (lf 532533)) (node (lf 69825498701855) (lf 1008926169741606996) (lf 69825498701855) (lf 69825498701855)) (node (lf 3391789) (lf 7969714100451206758426) (lf 3391789) (lf 3391789))) (node (node (lf 10671579287) (lf 126450682724392) (lf 10671579287) (lf 10671579287)) (node (lf 125358017388738) (lf 963870381587464246) (lf 125358017388738) (lf 125358017388738)) (node (lf 15906676901) (lf 1103500666968145956) (lf 15906676901) (lf 15906676901)) (node (lf 3408241) (lf 972881979022901310) (lf 3408241) (lf 3408241))) (node (node (lf 88859811120685952352403462) (lf 1008900880973856812) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449747535) (lf 1026938369496236090) (lf 7449747535) (lf 7449747535)) (node (lf 140203907735759) (lf 104464611000356) (lf 140203907735759) (lf 140203907735759)) (lf 105557411659787)))) (node (node (node (node (lf 1335429) (lf 139646432870411) (lf 1335429) (lf 1335429)) (node (lf 26941055131661) (lf 981879282807029804) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553901350691461298487312) (lf 1117024657037197370) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 132507124990128) (lf 118759067680816) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1302667) (lf 85767544438812) (lf 1302667) (lf 1302667)) (node (lf 100067571941522) (lf 123151745237044) (lf 100067571941522) (lf 100067571941522)) (node (lf 8120901717) (lf 1080981565829988424) (lf 8120901717) (lf 8120901717)) (node (lf 140204310257855) (lf 720657309608706068) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 153937533648916) (lf 1144000075715379228) (lf 153937533648916) (lf 153937533648916)) (node (lf 1144019871287656622) (lf 1117018059967332404) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 9371954918371161194654) (lf 8486511197877514797142) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3342663) (lf 828759099465662500) (lf 3342663) (lf 3342663))) (node (node (lf 864779649745649808) (lf 136347495383080) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 44535120453701) (lf 9371954895824997842998) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407143526599) (lf 82473304375316) (lf 131407143526599) (lf 131407143526599)) (lf 3383707))) (node (node (node (lf 4630683653) (lf 119852807700487) (lf 4630683653) (lf 4630683653)) (node (lf 1062946280693858444) (lf 981879282807144492) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1531270608053633044) (lf 8265060184905422045248) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1859763) (lf 118760409858116) (lf 1859763) (lf 1859763))) (node (node (lf 5436219409) (lf 9150359765465805717532) (lf 5436219409) (lf 5436219409)) (node (lf 135802505339063) (lf 1144019866924613684) (lf 135802505339063) (lf 135802505339063)) (node (lf 1558297154224209946) (lf 1144050653250650184) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3383707) (lf 7453367392674450538516) (lf 3383707) (lf 3383707))) (node (node (lf 18143888187405) (lf 8855446047466539712540) (lf 18143888187405) (lf 18143888187405)) (node (lf 1597507) (lf 1035927976698921014) (lf 1597507) (lf 1597507)) (node (lf 123709890961569) (lf 8855464099248444571744) (lf 123709890961569) (lf 123709890961569)) (node (lf 3539285) (lf 7969786166841337839658) (lf 3539285) (lf 3539285))) (node (node (lf 11476983971) (lf 1080976068271767592) (lf 11476983971) (lf 11476983971)) (node (lf 14698504387) (lf 1116998268757737530) (lf 14698504387) (lf 14698504387)) (node (lf 16040878251) (lf 90170020102166) (lf 16040878251) (lf 16040878251)) (lf 85771235573788))) (node (node (node (lf 106507) (lf 126452897726536) (lf 106507) (lf 106507)) (node (lf 12819226791) (lf 8265105209906579554348) (lf 12819226791) (lf 12819226791)) (node (lf 122610110881943) (lf 8855401031261475225664) (lf 122610110881943) (lf 122610110881943)) (node (lf 17114800375) (lf 7231790286609372577804) (lf 17114800375) (lf 17114800375))) (node (node (lf 12013756563) (lf 819740898920677404) (lf 12013756563) (lf 12013756563)) (node (lf 12886417590) (lf 1035940071326974004) (lf 12886417590) (lf 12886417590)) (node (lf 15101305051) (lf 8855464088253328293964) (lf 15101305051) (lf 15101305051)) (node (lf 3473689) (lf 747680006884605974) (lf 3473689) (lf 3473689))) (node (node (lf 4228128799) (lf 1116987273641295912) (lf 4228128799) (lf 4228128799)) (node (lf 1613893) (lf 981884780365283382) (lf 1613893) (lf 1613893)) (node (lf 1859747) (lf 16443015204) (lf 1859747) (lf 1859747)) (node (lf 3391845) (lf 909834889216999492) (lf 3391845) (lf 3391845))) (node (node (lf 125355869642914) (lf 1080989262411497512) (lf 125355869642914) (lf 125355869642914)) (node (lf 121509793800333) (lf 1080976068271767610) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906676909) (lf 91270202834976) (lf 15906676909) (lf 15906676909)) (lf 94567328546860))) (node (node (node (lf 112711552868493) (lf 1080987064931844192) (lf 112711552868493) (lf 112711552868493)) (node (lf 106114751766673) (lf 918834384642424884) (lf 106114751766673) (lf 106114751766673)) (node (lf 1777753) (lf 963882476215304264) (lf 1777753) (lf 1777753)) (node (lf 16712130777) (lf 7969759128750899150860) (lf 16712130777) (lf 16712130777))) (node (node (lf 5838725143) (lf 1080949679992553500) (lf 5838725143) (lf 5838725143)) (node (lf 434205) (lf 1080981565829988404) (lf 434205) (lf 434205)) (node (lf 123710025195727) (lf 1026943867054456916) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244337) (lf 882806692369694746) (lf 3244337) (lf 3244337))) (node (node (lf 14966579351) (lf 100059450884136) (lf 14966579351) (lf 14966579351)) (node (lf 1026932878448541828) (lf 1035927976699134006) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 56631493189671) (lf 134704671424600) (lf 56631493189671) (lf 56631493189671)) (node (lf 3506545) (lf 999906875724660804) (lf 3506545) (lf 3506545))) (node (node (lf 819750800901554310) (lf 1116987273641361452) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13893198023) (lf 1144031961552699450) (lf 13893198023) (lf 13893198023)) (node (lf 16040911023) (lf 118758262374436) (lf 16040911023) (lf 16040911023)) (lf 112155286732811)))) (node (node (node (node (lf 1597575) (lf 100064618414134) (lf 1597575) (lf 1597575)) (node (lf 11068262641749675245580) (lf 1080958476085575724) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5704933443) (lf 105558754000960) (lf 5704933443) (lf 5704933443)) (node (lf 811091) (lf 13557497930) (lf 811091) (lf 811091))) (node (node (lf 1433735) (lf 1116978477548240924) (lf 1433735) (lf 1433735)) (node (lf 1499191) (lf 136347495383092) (lf 1499191) (lf 1499191)) (node (lf 8120901705) (lf 1035947767908483144) (lf 8120901705) (lf 8120901705)) (node (lf 140204243140798) (lf 7231862348601457147924) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 50031738724379) (lf 963856087936303132) (lf 50031738724379) (lf 50031738724379)) (node (lf 1581121) (lf 1144040757645852724) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 8855473100950141190230) (lf 1843297) (lf 1843297)) (node (lf 3195211) (lf 101166076264484) (lf 3195211) (lf 3195211))) (node (node (lf 1008911880453079184) (lf 1026926274868150312) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12101460473106039095364) (lf 9150666024534118629430) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16712081639) (lf 91269397528596) (lf 16712081639) (lf 16712081639)) (lf 3506559))) (node (node (node (lf 13221601413) (lf 126450682773515) (lf 13221601413) (lf 13221601413)) (node (lf 3154468903) (lf 8043699245025388494892) (lf 3154468903) (lf 3154468903)) (node (lf 52232775720983) (lf 9371864829330008408128) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007269) (lf 13288210502) (lf 2007269) (lf 2007269))) (node (node (lf 96767761850508) (lf 85766739230748) (lf 96767761850508) (lf 96767761850508)) (node (lf 105015642841239) (lf 119852807815220) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610379350171) (lf 1117004865827668044) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326221) (lf 7969885233938512265236) (lf 3326221) (lf 3326221))) (node (node (lf 121506840682651) (lf 94561490010152) (lf 121506840682651) (lf 121506840682651)) (node (lf 5570617411) (lf 7527136373262611120182) (lf 5570617411) (lf 5570617411)) (node (lf 123709958062240) (lf 9371981940512506298464) (lf 123709958062240) (lf 123709958062240)) (node (lf 3490135) (lf 972878686393663536) (lf 3490135) (lf 3490135))) (node (node (lf 15235113123) (lf 119852807913512) (lf 15235113123) (lf 15235113123)) (node (lf 44535388921869) (lf 117653516124218) (lf 44535388921869) (lf 44535388921869)) (node (lf 130857723248810) (lf 104463671476246) (lf 130857723248810) (lf 130857723248810)) (lf 9060122664))) (node (node (node (lf 1155211) (lf 123154362794068) (lf 1155211) (lf 1155211)) (node (lf 1450033) (lf 8412697176895033917484) (lf 1450033) (lf 1450033)) (node (lf 122609976631495) (lf 8855419045659984740416) (lf 122609976631495) (lf 122609976631495)) (node (lf 17114783975) (lf 6124994649384040972300) (lf 17114783975) (lf 17114783975))) (node (node (lf 3557007381) (lf 8855256896282189807644) (lf 3557007381) (lf 3557007381)) (node (lf 16644571321) (lf 117653516222516) (lf 16644571321) (lf 16644571321)) (node (lf 15101304989) (lf 9150666036628746534988) (lf 15101304989) (lf 15101304989)) (node (lf 3211559) (lf 7453367393773962166294) (lf 3211559) (lf 3211559))) (node (node (lf 6375596059) (lf 105557411659816) (lf 6375596059) (lf 6375596059)) (node (lf 42336097181701) (lf 1144014369366540342) (lf 42336097181701) (lf 42336097181701)) (node (lf 195719848542244) (lf 16443277380) (lf 195719848542244) (lf 195719848542244)) (node (lf 3539301) (lf 972886383511928902) (lf 3539301) (lf 3539301))) (node (node (lf 125355869642884) (lf 819749693805723692) (lf 125355869642884) (lf 125355869642884)) (node (lf 1062962225558880396) (lf 119852807913530) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 69826572574799) (lf 107762877497376) (lf 69826572574799) (lf 69826572574799)) (lf 1026915279751708683))) (node (node (node (lf 112711552966797) (lf 1117018060974129252) (lf 112711552966797) (lf 112711552966797)) (node (lf 864788446912544912) (lf 1008906378532012084) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5973401685) (lf 1080976068271767624) (lf 5973401685) (lf 5973401685)) (node (lf 2007277) (lf 909828289194442764) (lf 2007277) (lf 2007277))) (node (node (lf 118209782145171) (lf 7527136358968959959068) (lf 118209782145171) (lf 118209782145171)) (node (lf 69823350956091) (lf 1026940568519524404) (lf 69823350956091) (lf 69823350956091)) (node (lf 123710025162911) (lf 1144037459110920276) (lf 123710025162911) (lf 123710025162911)) (node (lf 3506485) (lf 855785095008075808) (lf 3506485) (lf 3506485))) (node (node (lf 4362346525) (lf 1026920777309929512) (lf 4362346525) (lf 4362346525)) (node (lf 56630687899719) (lf 8043744286519220420662) (lf 56630687899719) (lf 56630687899719)) (node (lf 13208400242012121219110) (lf 81373255860236) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3252619) (lf 8191327257303536304202) (lf 3252619) (lf 3252619))) (node (node (lf 8486322024707295297670) (lf 819749695013699628) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040714439) (lf 1080983764853276730) (lf 16040714439) (lf 16040714439)) (node (lf 140203773452463) (lf 108862791794726) (lf 140203773452463) (lf 140203773452463)) (lf 119852807651339)))) (node (node (node (node (lf 1335443) (lf 1035927978913873974) (lf 1335443) (lf 1335443)) (node (lf 130303739125901) (lf 7527136367765052981292) (lf 130303739125901) (lf 130303739125901)) (node (lf 14430134419) (lf 1026926274868215872) (lf 14430134419) (lf 14430134419)) (node (lf 2023669) (lf 15973417070) (lf 2023669) (lf 2023669))) (node (node (lf 1695919) (lf 774704901707366428) (lf 1695919) (lf 1695919)) (node (lf 11437512784544503578662) (lf 105558753935412) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136354476007638) (lf 1035951066443415624) (lf 136354476007638) (lf 136354476007638)) (node (lf 3227907) (lf 828759098391920660) (lf 3227907) (lf 3227907))) (node (node (lf 8043492070650799079562) (lf 1080949679992766492) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691389105) (lf 864791188308705334) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332287299617) (lf 9150593986731289870426) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211601) (lf 828755801064947750) (lf 3211601) (lf 3211601))) (node (node (lf 2885984291) (lf 5637734440) (lf 2885984291) (lf 2885984291)) (node (lf 12175202411205714526218) (lf 918839882200645690) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16108011748) (lf 107762072190996) (lf 16108011748) (lf 16108011748)) (lf 117656804573195))) (node (node (node (lf 1105927) (lf 136348770959418) (lf 1105927) (lf 1105927)) (node (lf 7449600047) (lf 9150503889449974857772) (lf 7449600047) (lf 7449600047)) (node (lf 65426780905495) (lf 1026926274868314176) (lf 65426780905495) (lf 65426780905495)) (node (lf 8121147479) (lf 13556645962) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570224147) (lf 981870486713958428) (lf 5570224147) (lf 5570224147)) (node (lf 135801968320663) (lf 131948912115764) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610245066907) (lf 8265123241897275113548) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293455) (lf 8191327227616722354196) (lf 3293455) (lf 3293455))) (node (node (lf 121506840682637) (lf 94562832187432) (lf 121506840682637) (lf 121506840682637)) (node (lf 14161584323) (lf 8265006136212335362102) (lf 14161584323) (lf 14161584323)) (node (lf 15504023779) (lf 9371981942711529554020) (lf 15504023779) (lf 15504023779)) (node (lf 3318163) (lf 855780691592855600) (lf 3318163) (lf 3318163))) (node (node (lf 55528357437477) (lf 139646433132584) (lf 55528357437477) (lf 55528357437477)) (node (lf 12248998395249496195084) (lf 126450682888250) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1974509) (lf 118757322850326) (lf 1974509) (lf 1974509)) (lf 3892641803))) (node (node (node (lf 1155085) (lf 136348502523988) (lf 1155085) (lf 1155085)) (node (lf 62126769446953) (lf 8486511174787770613804) (lf 62126769446953) (lf 62126769446953)) (node (lf 122609976533143) (lf 8855446067257749012544) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577781943) (lf 6051225687487578062860) (lf 16577781943) (lf 16577781943))) (node (node (lf 85771907383428) (lf 85766739279900) (lf 85771907383428) (lf 85771907383428)) (node (lf 532539) (lf 126450682986548) (lf 532539) (lf 532539)) (node (lf 53332690034775) (lf 1026938369496236116) (lf 53332690034775) (lf 53332690034775)) (node (lf 3408169) (lf 909809593470238742) (lf 3408169) (lf 3408169))) (node (node (lf 10805829787) (lf 117653515960360) (lf 10805829787) (lf 10805829787)) (node (lf 55531042021381) (lf 8412634131997808754742) (lf 55531042021381) (lf 55531042021381)) (node (lf 15369789637) (lf 16443441240) (lf 15369789637) (lf 15369789637)) (node (lf 3457383) (lf 999917876880851032) (lf 3457383) (lf 3457383))) (node (node (lf 56628003282983) (lf 918828887084269612) (lf 56628003282983) (lf 56628003282983)) (node (lf 1695823) (lf 136347495596090) (lf 1695823) (lf 1695823)) (node (lf 17114734831) (lf 118757993938976) (lf 17114734831) (lf 17114734831)) (lf 100064886702132))) (node (node (node (lf 7527046286980976582794) (lf 1144046255808168048) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1080969475564880016) (lf 1116992771199516724) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 66526426882121) (lf 119852807913544) (lf 66526426882121) (lf 66526426882121)) (node (lf 2089087) (lf 6124994653782087483412) (lf 2089087) (lf 2089087))) (node (node (lf 963870385950048390) (lf 9150449837458353291292) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 106115691372719) (lf 1144034160575987764) (lf 106115691372719) (lf 106115691372719)) (node (lf 140202699612375) (lf 1144039658134208596) (lf 140202699612375) (lf 140202699612375)) (node (lf 3424567) (lf 8191237162221244547104) (lf 3424567) (lf 3424567))) (node (node (lf 87046201075363972919820304) (lf 112155286781992) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 118211393151171) (lf 9150548930943806783542) (lf 118211393151171) (lf 118211393151171)) (node (lf 15504007367) (lf 93467883945996) (lf 15504007367) (lf 15504007367)) (lf 3449251)) (node (node (lf 162730942472228) (lf 8412535047308448284716) (lf 162730942472228) (lf 162730942472228)) (node (lf 53331750395977) (lf 1035951066443415610) (lf 53331750395977) (lf 53331750395977)) (node (lf 202317723713616) (lf 12349423658) (lf 202317723713616) (lf 202317723713616)) (lf 123154631229492))))) (node (node (node (node (node (lf 1106053) (lf 136348502523956) (lf 1106053) (lf 1106053)) (node (lf 783720904639398026) (lf 94562832302124) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 62127843385361) (lf 1144039658134208570) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192107185) (lf 107763951239216) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1302673) (lf 864776894657396764) (lf 1302673) (lf 1302673)) (node (lf 3959873587) (lf 5637619764) (lf 3959873587) (lf 3959873587)) (node (lf 6510288981) (lf 139646433132616) (lf 6510288981) (lf 6510288981)) (node (lf 1720444884026638398) (lf 7969687075554907602964) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 5972959255) (lf 1026906483658915868) (lf 5972959255) (lf 5972959255)) (node (lf 140200551833775) (lf 1144037459110920244) (lf 140200551833775) (lf 140200551833775)) (node (lf 140202699579551) (lf 8486484176279750525014) (lf 140202699579551) (lf 140202699579551)) (node (lf 3195205) (lf 828755800930730020) (lf 3195205) (lf 3195205))) (node (node (lf 123705863938193) (lf 125351036928040) (lf 123705863938193) (lf 123705863938193)) (node (lf 1035945575395639430) (lf 8412724203990356328502) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781959) (lf 111060070252556) (lf 16577781959) (lf 16577781959)) (lf 3219847))) (node (node (node (lf 2483134469) (lf 112155286781963) (lf 2483134469) (lf 2483134469)) (node (lf 1062946280693907620) (lf 918828887084433452) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 48933972254741) (lf 918839882737614912) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023635) (lf 108864805060676) (lf 2023635) (lf 2023635))) (node (node (lf 5435957261) (lf 8043555121041219354652) (lf 5435957261) (lf 5435957261)) (node (lf 101717107957911) (lf 1035933474257109044) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232909840411) (lf 1144040757645852744) (lf 52232909840411) (lf 52232909840411)) (node (lf 3482023) (lf 999900282278887444) (lf 3482023) (lf 3482023))) (node (node (lf 18143888236565) (lf 8412697168098940895260) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115624272032) (lf 981884780365168694) (lf 106115624272032) (lf 106115624272032)) (node (lf 123710025212121) (lf 9150666044325327929434) (lf 123710025212121) (lf 123710025212121)) (node (lf 3424597) (lf 972868784883367974) (lf 3424597) (lf 3424597))) (node (node (lf 11476967587) (lf 1008918473160097832) (lf 11476967587) (lf 11476967587)) (node (lf 14698520779) (lf 1026926274868150330) (lf 14698520779) (lf 14698520779)) (node (lf 16040960171) (lf 122055723565076) (lf 16040960171) (lf 16040960171)) (lf 85765396856843))) (node (node (node (lf 1368199) (lf 117656804573256) (lf 1368199) (lf 1368199)) (node (lf 11745452199) (lf 1026915279752036396) (lf 11745452199) (lf 11745452199)) (node (lf 119311441748119) (lf 8043744292016778559552) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986798679) (lf 122060286967896) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403111059) (lf 1116978477548339228) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651826838) (lf 981896874993221684) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 999920078253801626) (lf 8855446073854818779212) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3277079) (lf 7969732112650693017622) (lf 3277079) (lf 3277079))) (node (node (lf 990878240020267148) (lf 1008900880973791272) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14161633475) (lf 9371810780636921724982) (lf 14161633475) (lf 14161633475)) (node (lf 15504007363) (lf 16442884116) (lf 15504007363) (lf 15504007363)) (node (lf 3490145) (lf 104465953325118) (lf 3490145) (lf 3490145))) (node (node (lf 125905692565667) (lf 1026943867054456872) (lf 125905692565667) (lf 125905692565667)) (node (lf 130305886871749) (lf 963882476215304250) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175177933) (lf 10335420442) (lf 16175177933) (lf 16175177933)) (lf 131950455947304))) (node (node (node (lf 95117487743109) (lf 1080983766396960858) (lf 95117487743109) (lf 95117487743109)) (node (lf 106114751783085) (lf 100059450884148) (lf 106114751783085) (lf 106114751783085)) (node (lf 9076770979996205891734) (lf 9371981922920320254016) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 25233924214) (lf 828752500785184780) (lf 25233924214) (lf 25233924214))) (node (node (lf 10470203524) (lf 1008892084880883740) (lf 10470203524) (lf 10470203524)) (node (lf 532525) (lf 1008923970718318644) (lf 532525) (lf 532525)) (node (lf 69825364451415) (lf 1026940568519524436) (lf 69825364451415) (lf 69825364451415)) (node (lf 3440941) (lf 6272631660065350516762) (lf 3440941) (lf 3440941))) (node (node (lf 12819095707) (lf 131948911951912) (lf 12819095707) (lf 12819095707)) (node (lf 112163408068740) (lf 981884780365381686) (lf 112163408068740) (lf 112163408068740)) (node (lf 15369543845) (lf 134702926594110) (lf 15369543845) (lf 15369543845)) (node (lf 3441009) (lf 8191327250706466537534) (lf 3441009) (lf 3441009))) (node (node (lf 100617059360931) (lf 1026915279751774252) (lf 100617059360931) (lf 100617059360931)) (node (lf 5302214727) (lf 1035945568885194810) (lf 5302214727) (lf 5302214727)) (node (lf 140203907735727) (lf 107763145932836) (lf 140203907735727) (lf 140203907735727)) (lf 9060286516)))) (node (node (node (node (lf 1597573) (lf 139647305891892) (lf 1597573) (lf 1597573)) (node (lf 24741897609229) (lf 1008900880973905964) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 1144046255204073530) (lf 1728595) (lf 1728595)) (node (lf 974947) (lf 12752191550) (lf 974947) (lf 974947))) (node (node (lf 1433739) (lf 981870486713860124) (lf 1433739) (lf 1433739)) (node (lf 3557187605) (lf 125351036928052) (lf 3557187605) (lf 3557187605)) (node (lf 66526963769417) (lf 1117010363385823304) (lf 66526963769417) (lf 66526963769417)) (node (lf 140203773386943) (lf 7969714097152671875092) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 153937533730838) (lf 918820091528314908) (lf 153937533730838) (lf 153937533730838)) (node (lf 1144019871287656606) (lf 1144039658134208564) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 9371954918371161129118) (lf 9150593984532266614870) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3408201) (lf 7305703376888051138596) (lf 3408201) (lf 3408201))) (node (node (lf 1008894837821505680) (lf 139646432919592) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 48933166964805) (lf 9371972910223507357750) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076870067985174806694) (lf 84672327663636) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408255))) (node (node (node (lf 4630814725) (lf 119852807700491) (lf 4630814725) (lf 4630814725)) (node (lf 3288719399) (lf 1008900880974020652) (lf 3288719399) (lf 3288719399)) (node (lf 1531272257522401300) (lf 8412634137495366893632) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1728691) (lf 122058944790596) (lf 1728691) (lf 1728691))) (node (node (lf 10805715085) (lf 819740897712701468) (lf 10805715085) (lf 10805715085)) (node (lf 101717107859607) (lf 112155286896692) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558295504352788506) (lf 1008918473160163404) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178765) (lf 882786896194338836) (lf 3178765) (lf 3178765))) (node (node (lf 2214830101) (lf 9150611967044938924060) (lf 2214830101) (lf 2214830101)) (node (lf 4765294659) (lf 1080963973643714614) (lf 4765294659) (lf 4765294659)) (node (lf 123709958095064) (lf 9371972933313251541088) (lf 123709958095064) (lf 123709958095064)) (node (lf 3359063) (lf 101166478917674) (lf 3359063) (lf 3359063))) (node (node (lf 12013854883) (lf 1117004865827602472) (lf 12013854883) (lf 12013854883)) (node (lf 8043708269824413548682) (lf 1144019866924613690) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040681643) (lf 91269531746326) (lf 16040681643) (lf 16040681643)) (lf 85767544340491))) (node (node (node (lf 221195) (lf 139647037456456) (lf 221195) (lf 221195)) (node (lf 16040452263) (lf 8412679162496524402732) (lf 16040452263) (lf 16040452263)) (node (lf 135804250415303) (lf 9371909865326282195008) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130791) (lf 7453151215494289850380) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161240211) (lf 819740899725983772) (lf 14161240211) (lf 14161240211)) (node (lf 136352328261814) (lf 1080976068271767604) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832853197) (lf 9150611993433217990732) (lf 14832853197) (lf 14832853197)) (node (lf 3522841) (lf 7969741119849947774998) (lf 3522841) (lf 3522841))) (node (node (lf 6375612447) (lf 1144008871808172072) (lf 6375612447) (lf 6375612447)) (node (lf 46734143692867) (lf 1008906378532159542) (lf 46734143692867) (lf 46734143692867)) (node (lf 1876069) (lf 16443064362) (lf 1876069) (lf 1876069)) (node (lf 3424613) (lf 107764488208452) (lf 3424613) (lf 3424613))) (node (node (lf 1026915284114751620) (lf 1117018059967332392) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 130305886822541) (lf 1117004865827602490) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906480301) (lf 96767761055776) (lf 15906480301) (lf 15906480301)) (lf 94561892663307))) (node (node (node (lf 95118293049477) (lf 1117015861950873696) (lf 95118293049477) (lf 95118293049477)) (node (lf 132504104607917) (lf 100061195714612) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332287348821) (lf 981896874993221704) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130745) (lf 828759097855049740) (lf 16712130745) (lf 16712130745))) (node (node (lf 5838921751) (lf 1116978477548388380) (lf 5838921751) (lf 5838921751)) (node (lf 368669) (lf 1117010363385823284) (lf 368669) (lf 368669)) (node (lf 140202833862875) (lf 1035951066443415636) (lf 140202833862875) (lf 140202833862875)) (node (lf 3309873) (lf 972878684917268506) (lf 3309873) (lf 3309873))) (node (node (lf 14966841503) (lf 864791188308672552) (lf 14966841503) (lf 14966841503)) (node (lf 125358017388676) (lf 1080963973643927606) (lf 125358017388676) (lf 125358017388676)) (node (lf 61029808136231) (lf 134705074077790) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359091) (lf 8191327254005001420868) (lf 3359091) (lf 3359091))) (node (node (lf 1035923583015338118) (lf 1144008871808237612) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966972619) (lf 1008926169741606970) (lf 14966972619) (lf 14966972619)) (node (lf 17114718415) (lf 12349390886) (lf 17114718415) (lf 17114718415)) (lf 5637570571)))) (node (node (node (node (lf 1204363) (lf 100064618512438) (lf 1204363) (lf 1204363)) (node (lf 97318390292645) (lf 1116987273641410604) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107619411) (lf 963875879145504832) (lf 6107619411) (lf 6107619411)) (node (lf 811059) (lf 1507408) (lf 811059) (lf 811059))) (node (node (lf 1695879) (lf 1144000075715117084) (lf 1695879) (lf 1695879)) (node (lf 30239992635415) (lf 139646432919604) (lf 30239992635415) (lf 30239992635415)) (node (lf 136904298930391) (lf 1080983764853276744) (lf 136904298930391) (lf 136904298930391)) (node (lf 140203706269886) (lf 7305649324896429572116) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 120407194837147) (lf 1008892084881096732) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362592289) (lf 1117024657037197364) (lf 4362592289) (lf 4362592289)) (node (lf 53332690018385) (lf 9371981935014948159574) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391821) (lf 972878685588357156) (lf 3391821) (lf 3391821))) (node (node (lf 1008911880453062800) (lf 1116998268757737512) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1477229061188665412) (lf 9372026953419035902006) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 16712081637) (lf 96766955749396) (lf 16712081637) (lf 16712081637)) (lf 9060024331))) (node (node (node (lf 11074183301) (lf 131948912001035) (lf 11074183301) (lf 11074183301)) (node (lf 4228243499) (lf 8265060173910305767468) (lf 4228243499) (lf 4228243499)) (node (lf 48934106488855) (lf 963875879145603136) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 118760544075846) (lf 2023543) (lf 2023543))) (node (node (lf 1543675923) (lf 918820090991247388) (lf 1543675923) (lf 1543675923)) (node (lf 100617327796375) (lf 123151745351732) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733439179) (lf 1144026463994544204) (lf 121510733439179) (lf 121510733439179)) (node (lf 3162383) (lf 909808493958610964) (lf 3162383) (lf 3162383))) (node (node (lf 121506572230797) (lf 819749693805658152) (lf 121506572230797) (lf 121506572230797)) (node (lf 6644359235) (lf 864791189650931766) (lf 6644359235) (lf 6644359235)) (node (lf 123709823844512) (lf 9150666047623862812768) (lf 123709823844512) (lf 123709823844512)) (node (lf 3359067) (lf 999900284157935664) (lf 3359067) (lf 3359067))) (node (node (lf 8338730055520019054755) (lf 123151745450024) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 42336231399437) (lf 119852807815226) (lf 42336231399437) (lf 42336231399437)) (node (lf 130857723052202) (lf 107762206408726) (lf 130857723052202) (lf 130857723052202)) (lf 3489988619))) (node (node (node (lf 1269899) (lf 123151745449995) (lf 1269899) (lf 1269899)) (node (lf 35737416605737) (lf 8486484153190006341676) (lf 35737416605737) (lf 35737416605737)) (node (lf 122609976631447) (lf 9150566950839874437184) (lf 122609976631447) (lf 122609976631447)) (node (lf 17114783959) (lf 7231799293808627335180) (lf 17114783959) (lf 17114783959))) (node (node (lf 5704491029) (lf 9150404801462079504412) (lf 5704491029) (lf 5704491029)) (node (lf 4228341803) (lf 119852807913524) (lf 4228341803) (lf 4228341803)) (node (lf 14832738461) (lf 9372026965513663807564) (lf 14832738461) (lf 14832738461)) (node (lf 3227943) (lf 882787995705966614) (lf 3227943) (lf 3227943))) (node (node (lf 4228112407) (lf 4832264232) (lf 4228112407) (lf 4228112407)) (node (lf 55531042054213) (lf 918834385179476022) (lf 55531042054213) (lf 55531042054213)) (node (lf 1603336999258325028) (lf 16443293766) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3359079) (lf 111063023091786) (lf 3359079) (lf 3359079))) (node (node (lf 1368103) (lf 94561892728876) (lf 1368103) (lf 1368103)) (node (lf 1062970472097464460) (lf 123151745450042) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 69826572574767) (lf 108862389141536) (lf 69826572574767) (lf 69826572574767)) (lf 1144008872681259052))) (node (node (node (lf 6346382602072256233604) (lf 1080990363466727526) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1080969475564880044) (lf 1026920777309929524) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 53332287348809) (lf 1117004865827602504) (lf 53332287348809) (lf 53332287348809)) (node (lf 2007261) (lf 101164465651724) (lf 2007261) (lf 2007261))) (node (node (lf 118209782210711) (lf 864776895999770652) (lf 118209782210711) (lf 118209782210711)) (node (lf 69823350956087) (lf 1035947767908483124) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202833862863) (lf 1035953265466703956) (lf 140202833862863) (lf 140202833862863)) (node (lf 3522869) (lf 972878685319921696) (lf 3522869) (lf 3522869))) (node (node (lf 6509830173) (lf 1144014369366392872) (lf 6509830173) (lf 6509830173)) (node (lf 98530627489893313900199942) (lf 8265105215404137693238) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13208400238163494748198) (lf 84671790792716) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3375481) (lf 1071975465952673872) (lf 3375481) (lf 3375481))) (node (node (lf 26940786663461) (lf 819749695819005996) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040845519) (lf 1117012562409111610) (lf 16040845519) (lf 16040845519)) (node (lf 9372026984762097385646) (lf 11140726822) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 119856096297012)))) (node (node (node (node (lf 1597587) (lf 1080963975187660854) (lf 1597587) (lf 1597587)) (node (lf 97318390243469) (lf 864785692092792876) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569923) (lf 1035933474257174592) (lf 14698569923) (lf 14698569923)) (node (lf 2007267) (lf 107764890763326) (lf 2007267) (lf 2007267))) (node (node (lf 7600842271574581133446) (lf 7084324429206577840156) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11437512784544503578646) (lf 963875879145439284) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16644776150) (lf 1117015860944044104) (lf 16644776150) (lf 16644776150)) (node (lf 3293443) (lf 792714903646765076) (lf 3293443) (lf 3293443))) (node (node (lf 981871590655615114) (lf 1116978477548601372) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 106115691389089) (lf 100060390441014) (lf 106115691389089) (lf 106115691389089)) (node (lf 1585320401457315920) (lf 8486529214475047567450) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3244369) (lf 7969786164642314584102) (lf 3244369) (lf 3244369))) (node (node (lf 2886000675) (lf 125351037042728) (lf 2886000675) (lf 2886000675)) (node (lf 12175256455500754599946) (lf 105558753935418) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16644882660) (lf 108861583835156) (lf 16644882660) (lf 16644882660)) (lf 123154362793995))) (node (node (node (lf 188423) (lf 139646432919563) (lf 188423) (lf 188423)) (node (lf 11879702699) (lf 9371864818334892130348) (lf 11879702699) (lf 11879702699)) (node (lf 103367511432038939215151174) (lf 1035933474257272896) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147447) (lf 118760812511306) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659219) (lf 1008892084880834588) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 136347495497780) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245001371) (lf 8855419052257054507084) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326223) (lf 828747003898052630) (lf 3326223) (lf 3326223))) (node (node (lf 121506572181645) (lf 918828887084204072) (lf 121506572181645) (lf 121506572181645)) (node (lf 15235326147) (lf 8412580088802280210486) (lf 15235326147) (lf 15235326147)) (node (lf 1876195) (lf 9372026978707803340900) (lf 1876195) (lf 1876195)) (node (lf 3342687) (lf 882802289357127728) (lf 3342687) (lf 3342687))) (node (node (lf 55528894308389) (lf 1008923970718318632) (lf 55528894308389) (lf 55528894308389)) (node (lf 1495239061920104460) (lf 131948912115770) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1941733) (lf 122055857782806) (lf 1941733) (lf 1941733)) (lf 9060286504))) (node (node (node (lf 42334217805837) (lf 1008923973335646294) (lf 42334217805837) (lf 42334217805837)) (node (lf 62125695639569) (lf 8855446056262632734764) (lf 62125695639569) (lf 62125695639569)) (node (lf 135804653068439) (lf 9150593972437638709312) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577650871) (lf 828747003226963980) (lf 16577650871) (lf 16577650871))) (node (node (lf 85771907383428) (lf 918820090991296540) (lf 85771907383428) (lf 85771907383428)) (node (lf 483381) (lf 131948912214068) (lf 483381) (lf 483381)) (node (lf 69825498701915) (lf 1035945568885194836) (lf 69825498701915) (lf 69825498701915)) (node (lf 3457321) (lf 972859988790345750) (lf 3457321) (lf 3457321))) (node (node (lf 10805829783) (lf 119852807651368) (lf 10805829783) (lf 10805829783)) (node (lf 97926090784102505085681668) (lf 8855355989767643299894) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369789605) (lf 16443621486) (lf 15369789605) (lf 15369789605)) (node (lf 3285391) (lf 1071975470918910040) (lf 3285391) (lf 3285391))) (node (node (lf 56628540153895) (lf 94563637559340) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436465227) (lf 139646433132602) (lf 5436465227) (lf 5436465227)) (node (lf 16175194319) (lf 93469494558756) (lf 16175194319) (lf 16175194319)) (lf 3892740107))) (node (node (node (lf 7527046286980775231620) (lf 774704900767809564) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1080969475564863632) (lf 1144014369366392884) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 5973401673) (lf 123151745450056) (lf 5973401673) (lf 5973401673)) (node (lf 69826438225983) (lf 7231799298206673846292) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 963870386419851398) (lf 918820090991411228) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 106115691372703) (lf 1026943867054456884) (lf 106115691372703) (lf 106115691372703)) (node (lf 122610245099679) (lf 1080990361923141716) (lf 122610245099679) (lf 122610245099679)) (node (lf 3522871) (lf 7969903254934091546656) (lf 3522871) (lf 3522871))) (node (node (lf 106113677910173) (lf 5637619752) (lf 106113677910173) (lf 106113677910173)) (node (lf 127008023044291) (lf 9371909859828724056118) (lf 127008023044291) (lf 127008023044291)) (node (lf 15504007335) (lf 96766418878476) (lf 15504007335) (lf 15504007335)) (lf 3473785)) (node (node (lf 90067113590792198824411146) (lf 8855256905078282829868) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 62127843418185) (lf 1080987063388209210) (lf 62127843418185) (lf 62127843418185)) (node (lf 202317723713584) (lf 108863060230186) (lf 202317723713584) (lf 202317723713584)) (lf 125351036878859))))) (node (node (node (node (node (lf 1138821) (lf 136347495333899) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 918828887084318764) (lf 1417261) (lf 1417261)) (node (lf 101553310987325458780586000) (lf 1117019159478976570) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16175194289) (lf 108863462883376) (lf 16175194289) (lf 16175194289))) (node (node (lf 1433745) (lf 85766739132444) (lf 1433745) (lf 1433745)) (node (lf 12282388643) (lf 117653516009524) (lf 12282388643) (lf 12282388643)) (node (lf 66526426865737) (lf 981902372551442504) (lf 66526426865737) (lf 66526426865737)) (node (lf 140204310388959) (lf 6125039689778361270292) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 5972959253) (lf 1035913683047874588) (lf 5972959253) (lf 5972959253)) (node (lf 140200551833759) (lf 1035953265466703924) (lf 140200551833759) (lf 140200551833759)) (node (lf 9371954918371161194702) (lf 9150566962934502342742) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3211591) (lf 7010528450110397169700) (lf 3211591) (lf 3211591))) (node (node (lf 123708011454621) (lf 126450682773544) (lf 123708011454621) (lf 123708011454621)) (node (lf 1035945575865442438) (lf 8855446061760190873654) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16577781927) (lf 9395896332) (lf 16577781927) (lf 16577781927)) (lf 3416479))) (node (node (node (lf 4630618117) (lf 5637619723) (lf 4630618117) (lf 4630618117)) (node (lf 1062946280693907596) (lf 94563637723180) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1531272257522516036) (lf 7896125303430559924288) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2023603) (lf 111063828348996) (lf 2023603) (lf 2023603))) (node (node (lf 3288604689) (lf 8264916049926136627228) (lf 3288604689) (lf 3288604689)) (node (lf 105015777091751) (lf 1080969471201902644) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558297154224275530) (lf 1117024657037197384) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3514795) (lf 1071957876316946452) (lf 3514795) (lf 3514795))) (node (node (lf 18143888236557) (lf 9150566931048665137180) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115624206496) (lf 1008906378532044854) (lf 106115624206496) (lf 106115624206496)) (node (lf 123710025212065) (lf 9372063002007264231514) (lf 123710025212065) (lf 123710025212065)) (node (lf 3473749) (lf 8191327237512327004198) (lf 3473749) (lf 3473749))) (node (node (lf 12013838499) (lf 1026932871938015272) (lf 12013838499) (lf 12013838499)) (node (lf 13893198019) (lf 1035933474257109050) (lf 13893198019) (lf 13893198019)) (node (lf 15906463915) (lf 130851816718356) (lf 15906463915) (lf 15906463915)) (lf 85771235524636))) (node (node (node (lf 1630343) (lf 123154362794056) (lf 1630343) (lf 1630343)) (node (lf 12819226795) (lf 1080958476085788716) (lf 12819226795) (lf 12819226795)) (node (lf 122610110881991) (lf 8265105220901695832128) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986798647) (lf 130856380121176) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013723795) (lf 1144000075715215388) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 1008918473160097844) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 990912328639266970) (lf 9150593979034708475980) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293463) (lf 7231871356900223533078) (lf 3293463) (lf 3293463))) (node (node (lf 990879889489035404) (lf 1026915279751708712) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15235375299) (lf 918834384642572342) (lf 15235375299) (lf 15235375299)) (node (lf 15504007331) (lf 16442900502) (lf 15504007331) (lf 15504007331)) (node (lf 3514795) (lf 972881985465417790) (lf 3514795) (lf 3514795))) (node (node (lf 125905692565637) (lf 1080987063388209192) (lf 125905692565637) (lf 125905692565637)) (node (lf 112713566560397) (lf 981896874993221690) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177901) (lf 118757591285786) (lf 16175177901) (lf 16175177901)) (lf 136348770959400))) (node (node (node (lf 95118293082253) (lf 1026943869403299936) (lf 95118293082253) (lf 95118293082253)) (node (lf 132503030849709) (lf 864791188308672564) (lf 132503030849709) (lf 132503030849709)) (node (lf 9076798002144061472918) (lf 9372062987713613070400) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 206716307161176) (lf 7969732107153134878732) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1237015) (lf 1026906483658801180) (lf 1237015) (lf 1237015)) (node (lf 532509) (lf 1026938369496236084) (lf 532509) (lf 532509)) (node (lf 105785658228184424395685918) (lf 1035947767908483156) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3178801) (lf 6493992588950267789338) (lf 3178801) (lf 3178801))) (node (node (lf 14966579355) (lf 136347495333928) (lf 14966579355) (lf 14966579355)) (node (lf 1026932878448541828) (lf 1008906378532257846) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9003074083391570215076) (lf 134703329247300) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457393) (lf 7969885260326791331908) (lf 3457393) (lf 3457393))) (node (node (lf 127005875298467) (lf 1035922479140732972) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989319) (lf 1080981565829988410) (lf 6375989319) (lf 6375989319)) (node (lf 17114718439) (lf 108862657576996) (lf 17114718439) (lf 17114718439)) (lf 4832264203)))) (node (node (node (node (lf 1204359) (lf 100059450884107) (lf 1204359) (lf 1204359)) (node (lf 26941055082509) (lf 1026915279751823404) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839167571) (lf 1144050653250650170) (lf 5839167571) (lf 5839167571)) (node (lf 974931) (lf 13154844740) (lf 974931) (lf 974931))) (node (node (lf 1695883) (lf 1008892084880736284) (lf 1695883) (lf 1695883)) (node (lf 3557072917) (lf 126450682773556) (lf 3557072917) (lf 3557072917)) (node (lf 6510288969) (lf 1144031961552699464) (lf 6510288969) (lf 6510288969)) (node (lf 140204243271902) (lf 8191075026037589147668) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 153937533730836) (lf 8265060165114212745244) (lf 153937533730836) (lf 153937533730836)) (node (lf 1144019871287591070) (lf 1080990361923141684) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 9371954918370892693662) (lf 8486529212276024311894) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3457353) (lf 7969786163542802956324) (lf 3457353) (lf 3457353))) (node (node (lf 1008911880453079196) (lf 105558753935400) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 48933703852103) (lf 8855473083357955145782) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175128805) (lf 87970862596116) (lf 16175128805) (lf 16175128805)) (lf 3441023))) (node (node (node (lf 10000375941) (lf 123154631229498) (lf 10000375941) (lf 10000375941)) (node (lf 4228259887) (lf 1144008871808401452) (lf 4228259887) (lf 4228259887)) (node (lf 1761367) (lf 8855355995265201438784) (lf 1761367) (lf 1761367)) (node (lf 1108019663920054450) (lf 130855037943876) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 11879456909) (lf 85765799706652) (lf 11879456909) (lf 11879456909)) (node (lf 135802102669463) (lf 5637734452) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610379350227) (lf 1035940071327039564) (lf 122610379350227) (lf 122610379350227)) (node (lf 3195149) (lf 7969876226739257507860) (lf 3195149) (lf 3195149))) (node (node (lf 88521223397525) (lf 9371972895929856196636) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033730115) (lf 1116992771199549494) (lf 5033730115) (lf 5033730115)) (node (lf 1013431976714764448) (lf 8855473106447699329120) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3408215) (lf 855785096081817648) (lf 3408215) (lf 3408215))) (node (node (lf 15235080355) (lf 1144026463994478632) (lf 15235080355) (lf 15235080355)) (node (lf 1679437) (lf 112155286896698) (lf 1679437) (lf 1679437)) (node (lf 15235375275) (lf 96767089967126) (lf 15235375275) (lf 15235375275)) (lf 85771235786780))) (node (node (node (lf 352267) (lf 1080976069815566412) (lf 352267) (lf 352267)) (node (lf 16040583343) (lf 8486466138791496826924) (lf 16040583343) (lf 16040583343)) (node (lf 119311441649815) (lf 8265123235300205346880) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130775) (lf 666609716033650700) (lf 16712130775) (lf 16712130775))) (node (node (lf 7748434236364146507923) (lf 7896026204447548293148) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16644513974) (lf 1117004865827602484) (lf 16644513974) (lf 16644513974)) (node (lf 14832853149) (lf 9371972922318135263308) (lf 14832853149) (lf 14832853149)) (node (lf 3178785) (lf 972878684648833046) (lf 3178785) (lf 3178785))) (node (node (lf 2080595991) (lf 100059182432296) (lf 2080595991) (lf 2080595991)) (node (lf 46734412161093) (lf 1035927976699035702) (lf 46734412161093) (lf 46734412161093)) (node (lf 55531981545509) (lf 2007224) (lf 55531981545509) (lf 55531981545509)) (node (lf 3457381) (lf 972885284000301124) (lf 3457381) (lf 3457381))) (node (node (lf 125355399856260) (lf 1144039658134208552) (lf 125355399856260) (lf 125355399856260)) (node (lf 1062970472097464516) (lf 1144026463994478650) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1957999) (lf 12349341728) (lf 1957999) (lf 1957999)) (lf 94567328596012))) (node (node (node (lf 112710479093893) (lf 1117015860944044043) (lf 112710479093893) (lf 112710479093893)) (node (lf 132503030833297) (lf 963870381587218484) (lf 132503030833297) (lf 132503030833297)) (node (lf 48934106603593) (lf 1008918473160097864) (lf 48934106603593) (lf 48934106603593)) (node (lf 16711884985) (lf 7969786150348663422988) (lf 16711884985) (lf 16711884985))) (node (node (lf 84023517546408279781031942) (lf 1144000075715264540) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1564735) (lf 1144031961552699444) (lf 1564735) (lf 1564735)) (node (lf 123710025162959) (lf 1080987063388209236) (lf 123710025162959) (lf 123710025162959)) (node (lf 3391797) (lf 999900282681540634) (lf 3391797) (lf 3391797))) (node (node (lf 8191210140627843104918) (lf 918834384642424872) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1630279) (lf 1116992771199762486) (lf 1630279) (lf 1630279)) (node (lf 65427854647335) (lf 134706147819630) (lf 65427854647335) (lf 65427854647335)) (node (lf 3391859) (lf 8781623064364780814404) (lf 3391859) (lf 3391859))) (node (node (lf 1035927981061849222) (lf 819749694074175532) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714443) (lf 1026940568519524410) (lf 16040714443) (lf 16040714443)) (node (lf 17114718383) (lf 104464745218086) (lf 17114718383) (lf 17114718383)) (lf 9328820276)))) (node (node (node (node (lf 1335435) (lf 1008906381149601846) (lf 1335435) (lf 1335435)) (node (lf 97318390292621) (lf 1144008871808286764) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698602707) (lf 981890277923422272) (lf 14698602707) (lf 14698602707)) (node (lf 679987) (lf 14497022040) (lf 679987) (lf 679987))) (node (node (lf 1433759) (lf 774704901304713244) (lf 1433759) (lf 1433759)) (node (lf 34638307581975) (lf 105557948629044) (lf 34638307581975) (lf 34638307581975)) (node (lf 136354476007638) (lf 1144034160575987784) (lf 136354476007638) (lf 136354476007638)) (node (lf 1148553160883421374) (lf 738671708118220820) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 120407060603027) (lf 1026906483659014172) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356162593) (lf 1144046255204073524) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690018337) (lf 8412724223781565628506) (lf 53332690018337) (lf 53332690018337)) (node (lf 3457357) (lf 882795692287361060) (lf 3457357) (lf 3457357))) (node (node (lf 1335331) (lf 1144019866924613672) (lf 1335331) (lf 1335331)) (node (lf 1477229061658452036) (lf 9372062982216054931510) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 136355549855972) (lf 12349243412) (lf 136355549855972) (lf 136355549855972)) (lf 9060286475))) (node (node (node (lf 13221666949) (lf 136348502523962) (lf 13221666949) (lf 13221666949)) (node (lf 4228243495) (lf 8412634126500250615852) (lf 4228243495) (lf 4228243495)) (node (lf 47834326425623) (lf 981890277923520576) (lf 47834326425623) (lf 47834326425623)) (node (lf 8523817079) (lf 122059079008326) (lf 8523817079) (lf 8523817079))) (node (node (lf 1812127763) (lf 85767544537116) (lf 1812127763) (lf 1812127763)) (node (lf 105015642742935) (lf 125351037042740) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510733439131) (lf 8486466156383682871372) (lf 121510733439131) (lf 121510733439131)) (node (lf 3211535) (lf 972858889278717972) (lf 3211535) (lf 3211535))) (node (node (lf 88521223348365) (lf 94561892663336) (lf 88521223348365) (lf 88521223348365)) (node (lf 13356277955) (lf 7896071254737473241142) (lf 13356277955) (lf 13356277955)) (node (lf 1859683) (lf 9372026976508780085344) (lf 1859683) (lf 1859683)) (node (lf 3391835) (lf 7231979457584931782704) (lf 3391835) (lf 3391835))) (node (node (lf 1351717) (lf 125351037141032) (lf 1351717) (lf 1351717)) (node (lf 44535388872717) (lf 123151745351738) (lf 44535388872717) (lf 44535388872717)) (node (lf 129757540335786) (lf 108861718052886) (lf 129757540335786) (lf 129757540335786)) (lf 9328558120))) (node (node (node (lf 1400971) (lf 126452897726548) (lf 1400971) (lf 1400971)) (node (lf 62125695672361) (lf 8855419034664868462636) (lf 62125695672361) (lf 62125695672361)) (node (lf 118211661586583) (lf 9371927879724791709760) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783927) (lf 7453160222693544607756) (lf 17114783927) (lf 17114783927))) (node (node (lf 5704687637) (lf 9371765730346996776988) (lf 5704687637) (lf 5704687637)) (node (lf 4228341787) (lf 123151745450036) (lf 4228341787) (lf 4228341787)) (node (lf 1008927827197264028) (lf 981902372551442516) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3260711) (lf 7969876227838769135638) (lf 3260711) (lf 3260711))) (node (node (lf 6375596055) (lf 112155286732840) (lf 6375596055) (lf 6375596055)) (node (lf 46734143692805) (lf 7896125297933001785398) (lf 46734143692805) (lf 46734143692805)) (node (lf 1603336999258325028) (lf 16443326538) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3408231) (lf 972888582535184458) (lf 3408231) (lf 3408231))) (node (node (lf 30239321546787) (lf 864785690750517292) (lf 30239321546787) (lf 30239321546787)) (node (lf 8707854107422429315212) (lf 125351037141050) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110621361578709332299202606) (lf 111061412429856) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 100064618266676))) (node (node (node (lf 7526974222789667537028) (lf 1117019160485757030) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1080961229026328720) (lf 1035927976698888244) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 66526963769431) (lf 1144026463994478664) (lf 66526963769431) (lf 66526963769431)) (node (lf 1941725) (lf 972878683977744396) (lf 1941725) (lf 1941725))) (node (node (lf 819742003734659206) (lf 8412580074508629049372) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 69823216705591) (lf 1080983764853276724) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202833862815) (lf 1080989262411497556) (lf 140202833862815) (lf 140202833862815)) (node (lf 3359031) (lf 882793493264105504) (lf 3359031) (lf 3359031))) (node (node (lf 53330676293661) (lf 105557411708968) (lf 53330676293661) (lf 53330676293661)) (node (lf 98531217821735768226848774) (lf 8412679167994082541622) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13208400242012120989734) (lf 87970325725196) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3408249)) (node (node (lf 1333091880732508196) (lf 7896026213243641315372) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 53331750412361) (lf 1144034160575987770) (lf 53331750412361) (lf 53331750412361)) (node (lf 1974385) (lf 118758396592166) (lf 1974385) (lf 1974385)) (lf 123151745187847)))) (node (node (node (node (lf 1597603) (lf 105557411708939) (lf 1597603) (lf 1597603)) (node (lf 130304007577741) (lf 8265006130714777223212) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569875) (lf 1080969471201968192) (lf 14698569875) (lf 14698569875)) (node (lf 2007251) (lf 108864402407486) (lf 2007251) (lf 2007251))) (node (node (lf 1187857) (lf 774704902646890524) (lf 1187857) (lf 1187857)) (node (lf 11437512780695877238806) (lf 981890277923356724) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136354476007638) (lf 1144037459110920264) (lf 136354476007638) (lf 136354476007638)) (node (lf 3318163) (lf 855785094202769428) (lf 3318163) (lf 3318163))) (node (node (lf 981870491076804746) (lf 1144000075715477532) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 106115691323553) (lf 918834384642457654) (lf 106115691323553) (lf 106115691323553)) (node (lf 1585320401457315872) (lf 9371972930014716657754) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3342673) (lf 972878685722574886) (lf 3342673) (lf 3342673))) (node (node (lf 3422871587) (lf 126450682888232) (lf 3422871587) (lf 3422871587)) (node (lf 120410416455883) (lf 963875879145439290) (lf 120410416455883) (lf 120410416455883)) (node (lf 16644964582) (lf 111060607123476) (lf 16644964582) (lf 16644964582)) (lf 126452897726475))) (node (node (node (lf 319495) (lf 105562176553024) (lf 319495) (lf 319495)) (node (lf 11879702695) (lf 963864884029325356) (lf 11879702695) (lf 11879702695)) (node (lf 103367511432038939215151126) (lf 1080969471202066496) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523800679) (lf 14496235600) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403094675) (lf 1026906483658752028) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 139646433034292) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120410684874907) (lf 9150566957436944203852) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162391) (lf 7969714098252183502870) (lf 3162391) (lf 3162391))) (node (node (lf 720662262378037388) (lf 94563637493800) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13624729795) (lf 8486367065097252634678) (lf 13624729795) (lf 13624729795)) (node (lf 15369789635) (lf 9372026979807314968678) (lf 15369789635) (lf 15369789635)) (node (lf 3375457) (lf 7969876242132420296752) (lf 3375457) (lf 3375457))) (node (node (lf 55528894341157) (lf 1026938369496236072) (lf 55528894341157) (lf 55528894341157)) (node (lf 1495237412451287052) (lf 136347495497786) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1941709) (lf 87971265249306) (lf 1941709) (lf 1941709)) (lf 9060384808))) (node (node (node (lf 80999653353768227677749252) (lf 1080981567373705302) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 91880723694654925561987088) (lf 8855464070661142249516) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9076798002144061571270) (lf 9371954901322555981888) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9372063017957162926262) (lf 7969687071156861091852) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10470203538) (lf 85767544586268) (lf 10470203538) (lf 10470203538)) (node (lf 483373) (lf 136347495596084) (lf 483373) (lf 483373)) (node (lf 69825498701911) (lf 1117010363385823316) (lf 69825498701911) (lf 69825498701911)) (node (lf 3522857) (lf 8191327228716233981974) (lf 3522857) (lf 3522857))) (node (node (lf 12819112095) (lf 123151745187880) (lf 12819112095) (lf 12819112095)) (node (lf 125907840311491) (lf 9150503894947532996662) (lf 125907840311491) (lf 125907840311491)) (node (lf 125909316706469) (lf 134702523744288) (lf 125909316706469) (lf 125909316706469)) (node (lf 3309935) (lf 1071978769453793374) (lf 3309935) (lf 3309935))) (node (node (lf 88858040197222780681601030) (lf 963864884029063212) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436465223) (lf 981902372551442490) (lf 5436465223) (lf 5436465223)) (node (lf 16175194287) (lf 96768029491236) (lf 16175194287) (lf 16175194287)) (lf 9328607284))) (node (node (node (lf 81605370723245044590002182) (lf 85765396955164) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1466419) (lf 105557411708980) (lf 1466419) (lf 1466419)) (node (lf 8120901719) (lf 126450682986568) (lf 8120901719) (lf 8120901719)) (node (lf 1720444884563640414) (lf 7969669061156398088212) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 7896026205551422750854) (lf 85767544700956) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 140200686117047) (lf 1035951066443415604) (lf 140200686117047) (lf 140200686117047)) (node (lf 140202699612367) (lf 1144046255204073556) (lf 140202699612367) (lf 140202699612367)) (node (lf 3309887) (lf 8191264183819008819232) (lf 3309887) (lf 3309887))) (node (node (lf 123705863954589) (lf 117653516009512) (lf 123705863954589) (lf 123705863954589)) (node (lf 127008023109831) (lf 8265123229802647207990) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577847527) (lf 12349177868) (lf 16577847527) (lf 16577847527)) (lf 3506553)) (node (node (lf 11745468587) (lf 9150404810258172526636) (lf 11745468587) (lf 11745468587)) (node (lf 62128917192781) (lf 1117015860944044090) (lf 62128917192781) (lf 62128917192781)) (node (lf 1657386792661942320) (lf 11409162282) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 125353654517812))))))
set_option maxRecDepth 524288 in
private def p33251 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xde6020837886ef01041bb41e3807e078a0f0c03f03c103be01e80ee80c3012c030474d87fe0ee21cec05107391d1e3bd87588e631dec39846fb8ef61bea38ac77b0e991c0e3c387148dc71e1c37140038ee6000a35ac7830d691bd638186f48dbf1c0c36f46cd8e061b323a2c7470e891cce3a387328e531d1c39447198e8e1c62388c7470e211d563b4875a8e2f1da438b470f8ed21c3a3a7c7690e9d1a6e3c5869a8e7b1e2c3aa47018e021cf239dc73b0ebd1a663c286988e0b1e1438246d18f0a1b4230cc7710c311a6e3b6861880071a6c00146998d32000a828c04520a13f6602b8fd89f6b17247da43ad80b20eb203ec05300f901e6029807883d701140f541f3808a07ca0f7c04503dd07b602281ec83e301140f8420580ae08127c9c0571f250e0e023838281ef010c07b40fd808603f207fc04301fd01de029807680eb014c03a407b80a601ea07dc04301f503e602180f88acf18cc2b346718c6219c208dc0550235046602a8118823f015408f4385808e0e121c3c047070d0e0602383809f770cfc7dd4f7d808a3df236bc0430dad42562a48020a127172433c50918086057407b508f8b9a0892846c5cd079d422e0b0852903190e260238388a11314342879087882e131a842c5db0d291bfe39d86fea10700741b55081834641f6126804520f941fe0ae809ca0eb0fc42c646b1800641d43585033a066018a832c24320c941f62c181eca0f70c840c950798e0e1c4e3c28712a0ef09bc04e425f856e0c420a8c151009a41da0e0c1c105c6097a83bc0b7052e1bb2816c08904f501fe816807e8d7b1af403f50758ee61a6a35ac6b500fd074e0e981e08edf1e1c3b78618a0e70bcc4b5507185b62fda837c04302d6112c07c506d834a089a835c6071f4541a605e902aa0cf0c6c832c60704f5418e16e88daa06740cc03f50618062086482fc1a503911ade35b807ea0bb02bc139505b8cc20b3a0fec2d903f9416655f82dd1781415e20a84db0951415626d8d2ca0a7090418750378822109a38fc2e315011ace38f87010d651b8602980af043a40da350c6a10e3d1a7637080030e761a72828c23f03d51b763b486dca09f1044245901a8d4f1a9c394504d8e86147a825c6370cc941263c687378f0e1cda823c51f0e86199a3bcc77b0ef11aee35d807ea08b1ccc3a387928e471e1c3915043830e0c9a820c64109be1a0a814c1650621404605690288f131e2c3c49010a07f0fd4286489b85ba226a815c04302d240aa81ec2dd13d91b563b986d48ddb00f403f86ed01dd40ee04c83108d5f1e1435750399f0a1d22817c619205e1d2281bc03100e940d60c38328a0671ad43c186ac84c3028c10782608e171c2c350c07f0d421af235cc6b900fd1c263b987088d3f1a7c03f46e98d5e1e1437446c38ee61b0a376c6c30ee61ae234fc6bb04c61a7c376502980a604dc81446bf8f061afa818c24b058540b681686ba823b015408e475d810a09ca36bc0bd01ed1b16362875d0dad40be3c5876ca05b077c36cc69f0db140ae15480f683a71b6403f869f0d75072e0e5800b03a5048602a80c502411b9e12f807f0dce1e0c35a5029805e01d2813c085204b021c18847678f2217f4352c6a50ecd408e31b86ab0d014086006801f03913e1e02a8120861b18dc7c3430b861a025c185501f81320c3a80ec5e10d211bf624684011fa51aa635486fc835b06b40d7862e9fbf13547ef501b8852406639486670d4f1a9c3bf5017a0061aae3558788a02b05d428f501380d20f62808c6370d05403e3bb86ef8f0e1bba355c6ab0eea199a322c64506e610f2806c6510c620b24338500b8c6e199a804cfbd0041401e3928428a00b096c52f41cd834a00c40e650038c861a0a37bc78b0ded400628e8fff8e461e1c3a04ffd85c627927fdc41108513fe626686789fef03b414e4ff583ba0a6a392c77b0e493fce32586909fe311f46dd4fef8e421cd63c587349fdb1cd43c587749fd702c41394fe9830e14d2351c6a30df60a727f3c4d302853f96390872d8f161cb27f1c3271fc309c4134809c8c07180c33c4fdf830601a40a14fdd8c9211e4076843e9fb718747ca4fd9848e08127ebc5bf099a0e941e74fd58cfe17ec3c4878b0ec13f4e331851d0e871de43bd87429fa311bc7e7c40f084d3f36004801d06c93e7619f8f9c9f9715ec3174fc9811202640c64fc19f563f042324fc7808e0e0c32c83809f8b011c1f58fc3870616162bd85850c5d3f060b08fab0caa14327dfc08f012a00827dec1a7035218ba230c65908c2011c1f583829f77011c1f583809f73192c32785069f6f19bc2504fb58b8a173452f4fb387ea02727d8c0c308413ebe26883d49f5b188c31484629f570584284419582ba06320c7c195010a063a7d4c5cd0cf13e9e318864b0ce13e962d0859b0c9a19c27d1c0b1064209ea7d0c64b0ca6165a7cfc2430be93e7602c83eb0759119e233862508c13e6e0b0818d0a4e19e2285c047066e0e0a283c50b0132141a7ccc5cd1f2f187c7cac4d50cf13e4e0d582049f2319942a987770e971e1c3a54f8f8c3e3e362e68f8b89a219e27c4c6370b1a173c7c3c6650d021dd47c2c78b0f113e0e31d847f0ccd3e0624686689eff18f43334f7d835609140f94f7b89b610542534f7788ea0fec7bb4f7983ba07da663c3fd0802331a7bbc3730725) (ReplayFast.packedGroup 6 0x14c0038057002e073c1144ec180a6015c11382230b96475272dc74f0de1378e029805704da476a3efc677044d1ebe02980550f5d1cee17487de8baf175c39d86ba90230bdc18647ff80b2014c1ea47b780b2015427684c48f5f134c0c381428f5747340468059000e015c00b863103d61eac7728321063a1ebc40887df0f6e396c0e487cb1bc606ec85487fe9bc7015c6f14e5b8642015c72d917090233b9419088109cb7001c00b91e50b96073a6f1ce5b1d820b646f14ec19e0e3b0414b8f009023014c00a800700ae015407081450cee089c16e82e90f9d1f6e2428ffa8f5f1f6c40847a78f4e035406987ee8f4f1e9c06b87ae8f57471c8e787aaa38f0b848e34ff78c923fda8f4c40f08e610a28f3c64901da11cc06a843f1fca10a2773c6f50e553b960298015000e0154070813e9cb7014c02b80551cb63b941058ee6a3cb014c02b8055044608a419091e38cee050a8f0c007002e07228efc5790c5d4776029800700ae005c33c91010451476e2e38226a3b31d3c2a851d7811a020413d51d5800e005c0e7429d853a1aa433251d3882e13ec26450c380b2015c86146a38d461e3a8e8c29d0d531aa43c051cf85ba1e9a3edc2dd0fb5473600a808b01ed472e3278670a393176c30551c785d61f7a731c1291cc547167518eed025239da8e1c245035607b28e0c23f20f146fe0198078a37b26dc4d18351133546ee3068613087946e60d881b30c5d41e60d181ec873b0f94198837920f20e728dbc33b06c946d6294850e9ee702c419082729dff08dc0ac86b89df7145c28d8e409df33be428a851b1df53be67b685191df13bf677f8f730a323bf277fc5150a363bfa8d9c63f0d0146c605891af82be02728d6c4d1078a19e28d5c0b12353058404e51a787e60e1a8d2c23d042a468e0d28204a343057c120831f06113ce6190831d1e711e263c487748687106422c83430c5d46560219194a15700e48554e4b87660ec47255199a3320b428cfc5fd233b1a943be51998c9e057c8cc5049a09212a28cdc5b90b7e0eb28ccc193092a465e1658670a32b011c233519387e61a3a2c5c44706861a3c2c58382a32300d4070518f84820c228c6c24104e5462e02b8247013946267ce91878b7e16ca8c2c24b03d5460e0658f86a30300e4010517f8cb618ba8bec26b0b9a01ac113517b82c6031407f5179888e45de1f88386a29b0fac8a6517582ca091c1845173843e09f6057807884eb09f40438274a2e30894113916f8276425a80bc2f7202d45b626a8073028d45ae1208310a2d3456c26f87211f0a19fa8b3ca9505d2285a8b2c3ff1fa9458e46f82e7173945868a9846d09be456c1778723064a1d048afc1710a3d457629c8552a2b7103c2368428a2b315cc8abc73d0e91454e2079152a2ab1d143c9515388da410421491518e4a1e3a072c4170985037e072800901bd453e2dd8678a29b0cfc1c1436d8b8e166a1b1c363001a0db28a5c033078e452619c8364a28f137428f51458e461d2c2a88613084d0efe1ac83bea28718cc33c513d899a18dc29e83a5098244f42d851418cba11a289fc65d058144f62e784d90cfd44ee29e85b0a273061c1925137899a0e9426051358e46137c899c7410a3944c626e84aaa25f1dfc3335007809a01448898411200e1ce2896c247061d1c6e382871aa2571ddc3335129899a18cc849512782f2148a892c5410a7e0082891c483084e0d2c1ec507784ce41da890c5e50139447e0c2817f013944762d18678906709b4193480190020b74419511b84da182a88cc0510096445e1ff83bca22b1de43335113882212b2814c2472051444602980ad0139443e00481c8a21b1334263510b866e0e02884c03300ed441e01a81cea20b1abc38346bf8d7e1ab2881c12b00bd440631981cea1ff150c2d8475f81460ed4013875ea1fb134c0a350fb89f2105c26050f982c6031408c50f78b9a0f5a87ac6550d2143ce0b180f6a1e3105c26584e9098143be05f815b025e0462876c33708b64292875c0a5004e0edc03150a98b7a42a2874c119023a033426050958a964252302c60504f1439e32b868ea1cb13c429650e382be062a870c2a5055e437e1a183410c5d437619e8364a1b7178c34750d9848202c418f8272a1af104425350d584861a42869c3f1071143461f086b4a19f010c0b4809ca19b19542788692a19705ac07b50c98b7e16da863c5ed0d1d43162dd90c38bb616d2860c2430c0e09da83fc04320fd42fe0b68308a17b171433c50bb8b8e08a27d9c16d1f6542e62fa90b78a8616da85ac32d06e942ce2ee809ca163170411450af80720d92856c0f9003a0e02855c33d06d1428e1fa90a285730ae4159862e9f67093c7d950a98a7a16da853c5bb0b6d42961f88380a1471a3484c50a18aba18ba84fc5f70b35427600f83668ee31dc433c509b8c6219e284cc24f0be93f167e28308a12f088433c503387e6142a7e2c24f0d1d3f0e32a868e8f1717041124787839206a42db47858b7e19e23c1c13d0cf11dee19b83688ee704ec33c433d867a0cec3174771806208841e680788edb1954278868e8ed31044162c34f084d0af615e862705891d7e025903283a700fc0e9475b808e3f0a230c46108c51d6619f8fc483fb013c0fe4151846e05420efc03f03bd018e025806280bf012c02f439b80a20e6a1bac04106e9)) (q (ReplayFast.packedGroup 6 0x67c0258051009a35cc6cf8d8d097a48c20d0c0451b26024c0418239046e08b46d38d9920ce36520cfc1490d761b640cf40b99b46365c33780451b2606640d080b91b221d243ba85650aaa198c439419f81da078a05cc1a1033e1a6a000c0451b26010c6c5803b0f36218414a8333046e0a5c35c86ed0e12000405c80bb06f215bc2b5885e8667212c6d342998d721c241bc8001066a0ccc376829910bd0a562b682390d721c241bc8001066a0ccc3768299052a217e331869b0ee9216e29488599b46214e1c78da0909f36843d0879690973664186868d10c501fe289807e90931bc436e81f8908718a431184648f3f1c443bf407f80fe03a43cf8e3f091a120442d481b903619e240ec5a10b3e14ec2b3481b8126020c30485a10b9609da40bc565220d20562b68f249027024404181928f8b159492147a190ae19e2385c6330cf217242e1884e8d0718dc33f4413874a16c203fc48f00fe011c07484a11c69100e2e6807307b101fe1fb8403080203a41c7838b00fe21e433487770eea1dfc3918f850e8a21647e8842d084e147c307841308222194080885f0f420114021803b1b7a36b427d887b0d0619fc0a582370ada1c2c1bc47c3863a064a3cfc0e909411e56826866880ff03a403f838b071e1284715407f81d21284009800506d215942c7863306ca1ef41c783f7080610040748095012239146f5807f1ff2143203fc0451bee010c6dd867b0f8601fc34692610f3e21dc3e286690292413203fc0451bee06640218dbb0076388c3488155052e08dc3038e0b03ea1e5403f47c5808a37dc01d8e4724c208e42eb47c3808a37dc0218dbb0cae1a1c329868b24c2206c71147bf8f7e363c6b981271b191efe3df8d77025236fa3dfc12b024a35d23dec013000a17142b083668f671d1428f4799809601443cc8d7f078e384a074c7b301d219bc0488083001e00140c980e124a5191629c855086ef103c322435b84da0ca2074c7b324b218c404a80910106011c0228043001e0014337866b01d248fc161862d01c20ddc234850d06b6494c0c684cf0cf2215c707838b1c211e5e0238d9d0716366a1bbc4990f650d6e3f281d785ba2082074c7b30cde4964009800510ea1f141b480e9108e214c40b886681d31ecc24c842f0026001492c87c506d219bc07487bd0f7e205c3e140e98f8a20542b4859301d2204c200881c81d3004c0028369008e010c01d81d71b62383c70880e907be0cb41c583770f2e210c424870706b61a6240ac013000a0da4023881510e249140ee8e0f1c220e2c42552459026205e1aa8e0e902b20543df47c5902e1f143e048758f6619bc0228dec90af004c002856106d1206e14b881a9033172c33c47d781ae10b23d9c87510ae02440418e4524aa1ecc0c9924b1bb51ece00780050fae1ecc07087bf01ae368a3ebd00d008a37dc0218dbb000a004492281cf1bd607d4705831b1c460a5c3eb81bd103121d642b9259008e0114009800510ea403471a8df7071638ac933881706d1499e00980050f821f141b448758122020c0c98ddb008636ec0078005020203846d147c58b2a1ef420087c4902f16442ca9245102e100440e81dd10e94996140902ea48b1644922487190320774438526383ea382a930c0471c8e15b471a525f9b22040c6d5525d9b5e040c6ca502f8a724574323902ea4b3215c92c525ba4b621742478844a4b711e423e884690af215c2448485108d215e429848f1085205642b81dd1029205e40b81dd10d149669268e3ea4af1ecc06b87bea4ab025404886712396192c28752539b9e365c0219251820236c2927c00f000a0382926c66f1c2949069208fdca497211c0bc883ea49319e426a8364a48f133c33c5245902607744255243800a00440e752418e5a1cfa91fc04500860bfc15e523d881e48ec7f2cfe51fb948ee06b915aa473133c0a34375865a0e341ba523787e60e0a91ac5430b7148ce04c80890325097e125825ea4630f1c917c339075948b632b8690897712ec7c3522b89f63e1a914c1ad03d502de0a780b701dd489e01e81570d7548961a3862ea4470554077522185c62a4290fc1890a6148760a190fd017e3e1a90dd11f2415486690c80d301ae245a90cc8bf01aa2b6290bc7770e96154290ac5e12427194c34752118cba18ba907c355085a1c9c395874f0dea155c906c6150521482e2698530a413195c17f8692a40f105c260914d08d1403e1a885508c2318443a785530c1a1854332900f05211846378877d05221844332520582be462a901c48124030d548a251ff8ec618028fec143028200bc03c51fb874a0f5a8fcc53d03fe16ca8fbc65d08bd47d626e84a6a3e717340398226a107002484151f1806601f285bc05900ae42da8f7c32323db094c2fe50b18e2a1d923e5c7cb00b2001c02b80172152073a3e5c73b00a6015c858473b8f961cec3e7501d8ca64072734c20f1cd147ae0dd85589dab0ff42fd4e5980b2015426784c49cab3b5472c83b11ca93b561d983b51da94796145862ea3b712548e547cb85be1f2a8b8c4d122e1473e7c286809e0f016402b90a900a6006400385bf1e0d430e2dd90c2a39b1ca4213401580a60054003805501c205128e3c5c30cf13a0e26a83d49c933a2474181271c911ede26587b68f571eac16751718b8a1ffa783c36907ad1f2e16e87ca9e03) (q (ReplayFast.packedGroup 6 0x17f2380c0cd09751bfe2a380208d8f2c2c35ec2dd18050de631b83788d73160491b46b1861e439c18446ab8b7e15241d185b0886f10dc3558897037a22a2355c1b9037622fa21bc87d112206fc43f440b8162062c0c9827304f6101e269856a87cf003407043758ba21a043c786fb0e8e0a6c30a857286bb14e48ae85d122b1077e311861d0c5206b411f81ec838706640ef81c30da21b4a19ac217066700cc03a432d87220edc01380a507be0cb419983750e0e1c24382871d06ba1214203433387220edc01380a508e611e41ae871b080d00ae2398479002311fc67840058c7214e490b8664800300440028001008636ec1c78db8800300ac0008fb6808b13540a34001800a010c008840b00021f146d54001808600140158011081610dc3e0866f0002206c6d780451b5a07d492b4005800200ac002833302023edc35e804700860f9c29483350c0b187c30d8468866b00040158005066604047db83e70a5619e401583350009139e2e486331f150fe639187410a450fde206846886f31aac33f4333800a00ac7db800500561f0421b86790f7a158433785a08663128c28442f985560a8431742798392159a119c66908221e72048c4210c5d00ee09581251cbd001600281030001001600880b9000204046ed8d5b0122020c00980050076063442b924882a3189431682c680771f0442b885a8057010c6d884e7008a37b470a87c51bc206640158013000a054401d836482a3353c3e087a0807700041d78799016a034492980110122020c01d818d024613540a883cd078a35fc70980a500c20cc435841519a9e19e2015c0011a9e020c011802b005235fc7078de102a21dc20cec3c30cf10546009800507960d92075c4cf1f0d025631d843d0e6644ba008c047008636dc0008e11002202540808dd4812b011c0758e35008636dc05a82331c66204c1898047008636dc18e8e1f02aa01146f983211c0e08b414b80ef0d8e1bfc17c867b033a02ac04a86ed02a2012c6e181311b0502560238d55012a02441f083f707ba0fe471b8e3110d61434258914e8467011c0758e350cde06740c382d2833b01140238df3008636dc0488083001e422c0c58e3706420c747038e1f1c6602ac1f081510232370a075c0470086024e0818db68023011c1bc8e33002238d41c88e250f82011c6aa87a08023011c71983790002010c6db8e111aaa03b408080eb1baa14ac2948e370cde19e419983e1008a011c6f98093010608cc008822d046e08e47038f390c0a38e2008c279008a011c6f980930076004435c86d5033a08146fe4279808e013c0288dfd0b4e38c2119c0930106011c00280a50156360c70380790b8a0c8413c419d833a08cc0f185690b3e170c2ce46bd8cde1272350c4d121790de60238e11085e011c92d8e350cde127a000c001008e0de407443e7808e374c6ec838b1ba90de63cd8fb700021e6c35083e706f20cd433c46a18002139e02380e981d238421f3c00f000a134c06e83e68817010c6da838b1b710f9e3cb8da086f3003c00280e11a89074e8ce85fa8343134c2504063841e018a03fc5bd0b2d0006002801306ca003c00280e11b42000403f83e710961e6c0218d8b0872218442f83790aca36440d080431b16055c1d7803b03a610140528d7307961c2a202c6a10815074e20281d286f3012c0288d73078e367a0e9c5f7008a364c0cc81a10086362c0ab803b0d721af436a870109ce218c0e981e303ea0a5c6ca8d9906360de2431c67b0bee025404985690ba217d46d34861802600141b4407fa49e01fa42fc5131f6d21762fb85a090b306640ef48538ba215c2427c6a70cd11e7e3cf83929097493c6cb48378c5a189c23448179c220e3470747c38c76199a3cec6a7084d1e6e3cd800110b21e743e1884b09b21e743e1919510a51f0e0488083027206323cec00f000a134c06e479b800213648ca80450086004441b879d10b221741f3885f1c1638fc6dd8df7015608b41c584391c561e6c40b92271bd61b640cc81f503be0a5c711852d0122020c3e1884e90bf13648ca852d24b5217602384d9232a010c7198e351b6e1454219852d10b9216e6ad867890b3011c42c8d9c906f1e7400084d9106e14bc26c91951096214e92d884f89b246540218ddb1c7e36ec28c843910b9212e26c9195008e010c6ea8e351df636dc219885c906f024404183210a5a064a402c78920951f06009800509a20d923cec0470adf384470b838f1c2915ae2e386788877179c348443780260014319836886f3024c041827a866b19bc2dd85bd0b410cce2e585c70b410a6671d83b51b0d0a562e285a0833f201416e88368003493c00040e99c1e0e2c70a40b99c560e2c71f4001800201fe0238d9c8003000403f80e9092a216203fc0011b4a01fc429842f1a8a368c22084490172149442740b9808a364c0218d8b1b2e00ec3ce886d1b421e5c1ef819f05320a546d380b90ad20ccc6ca80451b261f042ce81f50aca3642199c6070b3d02e63ce80b910d10a660488083015202ac6c7907b1b29067e0218d8b0122020c0aa81491b321f0c6c740b99b2e06840228d930086362c6a2803b052a0a646d3827f23bd00066d2800101d2496c24f8da2800301146c980431b16365c04a803b10b6363c0a481051b4636843cb83df071602a4337800106e610dc21d80b90342) (ReplayFast.packedGroup 6 0x4cee26f84dd15c5074e1fe81d2a6730ffc7bd5337847a4cd605782769f570fd47d5533381121422998c09b011209da997c141028a02b40c9532d87ea1a42995c09b0a11471e31991c69ef7136c94f8f7a992b0ffc1fd8c94a653060c1934c4589be311238ac7150bf54c9e2728682a64b467c82553238ba217ea990c3f3070112b608884aca63f05c40a0531d8b923e5298dc5c5213529561748a5494b70ba452d52a989ba4aa298cc1bf037a251298bc65b0a8e18ba98ac1bf037a252a989c4e509ba3432988c3fb0a39250e0df89429a131394684530f837625a2986c6590c5d27160dc89c4a593170c964530b85d22922520c2e9148126de0df89b6a5af171c88d51cda39a1d42965c40f1a0d227644e92ca927306fc0de8938a5974b2c96b489d85c60bac44e48a985d622a2809c4d520254c260f5858ca60f035c214530589020d54213530386b22ab2980c03906d14bfe1748a50a5fb0d648a252fb85c6317a97cc0ad00e94bde327862ea5eb134429649b7837226da979c9dd05da22da978c489241d4b069608750929b06f44a652ef85da22b2976c2e515314bae26f867ea5d30bb445f52e78c4a1a4a972c73d0ee93e4629c86391f211cce31c8a76887b1d1439987290c82103c26f843ca5c7105c8fb52e1812e062a96fc2e3117d4b761748a20a5b71cac366810ea5b3192c347489d85d2227296bc89705ca22c296ac6390cc94b4e2e7860aa44b0d1491252d188e2120c68452c9803e003496452cb85ce4b2a967c2e911454b3617182e9143922a617488a8a5970bb44eb52c9868e0ce413c52c786ca159a962c03100ed4b0e30b842aa5831ca4216506ba28a41aa95fcadf05d6247295ec1bd22b9245e1758916a577195c34952b986b23f3a95bc411081e340a95ac7ed05ba209a959d2b305d60b743d452b38f4a0b843ee47ad85d61eb2958c6550c5d4abe326858ca55b19642c650639c620bac83152ab85c222ca92bc4e5094d23ee47d9256993312442498c98a553137c6814e39a55238e288ac63722294aa617182dd17314a9e000884c907f000441f52a5813203da951c2dd17514a860c38dfca53f1cdc89951e785ba479a94ec483224619a294dc2db151d4a6654582db15414a5e16e8bdaa52b0b8c949c2dd17454a3e171928ea5230b745d5528f85ba2eb2946c2e325170b745d0528985ba2fda943ca8905b62a7a942c2e318a54a0e2418487193d4a0606b927f85020a4293ec419004130ee1718c3aa4f7035c827527985c6310a93bc2e318cd49d61718c54a4e718f433243e7803a0f9a891c4d50eee1c8c8915271a0ee182a937c4d1213549b617088baa4d71254327845ea4d31ca43a852678ca61632930cf350ef31de43c7525b8ba2408a08dc163018a046a92cc617085123ee17582e311f5495e46282e7155149563bb8664a4a71ddc334524f8cde373a925c4010bf53cd631f85d10cfd3a9e75385f91d413bc67988ef10a323cd2924c0ed1fe1491620891f4a4872a7c54d8aa115522aac7f6c41123ea18dc7f6443d884e10f41c5851ca47f106c3174fef8822444c7f78426a44f1394685521d86aa485e8a28776a3f700e40e751f9801a073a7f6cfed0cc947a61f7860aa3cf0b8c5d551b585b62a328d8c26b045546668cc919b85ba0b8c5ce5199950a0b6c54d5169812e064a8b1c52322b31d0c33447898f12199a89ec63b15dd44ee1aa8fd0a25f0e042c6510380720f62879c361038e159a3bcc7792095439e2e891b2a163056c04e508b86c20f6283dc2eb11c941ae3bb900a8fcb00043f24e5f91b2397a833cea11d1214647525017859e0c927c9c2dd17d13e0e54882e111853dae32586929e731204241846d19193bfe77f8f0785d60b744724eff95163bee17088bc9def3a3c771c2dd05d6237a747c8b705c22a1271dce8d1d6e146475d48d985c60bac16e88d88a2f137c1bc451588d6145c28a851b1df2109474745179c763dac28b8ef69d732a3417088be9cbf397c745c2e705b622ba731c2db12a1397e45882e114fd38ee2128eb90a2e3a2a71cca971c6f0b6c5404e3191660b845404dfd89a648722c5c44d0b15370e32190169b7f16fc89e48538c7e214a6dec03f1dfd3636320916880c700940314d83899a47ea6bbc241236135d620791e6980705848da40238046440a0fec23503f90cd605783348807135420148f5848641aa448c5c123f121ee2688f068977059c25d487982ba03e212fc16904bd21de06290f290eb16f489d470182ce1c020efc57d03bd21ce1228f9290e30fd4436c249013921ae1f88447221521a61ff851c90cf0b8c16e881e90cb1b942e082dd05d21f32431c8030d4e3e0a3e9c5c10b7a1f4a430c1872415200e06b91e88e3306f42a946e58b76200c37285c10f92095c3da47158e321daa372c7b50b8216f42df88610f921ff43f586e503761c542ac83510fcd2186025804f0b8216f43e487fd0376084a42fc5cf10b70bfc91648578ec617f2425c1bb22b9206e11f81f0902706ec0fc915d0f8b1d2c36d47c1803600240e747bd801200741b447a1834607ba3cec3ad21511e6e8cd85b28f3318b41614797863a46623b8c3f502da1a34286471d8caa105c27d845e81c700d4071471ba2c60b6c17088f4807700ec7318ee28e1736c40828dce8e1302c4299470786b20d544cc4705a162)))) (q (q (ReplayFast.packedGroup 6 0x1974232846b18a632a45d6877905c630c66188c5518824dc46104bad85c62eb46334ca9a5f61de416e8bfe98a7314c6548779157a2b7c567937115f132a655f8afb15a24dc45704c5396060de458244498a0e14f4319828b059a18bc224870a8cbf05bc32f80f51853125c0088c1f85a6385a32fc16f0a7a18cc14582cd0c5e197c2288c1f1fda30a41718c2118624f4c6204c29971227246988cf103ba4d5c78f4c1fa696385a16cd0710a7a17042db83ef0b9e18cc04b85df0486093c92382d88e2b031c23242d98b8247cc29e85b7075a143400e8f8705b11456a008aa1280a4ff479b8715268e13744ab825b1e850b6629e85c10b6e47cc113805b0aca0e6431993511c8219e409d813d05b24a5460f871505c630446128c290802104428a929e983f307c16e8bca983f0b8c60f8c3f2806314a4d7c2dd17910b66a038ca90e2a30cc4d78bcf18ee096c2008dff1e760b64774471587fe1c5488b4ca9995233fc66a8d37069e50361fd940b8cde3d32a04c2f321cd501e16e8c009a6f34dc6548cff19aa4f4e1fd93d29c835004550940527fa3cdc9a384dd1c813cde545895f15ae2b1c55a82f304b60d3c79b53fd95e22b14559895d15aa31b49fe540595ee2c0455d8add28062b32550caa1152e2a7c54c8a9b280713749b85401960a2afc568896915562c5c570934727fb096c1a78f3ca7db2c1455f8ad115c24cec9b85351a8024d425d6c2dd17594d469a88d251526349c5548acf162a2c0c17983ff1e754d469f6935127fa467c3bb825b0e6e257c4ae8969248a2562385c70b1c2d50067f691e6a7ff27240ee8d309fdb0b741718bad97462e845ce8fed17594ff65508aab153e3fb454d53fb8c664f3a9fcc06702854fde88f809d00ce37f29fac41f098544f68cf8665209644f29f9c4f301ea11a29f7d3f304b6256c4ae93ef12d14fce5558779153e139454e53f185a64d229a8c66520964d429f7c4e50ef14fb65488b17154e4fae179830ca7d308a41128067048609ea9f3c2dd1815398e7318952a7cb0b744c553e385ba25da9f0ca6705ee29fa9efc1dd14c94f765488b17102229e29edc2dd05220a041718b1aa7b3125c0088e16a7af2b341fd8abaa7ab257c57f8ab515ae29cc56393d5160131b62008c9518d94f560ee834f07fa3c829e9c34f09023da299cd191027d49de5678aed162a4ce458151658b8219e2838c63327a1349e5548b1504b6259a692d27716311de63bc86829a3713cc2994d07a0e2315a65fcd1b1a0e32fc6938d2509be19048b253d18b824f3e269867899bf4f3c2448cdea79f338423e8c84986b30d424493ce986b30d423e8c12a79f11cc60a4cdf88e6323a646ccdf091211cc6464a3f89262aba514c48b0926289a23dc47b090e11c4514447b947e11ec5134cdf99be11f464153cd88ca432c22f4b958c6e18f45ca53cb8a5a14d427a911ea7930cdc1c253c186b24f023cbc4f10f2e43329e3cc4305c62b82907c0d7241d1e5e269849523b614bc0c28796a08b1904822867ea78b136443050498c82139420a90490cfd4f0e0448510a7830d5463a53bf86a247aa9dec4f50d294eee208841519bd336e23b8cda8dff3f8419445458cb218bc2a286fea7730ba44a24c4f987249ec6275045a08a10fa3c4c6370f11445682091150f1d49d693a8af8a76f140c34753b582f2376a9d9d329013931ce1ac835518e53de63a986df1ef14ec652c82e915f9473e8e78760a5e3035c97852ffa5fe2bc29d7c5f10b35250e0de8942a75b1c443a8530f94c60ba4586494d929a0ba4987494d929a27b29d5c46d25714ea626a931a8edf14e43b753a78c82190c5374c4589ba31129d2c2491fe54e8e0ee8572a7433fcc1fa8f6aa73f0fb4284539d803e108296ecab705c6306a7fecffd25ba2a8a9cdc355155929065208ad49ffb0b947fe4a1b94360ba454c5399a1be0e229cbc359206e4e569348558a727118c23283f10a194e461fe83b8a71f00bc070538d891e11e463c538b891211cc64453898112143a9c3c48f19054e162448ab4a707173c26c92d8a703032407d537fa6d61472920d2410a394df62008e3ea6f7194c348537988324ac29bbc34b10394dd620c862ea26b120489a8fd0a6e7002c00d80e0a6e30d3c1fd84810143400481b402381421abc011536f8e721c9481b536d99621004634536b8e8a1daa9b4c3ff07f632029b3c03302893f7620a84db1fb94d961a59036943f4d9450f825b12894d9612c825713214d8e1a78fd0a6c31df43aa8572a6bf173c347531f82224c7a9aec0d70fb54a7e26e929f23e9406631e9019206d4d36005801f06c945fe319853b22fd4b36966934ca6b718f431c8b6aa6b3190c340530ba6162b7a845c4d50b9201bc8455357890a122464e5355892233ca1bac64306e94d4e5c4848116a13ce679c8c38a6a318e4589534d93ba0b9454d534ba68a2af4581848115bd4d169a28485091a2aba79cc48d182534365b38487169900ae9a587e48023004479c84910056337a008c011269a34329a7c4df247900460088cd8a69b11c42438c88a6970b8c41f4d0d993a11bc686534981f20af213cc01f001a14fc13c534787fe1004556534589262ad282bd05709b64a7a9a1c3ed07de4b629a0c2e513a54bb697689daa67f277c1728a9ca67b123c23c8ab0a6774cec57d84db15dd) (ReplayFast.packedGroup 6 0xbdc5a14cff87f6148a65fd357270e33c2655c02b229621d262ec1f51bd931561fd83968343197420d82890c5d00ae01585950341314e62982db05c62542629d3e312a5313e5df8c4185ba2af20d0c6330b8219e426981a11881311626c8778862f0c5c94193549883307c61bc3e505c64d2a0d0c6330b82068433c4c3596062be426e8c5298634a5c56f4135826a2f72591d1f70cba2a8631682be8f070bcc17a8b228ebf4d4c5b743e587ca3084620848118b90f9679c84870906306218bccab1a02120469c40eb890e2eca015c2d90b5a08040ff853d0b8200ac2b38bad01d616442fa808901320fd41f9827b225a08ac0368fcd1f7e0c5c19d8cd4862f04443198fbf0f0602643198317246603dc14582cb067a19ac3854317867648cc18b8e1907ca1d7c7018c4f1c191d7e550929320ce137406b8c3687cb38643af94071de2419c62a80d718850c5e33791f707ca30d46228cbf18624e2c18b8e0b280a096c4af4c3199b2139467143179c16388c17983171862035c7464cbf98ae4ed2622caa1188a4a4a61ace45186a0b6c62b938b17a9315e242938c87cb337c1f293b518ad0f96a0383e498ab313c7a285191de5313e18b8dce981b0a2c19e40eb8b820b642d6802b0a7a2eb42b38fcd01d52aa655482e305b62a4a554d29115512eb60398e82907f2e7417b8b3481d7170429e802b0ace03ac410c03701c1197e17a82f3165d04d616e8ae081d718cc16c802b00ae07fc10085c10a7a159c2cf85e901d601b4033857f0b0616042d68821013a008419d8135099e045426341358c660b64015805703fe08042e0853d0ace167c2f480eb107e15fc03685810b062084010833d0676019c04e80730b9e04d467f8679027630345d68c4f0cbe3e2462a8497197e4c4c0088f5b05423d9262ac0f52281197e177865e989f1364283816b08ca11ac1718c52975b2a845d68c4f18aa137462e4c4f89b23e2431b82ef02de03d46228c4e981b349469380f508ca11a423584d90cd2314c3bf94070e8a147416e8bc1179e0ff46064d27a51e0f9267fc4d3223e050209ac63305b200ac2e080eb026a19e2618cbd109ca2f4a075c1ff0b8208ac13d8085016219e4075813e907f00ac2e0853d05b2015c10085670b3e15fc2c185810c6601b441f4bad8ef230c462e4b39a06e2fd241fc28b067a0084410c19f000220fc9538f8905e620823c0c6511a0d0446269909a81830304061862e819b170484d402b80560b6410c81ff0a7a18cc08887810512194431780cd018604fc0a284d324662eb23c0c2cb022200ac16c8219040207fc29e863319fe2ce414486510c5e1e0406481ed058533fe1f98bad8b2217d259cc1110b220b640ff820103d60c2c088802b043246942d685cf0a7a18cc2e085f507ea159428a8bad19aa33fc3278b390cf12eb6185841f019a106c0618bac99ff0c2c3178cd50182031c0658469175b051459cc4d3175a2ce467f411185a604442f4859e9a0f0a2415f411185b207fc2fa857f05b207fc10c802b0bea1e042b282d903fe08040f585f50056003c10c91a5036e16b402b85cf040e1604683841f019a106c0618145027e044426981610a1d341e16c81ff0bea14f42c085ad043208040f5802b001e46940db80570b9e18cc103862f0182031c0658145027e133c26984a108ca3f040884781851245fc06680c901860b0409f844982be0c3a015c2d9043246942d6820103fe015c29e84490bd200aa3afc75f160a2c5c9a38f308ebf25a4555825b162d0f969f68afa8057071c2e785650b22160c2bf858107ca00ac010451589aa43da1f2c349083a10641f2862d002606dc10381110a2a0c3c0b2815f2671145616982be89773e1c09f43e58976141c28881611fcd04461858515059a044424b80111ea63c7c7a78f571e8e3d6c7998e7700820f9411b81590ebd0446269911f0a66051c0a1846b01a204449ed82dd0dea1e043348d2524ea41245f4444985b208640e385ad040207fc29e85f51f7e0fcc2244cd5899e1302224c099038e15941a4841d1f0e112466a4b3985c62ce25d0c28305022c9a59cd293188a2e8459c82f71e912ce65988b33166a4dc459c4ba197322e845cd9371173933fea0382e318ad335604c808901c232a60c9813e98af31346118c3318ae310c26d9370975b50049ea93a7280a4cec9a38fd48a2b0b3428a8d251526349c55482f31e5d14569ee93ef227911267c384d32322051216cc5c105b2089430393e885b341c429e85c10b6e0fbc02c83990b9e18cc0e2856505b216442c785eb0afe160433c84cf09aa0eb400e83450c5e0a2c224851509b21434283816b08ca11ac65491e705c60de49e38d0718464dc461945158c66170433c84d50a7a16dc26783ad003a07141a2862f0516145415982a122824f6228ac6330b8219e426a853d0b6e133c1d6801d038a0d14317828b0026016426785150b82089c03381350276027432fc16f054a03d49ec44498b9e4d2c22484d918a51126921934b0a2a089ca00844900ce501417790cf27fa408c8a092768a2b087413d808501623e1c99c4449844e016c28a42d98aca0714838853d0b8216dc1f780590732173c31982d90bea07b42ca8607229a19e42018227099e04d409d8067075a004c00e8345013a1124185816d219e450461444498cbe1364283816b0892)) (q (ReplayFast.packedGroup 6 0x116422991b8a84f06b40f741b3840a06cc2d854258a7a16caa11c5db0b655086391870ca83f0bfc16746a38c821a8c82047e5873216c205dc0bb016a10a20ebc285053500063f2800103ad50762419046a837105c27d8468a3db1a948f6519da33a1992a0cc62b0c460b0aa0bcded0ada384294fc5db10e90d7631f835c9e5716ec795451580e61452879c5cd21e53a2e1718e8a80c7028c0314d838b7e360a844c4cb253d0f4e267908887a30f4c33b83d0a82b09ac132809ca7bb132c9ee40dd806e3f3406e54138c961a3c1278f6aa8233f34410540f8e9615622f9c6530be61a42a02c03706c9500627b8530a7fb06249f451218bc644829fac39f09814fbe9f486910d260c9419193ed848646aa9f4c303060202729f1c189064d4f762768530a7b7137480151b180ce46c29ecc033006e04fa9eac5b310e616329e3c05300b20f5a9e1c05500b2131a9a9d14d079d45a607982c29c83349c7204ca980aa014c040808b19511d7e267875e9feb0bcc5404e77830e43f2686c41108551d7e66a84c721f6059c04e44bb9a1a1d7a16cc2dd12d5003e73b85c30c66003c33c4279810e45a2015c15b1f0d004e0a38143017e4642007c00f002609e426784d30976170c29e82d900563f068d2860a89773fd47e68821097648bc9a944bb813248cc25d4c679f82319a9ddcbb5276b0b7455953a78a8239ba9c6c2db05ea29929c3c41906914dd6989934aa6df19749ba535795ae40dc5785353805621d29a0d36f24894c4e16e8f36855f0abc31752cb8bbe213430552a785b6275294fc4e901c949466e792511b2d48fe16e8bce9e5717642d94f298372260a784c659247d3c160af8ee9032539be2e192a69cd33ca47348f049cd701649894e679cce3cac737820d1e1d399e7338209041e39aa733ce6704163c22908c2f505e627ba8fbcd271955465616e8b9ea31b0b8c16d82e513a9446e1788a7ca113045c9fa4cab882e484261ad0890989010e04d8042945312848fb484d847a090c2d940138026471a0cfc23d0409004e26a84cf001e067c9aa8012908f0b8c9a04013802630d4965484582c603e23aec25503f5145e04b875c833f4d4c0cf42739dd246320cfc53d0b86159c30388750b660ce411e83ad00870224139400f8b8618cc9e785c30c6619e413c85c3099e003c0c1817d094228a41368043044d011e12492d68087170c1368de303fe004c286809d2236010c0239195033e00042e78cab108a213428b884694534a7c26a84cf14524d568338013186928a60078321145234962508e168027170c2ee91e910e9003e26782790b8618cc692826d06b6089c193853d09420b3c15582a105fa18bc96b85dd0ee202cc8c5800f002646542105353a34a4d462e1853d0c0e16ca99cc1651f0d349694f910f23224a7c88784d5099e09e409f8f8702ca0c9c8d28d24a21f006c887529f8b8618cc94f8678a6270ce401052fb867247a41d64f379e6e2edc2438bd49e6f120c79b52cba59621d269bc2e91a6d40f616f903ca53f170c13c8bf7099e135494f92cb0b8609e45fb84cf09aa4a7c43a52cb8b8614f46ff92a78016007c9634bf595f20b745fa529f8b864b2429e8d25258e0eb4005809b04094a5659c8da2a0e726d40ee8cec9a4b14f42e185b30b6e177461ad2c907592fde136822a967336ec17cc1011bb50a0e167835a84f309e402985c30c660be42c791c7099e134c26a813b1fea0d2c019914b06ca3f3400f80130a7e0cdc19d8c5d00ce09b41128327048e21d417785cf0bba1dc48c590cf05fa32ac145862f0c6a2ce4141872317ee0b746924b39861a1a0461a878d0e460b7459c8bda9feb170c6a0c53d0acd28a69a582e914512e5e16e89d185be278a17cc2790c664a548e384cf09aa04ec839826d06b60c9c2ae82f9059d0a0e37c87770cc6303c58c89d11a822e5c1418ff497ef2f745fb8bc10ed22f3a839c0310b8607242a09072a52b170c3198f970cf2133c83086290b8616cc85485dd25270d141d65073a0c200c40e4801f20e616da948c311064d3d9616182bf02d203e2686cd0d091a3d92947cc2105c62af2941c3fb069e0f0293bc085278549d612581eca4870fc41c1427984f2170c8e8c633248d44f61718a8a9f83303c1788b96995711ac233801084f309e47e08cab0b8618cc29e85670062419c7ca907380f202241d650678a7a170c43a85b7034a37fa13ccfc11956170c13c5049875621d27e0c53d0b863f027f6d2370c153d1e7a38f5b0cfa3d72674d3bb259633a27f3c11509853f06655856704320b627b2cb49169a120c5a84f57887232227a4c63723a2402a7a2c9a113920fec4d64b438cb6349c317465f8cbe2d0a7a1c2f316393cee5ff84df17d13ce616f898a932f25d44c682f1132d3496570903715f525b6692907312d931762e18dff10e92e7662e8de095372a6c16e8b9c9e6f12345d84f2f95ae3c7e16e8bd49de70b0c778c0c90c5d3ba60438085061d39de26a91c69c83197491f4dff8b6e177c1024a51a06e2942655d14b1955349e1438d269a7302641c1445188a211143174d3785ba2832698c41719a932ae2ad8cab0b8618cc43a85b70bbe3e546984a29945232fa698c205003e00cc1b24c5d98ba380a16cc2d90b65349e14480209a4b0bd417b89769a0309340f64bab8916124463e4b439756) (q (ReplayFast.packedGroup 6 0x1cdca03840f17da2f242729037094e0d2c1cc8514a6cb19645f08f9529da2f227a4c2f7050a03b423f8f48a4af0ba4a754b7f8cb62dfca774f9588e24ae25bfc65b1f2a2e14a03904b0eee1cdc391865916ea2d9c23892b916b2196c5b385c129d2495c9b28b7ea4af170432d865916ea2d9c20794e924ae14527cad4f10b96196c5a68659280e412c3bb872316ea186c5b393631f2a2d62a7ac4d50b9653ce30d8678a9e3196ca77c9f905d229ca92bcb7f0732495aa76c5bf29d319643298625289644dc08a94e8a9d70b7c54554e9a8f6143aa03c653160a194ca0354e7874a4322041c083202650bc1ea4bad8b9a2eb2a72c62b0c460afa8d7c24f235d538e06f9250a1a302a486854e1806639aaa6fc5f507de16daa6ecc091d45536e2df90fea37f0f1c8df54d98b86182a1eec23d07b9535e2e78874a9ab06b40f654d388b60e22a68c68f0c4616c2157c28901920aba85ac38b2169533e2c481eca99b059c34943dd842a09da1cdc4b90f350e261f98388865f0f74197839a8d8b111c60141e383c61b1405b5211818e3bc28c0c33d2301477e0b580f89c93057c205457f8afe477a65fc067028d319e890860a981332fc5d5c49317552e4675682df05ca29fa094c1291c912cfe59f8c0905e22e42631cb8d18c60bc46024b3d98ce2cf417b8ba498cf0bd41798b2894472cfc17a82f31655280e63389f114060bdc5114c67a42228041788a168cbf197c6334b3b96760bdc5d154cb9a4e44faa64c0f51fcf197423148a39fce228c06b88969fcf034c06a89dc9d6b133c7f34ead85c60ba416e8a029c9f13541e74e4b9c963ab2726ce4d1d6a0ed47274e4d876e0ec47264e6f803e06bc737836a9acf13d486d46b38c620b4c6b344098d661022a63c26d295b18c4a5654998066526248cc91901ae2302a62c0d701aa231aa61c1b30b69530617982f5164d2216a60817902ea2212a60c99102e6223a61ac50d186a02727a1c0cb0231313617a8f4298872dc45ee82f118852fae5f58b7d05e23132a5fc9531272264aa52c2e705b6236a8a8d151206d518e1e184b128c550fe1b4801f287d48d600594a49e03171c78050a780b2015c853452387fe148a85dc40f08e210a2093c41101aa10a201dc03b024d42e60298057217537e626c9208986b023c045805900aa30d26efc5c1216d37762e68f949afb016402b92349af742e42da47ff8b921ffa6bccd7b1bba35e41048d7c9bbb082c1068dde9af735ec6ee820f1bf152f620b84c89093212414854bb803e0074145548f8a76523a275c5c721350e7e1cf84eb098152e62e59142a96f015c02c90a8a96b02bc03b54b389f63f0aa58c3a10b6152be31986310b4152ae6f1873aa6332bac2008ab094b3257c57e81bb13c5271698c89c514b126de4db8633295624fa4dbc633136d52ae0de8a44a93f06f456b491d923a122c2498491020e18c46a782d3293e52ac63e549f923a122c24988ff01a62aba48ec1070c622474a578cbe923b527c48e54af8c6252aca56c2d31a9d52ae0c38d48a95300e4a53c1cf294b007c1b453b3a82a4ecaa51c2ef236552860c3852ea93f18c424580d701aa23120f0c22d03c15276035822a988f2b941718c46a937140c86d54998c661dea48ec63115be034c48e5497923a035c46253c38cea187c04793c30a11525632d82c6a92717042a185b2a747191c9d1549180ce08aaa47c2450b19523618380f8a817502c7b4548ba28a44aaa44c62f0b1a521e0d69486a13b002c84e548784960ac40f554858bce216aa41c5cb045552061fe86009c83390401053ed87ea4fb2a3fc5e725b151f632a85050d251aa617b863d03ae1aa4825506b869e41aaa3dc3f507da43faa3cc4172525075e0ee81d6a8ef135426984cf19753cae3198773079a172c8df4ee1807a01046db417b8a3205ea72ec4dd0d05319631d84db1fa51b4e50789d5037a24da368c5431e5504a663281291cb9070636986d50da21bac0e04e878ba218fc7ea4e818bb243fa632c12b1cb92a863128aa0967f31945d382f7167d39469f48692824f394474281271d19398674081271d0d397673081251cb904a60948ee0a8eb27344b381bf129551ce0dc81bb161546768ce860093f751cc53a81b913f551ce0de81bb13a551c66f581051b5551be00d80daa8db00641b3546b8182036aa34cfbd220d519e8dc8204a8cb0594874546387da48baa30c03701b5517e8dc8fd8a8bb19842d04a1393d20b74509545b82d603f2606c01f003a3032a2cc5c102212406485890309ba2402494c8d1111e07744944245835609140f55457a84e07c4064809701ed5156326864f03e2025c07e545382ba0502422c0c5108951461f5833f0711439e2e890e704b61d9a8e0c243205a3e7a0efc1df2382159aa27c3e907c61472a12c5bd284951362e38224a8970e948865449899613b426145d38ba6138433f5447817a03eaa22c24d03e1510e0b480fca8831c8c401543f8072074288ac477222950f606a842ca877133c84d52dba5b610b2a1cc6550d1e13eca1bc3ed075947be248848b148545762df909aa07317448ae90390e960bbc3b191eea3d347a42ee85b08f3f1e7c331543587561302a19c41b08c940e6873903922b950c605583e10dcd50be01c8e6aa85b13ec698542b8e961c8c2ac828f085550a60ad811888b3) (ReplayFast.packedGroup 6 0x13cca645585820a362aac1c0530445242e48f848712155606a62891f01a62b82abfc33f229a1ae4a49557d950a121c540557ba486210aabcc5eb21fd55de133860aaaeb3e541258798a06302346939030a997299446480d916411dee01c85650ef540c632e9031299555ce06980d5150955c63918ffaaadf02b40c55497a92e03540698adea237446c54a556d84f6088a78dcf1b1519547e315951eaad70a94232556989121214637556795fa22fc0bb8aa29e370b6c55148eb97b223ac06c8a90846b08dc11a8f1aaacb189c2325563a11213a4a14853098c7112c87c80e4967b2cf463154b38bb652ca7c1cf8305ba0bac47551938a06464aab0c2f72005557657382dd17c52386470952f950e0b8445c48e185d60b74470549b85ba2f32a2ac63d0c6e2df265dc40107fa32eaa26c5432a5d10f6237843ca8471944a2a51e98b7647a2197c3b1065d4cde30e955ca08b134482250b587be42d210cc217266d073610c81cc8d8b0fc43624b91840e2e421cfc4cb073d4f0e136944c8117022c9e153f38b76508a5fbc5c717ed487e268921ea62f1954a4d4e818b763a02779c2891de537fe2dd8dfea58f170c963512f8c9a44ba17cc10305f14b2e2dd92ca992f19749f94c8d98f23232648c287262d321e6438c9709be3242436c5b10b6e0fcc436555f815a442297fc4bd25fd402601a90088577007400f82bb01ee03ec04b837d03e50aee15a82bb21bd38ce2688534878f00cc19c83c706cd1e6631287988baf056433e85d69c4b389405cc0b9071e0e347144e259c6a38941c88e32aabb188c3158c94a917092c0f850bb8a7211c485d53ad86b2120ca4551598922456480a5163894e0e6472743198632458a90bd2170cd1448e20791229eef4eb47bb555b8e4e173c352920caab31bec14d45758c920dcc29c81dd0ae9555e0c18328a4b70bdc92d41d78c8e075aaaac5e110b5413607686a28f8741343e150db89fe436aaa9c5c704da54245fb4cd98ba2336285dd53f1f9d10fe207863b0906199ca0e87770eea1c8c39690bb020210fa98dc4cd2635143e0b0850e8d470bdc14286a2aaa3079c0da554f859244e28cfd19f0cc93fa62698fe8aa9b03b42398e7eaa97035480d54a189a65282aa4c4870ed14e8e29c93a2aa8f059408e553daa7a455c2a8554589123abaaa1c66f06b555061ac92b92a7f49a42a8553d8a7215c2835c48720d5083e27692d883830d8c1b480331f5d00960fa8199041e028c01281c0aa771964232414b829a052c3c454d18a02534426284c102ca189434b5539813a13fc2f690e929a319dca6850e9a1d21312a9bd535013a1404728553589fe431a3afc75f07520274a99c4fd1d6954c60dc81bb16111c1612b8704aa5f179c87f85b90b8221caa46c657057e5234161538b818e0a2a670c48b19c1473e2db85b1049217d266cd1cf0bf531e6249847f091631e262bcc57271631f423e8cd8aa5b00dc1b4530d8a764c32a95c0b1032554a6a5d90deaa4f119405e93ccaa4b2764a91c2dd140954860ee80ed053d547e16082c304965352a8ec5610b35546e29c94e8aa33137480a4e279c4e1a4a6a0c5bd1a815436242950c942b0b7450a5517834a3f62a8ac4fb2a27105c89b55118eca1d1c9d1550f8dea0a42a86c48f144d291606b8a44aa1711dc3e155098396073c2e3906c98e731cc640835119611a163b3868493130b744c4498585ba261279ccf3912954f9e9f38b14aa0f2ef416e8abaaa0b112ca2d5503a7d251f489055018b065112769c65309ea17c43474e27864a0c8c9f68690934f38a41d98e26933b395476947078e0e26744d354ff806e0f9c1b4420b80b6082c73454fda1be0e02970c08725c153ee55b94f9955a46f61ac8aae933b46f4383834f13391c1e38391bc9233246406a80d315b553de056807aa9eb176c42d4fc59f8a1a4a611c2f105ee308aa78c143005e050298cc035006205120c8c0810116064293ec0c324f932f62778532992b437c1c243798b1a173c1bc4b378f062cda3cdc09b048608f43cd4c6d98da325465e52eba6322b92918c5b704520fbc91844138b7e104a822c61b1f51373600f820504921aaa3d9c3a521891e4e6e48dcd03ea372a382c5d10e0a212a320c64125d641146c6879302021eca906c3ff0bf5154e3a586ef241a154aa76c5db0d2142ce2ef90b2a9d30d642a854778c1e10a2a03c5cd04554e7e17f90cc81b7007400680daa6cb035406b88bca35346a406a80d7118546a648d80d315b9346602c83ed2351341668284df1a314bfe0b3939ea4af059c7c352559c2e36c40818d968a1f3f242874f958c4a18b41604ce39a0216ca090c16302412f861368322972f3914723867d1c452dfe2e585668b0f3e5467193b10c4a501c5bf8be124aa161c92b8ce320962e5c3ba8f850eee1c8c5db8bd526c636fc5e445878cb2194c25185070b0d495632c864d0021161e82587750e5a161c32c864d0c6a125c92a525799c64bfa92ac41509ca1e2421f82971e4d338ea03904b0eee1c8c5f08f9516fe495417b880509ca338c16e8afc99c7186c2e58679099e51dc671936319214956a03904b0eee1c8c5f08f9517aa2fe45db936329ea2f225f0c65924ae2f827cac63524aa2dfca038f951e923e5492bc65905ba2b927cac65924ae3cbc5f0872326ca283423887231f2a))))) (q (q (q (ReplayFast.packedGroup 6 0x1734175867911b601cc1cf8bb7253a184c38c8978873f000430d861f09da0e7c90f8e50abdf1c7c5df8bbd17622ee40898363175e0d64af7920909da13ec5db8f37092e0ffc7b455ef977e2ee4b0f8b1d0c7a57bc895d2fd225551ee2459252a7ab0b2417f885b0c0e0c8a932c1bd24c914561368514a7830e6474053b59bba531c28ac5c5239112b60398515028a0e6425653098a864f5238fc71f17314b7626a915c8227044c955cc1d0d65431e16e8954a03b1254872501985ba29a260ec2df05ba2762359ca0505d22a02089c6b30c62044c6ee8c1d18830b749554c1d8c62377460dc8db05d62a02359d61d1c72044c60d8c41022638e460d82dd15660b8416e82df022610443f489d9116617340398ddd0c361acc94e8ab48d6700043594c1b977e00045da841110462a0417482eb140a236c2e680731bba4a7430d8bb70d67061c6fe8085013213dc72843478b9a01cc11441138d660d1c089864b0c62176c2dd94ed25b2305496b87348227044cb08499f8002359c9384735848e06cc2d2945e82274f04359834725ba0d6432585db0b761784a7692d9182a091c60d873502264ed239ac3590c8a15644cf81bd1571044e20892d909b21d243a887350e52129c25482dd206e0e6408981b3116651649c24c1b976a2eec20886450ea21ca421580d71501305686295f727e51ace359960c8bc3000490a901d02da178432985bb0a863a04368947b1f3a462c9ea826f0c151ace1a386b30bb653d42ce86530a864854740901d286e3e74180801f26111ace80c960f068e176c60d836306b2305432985431d0240747ce85a50d66522260acc1b06b20d1c2ed90c71842307431c90bb182a4eb43b68c18a18f0b6c80c4c1b983640661a38bb917622ed45df83591c722ec42ed94f5218e406458e55578002389c18193ef282a555a63ed36918f90d1e1a3861f0c4a18a431685a10b4a166ca3f85e72b1e513421d961324fe17047ec90df08b20fc4897539d80364e72929d2fd24a5431e5d88f3708e21db45d945a58c4a4a4c25c90c6868f0d1c33b85a50b36150cac78f9d290d16961a386750cee165c32985430bce563c3488f9d29110d1e2d28f9d0b424d0c1d683470b36521e318864b0c5e179c95794871fe547668ec8726ac3f2ee45df8b1d176e18f49d6561d9762586e16e8aae8b4b1694b09859a94330b7c16d8a18ac3317b496c56138a86179c2dc5611ac222eba9e0d60f176116969e096130c623fcc2d28678ac2f0b7c5125613a782584ab0acbb505be28aab09c5970877194c21d561185b63042b07c2db1825306e16d8c1aac1b2ebcb05c2dd155958265dc960785ba2adaa32c2e117614f0612393c10ce617047d09466a783426c33c861d0b62179c2cb51f180fa47c40188d40838307047eb4ca1899a0e94a3284c49907320c9e08ca0a86b000420e94350041581626584ed0c52188c26085a92bf9580e2ad862eac0318bc84ac001212957fe276852cabfb13b434755fb899a1e12afcc359182554e61d49538abef1524a1b55f5893a19540728877240d57ce9b5920cabe313341d285bf226e13147cb841f023157be26584ed08d614b2909c5e7242500ae01581469c930c7c72455ed800201ccae7826704de13548b6814521620e845d641d383a6198a908d21101f149fe2a185c10b7221cc95749a7934e3602773cee724fd50c635294310bf555963169564abd71364a50535f90d2483426c935eabd30ec42534c6588ee3192af3cdcf1c32146470a55e583ba0dd2af1c5c10b6535160808d44abc336ec14b8e22abbf035473d55dd89ae19e2aedc4cb229d57666d681f51b55497e0fa925eabaf0b1c3168464abab01e409f55d389d2481a75fc0ed1d7d574623b87c2ab9f01cca0355cd8b9604428ecc53923b1572e3268670a6c314e49b055c98bce499a9fcc4711f9d4d9e0c193f8a5d300dc9b348a991524ba44f255c78b6216dc124946697972f2c5d783ff17792f2e1fd840117955716a8294431ed5570e183947caa07540c9f490f494b3271452c50b180aa42c2abdd33b2af62bc2ae0c6750a593cc67988e75015639b2798c0a3014a3cc2adfc22b113956f616e8a08ab770faca3c8fbaab73082473255b785ba2ac225cc4b907da4a4a421c65d08ca210c3168e40a8ab18eca2a4e41a6de390276dc62f083b107c20e4e5789a6050220ec41d004139567ae85f91e65267672a899d1cae0edc76d55b58d2214424dec471090626f2ad9c4950a5956c629e9579239d518607194610acd56be3878394a8ef1c8ca3b55ad87964422ad5c031039d56a617082dd1189569e3588694ab4b17042a582010b6544167be85b2a16b42d488290ea90e3015c43855a382ca3d0a664cc71195e0d5466445558a7206f42aa557b960a13945724d099a1234b2647c4dd09b6323a7d6d57b1f59226e17582e91135568620b8462ab3f1a449f686928243048409f559d827e051c2679338824348e4090550daa1a290a960c359258253a2a10c46f1fa250841c9559b8a72403aaccc65709da1a4aa6dc3a529b5565e18285f2836b08042a581b4a70b565c9c28ad6ab2f123c2428aaeab2b195419b919307051ba6ab8877684c30ffc300406380c61ba41305593989a2f02ac8c4831ff5563e2f390fea8db001ca36558d8a762dfaac5c3ef075956260af8fc4ab0f) (ReplayFast.packedGroup 6 0x39420b84611a6131362358fe8984738e42a7941f1782308c0c384d3189a11ac29a4c4da78a370a611c1870226308c1778c4190661aca611cc23278a1e225e0c11320b12e661d585b0963b321c26e84e519111a6e26780e488c3128443b846708c20df48a6454f989e044c71c92ab0a9e310416e8abf155e2adc55d8a690c6e0bdc58e912b24b6408c34d8aad1572173ca6d8ab2963b11ac5cc934a8d37104431b912b0f12406c55684dd01a201cc73b8ab48a9f4aac71c811317722ec458e8a811782190c17582812096236c3bb87750a9e2ed434d846b08e23cdc5d984e929411a6e8959145175e0d2c0398d828a9f1cdc208869b2856153c1a583590aa62ebc06884ac984711ac79b8bc1173357ac40244ad89aa12b25a9c5e90bd60272598cb5316622d4c6118b9896a7564c1788c4d16a535c66b890fea8e3221c17589549ef3437c3ad47358bb616ec39a94ec90973de442554658c96176ca7692d902da50be2e385db2186267a4f9c2e913e51f0e23b87c2a83f29a460ac2dd16391cd639a8c149197232c1758a68a82b310446d53fd8cee08aa9fbc15d01f9062e044809903153d5601991729ceb140c04e4e73837206ec55b4e71a8e2372271ec31f2539375e71e81051bae374c1d88dd89c7b38ac71f83b11c79361605991cc934f19bc19443b39cea269c1d983b11ce1269e7a583b71ce50a664d3829907620edc6c24e759cea3d541da8f4ca7df1cec8e653ed89ee1a4a015c02b028924ee49d89549f571a4c7d58690a7d30c9ca0f8328a7970c0488f493b837e24ea863c16908d125e68638978a77b02bc13d53b3a97653f2481c2eb12054eaea3288fea70709c49c15215a62e48529c1cea922424ef291dc2eb11f91a9e91d86a72a154de69bc82eb05da27629bcc8b305d2227a50cc4d3143121c60768ed68003000443850b1800242c2421c00110854ae600093ee9db7000476d441d80021072720c0011c8140260009008a53b0004acf5031800240c2436c00110d91d7e000875ea4fb0004a9b4e278002389a68cc0011a3149c6000927ca437000490d4545800215127f1c0011fc542ce00090b2a42b0004a815207800253828c0c00123014816000942ea35f00048d74c678002319a8fbc00127652d0e0008b42a24b00048924c35800230d2728c0011ca147b60009414a39b00049f451bb80024ff2890c001224146ae00093ec9cd70004735518b800247da693c0011a4d447e00093f68dff000437f51118002481283bc00123553f86000918a9aef00046bb4fb3800241da7b6c00122213d5e000911e9d6300047d94ea980023f8204ec0010139008600080209cfb24241758abc88733aa475884391cf9322e2a493788f87136c3e14c1d89da44da478d4a511e20bac54b4a1980024f2a089c11323750e7e55c82eb120d083e1ac88fc82270e7c08990bb041d1ece27d8f56841f044c107839f0f66133c2758a188f67083c6208c1d073e4ed464541b3800217142ed90c3074a3db40d994d124e106ce2e285db074a1ecc20981b30c46091ca764c1d983a46ee620820e9ae33eec2c64c1d9c720e7c08984cf183a105c32a84fb242a48241e98eb501ee481a60ec20f183a044c1cf8e39041e3fdc0088497099e0d8c2e386791ae20b74a7d50bb8002133c2ed85bb2186453c30d90db29da4fa480cc2710c153fde27688609edb000404d8089013254e2651c5db09da57f4b0290850c4a195c9f9917528910e7e1cf85a1022613345df8c8b983a083a411c3a509891cbe1549442873f083cb0d8ff7217616841078113073e13ec27f85012c0e40647d3846b0e5e3db4420864b2aae585a397c4d906b24bf4397882319164ae4393874f29d2191429b91bb19460dbc2f392af23da521a411d2fd0e821cbc1ac84d90c9618c441191cd19121c9c3a794e90c8a14dc8dd8c9b0bce0dbc7f992af291247b625c944ca0330d8c164901918ae126407e960b06b247b476b80ed19150e7e2d0839f041e044c7ab8c40a3db0b744118ab49eaf4b6426785a328590e7e1cf90bb0b423fdc7ab820e9edb0b8447e4f57a4123dac96c836318ae1264a218fa70b360c742c08f5706b2582a7abced71ed23db47b38ef91ead168e2d1909a9fef42ec2d0820f022613b47fb886105c223fa7fbc71f08d6581cb0584cb203a56dc32584ed0d260bbc90492b90e421bdc80c82851fed473695c8869191142ee2d0820f022618c416d8a1905c223c42679164940b0d2c201471f899657fa1cfd607041f044c1cf871f26361c7c1cf8e3912f2044c5d88bb9175e2a040de820f176e0d644bc85590e921d4439e872927562ecc27d9209140a2c725dec61329d1281696c92150b9e4e8c5dd420f8bb6083a38fc39f17622ee40898bbd0e3e2ebc2668a81177e0ba45024bbf8b9a426a38fc71f176e1214411c359228a1d043b188692706483238fc35909da132c80e95ff176611ac7e787270e9e1914a3f8bba873f0e7c38f8a8105d228149da82eb11b51c7e0898bb9073e38e45df8bb1175e1c7c5d88359177e13b4265921524122eec85d8bb32bea439238fcbb71e6e18361ac93ad0c1a183c8e68550873f2efc5dc8113177a1c7caf7839f163a0bfc904885b09b213b427d85cf176e3cdc5d9863b208e198c0b8877d23da0c9a1cfc4cd1762208c31e8a810cca0ba43bb8a050e96)) (q (ReplayFast.packedGroup 6 0x31d41ff8c9cad1313541b156878bb24c22b42c5c30a82159ab41cfbb234e21d2b40c2452a025092b3fc24104ed59f601c8366acf738ac6c483b71c7d205e40b8e16acf3350473590a8acef37d41c88df0a9bf537c2d956479f76160443a4b5bac8e2d6ab3ac249040946162d985b500b24252828d051230a0c9a931cdf724c637aa890c189224159ce1b18e24ace30d8c074543f8aca50fa64fcdf5071e37ca647c1bb1bc9321e043809703192c7658e8c87191e327ab37ce15071e3842b36c62b069159ae8bb91a725b159a6a21945b0d2525c64b880ed1361599e39e872099a70fec669503b813640ea9bfd37f0c01599693a82c2acc70ff4b2f5421869e5082a88d5112419598629c92c0a49f493c6ed565f869e0dcca10471da85a453438e52e5a5ca199293bd2770a65597632b95fc9f03044c55f4c3998560d6461c4743891a33fc3a18f80a857184c2154bbd977a50aa238c471225557e6243912a895b3fec81b80d10959524602b805304514a2e2438abaa3a30d44afc516385ba2e6a54fd28b153d42e62e591d095cb42e47d99491013911de5728ad308ee2b5a40ec5c9103927c626d9162908f211c4f88a669637299c16e8b1aacb705cc47c565988023d62b2bcab507fa2b1ab2ac0d70e35594e0ee8aa4aca3100c7358bacac9f0bac21b4939927252fc0dd89d6ac9b100451a55d58802330273ac5051ce9568e06a80d711655656033809ca8a703f48bd944728a524ae07e917b288e02140ae95d491f323e40bc892a8b17464c2c555378a7654da80cc5c520311836241860c873756549e441a383460e6a1a2c3ed068905ee054817aa463189cad151938caa464a868c13901bd009611680249edf48c42d9408380d2020a3afc4170ebd082e129820a9cdf0534868439b801639ba1a2c34507353cae0568f2a82f705340bd49f185d227c223fc48b0926304a075c47f08e203aa23fc47f17a13cfe7b48f3f0bf23dbaad1c62d2b4651221b5c03706d5592e2e781d2ac930cf4a02564786aa2d52b22c35506a22f0ab21c069008958be00e837d2c5d5626ac48692ac8343d428191ccab7b56f44ee82df150956f617495bcac7f0bdc5434c4995ce0b8c6244c3b98762b62256c34b0959488691092a3154d488616d922098b331641718afcac7b54cc5d282dd15454cd6120933484fb016c1e0421d843a09f24c7c93f04b2263a866c4f1219a0c7429956278e2a18bab12d6272c4a225ab1dc95f09062562913d63b244e2d9ab1dc48308ee2d8ab1ccb8709062db2b12c2df115d4b7e175888aa59f0bac9674ae5890611c4572489985d6589444c52a99602120c56e501b8c7618f45bb48f7a0364b7c47b4d09a5523422b1bc16b02d21a4ab1ac5051f8558ce57e848315b14a6e94d8aa4aa730b741718ba6a83f0b741718ba4a5a32fbc26d8be2a44f11c45ba4b3f8b8e54e49e14a2394462cfa37fd317242a02140c186fea2cf51f489090f499b74b4466d47338c7a1cca682cd0509ba489a43ed41f10fa0ba443f503da07a459a4f7c9ef05be0b744e949ef93de0ba45324c3398660bc45e75631803a58be20c93ccac5b2e2c2418b70ac5705f419392a782da05a42334ead941e2a3416f89e49723021c042808903060c447f145d79d5a2e4495389d687d30fa42eb562989162452b13c2ed05c22752b12c2e925dd588e16e8bbaac4354e411249e79422279ab0fc0ad044d568e27695a2ac370b3c89c561794f22cb616e8b2cab47568c34949fd93fa0b7c596521fa19a13c490f91ccac2740dc57b561181b235ca61bc661186d039633080e4ac1f05f44194a0f85ba0ba4507560d928e0ba44b0532b812e4caab05c4f50139434e1c490d30d1d581ea1290a90bda0eb2b02c06b07a94f8e8f693e2abff032416055f7806200d40a35125804244949b755f5860a179491649e793ce0b7c5474a1185d20b7450852598cce1ddc39186ef24b20a42af7c2dd12f9030e0618820a83b025c0428276931326244b249bd937a5072af5c6330a7a0682671d1c319c539564228e54a47305c491c55b78bba48ba4c8c99105c6257aad5ca9d05b62a1aacfc1ed1a022242ac9c08700ed552e8ca8a9caa734b1411355378a7e3eb29f6c2eb12010c1e32b830727d954ce16d82e31519542e2658678aa07002403c54e99f2a5352684cd091a2d538620b9532a9a305f41924937a9a20b7417489369a6334c487c94bca9a3254416f8932a94b250c4ae5487810a02242865389810a4e22a0fc2e105da24da66dccdb19d550764d884771369505606981731d114dd611295ab044d4b8e33b85349fa718dc26e8fd2a4b7122c23f8ad299c311fc670516b85ba2fe288ad20907ea216a812c4df087d13a627492e2a0472c34602c2dd1809406e17382eb1545395605e803a99133bcc7b24c7d85fa02722a2c4190a89310672a8f58984731f46344c1b87fe31c25dcc48b2a951e260af902503190396072941505c2039460d46b3a8b63b3a2a7c4e92b41045681a913922d605b443040e598464dd42a78e39283e2f0407282f72046173c16f82dd25ae2762072c54f1c72308ca0f8bc120161dd47c2863d02262ee45d88bb7191231041778789222a4f6c26c8bb3176a133c0728115205245ac3068baf23e61aca644cbb71762402c3bf874502e250748a384d909be2ed45d98461899e) (q (ReplayFast.packedGroup 6 0x18f4095858f274e07bc72f888d0cc61ddc39182eb113e2224443834f0fad227e45282e905d6227c45388a1069e4dda452c26d173a3edc931488d890e120c48146a99cbe04ac9d388a50b1e1aa444648a5adb24724136819e8d53121c1758907110e242c35488da911b397c095863d0cc61ddc17587230b1e4e9c0f785c30c661984a8588a504da5b7c4448887069e2232452c2e9113e22941a788a0a6f3121c2135377a6ee4de2474c2dd11d14fe617588cc95770bb44e948eb85ba2f0a452d2cf05d60ba4a8588a4825723ac09588c985d60b7446448eb82561d0e45682e114c90eee76985e70ca6563cafe922e825719842cf8d411f9a4d342de853d0c6623ac145812b0776198400886590c5e105caee43bb8c7a19946a087770e460d2c3eb8ee2825723ac31e86650efa1c3c3bb87230e0619842cf85691a820d2c9a596e116022aec4618acd15ba1d0c1fd93f9085a40dc0958393073a0eeab70c66111d64d2c6a0863d0cca1df4387834b1c625b8477f557d90fe4a2e170895091d735041a585bd0c6623aca85928b1dc60bac16e848711b54a2e31e86650eee1c8c1758ee305ba40dc47148a5a06e2292475c63d0cca1df435286610b3e5a042de853d0c665b94a8596cb11d64a2c92d957d255a0b842e788b51daa22ca475cd410c7a19943bb872306965b9cb7488eb15b95ba631e86650eee1c0c2de919d1c615b9e5609037158946761fe919cadcb35041a586650eee4bcc39185bd0c66542c96790372dc7278417688baa5df4bbc4e9519d8cc24672b70c401072d4dde334877d0e1e31528ced19d04a60f06115805b26ee0f02b6fc2cf17395b7616e8882adb70bac44756d98bb65092b6bc3fd268e2ad2b6ad401270544860c09120ada70624859489b91365892979c48b259f4b3c979528ba5162b72b68c8c70fae247a958d2e710e92cc63c18b3106e6288a38ac41b0e291ac62ed86b1067221d238ac6550e2a4ac2358c5db0d6221d2b4ec4fb242522364469037111523ae216903711d60b7457b56798b7a350429e934d1f9a375c2f7969d040a59e2b67c74d2d9b4834a6bc39929ad5b2e2c08f9d10e95b26033806d16a62e62640c49309163202b63c0430c155b16249848b19095b0e2439036ad0f122c895537b8b765a1a9a8c4cb0985399e0cf93509baf509443a8205013648ba4a2c9bd1cce25244a2937b127926766eb899cad83095c787556d80ae014c040808d2ad94b9ea5b96b6a18b176c97390c4ad7f498c43e5333810a4ccab5ed14d246e16d2703d6b70d29252e44989ad00ba252a6f9cdf303ea381ab5dc5db0ca6499e2a18d70933f150c2f3858524cd084e12b82128d17171c345868d133d20761af881cad732ffc5ed846d17d15ade2f785ed01395ad639196b38e821d8c9af421d80620872572c5c715c947262dd91c8ac530c042f94491892258a214ec63d050a0a72abbc5c72aed5ac632985c10bce5ac4ac745098ca617042f3958f24261a441f683030a115ac69738678ac8f591c2d056afa88603f40ae88328edf10543b749bd937a27244e0846d13715ab62ed853d284a4b2c8d193a704095a8e12b919eabe70c0c08c4d859b0a0c9aaefc1dd01da577a9bdd5f30a454dae2f3949324264dec0ff96a28bff4dac2ff55d5882e4ac21ebd22507ad320e1fe95d496432c8464154c18bb65304a7656ab87de1a3a487c40107fa243ab54c5b70b6217bc8d156a78cae0b048ef8692ad4b54147e256a389ee0c22a66d0cb29995a862508c0925295a7e0af86928d2f08147ec8097013617bcada8696ad3b003400585ef0bda08141d685b6ad3316cc2da8549075953368158692823b04740b294cca4e3008493880bd08c53ad62808eb4874f0e9cb36c5ed0b61530685f868e820304046da4091867a02428c2c687286e16c284ad0b30b650d2620e83489733461402b909517320082973c4b10d1d1ac6a1b83ad0d2a02643584ca187ea473a39ac5db0e6a1a3a60ec4ed183a32849734b3b8b7e3e2a178c2f129822ceaaacd03714654bde2358467191937466e881051b6543ee8a690330b6107ce04d81f297d74534b4d8905803e2faa107c8ff041e24126e6c0991c9934161b9847d1ea52cce07d9254963f2c7c17b82f517352c7e58f82f316650dee1bd91ce998f106497b4c03a466300a659c62d2cd9317e2a48dcd21f50bc66008c5f05e22e2a5f5c5491bfd2e7e0748b308f071e0c5f54b378c861a04aac878e8f072cdc17b8783173d310e682969886930eac1a44b219966331c67c483f988620fc17982f5164133362df90c92cea16c2663c34f06aa3332659c35106aa32ca63accc718e95a6e1c19237229a026ca614dff8b7637fc2d853b78b0616ca82ac6550bda4eda68fd0551a3d3bbe0ab8eee99b318fc66c50fb87464322691c3a921f534166828d2309b63452b4ccd051a655a5e1f6868ead1b170c2b3484180b2014c1d9884099d710045ae4cc199d60d3c6604cad86a20d5465650b7a16e5a32b4ac5650b3959deb3b8df6ad27382c70483911c095a460b384669f9713cc2778ea88d9f19647e5952682f71b3c0bd568f8a7a16f4436568d8a861516784854500413aae8a6923710e9393691791ce9c9739347258eaaad1736440fa8d92938f058481f49ab938e0fec20089aa938f271c1fe89a4993b56741934c75994e) (ReplayFast.packedGroup 6 0xbcc3e84bd585ba2f52691c2a12459341e02d8d070cc23504691859e97ab1ddc3918bd49a4714f42de86570c6657d4b6c85db0b621a3ca3184b92972519a68dc03b0bad341e51e8661001e167a65ec2db1531318e76a93910fcb173c3f24a438a7a16f42db95b7284905be32e84cb02de318c2744a3d8076397a519d0a3097216c24fec18b197925562d285b0928b026c80f491f9be6379a48ac1e7058d236e314951e8d63540c9504545830e134c8fe44bb8182518225bce2525550cd6143955085571514010862d06fa11a2151cd0723be0af212fc4fb241105be26595d2807719840b78c09007507960f294de807700ec0b7812b8cc2349201dcd411f9a05bc02d86610942208412f812b0b3e00eca5c865b1a8214f42de84cf1ede0a8c190821702424a52151cd410b7a18cc115806d1e56236a01dc5bd0c6619e412f8d4102de016c330812b0b3e196c7e6882109420d2c29e85bd0c66135c334877d0d4a27f4129832104d6442401d917f05460a941558d710b9e17f47c142aba96e118ca9d84b109fa5a3a01dc7770e46135c20684b7084e00ec48a890d0d52246a095c12b0555097e2de86330cf2016c12f858f1a823f34410816f0cc20cd426784ba866b196c2c78d4109424d3429e85bd0c6647c426b83352c8e4c242e785eb0b0608142db84b522fe0a9494a81711ee6498c4a243359956105c15295c728c6118a12fcd410cc205bc250934d0a7a16f42cf8ce30cc2255473396be82df05bc2de8633279e016c12f83352a16267cb65966f09164eaa19ac05b0cc205bc12f846b0b7a18cc9e7853d1a8252dc2cf8c8d0cb64bcc33c8a332a160c8413596cb066a16c42c69463055a4bda19acd1b16a5097e2de8633279e0aac119416f80b652dc35883790cc205bc2de8d410c664f3c51e826b0a7a542c7b78335296e0de4155867901ba167c7e6865b2d96047c48f82fd063e2d4c2c6825f29c5247e19281810a56149c5a98ea3238a3d1ca62891e947b08acaaf832886f30bfc42d9115060e4f8cb5b416f80b616f431993cf0d620aac6a0853d2a163dbc330859f0cb628cc19a831b064209ac6a08fcd023e19842cf96cb069614f4a5b805b0cd21ddc391816f054645fc20684271ded05be32d80df0cc216343df8b532da20de426c816f0a6603d424e4a33a79e27f6115955f0066236e19382a121b90aae29e8d410c662fdcaaf803306b620cc96382a105560cf2444c2ff0cae389a358c2330b7a18cc6a086612a1612ee29e85bd0b3e4d346eb85e90bd648bc10285b684674e9c6a085bd0c6614f4a858e6725f637fa02dc88900b619842de8d410a7a0d2c46d91ef13fa3dbc0ff86b1046612ec334928325dd08ce5b6963904662e0a4fed1ef13fa016c33089552d02167c512c53d2d9657224fec8891a820d2c46d866100b625544fe8a33111235041a588db23de198402d89552d0227f431b904b0cc212ec2cf93132d960ba45124a33ac5a2e2c5b086a90cd122266a0834b00b628cc29e85cb1486222431e8661147a3dbc0ff86b1252219925eacbd51a451ac66a0812b0d62003a948d2cf13120b749485313a6964bbe3bb872326ae5b9c354890aa59f25944ab86a912bd47be8f7805aa523260c354897aa3df18cc2de9246948728cc838805a947b290c5194a3581ae2f4a519c889126d289629e95c9146a1aa45198a3d144a295e2008fd2946b161c5168a352c9616324f1c2dd17f9267e330859e9113278c02d888920e24c4c31e866314ae016c4cf89e320e235041a5888923de4a0e16e8bd58eee1c8c5ea86a9178e40dc5e14bd597da40dc5ea51ef8c7a198c3bb872306960b746914fcf827e085c1934d2397e640dc5ec4a579486278a528d4e12362133c691875f23da07fc1124a43a172016a505c2dd1415278e02d899f114e35041a585bd111218cc521924713c5290e17491ee93c718f433182e90eee1c8c4f18a430d5255645184a43948e40dc52b49e394a2290a4cfc05b0cc2267c2c793a703de170c6a0853d0256003c1668b9d21722134358499f80b619844aad6ad001d242eb098adc920f276c16f8a82914b278416f8a88913f2b5c5638ab5069e4d5a444c8a50cc222246a0834b0c7a236c44f86650eee1c8c9a58661059a35041a5853d2d0218cc2138fcf081a167c7e6934d0516267c317830b0cb21e0c70648db80b6229e2de93fa914b198444482cd0cc214f402d800f0bb635042de85b1067250e492d88a1893a385a444cd41069616f431e805b0c6619849e788890256227e56e8ac115ae1aa433248898b7a016c31993cf0cc24d2c444488da9d6278a444c66100b604ac2de8633279e35041a5863d0cc61ddc3919037248e2bdcb738af10d531df435287770e065b3a095c5bd0c66003c92385db25ae59e202dc12b00b64e9c44486a90b1e397c446888a8d530bac354488d84da2232444c05b259d1aa6095805b274e397c4ac889f259d016e354805b0256163c9d381ef1cbe1984444826d05d65b7c44048898d52016c44c46a980b604ac4a793a71cbe227c977405b8c7a397c09593a70d5222249a286630eee1c0cb128bf700b6227c4ab895f2506255244fc26d0b1e22360f786612dbd2226354863d0256397c3198d410696222497986630eee1c8c81b95db2dc522261368bf7278607fc884955f010a472494846a98d52)))) (q (q (ReplayFast.packedGroup 6 0xda2072c0e51cbd1d0e2df85d90c16531c35043c1a2e21dba14ec8ef127d039644d829d01ca18f43a140e581ca0f042a686650eee1c8c45d82eb05ba3c7c08948bb8eee1d2c45d834b0ab206f430840e581ca23ba46bc2eb11ad1dbe2e684cd074a57ec30f861d0982443420981672c0a42ca14ec76f053a153477f8e8f0906485c1aa81129177173426683a52bf6360c8ee861b0c3a01ac2db81ff24f91dbe072893e853b0f0443d80e5127e22ec60e87431d1e18f433287772a5e103c5dc80ed115e1dbc14e82ef087522ee82a921e8edf22bc45688bb118222e4142876e94030ba45004e5d859e2f823f2ce5d0fca47d2072c3c11d72153477180e49e3f238c72488de9dc7412c3bb8ee305ba3a3c51f92009dc718dc77182eb2ae63a3c8278a889dc718dc45788e324f6237a3a1c8c90e853ae6afd861f0c3a311620991370b9e31121e0c54d078139261aa96c294cb0604b6948dd9bc64b5c5f0835b0bba06248d743c18782299446e43c18782299672482eb1c920b846b881b714ca19943bb874b0ab20d647474a658c7a2992724cd71036e3ae4464863d1c913ae6456863d1ae206dc724c6650eee1d2c2ac835101c9255631489548edb176c3b644718c7611c2374c6e92015389e1ac842a8d7f1afc05b4dff8cae0c1ca174b438a862d0a6b8c1011cbd34de2dd86d1048a5aea692c5bb012e091c84a4d1b86a231fa218cf350862214a51fc48b147d05be878914d02dd331e69b888c98ab18c466345478b7a315219ac54706690e9e2a483a6868b18a41a24d0781024f8a66ac4cb2ac50fa611d83e8810713540414b3f84da2cfa660c2411c91102e2059434995b49fc87f4c55813656c2509d53114252f3e5e78142980b4a8410f93ce979f051c05f9338891b189466a4101820212325dec6610b312c8e24d8d6a91d7060c626410180b6040447586610bc342ec2f0859c91d723ac24648e791ce3ae2528c6112af924ce170887e923b176c96b48eb8202176c96b889a8c230bacb6e410191d629440808611247e0b74600860d17b9184652888eb020224cc59193d105ba2f3c4c68bdd037a494c48e8610964723ac08088ef85d60b744774a5191d6040402d8c04935f0b744bd48eb891a24cc08088eb1646171c5de826d20961dd47c28661135e294462a8a0718f30b745e34c55a0961dd47c2877715ae0b745038bd294a34f0c0ff85c72362378c136924714a21874008849b23d235ac04e82cf05fa583a4d7c933020223ac5918bbd135e412c3bb8ad71e3d2ef649988eb0b8e04045918de304da412c3ba8f8500b6198464c916b140e2ef416e8bee977b2944923849b1ab52b5e3a58bbc91bb0b7417588dc91d7040456b8c550c6e23ac24580d705ba49640de897a98ab2b5c080947b1dc52b5e080805b11cf0b7417588e6952b18f45b841018202016c5868ad128f62b8249fc8c705c22a52080c101091b016ca2e41019266040449f8b231bc609b42e3904b0eea3e142468ac1158e40945618a51140e2b12246c933020224fc591904b0efe1d143be870f0eee1c0c3a5863715ae18342468aae95af5a1c56b4c4d859e0ca2591c26d20860bbc9e28804942f2a3c504c2e11181281e9698e5c927f0f04747906b1c610f0645a82e11505040649983c100b62b24825877d0e1e2b640808afd2c662adc34dc34f18a9040649f805b15922b64825877d0d4a1ddc391870302022c242e093d10c3a2adc1a78c628203061c02d8ac915b22584136883306b60d8c55b848b05520a9c1a78793020210b21e0c05b1592281c825877d0d4a1ddc381893300b6198457e893f0d362c241ff826104a617041e0469b94ea412c3ba8f850cc209b49e1892f05de40a440293db20821364579869b15cd281e02d8ac91266016c82587770e0618dc49f8a070b822c248ce8ab6940f061c3308282927f016c75c493d85d20b7450b4933926640f2246d59b091924ce8258777189a016c49e82e912660ba482587770e960b740de855914120d64503493da0961ddc3a5863718f224f45918957127e2562591d04b0eee0b7c3a591eb150a0d64483493d98f2412c3bb8b23127931e631b89db2d0e2772626c05b1d5930a62e88ed4891b123498883fb06a2137426f83b9073a0e4a5eac1bd13d12c8e0dd8b22927f4eb41ac8a590ab124f6825877710fa583449982e912b2255c62692fc92671d2c49e8933127e2ef61ac8bbc96471d2c174855916464e6c5604b23a77e46f251ec48d262124be1678322914324bc1758b0c8fab32b466047798cc21672125c1f104960c8a2a7c8a305da10da274d4bb2449102e02a805909890eeeaaf92772211016e6838d1b0076198402d85cb0a762dfc2c783bb0bce563c448914b18525a74115902d245d016e6838d1b0a762dfc9a68fcd0076163cab6805b0cc21f542358c7908165b2c16988212d8a30245ea89fd245e21d42e785830ef20c3426c82ef1645102e2c785cb18f211acab6853b16fe196c3198661082e208460490f1211213a42a795872afe43e40ff840a90830b7407547d580761984683858f0a76346c5bf8fcd069655b402d82d310421f5451e884117aa2282420c6690cc221025ead6cb1f9a134c015806d2296019c8db8875192e2d4a205c4cf2d92051c205822a90832f5498947d59a3642e451e47d181d221023e7c7d50f9e) (ReplayFast.packedGroup 6 0x29cc536864114dd36de0d3938a886738d42198db698ef31dc5a382f7175d4216b6c85db0b863f0429e90850b8618cc2b39463229d4dee931894b1b114dde8008832a6af588c55c52c5815a4b1242cc22d03ea21629a0c62f262715743e041e18cba575a012c199004a07d40f052f794b205e4979c939297e2a8c0dc8a20a5df11942338417290d4b4e43b813e91f323e40ba965b18b549ee325950524f63daa6ebc1cb0202175a68fc583057924ee820893a98bb31746eb4d119c2638642528dc09a13347c6848d10a59f17642ce529b88a61d6a94ac39909554a4685485472345190623684df081e1902941d3b3070149fe59782dd14f527fe4ff82e914f5117622a845d1f7949f60438085061149ee0b496a4a4ef1ddc3ba87371f0a1f92846c3d1211a050403a525f8b02469a0f2d1c303ca338a6d7c0df1d1136ae06091909b534e747de4d1f9a12347a21acdaf1b5207d46f984351b5936a66f384351b55363e0af81611ed5265e04b899685f34a546c782f9020e36a26c7d5851b1d494e929825b04ae2872929ca4704aa30fa786c47308f226d26d7cf0d086a36ba6e8cdd11c45265e042827a92db25b44cb502d813640b291fc81b2a02182a6d9ce231b32040c6d95225aa56025c8fe521f848a206c1115201a44a0eb28fec0b104f5473e94991cea3f338943368c94a3eb09047f94e09871e3822786cdf31e1947c69318c9f24be4972635d48b288a3fca4ccc299168e266447e8c6918e2577c6354e7b83ba03b473d51ef8ca219c2610cc211212505455e4ea78082384274dcea71d3529768bb91a70d1d28e651c83fb07fa297251cd64d14710a8e32b82ff05464822644c625191141d61fa9074a00b46a4ac085d11231033e0679600939744b48298226928f251c12a9004928f251c12c89caa38b0e1c8d396c6a36f0fb428651ab880232c21afc63306be0d842ad8d271c8140c618f90009f3303cc7cc903103d906ae0e281aaa33b172c2a081c50acd4006b0f96209ff713748008ffaa30f13345df4fff9ffe451a3abd5750ead3ffe7ff8ffa9f3319747cc516b8c6237728b4d5ff0c5d077e1ff91008347170c0ef81a303d90d068bb9451070a0d042604cd3882e334a8aac17119fd44d629e94dea12b468c84a4cd38c6614f46694c5d8b5616b462e510d8a7a104a881c4dd10d9440626f886d8a3a455479a43eb87d621b2439c54310e64eda85dc3a92985428e0f6939d29a942261af83611a4d416e73583d4a0ab18242cc4a49932a0b9c449498b91260b844c548ab94920364455504f88062eb41a58399268141060de81bb13b140f626c846697ab44ecad7872693c3096c12a89e8929327845ea894893c306ec0df8964928752944a181bb13c140a62be9418a03f194431894e90579402622282b89fbf006c14396a68ecf1d9c8d94f99851245a27cac2fd29a13226314862d19113dde1aa8ac09edf12243eb4d3586a23ddcacd48edab522a4c17588ec942b28544f582df152528561748a14904713344114d1b8a923eb2669c3a52b8d33261fd9134994f153466483591a3531d663a8d3519a6329a7a3d1370826539ca25938902ce0002795c5bf226e0e945dc4f1f9d023eec9bd49398a9a24e2777cb53230d3b8e100840a866b015c029822683570cd414381ab03693b4602a805700a6478c1144ebda92616dc2f492929d730d541a88c249bfb18849e74ddf8b82377c5a992668eaf0c3c7ca44318eae1e342184d838c5a39026b4c0572b0522ee45d85e101ca15346b480730b7e573c03795089ad3531c6ee406f89aa01bc8814d5f83fe47ca0e0c3a50b7e0702650cf8727b12ee665085b087470e8c0104b91aa724a6a45dc0450bad102e26783d30815146e2508c091ad50a5627f93f4850713543c241439a325aaa022c0e5050619842a68b91008a17347ed84d523ba02fc0be81831b0622ec8e640bf89aa17347ed8f9900e645b40a180bf17724ce4209868d226d01165c880e5050613542a6804502fa060c00a829529e638f4633945c82a7054c7778ebc82a7053c0a98ed0822b02ac70a40458cc231342a681cb1722307408a80e505061354330831b052a19e46af8d6114b2146c0348fdf20260114591c0bf1041146e26a867906360c049f78277262e35a428d8b22852b0a0c330854d05292ee6a79869302ce3e1c25e83d49723039414184d517222ee46fe831f23e6573c6ee9029034a4c648804dfd972219842a68d83859e2f842d04d2591d640225dcc0e505062e4433086b100e613540a1826d106640a48f94b918cc21ac407282830b7e3f6c8538661172234945dc892f04d2360c68c91ab0b61360e07282830cc216fc7ed8d251772405a692c0e5050616fc7ed90a71722153408a81cb09aa453c6c18d25062205f482d8d6d1abe358452c85191ad1360e14180e50b7e3f6c8538b910cc224bc60e817d216652c47544c1d8cc2405a08ac0e5050613540c38115183a0394330886109da13d427b92a100d24fbcb0d4c1d80e6050c43081671bfa061c26a80730286173425e8fae977305b41888247049e461a08ac0e50cc20b3c08a48eb803e47e2358c54d0b410a0e14185e18a9a51722a2c5450d623e1a141c0e50cc215342f080e50cc2153408088ef23aa09b449788eb20764b5c8d7828291df072c08048bb8b7e5adca58407180e2)) (q (ReplayFast.packedGroup 6 0x58a4769809c83bf2d545b68b6b03be2d8a675c3fb19d539f63de80f69c9703540698a6c99df29bc53e84e514e1259653c81dd12c9242ea2e85bd0c66242c9e78f829217517467792a91c962b7456686690eee1c8c485834f2a0d39369b195069c97392c2678f829c9751742de91429a1b13642054cf385e62a42678c41124ed33be98e8f8299db139420a932729ae129a603c5c50c152d9e0ee8dec936b4cc468644ad882212b242ac63925ca15ca428d479180d1c16a0b8e1a86bb1704b364159862633b4679885110aa33bc2e8870506ba33c47c8830d24c2412c992936102b21df411681f528611c1638289b486bb26d4a4f8ced20720d74164907316cd37ce43b945b2702130a6dfc25904ae254a6c3c95b0376277a692c4d109a635c2633cf5709da57f41278692852b135498e85bf21363e5c9e382951d6a319c6928183013a58a42cc4c679f2e3ad426a8295278e3aa48098c669a4b16fc26a84031f2e0a5484d93e909aa4f1ca7990131a1b09dc8e690d4956f2adc5ce4c9f83e2194c9144389871252ec9cc4c1f865259fc1924b2bac823f0a1dbc2dd165501861ef83b707160182603cf9d08bd2eb60b0818c8813475469240a5817a2082030c0a508120182226c44d08863de2590c64b25b242fc34846ab8b82003400e801f0d56524c2d88b99176609147ce92ac9097095c0dd884a96230e945d64af98c3a104a55bc66f18ae498a4f5d34d2339266e6c781928f171704115878b00da3b8a498c06d045524b67eb853d29ce08046df83610839249e32686590939248e44580d312b12426491837312610dde237837691ff3f8400095b491eb165400748ab89aa52e2443c09909ea569a23fc47f180d21f60ba8ffe8e37155c394942a8a8f45449ed447f85ba2c420c5c18b0a5a134c8e591ef08fe037c92a447fa7ee14ca0c5c88708fe14b426584d109a619dc02e853303161c6c2c8853d11ea19b421c94450a8e537c2d680df27ee21f455888ab258a15944cc48ab886a51c243ec53327ee134c06f84d10cee3894aaf8565045647c443e45478a7a026c2a382491c9a0eb480090211a81221e29995c111551c6e29684d106c6389426993ab01be0d8cad18d9b041e0bac5568359156d062e23f852d09a2134c02e85332b8240340c592e10bea22ac2c883630e3511fe29684d12b8214cc45584d31ed63e9c18e867708fd1e1eb39811288ff11fc38dce2511e111fe7d388f52abe0d8c2b295be8873117c233841b2121038e3918d0c80bb181c071852d09a64bd402e8d710a6610e453288f0887319dc02b800700b20cd43c340e38a5a134c97a805d1ae20734299805d0cc2038c0c48c1f07e728fc171847e81c714cc97a852d09a601740718e25110e0fcc3038661235e10e4191871a910f19842438e170873299416940e3800e00641b2946680bb14b426992f50a66570402e8439110e038c47ec8fd1166035455748fdab46034c47f40e380ba10e4ae0853325ea14b433b888709a6038c55682eb01c623f2443c887039b15941b140e38b2a181c1b187c10396400407181cd0b5a392a443c8ab1c4910e644392f508721534590805d036e14b426584d3292e2422488c8d501b22dba484d395257e34341758926910f10e429684cb25ea2be45678adf157a221c2088e270e4e1d3c2ec959b162110e602e852d0996134c33b92f50a6610e458588c5159e2af417689eb0c0e15948008e2520c23e7414c48878a5a134ca4b44398a5a134c21c852d09a64afc29684d3277e4bd4296888709a60d3c1758910910f017429684d3257e0bac48480df292e1594aa2443985d624b202ed2f500ba10e459083630a5a134c06f94971b3510e629684d30a6657044558c9f08722ac493584670836361c8484439885e181cae085330a5a22ac64f859325ea0d8c26584d30cee37cc06f85df1cfa10d438388871336035421c4e7da47e19448514435886a498a6f9c15d01fa361e80688f0993f570429988ab25ea59ca455d25f0d72472c327801d0832118c0ae90e101ed01762ca92f5274e163c680852d09a619dc29986071cfa51ccaaf80dd206608ac6f394751156259c46289eb24c637cc02e838f1b0d22ae45589b91126252cb0848ab9bce498c6f981b9193e0e3c45581f51d3951d64d68acf037228eaa39c52d0cee134c73e946f8ace14fca33c6b91c49514614980ed0cde512e71a9435870a007407d8dbaa6c318e49b092d4a85f002ca375419993e37daa0ac4a30a0d4fee25094dca62b0fd42984fe39fc629860c1809c939b51d44e69473262a27aa4e6c9cd28e6298240ec661103a016a9fad42510ea3e74a47531d8c664c729f7c4d3002544963199124a4cf19c4326859a9fff12147ff4889859222225d9c5c1292609149334ab195620b745d949938b22044a4a3c9471325379e6f58de9071e379a48ac62d0c4a2452049c38f012636724c9cc611326095c51053e388fa37aa9e2ced3060e565c04e53bf85d624229dbc66520964eda9d6d3ad273642142ca800f0b86397c9bb85ad25ad4ede31c8ca4a767139445c53ada10a16549cec00f11354e2e02c85c3271615749ce9021212b0eb404d8089013242529cec595059e4e2c2b290850b1e45345f08b9ea737181c10a9424973f2e7c706538ba10a1654007805b11d93fd67fa8a96a713071c0e280208c83) (q (ReplayFast.packedGroup 6 0x2c1482587751f0a1ddc39b80e316021fec57882330d0620142e782d7252a21d2119c05b038e071432d853b0b9618cc26c957b2bd642dc1559389056a0a941be8f890b1a08ccb6b82d50b5a3cb240cc0e30cca1df43528b0115fe2064582932305c222f445596569033216c2e7920905fe18cc071863913a2172c40c94f51602467c1298eff064e4ca43b9816100021f7a4c1caff01c63bec7c8866113060d2c53184030a9a2962446c88d20961ddc39b87230cc228345788f2f268a12b2531cb03158e51ec7974a0d9606412c3bb8f2f1dfe2c44563934525f9273e5819485160a412c3bb8afd198e2c0c3fd8ab5139e2bc43b78ac71e5e4d2c97e49cf8e4639247974983800a2c0a472c53d0b7a419c9649094905f52ec64546199a32513483a44ed8cd24aac90e95bc851f06f42ac8e5b0521038e7978603176e038c5ff8f370cd21ddc3918a8b05d6239466388ab17920d3c7b740e38c0616543018591227a2e8c5458bfb17fa260c0718f2f0c0618cc06b86190ca20b246f08d970aba36aa071c0e3151613b40db89cf0c0622ac02d859517fd038e54584ed036e180c5fe80e317f6260c0dc8a0d0b2222ac02d8bfe81c72a2c2768983036e3cbc3018633176e06e450685cb11562f2402d834f17fe0b8c5d1924717da20bc6008c29051e038c3b1482f905e222430c4a439d4219bc75b49cf9e522832424c66f1c05180e5fc8bb71516180c54588490ea21ca479783551edd21262ac83551e5d1ede96e8efe8c332c9c1748a0d0b9607743238ba1176e3cbc06b8489109206dc3db87d70c321c9c78385370e2e1a944558c6317911ede1748a0d0b960d2c1a78b7f17923f6c77f46198fae1ca47838619217210445f6471f8dee1d22301c1bd1305168e06b8ee70fad13b683d8a8a898b07741f7cded0497206c12542d38ba24c9203fc4ed24264f7426287b70cae0fbc63392312b32168c4e7807f21f250a400d82d280ff132cb2e94490c3e180c03f950a85a70b4cb3243ef898a168cb2e83ef0e3e43c424e45a3898a195cb2e84ed060e1edc26585ed18ce168c87444c5939e328c52184ed1ed613142cb4a4382be273c521824f0611290e26284ed25b21682262c9cf09da132c52184c50982056c3128fc4948713b45218695139e57f4312944922ea5092521c63309964472458d6551161273e4e793dd030e226a4e7c4ed0996273c7fb8a4309820ea426584ed0f6e459430d869323764f72521c625083e57cc34949cf8996512430f916493973e9c18e8f6a922344ec479d2692b3510c61ac85390c8a55043a5843085470a8c7ef8d0091bb13448ae4887a746455c3224843a7ee510c193479da412397a32fc58f21024e9c6804511854a0b3a279c62f1a4e509a277c2a501f50ece1b994508467159465993888347244453d416f8c662cec4e78233034605bc9aa4233846605be1d981a30b2a52dc2e1860b2392173c0b78a6510660bbc627830d20b105be4e781a30b86182c2e791c902de2ac42ca858f189e4edc3ba8f8520b24c9c60b93eb17690ece2ca816f093a0eca1ddd02120be1e721d9c1a30b860ecc8e3805d8a4e017430543b3a38e068c2e184cb07660eec43a92fb0a7a16540d1858f02de47a41c382d3102d0eee26584d30b2a068c2c7816f0a7a47a41c385c30bb638942b28a430776016c11591c3191a4dea1d9c4cb0b2a068c29e91e902de0ca419383b329b2176c288805c87670bf416741a3834609b430383b3284a002c0cf43b389de09b4964853d07664b1a0d1c4ef0a7a170c0d183b32292159a1d9c607284a4e6c82f41a3801613bc29e85c3109a18cc27986070346576c44383b289e714f42e185672736399a0d1c58f0b2a002400584ef0a7a170c426816f0c66481c0d18e672bb60ecc04c89cb27e24e2a277c60710e90ece29e85c3075a48bc964939b0acd010e02191e882df14f42e184ef0ace05bc7e0942482df1db42ca800f0b1e13cc0b795eb023e170c277853d28c2159ca5b86330c0e197c7558beb1f3a4dbc2db914f20c2210c16983b311ba04a4295852700b9237645a82e311e5210e53283270542237232fc5c30a7a13bc30385df0bba1db42ca800f0b1e13cc0b795eb0cba159ca5b86330cbe51e42d683ad192e18bc964809d275a3ba481882a10651197e29e85c30ace52dc8339387271113ce277876d0b2a18cc27982cd0616576c9c588750cbe17742c786331d5652ec226834300b9197e1858b9e89e714f427785c30ace1db42ca800f09e6132c66a94b9221d13ce29e92cb09de170c2b3859509e602640c082cf06b6419c81083ac89e714f42e184ef0ace1db4a5b8311271621d483385dd1a0e42ca277c53d0b8615944e792cb1486016c2c790fb0eda165400794b70c664e9c06e8c5d229e298c27985250a4e13bc7d9822b00664b1c19d88430622397432f82cd1c19210e9b7884305720a94419856f1841298e4e78a430aca4e9c62e876d0b2a003c06e805b14c609b4a4b82d31b2d298e31989cf148615949d38c5d229e14f42e1876d0b2a003c06e92cb00b6163c87d822b2b5a00cc963833b292e298c9b79141054a365a531c08506223974167865f1d3d273e31995da934311fc4e08373134124d6319930c837f27ec4a78935037e25ca4a6c94d139e298c0dc8b0c9ef327346b04ee3a632542274ec1890302) (ReplayFast.packedGroup 6 0x33d46538f4e882b105454546b38c82572c8e586b319b9248617589208d67472cae5864101ae2ba2320d1cb2b9640340ef86b30c8225c25b5d3c916b315bc5584971898a26c2320c6410d66077c80695cb049637b40ee888785d62562320d5cb201a092c44386410d66077c6f681dd1115190635981df2b96472c8068fe91e5e137c1258ded03ba25c423c8640910f1acc0ef8fa710da26ea359c0d70d663e9c0ef896910db07741f7d5cb201a0fba359c1df0ce21acc43680d7110e11cc0768b6728463b3a443cfe901aa21fa436c0d70d663fa48e580d511711ace0ef86710c461894ae58fa72396403431886b301ae049c4ad81dd10da165499e8ab115ce0d5444385bb16b254048824b599e463c9c1b18f470a0d221e573933d03ba4cec44385cf2bf616ec2d983631efa3c8a436c1df23961acc06b895b03ba472c57581272b963e9c31892eb267a3e94436933b16b22da64ef82df150d2d66806918713d607bc79246b381ae077c8e5900d024e11b426f80ed0c831acc7ad41df8c82035c0ef8641201a4fe20efcb6b17422e7cae591cb201a18c47f48b7f16c62db47978b5908f22da40ef90391bba06fa5bfc0d70c812dae32095cb201a035c5b5464196fe19025d0d5cb239640342ca8ba314de29dc5348a7506e62e845364ba3a01a035c5d193a927f12e8e2ca900d01ae2da45a495cb16d6472c5b18b551a6a3cbc7f48b7f11992e86237835517a92e7e7d3900d14fa035c5b84641ab963e9c8e5900d14de22b453e8a771fd2049c5c48a790ba219025c4c595275229a453a8d3514d52dfe8068e4a96b316545b6888d16912d0e806859304da190c9314b279aee4a72526c1b914992c5627b969f28012c1692e8e0a96072c0492e81032bb12c06b458d9495ff160485292d88487090c8fa4afd83ba2d62578c6071fe6090459045e58bca182a563c66f1739223623a888c956b02ec1ff8a8b081e2b6a545c479248129ce044808f0bda2caa532c401240647fa531c41126e20d3c24084d9084e556c3474a3389a64392506c25b04c127463188f8c80bb14ac02e49cf85ee4d624c1c53d2d063154755495f891e122479749239246035406b887e91b748641a88355121a034c56048bd8aa61dda44fc5ef23ed2236200910090fb10542728e871e6a1e343a587372bd219121a6c34d23b5204631e96a28ff7035443e47f98f42487a3fbc34f19911ede2a18d1a8edf378c3b746ab8c461aaa277c0c709dd19664858b148557196415547918c5228ca34dc48f0d351c7e12795768d1713dc3454349803e0d22365c62323091aae30e88da8d0316ec5f54515807250fa030c02700c10d5ea1a8f52869b1254866423383ae02ea0edd3ff171107662b295ad17ed075e16e80e28177331c94c803b1602049c581895f000629cc02282cf15fa163c57f81dd0a29000e0938b0303ae000c4c18afc8007331c94c803b16024b5c663929900762c040938b03156a171ca5c800300b62fdc1e584a128dd000e66392990076049c4af8b0303ae2ad42498aff0c72198c3be86dd0eee1c8c3198313040e1fdc3fc81b70aca07ec0fc81db03b23cbc2508e3f1c4a385c71580ab246e43841ab834d04c636ec37580bb0005075e01d8b010b1e049c94c803b139e2c02093c1d7198e4a6401d8b010466403409386438f423df49e1412780762c04663929903ae257c119900d15fe29cc0ee85150b0e049c5828def05ee038a2c3c31d2916372c6fb8107020a364c8348dac8a2b2f84a458dec846700ec5809299198e165457e95430cde2ad431885c70cf243446cb8233158e0d441b18e0e846718c46638ddd26ca3cba0ebc03b0b262c02093c0e300762c0494c87fb0b262bfc4af8ab5111229cc2ca8afd0c9600ec5809299198e53b428a82ef158e075c38f959a80774a6466387fb0b82049c57f85430b0e18c4326803b1112179cac796b128fe1aac3db943680772c141198a730c86049c57f85870c9a18c42a1803b0f22331c2e080e305ee1a042e795e30b621aac5d98245255a0dfc77f92dd248e0eb2119d299198e049c57f85870c6200ec39385c1201a11ac77f92dd113d07de2b4859a824f049c2b4909e824f15a401d87910d96331c2e085f725321fec29e81f71606049c164900d111211ac58281e50ba246cc1778325057a05c4073810c824f07dc5818cc72d02257c53981dd00761c9c119918725ba2bc445e8f2f270a049a119cac72dae37d20fbc03b0efa4b5201dd2990dba2744581823314e6011457e858715fe038c408803b036e257c0ee92d503ee1dd412986f703ae2066177892e902327441199299160601144088afc8b0f2c0c1198a7324e61dd47c29299008a2bf43198cc70b0e2c1432985e72d624fd4408d31d1dfd161e0719299008a2bf46638a73102255842e784d92b4a3bfc98e858700764fd40e3840a84672c0c2fb9299198e038c40c8aff290a2c141198afd14c60b8444688bc90334a6466385690c72260c40c8afc93a31edc56389d115fa2ad4663853d0d4a1c5c2e08c63069e3cba4e8cac7198e170455a85378d4a1c5c3a7900f06a214dc631489fa48e227a402c7230e6e12b220ec2db01c50b562ed96d9238e21d41e191c9234a3502119c0e31df622ac02d81c7038a2c1482587751f0a18cc3fd82330816107426c8b430d06173c8244233958e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf9c05183271066181c30481cb248e02f41f786d72196026442883830d66389477e8ef907622ab21f7ce711bee07744fd40bd817a3eb406040a383be0c8409c812f026e3b8c931402783be15a41a08357020a16547f4938503ee0d8c0938123201a18c41f7832102fa498c3e081cb01ee081c2e384eb160a36ec3b981331bee38ac6c48dc703ba009c05186bf00bd0fbe1b18569201a0c9c41982f904e2181c43b813f00f2002400680f7219602641c186b31c4a53ec77c41f783be0c7418d92630f82464481582f8820b15a41a08357201a04142cd8797024e193c2b4931d0e3a4e140fb896508662b320fbd3471e4a07745358a7114da298c53441058ad20d5c806863125ba041423783ef024e07dc2de9347248e3c940ee8a7d220629c2237d2dd0ad20d5c806896508de229ca2c8b0903962524781446f959a25940938433aa0e0fec7924105a01a10cc08285d114fa11bc093848f157d11be4539459161a212c4f6443388663fa405d4433891e541a1bac87705f1041696e83750ad204141f7c8a70b350416093848f155a077432383ff2a22483430a87650ed61bec3a38745053e15dc073810506de40f42904375a01a3fa4093848f14d10d5e327900d0c6231ac0f7948b03e2206c00580170036007c0d7809701360c9c821909109e6105c286838308cd0d068068a6f03ba15a41a08aeb06ae31ac577963f06e90d5e1a0900d14de07742b48aeb0b362ac498e8ac307fa0d5c2b0967686af04444af8f248683403453781dd0ad218c42ca8ae71026277c2e386431bee4cf49e780ba83bf40348e595cb08ea0d5c0ef84c514dd077e1ab847503be572c8e5900d0682253c1bbc3ef12f10d061a0859506ae11d40ef95cb201a0ddc05d8fe900ba072c2198b6714d227ec9f1443383de50bc6cb4377ab964034125834106ae11d47d3900d16ce2e24456871915750d06237835708ea3e9c8e5900d0e3e29bc53e8a6906823cd43c7873106ee29b21a0c357239640345378fa714fa11d4534888d00760dccae58cef09960d046f984328e3f40348e58fa72b96077c23a83570e3e11ba262c4c512b51c7e38f83ef15de256cb1f95e487df03b41f7471f957e25e4af284e585ee2a02237c35708ea572c80684e514f10fbe1b9847d286a3b64a238eb286af0d5c2378475201a26241f781dd16590d5e8e5881718ae0d5c38f81bd0b2a077c7f4805d01be072c748481786ae1c7c2ca81df037a3a8c78a88158f82464238fd1cb12f2385c244847d13610d5e2ca84752b96472c80696090e3e25cc4df837308fa03b41ab471f83be1c7c7f487f781be365a38fc5952c1211d4ae58fa72396403438f8b77171a2e141b984df08fa3d4c8bb8f5a8e3f21b423a471997c20d6c0af871f06211396262898888df1c64ae591cb08de4f242728475201a092c6f681dd1a0a25e238cc46f2396572c5b544e5a01a472c33881df08ea11bcae593c909ca30547f4851305d6205c467904508fa0dcc06e8eb289cb139423784750ce2472c80688990ac2305417594f30e3213547e6882111d11c66467888d11a11ace7b888151ee9139635991cb2b9611bc9e484e503be403475194471d9e03b45ac46b39f4e472c66f44e59f4e472c8068b7d1132305423e847523963e9c8068b7d182a0dccae587f688df11d40ef8fa72396403427286b316fa11bc5c6853912ea1c643a8872911822e2c8ad8b7091833fa446b446f89ca472c7d3900d0d662df423a95cb182a0dcc3fb846f16e11fdeb418f528d6713948068c150fee13940ef8671239640345b18c150d662d5c1fe834f1e991ace17489f7208a461c5ba8b7308021aca44cc5f724cd205e17488991fd227e23fbc4e508ea223480682dd11923fa407146b389023fea272d00d2b9611d42fb84c509ca166a313cddd126d07ce1c28387003e07ca272d5cb2396189c4bc4475ab96472c35987f709ca11d464d8627ad06205a23ac627201a472c7d395cb03be1acc272859508ea2d3c55888c105ee2eea460d15318fd189eae587f709ca19c43138983102d11d668a8d331a7e329423a965889cb139417484e505ba2304ae5898691831394ae5900d076e1acc27281d709ca23040de81df0aa61e344b884790d661394ae58fa72396345452780cd1422400c62184cf1241284617b8be492e33c543e081df23223a8a460c6b303be572c7d391cb1a52343c69d916119e91fde3fb84e52b9628423fbc63111821fdc1f3836b1bba037a3fbc8c1239640343fb908316651fde35981df2b963e9c8e591870fed230680695cb0d66077c7d391cb118223a48c3850718863692474cfcd16652306460850718863862460d0b9230e03723fbc50718863a9202ec6310ad6171c1ad826d00b91ace7f484e52b96190617588e889cb572c56d95cb23962ba480691cb2b9619c431281df1f4e2c4c53b8641118229dc06f80ed1aea11cc73f84d909be13948bd80bb26a22bd2320c40f03be3fa409384df1fca456a0efd5cb1f4e077c32086b312e22c4c3fb8b0f15163fa409384df156a4b745654a8b8c82572c48c47f78c82572c48c95cb12e2190455c8adb1f4e2c4c3598fe92752049c3fb8aca92e31904ae58631123225c46ee8a1092e31904ae5897101ae32ba4b8c6412b9624647f486b3239625c406b8cfd1e5e0ffc23c8f5892e3165462b836301ae) (ReplayFast.packedGroup 6 0x366c6b983b507a236841c88b46806f193c0ef900d0c62142c19b808f01320fc401b810501ee1dec58081fd86420be2082c41b08c6031cb0187bc806f50bc01b9270814715943de4093804e037c6c9407980f2009c80680a3020a07740688ab103be40342c383451efa07bc3d081f1103607cc00d8197012e046407d8db31dc2024c71a8dbb1c1638046f58dc706e202d4027820900521a740fe409381a22ac408180931b710d166fb81070206372c9fb8dac820b29bc06988ce814701e40ef900d014629bc0ee8587020a364c6cc8c6b2c7e2bba082c02701bd028e558802705d6037c6d18489122501e65748921004f009c03c859301464ea40824299837a0d6414886f10de61d3c38d4105956232dc5748cdd01ae12241a78da3282238aa051c0790b26009c2ca93a906c6028c71293568147164c05180bd13cd01e6013807908660d5c96e8104822f498c0838b00820b193c0ef900d0c62150c7f4810502fa060c3d58b531656050408b91650b82524c26785b1048a11bc9c941178c6240340ef854302820c743d5818302fa2d4c59583210c9e16447f483630396045c1f380c1026e038400583450d9e0eec2dc824524c6257c14c956918d10eee20b95bb286e119a1a2d00d051505068488121818e3c2208bcb530a86193c318811702424e4c0988589048a119c1a28cac82632c0c9314121899e491c20b90870ebe11942d3858904a1045e09981310242105cad0811708ca18bc14584bd08b216e2090d393083600aa082c10505f2193c2a18121201a18c443b83bb028218bc33b84cf018e10649e641219dca193c2c8900d0c6245942e084cf083258c417c88770f0e048403384c5075a17a481d8fcf292513162e0854321fe55e42db85e9219e3f3a20cc5430b023e742d841058c9e16442a18363020a403431880d1018246449c780e10016414414586cf082e10642e08ebd0456094c23790ff0b9e16047129609037a154c42b446f8a8656ec2d6858c883318c4327900d0a8603042c880e100160a2c36791911fd204141dd84192c12320c2754419837a39c2082cfe90b2210643189507020a13146ee81cb14be06e46f54419aa0e164423785912a0e123c2798cf719624da420c44f3aa0e123c1b193d307de332a237cd2b1e5e257c1f7c1bd241d0d5e013843308de166c1ab950719fa33441a78f6f0e4e0ba438783ef0d3657346974357804e11bc7f4835709e514362008c1a86af143463f8caf26d20d5a286c4850a1a4df4638450d890a0ffc71f44f39986326c1fe84eb92be38fa237d31d0b3510ce2378b0f1572166c56d8489263a10cc565446f8b2211bca838b0909d60d8c56e8c73091238aa275cb092a0e18c4262848915b913166ee81cb129237aa237c59108de582425b8fe91c7e100409344b789122b62237d2dd08de3fa423ac59106c64e14b6b8419237a3da2237c59125ba0d8c5568ac109120d5471544198b220ebc1a883631ed10dd616e8be480f32ac403c8fe906ea17342e481cb198e123c6f584191b0e2b9a20cc1bd14990dd626a909a820b123c0eb40799fd2009c03c85911562315c1b181050faa38aa082c48f1c7e10041fd8cb880f32ac46898cb71a160ff41ab40278ad201e42cd8027020a2ac403c8569201a18c445585cb279e315c4f581ef1c7e37dc0ee8ceb16e9009e7f480790ad2166c98e81051562009c1748a4b14720d5e2478e3e820b01e40138569201a193c2cd835708de06e41ba931d020a0f9ca93841924861b5c23141058c6240342b4864f284e166c25b847503be403443b813f020a0c9c815910f160237240839262820b50740578104896f40342b4859b02fa12dc07b8fcd221e350225bc64f201a18c423ad53708ca118c31794bb24850dd603c835706e9106604c941d070658aa1ddc41b201a115c07b941d2c550dd62b4864f0b364c7420b841b0c5a18a480686310b7a260c23a841906ea43746a082f9254a0eea20cc5bd263a105c20c86290c9e40340be8183087250dc2d892e717710dd62b4859b096e159c1ba93d8896f00c496982f888eb16f432786311b5659242b34357a01a15a40ef864f0b3618c445589eb2172172c23a832106360994772853d06ae44d425b91cf234a106420d80991f7e32842b344758ad2193c2cd88ab201a27ac3188ec108ea12de29e862f29760a2c75580c7286511d62e5841908364e24498802088df548c2b4859b07de11bc453950c88df166c523931d146210ce1fe8e3e87df166c244931d1fd228e471f4357a8fa43d49d0889e86835acc06b957080f318c49d48079229e16541b1834106ae0fbc13684b687df40340ef87ab09a6133c33b864f2c5603dc20d845f08de0fba1abc341201a077c3d584d3099e19dc051859506c6119ca1b83572c5610cc237c31d0306459c81f860a8867134c267867707df0c9c3b8860a86af077c8068321063609b413890c11fe6389417c8dd118ee04f44ce43418ad2028c05e8680820b21dc36b80f72a0604fa05ec6b925ad028e327900d0c6254a4b184079817a028c006900d0ad2007c0f78ab1275245dc1c391a72792528404492d72cee315c03c81dd2cf62d5a05ed3a9156238942ca8362814716542b493a915620e1405196891c49028e8e39672804f04149d48341020a3fa409385950ad20d5c327900d0c620d8c9c281f7004e)) (q (ReplayFast.packedGroup 6 0x9c3188627006f037c4bc8959124612246d14027804e00dc123810702090486a83825713b104162a180df020a077c0cf8161024205020b0c19f020a07e480680931c6219342c887c1279a16240b085911bee07dc09095e0833f04140fc864d1c62067c806962f0b22083c0e5930102423e3c46d8e2b0207040c6da420f9d1e122406a83551bd610dc7158f8f06c507e671880df1b4605862448e8e828304c42c4953a8243403431881410242432c299410581be067c806864d2c5e1644318812702c21f0408285810b12083c0e58127270a4c040fc8aaf11fa461c9818eae841f40342478da31bee07dc04990f52bc2560422d8b96820b4f343168417020a38940fcc8b304363e020b0d00d0c9a16440b086290af64f343de8e251c61058609380df201a19342c885930c6207e4107811311663e0414b843902c20504977818c852f193431882f902424f3420b821b955e1fec559420f891e368c9be91a883f3077c09380df201a18c42c4813108b607e42478e450282376c28c8e3e83f3077c06f8589026240340938631116605d49c288fd03f23a320cfc0df0b22582425b819f1b45041e01b8027020e067c2c8960901be368c244891683f30c840a0857d1601067e2c89218820f009c0cf88fd020e0d5406982dd11bd041e0138037048e067c0fc864d0b224034b17820f260238ac0838dd283f319342c8900d03be58bc049820f26021f040de831d2122086ca078e1d1b6a1b6c14b81f8843723f41aa8ef6841f077c0de82e9114623f46f5820f0642086c1b183690066501a107c1bd020e37220cfc027006e091c1ab864d037a154c36d81fb04ae094c806859101be58bc6c881cb0f824c046cd820f0b9a0d840cf8d9d1ae642d46d0436186ae037c0de85530db607ec2c08da70bf23682107d00d0c9a164406f962f037a36449808d9b1b46083c1c88da086af164ca8381bd05d64bc448d4345837a083c2ac828f0ea2185c140872908562d22107c2eb041d091e01388e0843737941c88de882630be41908130842f06f40dc8a3684134f7c54741b592ca2c3a08dcb011efa07bc0f887f9211e002cac940799ae6072c03c8e991d2e3a4c1968e9480f310dc4fd81dd1cc101d617b95e4806f009c8068079006e082403a81b5023607f62b280390396554c2cd41b580ea00c40da8565294d06d6104900d0237246447e809303ba59da049ce4b119a035c4564075823601d404980af04da087c2cd8d412b5a426a049c1b50412046c03a9263201a07f40569091032a00240498077043649ba0dac20901a204c203ac11b04120344806807524c604c40da81fd820e1e4a0dad2f90012424203ac1df201a0c840578075066623f40da83bb1c4906d606882f88237226c0ef811b0c9e40343188bf70b36172c0fe8217036a3504123853d0c5e00241b08417299a373407b41b5841206d2123c1df0c9e2fdc2cd85cb201a1eac3188d410a7a43ec6068247004107f60ef80d103f9046e08d948317ee166a08dc20901a204c4318900d0c9e082408d80d1042e0d1400d801d0836081445188fd0136498c1c1862f123e14f41c692190f7a323a1a2d091022e1e4a10bc62d018e52ec1da93cc841340347be81ef0f4207c440d800b010e024c3fc811b9af2228a01bc027201a00dc7be81ef0f4207c440d800b010e024c078c7f91135024e03a908f00ed00de03c864f004e40343188093006e03c408d836d04124f3423280c706890826370841b033f40340ef837101be18c423382f9015a3e6a08dc0f1201a077c32780df16020c8408d93cd0c520be4580900d01ee025c0cf826d1135067e057859b04ee52e42e595ad0acd046e05780530c9e002420d94b500ea117c2e6826d04ca085c73a835681e340340ef864f01be0824190831b0f5611642cd826d04e2182413486072136459c08d801b083650cc22f80f11f96067c75485b521760e8426b411ba79a10cc20b811a88b340340ef864f01be082418d83210c6211649e68433082e51f408dc4630f7e046cb48446385f205ac6d28533120224a44af8e3a88b314f4123443381ee0be2123c41b2c4d0826806864f01be18c4580820906da1164123846708be18b4219424786da403406f846f048e443c23142478c9e157480696310c623b0411383272712091c0b68715062111be80687c108c7432c17c44598c9e40343188f9b08710db62b1836d039510ce318864f201a077c1a2841b06e342448158326868b4d049e6420981be2c04042820901ee106c063934084132c046b984650c5a04146cd8d9d1b460cb46d041058aca42aa01bc02701be009c03c80370c9e041422b845b041240341a28877229a13243188371003a031c05e862f0b3615746a0437183be4034848902b1066166ca5c83d10a66135a1a2c631068a03dc04c952907050d1600e910f07062c0499886092d35082680681df0776115c327863104120dc403a80af06890eee004800d076b34e407b4371a01a077c104845708b6193c3188345063609b4132821f042e3dac1abd1350b350d1658083271f7a00c481581cf018e4282104c32102ba42440568b01031a00243e0910f00ee1344a5c410580f2009c01b809303be403431882f9063a0c846d98b011b46362c14b8105015a00c497c92c5212e08848c384d11f36257c9c289cb27da3692082d14d1b3e) (q (ReplayFast.packedGroup 6 0x403403b859106c603c447e809311b611f443840f1a01a009c01b810700ee164406f80f12c120d14534954d155d03c608d802680ef041c013842f201a03c47dd838703e64f241c28089001a01dc06f842f1332046c92480928243037c09040f181be009c078812192320e7c08dc47d1b4503c60ef80df020e00dc013900d01e2048471288fd05f20c84962811b29ed04869a6910903de02bc0e6843481e3037c083900d01e24d340f781df020e00dc0e6813081e3077c06f8037201a03c406f8037004e40343d08e25024239ec5a48473043503c607881308243024c48c81dd01da3b347648ec71ca60cb476541078282139c10781df020e4034013842f028213440fb82f9064200dc0fc81bf0c620584350812127c629a2107c20f01bd0486076924902423b0a107d00d004e10bc0a084d103ee07e40df8107006e061c73884e702c327ec9248e7313b10506013842f201a083ca2d863102820be43c2867709aa13349998f9a8283050426a80de8283009c0ef8107017611e4217900d041e516c0fc803702824ccc7dc8507048e072c14a93a90f5626d49318c6b132605847f84295839610bca2d8bad052d05060a08247a63a037a0a0c24703f2072c013842f201a083ca2d8107017600dc06d942f02820a5a123c1070176009c217900d041e516c12381f9039611e401b8631248e0a5406183c5098e43bc738810513f5091e0fc8107004e403412389d513a641344f6424783f2072c013810708f200dc80682471ce227ec4a681bb01da1a8c546424783f2077c01b900d0642404493182451af1083e10784cd22b9083e0fc8027020e02ec23c820f263a072c26a900d085e514c01b82471ce227ec07692491dbe044cabd4247804e02ec23c842f1396091a14bc4791ce210dc4fd81751d7d083e01381df020e02ec23c842f041d07e60ef8107004e10bc8c389d1017611e45df84d503f2083e107872f1ed6091eabd8e44841f037c01380bb08f2403412341f9977e135406f89d1230e1734013842f201a18c40fc4107820e13445df889b1fd2041a0fbd3f728b614ba0dfc4e70395041e0fb8107037e00dc013842f201a315c14b820f06ae0d8474c8093123223f41b981dd1e3207cc78143618372228c6d143578b261644b278e991e1e228c12b91a8841f06fc0fb8027085e077c8068321041e164ca0e80fd05f1083e0df81f7004e10bc0ef8c57020e0a5c01b900d103604c480681df103619b4013842f01fa516cb34941d2636083a14bc027085e40840e58591070a14541ab41f7837e07dc0838027085e077c80686310cda0a5c2ae836106420be41b5d38109de18ba1b0c027085e315c8068843048d0d5e62b82d99c4a086a14bc1bf020e07dc013842f201a1f0407d8c57048f368c6dd80ed0125086e47e8da283ef17348c38107037e009c217900d0c6207dc0fcd45b26663e6c17c41f7804e10bc0ef900d03ee16443368c5703f2083c10cc24510360892107c037004e10bc0ef900d24c60c847228c43163a0be41b980e7289507e601b8027085e077c80696691ed659ac635831b086907de01b8027085e077c806863103ee192cb348f6b0a124b6418d8c6b0bda0e2421a41f7806e009c21781f7085e48640de8c571bd507de0fb81bd1a12315c75d41f7804e3a6423984791e5d041e0df81df09aa4c74083916d230e01cc190802b0f82573a083c1df006e4c748068027037e13542179453020e07dc0e580d71e5e11e47628b39275203b419089f52d822db20fbc1b9037a2912083c1cb085e041c62b8e98837f037c98e81f709aa009c217900d288e00dc62b8bbf037e37aa0fbc0df2322443c45587c0837f06e44fd92492a49050601b8027085e077c8068321190e3f240f583810869041e0de8eac820b03b46dd4037806e077c013842f201a037c49181051e1a041c440887f111e222c076923d269e39fc26c88950e5e3daa083c105004e3c3401b892301be4034175842f129e02ec07681751cfe4fdc7464105806e248c06f8027085e40340838105037e253c43f80ed1aea39fc26c80fb01fa4fdc0a041bf806e18420a0ce550a5e002404284d100ed041e01b802708e60416443888a806f009c01b847d12f100de01b8591020e009c80681050282253c4b1895901da10bc4bc834f286a0dcc7b38ed91f9a03ea0a0d5ef004e403416e814101da25aa0a0c0d710061cac366810a820b00dc2c88107004e10bc806895712de26a44d180d706ed00de0838363028204148068027085e041c01b819f81f65abc0cf41418282041c0ef8027085e40340df872f22f6511c07d80fd28a6516c421813f003a0f4c04b80990cee3dac10c83ad1af506fe0a082f9020a041c1f3836b006d067e004892a820b009c076810482c303b40df8dea820b40340824141804e10bc80693f71b7603b4082c2d9129d00de3838ed6804f009c01b895b05ba25fa01bc027006e184408280371fd2075a082c037004e0414af741078c62189a082c027006e18c431389af01ae25e4247864f201a0ebc1fd834f0fae1c9c387839306de58c408294051d6d04169e98978806f009c0828957020e049c01b859512f225641b193d2806f4034327803712ae041c093894f13120ffc0a0896302c225a43d9895d12f2298c4ac416199b20bdc4a841419312255c2c8847512c1041e7f48036820b) (ReplayFast.packedGroup 6 0x13a1b0c2970cc220d416e865885f71ddc1b0836b05ba0bea1b5c7cd05d21f721b0d2b30e6e013402890b9009e0b7441382dfa22620b2027c04d00a20b7a024c7770e6e1c0c16a8297009a01440248045009e081c3e9834525660d8485c82dd05bd013e1b582e9052e01143bb87fd0fb21ed429e86e50e6e1b8c14b804d00a2204402785cf036e16c402d83a505bf1fb488987f28093012417482df0fb9012616a836b25661ddc024837705ba0a5c39b8703009a01440258827222620b4267837901c6445c241837110490de616e8051009a1cdc889882d052e4f4403f861f0c3a20f46228ad710490dde3bb8049052e1cdc02680510fda444c3f9837727a201fc30f861d10163114a3d87ea86ef014402687370fda444c3f984cf0e060a5c02580bb222e120c3f58371a28a01cc1d2834b21ed0dae3e682dd0f9101261a2836b0fba012417dc2df0f9101263bb82970e6e0124026805105f6202c904837909b202ec25591590fe642e43d242fb8eee1dd47c287370e060a5c024804d00a2012c17d80bb222e44c43f5892d0fe50bee3ee863327a20bea1b5c777068a0b7437187bb06d61f340dc804e86d716f416e870306c20bac3d443618c6622ac9e788252232038a109c2dd1079013e025804f04250a5e14b88670fc60d5e16d87dc868b20c416e87fc85ab207c16e87e2852f0a5c16a8345052e0b54013846b06ae0d8437287a52136035426590070fe50d86013846b0c622194a8580d7200e0bac3d843578f5a1fb21a2c86502210a5e1a2829705aa0d5c95a802708d6401c1b080d50f4a0dac96e87ea86d7009c2358051009a3fbc1a787e686c3014402691130e721c949ae43578fe60b74416434590de0cb60eb8126852f0b5414b92b285f70b843d242d5900e0b7441c42978c622194923408d9bc60232002c2d51176011414b866107ca0bec1968c25143a2cd460991d10b8218f41fd80050cce30f43bb877d0e0614dc1dc93c1187d0cb645d80450c1a304475c921685f7011433083e5117630e490b8f2e85ab0b6c17188bb01762a0c022860d23310b1ead2829f899e1e2cafb840a852f081c66395bd090613b214ad4f50089000613685c70c16000459f4247805e3f8a110c2fb18f9083e5848ae715b2598c564408d80ae0164046808f1af5050600381408403379ca0c81f524c6382448f41f99a5e07745c341f78b8e09b4800835a83e7171c98b8fb30455077e836822a837f007c0df4141802e52dc0a041bf8b82152c0df41a98b82073c0d481bf840204c20cfc5c704da4dda0bbc26d0b41058647a8e5e828319dc0e79490826f01641d141318b66562c2db412198f22b1208dc995112605dc4e441198c6642242af8e40820b075c94c40b985aa041405c410789f634c4a0d4105a62e52cc917929e81730b54a5b80b9296614f49f991c9042a239205cc2d501721654082805b05fe2aa2082c6570b86159c315859500b657d42c7810525760b1c2258e25189d04160f690792d0903c699c942d023102e6a5b858f262e0e0c00f800d0b860e6c29f85670392570c7d991c880fb4c7472f4079852201de06b95bc80c3114489f403794e619547288b2b0bde39d2017c17d064d009e030864d006e15f42c4900d03be54040178593020e01dc2c88363004e10bc62b86311c4a1e1ca83960906d60be471f831d0642308c6d98f3f06b231da01bc02f00c2041c013842f0b2219348068631006e1f040e580fb00f2088410e906126ea36a492392c505f101e6013842f201a01842c880370f8203ec03c4037804e10bc0ef807700c219342c98037201a18c455b807d270213bc07e857f1766507203ec1df006e04c4017c027085e01dc0308c570b22041c01b900d01be205403e8137027a4e3c017909b003645cc828926280fb01842c88027085e4034a238079820e01dc1b18c57020a59ec7158b5b168d018603b8107006e009c0ef900d00c219b403c807d01723cbc40180d70e421bdc0788b4d19361924140952081e310bc08d83e7280a03c205cd00d03be009c01b810700ee0184336807d085e315c31881210282541c175924928a245ec27793f7017224249ec90dc8283048480681df004e00dc083807700c219b403c807d085e315c1408649085e03b49be814103ba0ba414f86f92882308c5138f2513d6567a0a0c50d18fe3b7406b94471d6d048680681df004e00dc083807700c219b403e842f18ae04845a7937d171d04860838027201a0484a838b6d16ba33acb2f4121804e10bc03b8c57201a4df460a407d885e315c31880bb00fa05040908a6914d629e4200965e82832c3c2868e3e824310bc09083b32a0d04869a38e3e80fb29b456d8ac115ba03b40ee83ff1dba515c79240798b3601862ca810706c6041c01b8027085e077c806863100c245eca2384ef01f64fdc0cf96af23f2006c004801d024201f447e81ef070a01e2030c027085e01dc62b900d00c205040e588eb017a38946dd80ed14d10506013842f00ee315c01b900d168605846f54061804e10bc03b8c570bee18c40a087c1039623ac8c880bd1c7e389410d82f9024645bc6c48e3500c238aa0a0c1df0cda009c217807718ae00dc8068631168605047129529070905062178c572c12410476280ed13e503c62c883851c4901de7f48027085e403403b93f728b614ca03bc107004e)))) (q (q (ReplayFast.packedGroup 6 0x495438584b701824e3c09c882107b10abe29d843f0b92163c21d80bb0cc2125c008865b06ea1dfc3a2843d055e142417c931d096d0abe29d8633055e13bc8ef884522fe317c4118420887b242c1ba877f017610f43308497002218cc3a284e5115651ac28385092d42477c71d937d11f9142631981710a3e014499d450780360a241578edb05f24cec8af443d8fe21fbc406843d0fd110fe2c7843e89db2a0c4a88a0d14fd11de65e8a82887f242c21d80bb09da196c23b8ac315822a0c16d843f1bf22a6223bc0bb08ee0dd43bf87450efa1a949af44f381764d7c48344ed86ea10ec23b80bb0eee1c8c27684f30b1e242a279c77f0e8a13cc26f8869204a2b02279cad315861aa41a78ab0887710ec245c8a7113510ee273843b06ea1dd47c287770e6e1c8c24584ed09e62b0c6768ac489e70dd43bb87230876139c24584ed0eea3e1439b84f315a62b8c92d8769156113ce6768ad526c62aca276caef15c22b449b18abe8917132ca5c443b9da601fc319865b08762cec2f3863310ea2894158920086eb0dd4332863b0916131431c8ae9290a56aa1bac4c50916199431d8375290a13ae171919486eb122c33286390c760dd2262c66920963384245c669098a30dc24584f10cd211ac519879c89cb071c879805a891719a4245904b15c2412c93c84c5898a2eac33444c5a0964e7cb628668897b45c497a8e331f9606246038eb1064512ee33b853b0ace194c25e84bb0bce1a44347885b063612dc7e690cb24a112f618f80b1253a1a44a4890c0897714ec33b85670786563a25bc63309750a2e7e6934d05150fa62728abe809301241f444ab809239ba202c049080911e60248dbc88eb012434c447380921ada237c0490d6911b602486ba88cf0124376446580921a7a231c0490dcd11666048e16889b2f2c07143c1975e2b5c5d841c1838215343308979127606f4557947b155a1d0c2ce41c1889a15340898459157e2abc51f947b155a118c3748ab307820e9448281c088c728fc06888fd2bda13b222cc45920960b743bb855301ae2ec222cc54d02263214b6280d7117a19a2226c44d0a9a1de2226c54d0b761b442ec81cb042a182a21cc23f057910de2ce816f0b3d10d6226838088674d1c9eb43f989ea23fa1f2caf92bf50a661ac81bd0532185430b855724d2389a10cc7a104310efe8ea8ed0877715d4b33913a876b53e41d9c3511eed059e0b281671ed50eb671283a38cde03a21d0c307059501761a2805c873f0d141ad4393804e465a1c6c66f1c690e26635837b83ba19bc6f643799c2a0d1633780268537009c16542958cc20daca8382951566163c64986392c2a09b44bc92d50eea1bdca7a8b4b0502077440c829a85f70bec4524295852a0d141bc8f010e750de61bc911505fe216cafa8607048d0de63308045059e2bcc37f8d0310c633921a2c34515e50dde57b837185ba2fca1b5d28d250d0d860438089223d0d5e06b9258868b0bac49242fb85d2282a151c2ff10b60b2415142df85ba2ed216ad28915f50a5e29e914d1d560dec8d342699092382a125c4e90759084e2229380841739a4105820d1e15082615280c72121068e303827482830c0c8b285c104d605048e696b72bc616d4311969680f716f443a84b10cf101462669092809f192c476404d8f961894192832301620134027805104d2421410986950992178c8584051809e01343298657049637b419283230c96186c02894b90cf2172450a85630201014603f825302e2192c32b86530c6a1334267805100f6489c33387770efa1c8c3528f830346532c16e80bb04c229aa0d1c23304c22d5c8ad8b5480f7076c5bd8b5f1726068c5b783ff22b611b41fc405184a6133c329805103ba190432984cf0cae28241044051899e133403f864b131226f447686690efa1a9430880bb04c2255a027c04d0ca6195c1258ded064a0c8c058864b0c36013c02882970cf2133403d8be11f4101ee03d81cb020211fc4e681dd1296399214bc6530646192c82a421389fe41da028c6530c96186c82a9246809f195c325927f008a29d416e8b28809b194c19183250f96192c02681812706166402686530cae0c940c3824b0c96013c23f805111aa0b84597405196ce262a027c04d09ce0c8c3e5832503024e0c0588101009e52e42938e06809f02c4311827720421e6a026c04d009e0c8c26c8695064a02c4860404f8c9601341098f390ca6195c325824b1bda084c1928171009a013c02881dd13fd084e19281710ca6195c026804f2ba20c940b886530cae092c026804f00a2084c6f681dd29dd084e32b8653064a05c4026804f2ba202ec19286530cae01340b8804f2ba24ee2028c64b0ca611fc0288cc70f862bd2028c6530c9611fc52d87c314a9013e125804f149e0ba4574404f9bda013c4a082e912b5013e0ee89f705d229ba026cbe10c96194c2cf404b879a478c59181468093012c1ab804880970b8c024c2970092013431e87d905ba203a024c2970092412c025804f1015012e14b804905aa5214025404f852e01248258212809b0124332829680974b54400404985aa1ddc02482fb06c201341a292b5052e0114a7a85bb0e064acc923861f0c3a012c02782dd107a3114412404f852e202c62287ea8097014402583be809b1ddc39b804d00a2013c1b582dd05bd0dae39b882705ba) (ReplayFast.packedGroup 6 0x4ce5d58795046502fe82f8130816f00bc329819d133d022e8109606805f02dc017817d060602fa017c08b008a00bc756404d9a2e2014797402f805e013205fc08b183901b69968692809b02dc00085c1009a0efc19380bf23da17b41d386910d961a52026c08b0cc20b3c05b81830b820c8c132804d0202524426a815f013900be103802f0116011405b8661062601b40c191a1063a3b048e696b7006e336c1ed815f27ee126c09d81331e663b3c7768c411eba3cc401e814f04621192036c0b7077e056c036815f81124594b5b861b0c3a0652036c0b702c201b403983bf02b6000433b815f0319065634783ed06b906360df818c82c302dc0008bcf09aa058409f810111d600d40d4418d874e00820b0c0b700022f3c26a933902bf1f04080415ba3da19849f4402f811602dc00086610f5e061c017815b10c213d48f693cb064d056e181961a805f02dc3d7800111de00bc0ad830125422184034960a82b7198405b808b2c3500be0c384d30f5e0c0c01796d52839013618f832123aa38f432a804c82370cf41eb40b7820e022e3bc86612aaa1682000c11b016e13ec26c800100fe022ca7a80452036336c119904702e220cc34692d6825b1a4480c91cc82370004a2e4107808a239a045c89b099e02dc28084ff020e022c2e091dd29e65adc8e68690811702dc045800111dd041e05b808b0002041c2e088ee820f02dc0c180010116041c193868d099e13ec03f92470c3a16c497f936711dd041e13588ee8117133c28084ff09f601fc1f283a50b7e1e142f7808b013a01a41ea40b7816e046c04295f1000202dc083811b11de060c0428e590b8247b403381df053d046e0838e59239a394434a86251d6a5ada083c3a9091a54d205bd209008a0004473409f8caa50b48e981071e86162caea40518caa18cc27485a90b5a16f42f395d52d7a36dca0d40018c6601440008563248d000603f86610942037c02881b700fe18cc3309129013e02dc08d889b00023a8c16783750cae48243bb877f09b212bc2ae86ef0e8a18bc119827f0a3a45641488f8307fe22d208dc11b2352000444d411b816e44a403f86690efe1d1408d82eb025a02ec29180b8823702dc334877d0d4a44a403f866111fa243c7ac85fb10be0b3a05cc8b501aa2b0205bc07f1755027ea5c889a80a318cc028805a806700cc04f96d9042a472204fc04702c102460e9895280d709bca4e4033806622ac03540338b2a163c023816f00b600cc05b809f001e42e49d381a50022125c32b95f514ba07b4931826f20ca48b494786331c4a15bc2ad8fcd0542024205bc033017202da019c595008e0b342e5858f247e016c2ca858f008e05bc2e580331bda076c0ad87c70236003c11581a504de4194b1a81f2823705bc02d85950b1e37b40ed811b02b737b423f81dd16a22d7c1fd8e148237016c2ca8047149100ce6a0805b0b2a011c0b78033001e452c94f40338066557ca5a8b9d0236373a05bc8f5013f35c42ca804711f501ae72f8047808e247447a800102de18cc26b914e808f172c136860b008e45f403585ad17ee15941e840478b9618cc33c80471bc6027c136860b123a23d42ca800102de08840ec8be1106646744e38c8720fe3edc83e818d18120544a64821b24be389204fc5cb04da17743054047a5ae1654167891d008e09245f0835b02be0c42023c91d0b2a23d40fb85cb04da18cc1138679079242a2000c0010b2a05bc2508458800342e4000816f063a0b4c16482a901be5a82000c63300a242e40cf8047032a18cc02890b9033e20cc13685cb0c16000427e815b0b5a52f2000c5cb04da05bc85c863300a22f844198195033e163c8e18fb70b2a10bc33c83130bee081c16284f9096600047b6809f1cba14f45fb81fd0526302406f8cab054a086cb3b8e232d2636ec11b82630dd61b0c91180b7016a3a1210dc0df04350b162e5826d02de42e4319805117c206543058fb70b2a105c0cf8e5d0b5a34c47f341958c66014485c819f10662f842e5891d04da05bc16282c90022125c06f8fc9190e143c305858f0cbe469c2d68195015a2fdc0fe82d8832b0654858815109910b4e2ca82ce858b165472e41f7859e07da157c5d10cf614e414984c510aa49841698f91061a1df442c87550d4a1b54429932307be02ac23c428d8a0a431ca3e41d3aca6299a0d2c979137227044d68f45134250820ced29f2db214f40ce968d034a3f64842419d8b2a4a7c2c785c30c665a548e48e67033a4e9a0b5c74b05d20ed42ac91eb12f225344ac906b12ad04e6810910f084103ae09c884101d64c7409c83750eee1c8c16e81d3178605ac5e241d382720dd43bb86ef00b606dc16e80eb0e460a3414881d30b1e0aba0e9c3750eee1c8c16e82c50c661dfc3a280d72b7a2ec45e891990b96074c9e785cf01c6216c43484df17b90b16307863b17a20b14558428d82720dd43bb805b05ba03ac29d86330cb61c8c30b827f0b1e0abc14684292b7a2ec44148bd109ca07141fe8edb17a631944538f2e855f2f647268be681d704e41ba87770e460b740758ef711c205ae20793068273163c21f890b027210ec05d866100220dd43bf874502d6482498e84d90a3a405420088b282d701f421f4139887610fc3308011055e125c29d865b017618cc09c921102d605747ac8f5b0a323bd209cc5c90c66)) (q (ReplayFast.packedGroup 6 0x4ca06cc00101b201f4000919901b200040a185d7013e000c24185bf06ea1ddc0008073100a448c0a695152b55053657992030225050e06c809f00020b7407184832c7a175c502921681b3000405b80d90002027c082848300460dd43bf87450efa1a94000935f244104ce119963d2332183405bc47705c6458a04fc0b7009e027c09d84d300024daca5c8bbc816f027c02784d3027652e433080b700fe0c1c1b093c50b2d02de2698014813f013c04f813b2bea0c1c0118d6702de134c57284071e02531c7ab809d2bee019ca84409f8cc21db469b8436809f000472f40238c36008c0998001009e4f4472f404f82660004011861b009e16f49e7889c809f04cc000804f013e02dc32a8ffd25da11c499f414185ca276a099c09f009e02dc3258acf0266192c329847f0caa2bb45858911157904ce3258023114e23b2027c133009e000401186570c3605049e880e5283d0506027813b8002175a099c0230c3616f49e7804f00022362027c0230c3604cc2de93cf009d02de32580b7261602dc00092cc816f02dc06cc001233102de01180b720e2192c95f40b7804601fc32586570ca6195405b847f19d22b7c5b78cf924ca26e205bc0b70046195c00080e509a6186c8b292cc816f000461d409f8046186c59d4023827602dc0118a9b05c6027c09d80b70c96008c31a86670cae2a6c79780050caa2b4c56c81390cb20254560814315aa136c37e8aae812b1df43528a0d12b1008e32b813b000a02dc04f86530caa18d404a80d90bee199c3be877f0d4a1d14011814101762c1c5738aa31592483413088690a46083c2e7825304b2136426d81712ace4eec16389e4828304ec05b8657000a008c62c813b0cae001401182dd0caa2f8c353813a804718d404f813b016e036433380950caa050405d84770efe1d144348523029a0ffc3be86a50eee1c8c381920d04c2173ca278231014e0c6443a87e1153a0e64239915b222e36fc0114141812a04ec31a809f016e036433387770e461954983805b036e103c92c8423188e0b8c3548c2681b3195c09d800501b202dc48581391e35036609d8657000a0b8c05b941f016e04e495140958cae04ec00280b7013e195431a8141012a104406c86670eee1c8c39b84270696316420885bf02b5036604f813b0cae00140a08095082202dc2df86550c9618d409c86590cce1ddc3ba87230e6e1cb42138429069603640a7815f05c63f74625415f91a627c45bc4095816e050c325809502724a1432c4095816e050c14a86530caa4adc68b8d1d1a0631441b9809505b64b420adcc4913e223da0a7c13b016e04120a1c6230c4a104c34391368277192c09d8adf028219640a1814f00662c2a0a7c64b12ce195c329847f0caa2bb453d83bb1579050e3258a148283192c32985f70b3d04ee0eb864b142a013c09981430276050404f85cb2172192ca4d864b0ca611fc32a8f93029e598c9dd414f87fe195c325862309b63dec9bf91e70732094c2d88689125d050e3258a15026622ac02741418c964a5a09dc13b0c964f9a09dc133027300cc0ce41338266192c35e4133827204cc325865308fe499409d840f252d04ee32586551f2504e6325865724fd04ce32593e4813f19543258010811726ac4bc402f805e194cb148543242652142f3809f0112022c318802702664abc22392828267513425c8c9e813f194c2f38691063a35f490985432c52186495c408b805e194c2f38691063a35f471e91c91d3a0004045818311d9022e2f38d7d000200dc24f8c7500223d6203dce69041656e4736402f80f600bc2ce407b80f6176c017859a80f700bc42d8ff3234247242cd405181be26244918e9a805f18cc045864b005e216c43a92d9268601ec125402f805e022c6c792e7030616f43198679004e14f42de86330266135c04f825f2baa0144145856682671264013409f89ae027c24c408b8b3e011c0ce402f8302062497385bd0c6619e429392d9086d0006330802f011652e405b80010a4e484c21b4001805e022ca5c80b71a4a07142738001026604e48288a24827300bc05b939f01d504ce05b8661086d02de017808b008e18cc09d80b704d604cc1ee8140826702dc017805b263a022ca5c80470976267a05bc02f011652e42e580b700b608ac1e58d40816f19840998c4d005e022c2e5833502760c0c1808139063a02dc0c1955702864ac205bc15b0272000409d831d02e2022c01785cb066a0c0c1808133297218cc29e8fc9029e3db43ef815f09b220bc909868f09ae4e242d683d1083602dc87d846882bf198424d8e1682b73cdc1708490827704cc330813b125d053e3ca8efe827704ec045826b04ca04e43488693005e04cc2e58e750032014c02c87ab29221ae42b283d10fa104ee09c8133000219847d59016827300bc04580470ca6267a099c08b005e5214023899e811700bc045931d113502de6db8ef0811702dc01786330002016c04585bd0a7a5aa42d284e91f3a3ef43179607286e36dc41b8696811704cc9cf8001016e00bc319805b1b521a5c045413391360004017805b221e04e490484d924ae00bc02d8661232204cc0b893e9043a04fa09cc02f00b6157433082cf000200bc02d910f23c206dc05b863302761bfc6d4813923c904ee5d586690eee1df43bf86a50e8a04ec279890a82771bbc03c828113dd) (q (ReplayFast.packedGroup 6 0x2f1c071920d07fe098435485d30b9e175412e88750732004c1de8a3d06a6017c27186af08e5060608288ab01762b143548013069e2b520bbc95d05ba26020b5c04706ed05865f782dd15e5029e053846282bf0054350415986aa004a0a7cb810b2a2e0a0a5cbef0b2a2fca0a1d5a5026d044e0dd875c82230ff40094105820a0b74936410591c60bac54440959e5e035c05d408d871e004a020c39100250056a5780150ce6182c2ec808c802b010400a86330c621684a6381cb1a96273423d849d1ab5010631982070396081c04a86330c62168430385f70b3a004c00a861d0c36350c6ac8d4b1aba27341f1804f129a353c082858d1aaa08fc020838f20ba3dcc6ad88ef0636352424b83af1aa202a40a5851304761012082c633040e18c44e6804f129a412c3bb8d59002a19d43398fbb29320f3c6ab8d530e0e05ac1d88217159102560828207012a08f400a86750c6204447b98535002208446b141118222004c00a8d611ad6121c4db925a820b18c400a849c812b35341068d4a802b52b40828621002a186c08982bf0642025433a8631029e050c22d852f1812356a0a1c015011a18cc30e86310285053e00a8095011a18cc30e8631089e050e95686070b41044ea56831b1a9d025600a8105295a023430d862105860c6ca4a4015820a52b404686210b120254089808d0c3e54ec30294ad0cea18cc3188d471a92351406f80150b423f2c2504095820a52b43198631055a02546b081770395025608282ad295a02342c1885b0c6618c40db81770b42146c4e688ef012a12f2089c321063e44fa088c6330c62072c7bc41058c620b3c6a740958c660ab415b844b1ac235bc6b28d6d0cfa2532046c6330c62167201ac485209d004e831803500260254088403580260cb4046803517810236b0e814f02b20b7c08280130b26418c26e81592556041404a801305ba02342e790ff073238e4922802725ba1cdc2358bcb2265023608280350226053c0468095002638e40a182c91f2a43fc8db8f5e828700d4b048113029e02340098e39059203347ca92dd2d1240fc0a18f5082b338dc08280352c12004c54b80270b2611ac540814505c24b744594035806a4d5c2c88012829f02540098631248e418a0a2c363028902360098105011a1644b04408da0c6004c0468631012a491c84d84d5002638e44bc81bd004e11ac16e8bb1176a4e5c5d74145876a032ca05408d8026023471c80bb14d205145578abf004e11ac04a863107d2053c9238ab30a8e0ed482792aa829f29a404683e9017622cc47e80df02ea3a243c48e9e828b0d14009408d811a041601a9356811b264c009403b85ba113201ac035029e416201ac0352a0e02540098631007638e4013846b011a418c92392dd156610cc881408da0c6004c71c802708d600ec01a80950c62491c96e82dd2a0e2ed45e59102807700d4a83803b011a05144bc408d80764aac009863105c630649e888f0807700d404681052a0e075c01d410580264aacb0495cd20c5023600980272556025484d80352a0e18c429c808d27a2237424a84cb020a2ac491d887d086231ea046d2ab029e05640468c6e82b3541c01d80130c623774481408daa0e00ec009802708d615a40ac80d72cc100d6955814f012a004c318859502be38e4046826d0f8223ac83192471bba06a40188035193a05f40c190b30c15057e4bc92ab0ad238e4009802704da4f0c8e18ac682b71b64236414f9c72004c2b480950c62009c4bc814f069a4f3c1518c6b06f6232a0a7c0130226418c0a68095002618c492393bb02264c740098979004e053c009802708d6044c2ca95070c9629a45a68b4906822d1a0a7c56907110536a5b8888828b2a5c7fa90e682872ebc1ac8bb0820b004c0138495020a2ac209dc66f1e210416009802708d62ab4aa08aae8027004c04ac5c12555004e831801309a64aac62794b92c1207042d040139c724aac62781050c6e19ec831808d00260254b04853d115613940808665036e07143bf8745027602ec9a28aaf019633c428e8d0d156504ee62781050c6e0b7479b83571761025695581050cf602340099507189e0114157837517561ddc39b87232556418c04a82dd07822ec42568b111769025662792ab020a18dc83180bb155e2ae48958543155a33c45888ab28027081c082867b20c6313c0239609008a0dd40098777012a0b7405d8aaf0c1a2ab209cd4ff22d9041671c8c4f0002416206cc44d05ba032e21980ba8027135462783750b763f6c7cb867901b201cc065826d17ee47a4009851b063a091a06cca2f144e28b46228cf11455032e1338d5e812b0f04540404f812a013a04fc05700b2432204ac09f01b20014000963d012a42e409d4095829a036409d88ab037e032c0f58a25000219841668ded013e04e461b8661020a3cbc54d935b05c6199c32c80951581041602d81b70cc2050c31e86670efa1a9408281450cb213b416d8090828b18f433387770dde4a020a1c1430cce1df4b0b80b718a61a940828a0d1635050e31c83b70e65032e06c8023010e026c2f78143029a18cc29e942510ea080c34b824b09aa422c09b80c1083618bc0658145237e417c6a0414d827251720a1c09b0b8256940ff88912d32100c8fd83468273036400080230bb653b4347816d231e472206cc09f01b204ec9da81390002) (ReplayFast.packedGroup 6 0x68210ac0151de5084600a936e841f0054655420d802a462a060c0150181082e00a93ce8407005464841ad802a06b20fec015245107de00a91b883e7005486f41eb802a0d0a0edc0152359076600a909683a700543ad41c1802a3ef20dfc0151f4906c600a862e834b55cc46f80d7115d0676254931f0a3d065600a90bc830300543148d828283005432e956b0c5d011633080450282060416781bf032a067400a80d71c2e365c2ae859f124e36aa0cec1bf030206c433082cf028201140d28658832b19840a081b1032a1df436e81bf03020b3c0ce81b7008a07ec70b8253094240d406f8d97033e46a20dfc493002506c60098493030206dc0a080450cc2004c0d881bf03a60704ade41d39156139c16780df12464fea0e0c04f06ae18dc31e8a00837f262402781b70cd21ddc37781bf038218dc1ab89a283832d849408cb4837f06dc33487770dde0b743be86a50e461c0c02781bf12ea4a044dd41bf8c6e30a44be83fd069e55249b181d3073a1e7a0d8c013008a05040c0819d0362198432c804f12d22564334877d0d4a1ddc38181bf0b9e21d41cc81d30382255a0e9c34f2721070688684e700be295c05d41bf9daa17ec4ab840109ce331a0d8c6610cb219a43ba8f85009e253c4b481b1139e25420d8c04f12d214f44a78661059e173c2e888752bc6258c8d2824512a2370c7a482e109b2256c43f92ad206a11844558f9c833b06040db83f3033a398c3348777233606a606b947724b106760ce8141008a060433082d1034b19a43be86dd033f06dc00981fb0aca167c07485811c2a17e470d419d830219840a0804f036e19645ca8c8106ae46620c4c0150cf106060c4805f008a016c6a0834b030222ac009818d831a56f20cac04f20962a54332418d890e213cb614189808a14f40278d410696016c0c088ab0282004c1d294e7199a06c40c4840d082e515433287772b7a1c8c9bc4189802a104c2bf8f2a8303011400981811a820d2c02d8ef709ce121c3348eff0efa10043878396830305047c14161899a017a0a0c04500660114330804f2739011602281070026058400a800501ca4f44423863d11760504afc92cc82830b8c0a04161802a004c08380e503020014022807f1176062424993d102c1062631b863d168906060098107008a017c0279199090e3924394877f20163dfc5a241618cc61ddc3a58a1b06a224e42ac410b8bb61a3a083d63d008b01140838a0f0215053e00a93cf030e012a0a6c0151ff1041e08380450cc20b3c64c812a829700546ee4107820e049e00a93d0821700040228b0d0026412c3bb872328ba042c0834121802a09b42e38a07248e017a085c0150b76453c92384d515b2017caa48ac880bf017c1b54105859636c202fc121075e017c013846b002604141fd810b0a9a0d440a6410b8242004c085834f029e052c093816115ed049e090801302160d3c082805f004e11ac3eb87270e1e1a6a085ca4100be009c09081270026042c1a78b6519ca172c2c889b304320dec673410b8296041402f80270216193c09083af08d6049c009814f13d616440f78181136626244ae89c30fae1c9c39186a52d6630a416a418180be049c0138591029605845c1837b1a4105860098121020a0fec02f802708d60e5c38687110e061dacb6683b8829f04841d78013020a0fec02f802708d605361b1940a82970484009810507f6017c013846b024e17dc2ca814b19ca053c579834f0b461f5c17481b70e4e294c5fb871704f9052e009812106a2017c01383af0b2a0d8ca068105820a08ca085c05f004e1264082c05f020a134c0938027092a514c0858b650296335a085c12100260d3c0a6805f01ae009c23587d70e560b743668127021605840768b2482c3017c013849517bd053602f810509a6049c013849528a629c4571814b81da19bc6d841218242017c96e8104828b03a40094127820a017c1b58161263a0b247ca814b024e051463c414ba63a40d495095cd0319051609381d700be0584093854d028a004c0a681810ed630a40a5414d80be05841b5814d05a906063a2810500be0dac0b0931d0b2a31b4013846b002633fc1b5805f059205c419282ef02c2049c2a6814519b2052e16e814a824f041402f836b02c24c742ca8145004e11ac16480130fea2bdc562888907fa0b5466c8c2905de1dacaa783250e8a45540934161828a15a4082805f06d60b24009859b275205845798ac506a2566c3a887110e522b547e88ae323b61a6c093416185ba2fbc5e9805f06d62604013846b07de004a0a2c05f028a164c0b0414586ee017c0a2859102c32bd416e8bf0828b0584082805f06d606248b582c9002605140c38cbb1c29051600a810500be0dac0c4916b0bee0b247ca802708d60ca41298c0503020b740a2418980be04140e5894325ba0dac02f82c9020a3e540c490352542063605785448313017c1b582c9002632ec7894183800612042134181802615345e98a650c0505de247801282d75204009405f82d6017c54f416b85b60b8c544405f802a05ac082817700be13548a7837080bf2fd402f804506ea1ddc08081b70aa60b7451a4177802a2fd402f810515aa51ec1418ac482d717dc358805f82c20bec0b58bf5020a22ac103800105aa18dc09188a720961ddc3be87750efe1c0c3528f850e8a05dc0c082dd1056))))) (q (q (q (ReplayFast.packedGroup 6 0x53416e81a4829b080445d83750eee154c0de96db040222ec1ba87770aa606f496f88bb06ea1ddc39181db0b9a56440a6805e8403088c72f82010447135411e85e0840322ec0ed8065000600041ba877d0d4a0804485893f055e285c11194db0026173c92542238c6e017c26e86fd0025080645d81db00ca000c1ba87751f0a1734136876f00be281c001800106ea1ddc3918ae12b0256420edc5d70a9a23bc08e889a83b30a0402f41a389aa06220c2c4c100bd054e005800d040a04c20a7c293163e30ca08fc0130d8a03a208ec4d504f9019e01380130cee061c0a78066819f0d3c00940c9843e062204ec4d5032901be03985cd03be08ac03787c12ca1019e1d1866f00ce14c426584d10cee482c24a925f1f7621d47dd809d08320e1204ec0df00be007408f8d9711b63d447a584a51dd5019e24a809d20de0074033409d8cde12541d190a500d30f9c9284051819e004c02883a3019e054c24a90a507ce13dc27a90ad0a5219bc928405180a2033c0a983630a4a0612028c0cf02a614a427a805110f601a40438243013a0324199811d1f5e17242e28d85034617cca8e41a3860a0b2c0ad411d83b6032604e8069019e054c292852909ea125403f80870026192c08e80c901be004c846800d07020e8a04ec069010e033c43d81530a4a02740d185c90b8a0b420d1c09d019e004c24a8e4f01933eec1d1409d819e054c292852900960972034c0cf10f6054c292852909ea13dc03f864b013a032403481a300963a0c19c81d9027e0c048c187010a7a06c20ecd52d034f208429e80c0834716fc80940c98192033c337805102b7072c06f8de10a9e365a064c15b019e054c294855b01920c7a0adc0cf02a6004c2c891790745054e0a9864b03b2056c1b184d10a6256240ec815b06c61344298887b25b2448474e859a82b7033c24a81532b8a056c43084e7005e0c7a0adc0cf0c96054c24a81d92b8a4b64165855b034e5624928415382a619bc067415382a6504c96c80cf092a01fc325820102b6156c0ec415b82a618ac0678495291a1ef40ec4153819e1254325869325b2497c17f83072826014403f80c903b219bc149851503463b8470c8de104020b0c6f6918302a6385470183e1015608b40ad88588403160c15c41d9819e004c24a92d924be0e8a0d3c01307ce03049908821074506162b0818881bb080400940cf804e175c028c0dd019e01440c288eb061a13c485241858b220c34278966a81bb0144067864b016600e42b281cf034e0b1a067c495019e59ac2c88051092a033cb358ed311d60e02067c051019e0764268801300a207341d140cf80a201fc24a864b05a6004c06783a306c600e43de84d10b9a416a067c051002615941d140c9892a192cae2830704bd0146028806589a2092a028c0c9092a014403280b1011202140678381215a0f9c18f84d3197d033e064801300a2019424a80b1010a0e8c1b18fcd20e20c82064c05100ca02c404480850102090c3848a1909e24b8c71980c92cd6442c18d40c9802638cc7128fcd01ba03e417c406580a2090c032802728ca09ea059ce250025019602880650a4a586433b94910486192c728809d0216265a032c0b3011e13d403240b380261254059800700320e041258365074502ce121864b013a2c9ca004065a8264b64325869300ca02748d7940080cb4b64325869304c64c52028c64b00a2088c9fe901d00ca02ccb0c8d6900a24ff43258223203a01940598693066a4444a0040b380fe13dc1fc406580ca021c6b48a1906210196028822300fe017c32580650a52061434992d92a8e16b43378d1080cb02cc028c3191f4e009c0288677044a35a41d08065066a13d418640658632009c7d38d6900a20e8433b84d1044a134c196864b015a019429984f101be033c7f9829b01f2031c06485ab03610a6e02884d3063202b406f82f8819f14cc7d3802700fe192c3459547019e3e9c154829a819f0b2c1508791019d0cd604e8fe127490cb62c883630637004c03f84191c490c6602884d309a214ac18c8013092a192c52e83a322123f34042832086330144292947e80cf42941d1405184960c64009901d0c9601442ca83630b2629741d140519ad20c64033901d0c962c5418d80511f9a0c8607c831f8cde538a028c013074659ac18f866f0b122e74028431f8b020c766a0859a863700bcab7406784b241c4033916b06c60b46009901d0c962c542cd8ed3278a0274b1482cb05a203a218ccd69004e3e9c29684f709ea0c64043831b278a0b2a18dc31120e209642cd43199eda14d2188c0271cbd0c360c592d8860304fc3de92568237500c0094015802a046a17dc0150869018600a806085d70054a9442e5802a20ba16fc0150eb10b6600a929a85ab005422e42d3802a36a2067c015019d0b4600a9282859f00548b442cd802a3222163c01521550b1600a9008857700542b542b9802a428a155c01508110a8e00a9164853f00541554295802a1cd2145c01519290a0e00a858485030054923427d802a1e12132c01508a1098e00a8cc084bf0054908425d802a3e2a12cc015080d092e00a8fa884930054ae34247802a0ae2122c015057508fe00a94fc847b00548a7423b802a460211bc0150afd08c600a9488844f0054a344221802a303210dc01528bd086600a9456842f00543b941a1802a) (ReplayFast.packedGroup 6 0x1262035c09f0c9652ac0e2812d00fe027c325815f2956071400980270cde02742e28595001e12641d6921502b60884980806a838b07140e3809e838b027c01394ab001e09c490a849882bf0bac91b410b813e192c2dd85db0216057c2d884b10311057e04f864b02161404a7690c321b618a40e28335043649f4137815f038f00bc4d38026838b027c32585bb218a06220d9d4c12656042a0afc14b0365040627d805e813f04d4023813280ff01fc2c9813280ff01fc2c9804680ff164c09a400f82be0144007807900fe0ba404f407f80a2011c12c8100801f01fc02883af0046359c2dd85db001e2554a769699008e086a007c3af038a008c00741c5875e01fc0118294801f01fc6ff94c11ace003a0d5c3fb002506a618585e50611067eb388012808f09b42e3860b008e4b3a0cec2e100e500060008c30831b0004363418180024f920a9c0011e75053600093e68287000423f41378002273209ac001155104ce0008a1482630004476412b80025ae2090c0012b51041e00094968203000447d40eb8002202205fc00117d1029e0008aec813f000451d407980022b3a039c001152501c60008a7a80cb000456f405b8002303a027c001179901360008c0a808700045ed4033800220ea015c0011631008600088c4802b0f4c02f400589a209f2000c005000200cc00a400f8b8207fc2ef9698800300043bc4005809e00143308015001e053200ac6610029001600288e70cc2226c72f8047002b00042cf400d84aa2d02000c005001a000408340038b82150c0ff884d0bd60942000c0010006003400a8021039651746b885bb1bf90086002800d0042000200ac00100ca00340a64001801a00147568001001a052c1004001801a0014756800d000a01342e0800305120a1c31683750eee196c0068543000a08cc00088e7002a04040db82ab039e00c401582dd17ae120c0d4402b8efe1d140028ad9161a2b24584848319e2148c91c805e802b00340904001801a0002001c00d28ba0054001865b1e3d0056002800d002a008609388e6802b00541198003001a001401084df2ab90086027800d03b5005600a800d06ea150c32d81b1081a000c2e0804f000a336c021841f005612fc25a8021009b176496b963c804308cc00285c10efe1d143ba8f850a3e05c401086830b9e56945cc94f111cd00ae3bf87450eea3e14002802a80871dfc3a287751f0a1ddc39b800500be3424253839900573a0487f85cf0d0634b4010cccf10d234f200ac003001a17042a1865b036210341ba877f0e8a1ddc39b8005009e336c10084d500e60054010805f1a1201347d8819c8043170400a83a500e1000e00180210b7e150c107805f009e068432d81b1081a0dd43bb8723001a0014021805b09aa01cc01580d10466564493b8cfa80b7013c3ba8f850eee1cdc00288a10fca08ca022c543013e021c04b81ff1ddd010e00180210a86196c7c781b08043000c2df8543001a0014107865b036210340108043041622a2021c005276100862df854300be013c1ba800d000a49dc9874003800600346eb40038042150c107865b0362150c2e0800d009e1984002805f081a0dd43bb8043020206dc0019277062e04d40d48b0c8087003409940218042049c00682008043150c107865b036200342a1866111de16847408043252500362a194b70b7a011407595eb0042016c0068211041e4e2409896cb20be01e40a9400d808a03ac143802100b6150c2c794b7001a02fc0e48d2706fa18b41ba877d0dba57ac0538661114e52e47c1819f02820a94292829e817f139424540798a8617ac0f492ac8043139c006c58f008a03ac00983750eee1bbc2a186610042016c0db80bf038e0034107849304fe000c250807926fa1962006c02100b602fc0e3800d001616f4022865b0a865b2c0989675261102fe010805b0aca16f4022858f0a8604ac112820d017d04ae02d94b701d6004c1ba877f0e8a1ddc39b95eb0a8619840e293890006124c0c0837d270e0d24514839900be136486b931123561472010c04501d657ac2a1812b09ca050c2c081ab2bd652dc010835f026e4e1a0a1c14310e904ae0c68013092604aa0c6c5bd008a03ac009804f0b1e196c33084a119a6017c11582491a820d2c0c642498a86196c0d885bd10e6159494880b30b02115c8c49517292908ae32d85bd19a652dc25085430c5a4224288956504924e4c6a085812312025c8d14225a0422072111c4010025002600d8009003a3e62106c55d0cc2167c8f09021041a03aa100c00511cd076e0029022829b0014756400180020486002963c814f00140908985024218440ed804f0cc2004c00784931312013c0a681210cd21df43bf86a50e8a0b743dc897b131a0ba490682610a4621a427084e30baa0b8c0534121800a2584945804f029a144cb1d896910fe402c3bf87450402016c4ab812113120ffc43489371fa613640e281c70816017a090c04f12d20534289963b20161dd47c2928b10fe314c090893684034a2c43f81db915624da0d1d51300bd000e0eb8002829b053405d893712a2049c499414d85ba24dc308812701c503961a88012800b053407281db024e00120a6c20128f6068c0a680b6840346640d1c01306ea1ddc0a68101036e503c1d982dd2c8901c62e683d500e20f3a0a6c1db0b9a068c0ed80650402)) (q (ReplayFast.packedGroup 6 0x1a2022c00100ce49ba002c0010066009c0028498806700040138495017601141118033009e17142e485cd13d2262400080272a62072c0a6404f800200cc0138495017601140d580cb0b2a171c1b18ac912ae072c4ed83b5191d00ce0008027092a02ec02281ab08d600cc2ca804f15822b240ac805b03b222d405c807480b700040198595004e125405d80450356013c5648ac102b2255c0078ad108d640dc39387230e9e1d048f5914700e2276a027c00100664ea4019805b009e0004019800f004e125405d846b00ca01cc57088c72b02056403ac17525b501ce0008027092a02ec2358073116e546439f82ed1f0a277413692d70cde164c19185cf29462b6a039c001004e125405d846b02b21fec81b87270e461d3c3a091eb228e225c038c171073d01960008033001e009c24a80bb12b225a43fd887e80b700040198595001e009c24a80bb15b22c3445f87fb009f05840ca40338002009c24a80bb008a088c2198add009e2c2402d931d23521f6c019405b8002009c24a80bb008a10cc39586cd263a0004013849501760114111846b00b5013e0008027092a02ec022822315ba10cc2358159009e1cac366811d00b746a44618175021d013e000802708d610b481b81d923510136926800080970d14000404586f20002021c00f0b3500de1118111134900d60a3804b1ea900ce0b0909a805f063c47c8dae80471644000402182c2076a006c2570019004691a8144800304cc00080210022092c26a813080030004098401582c2034a000c0010022052c099400180020b7406b80428003060403c8133024e0b7400080e300b600540958153017e456c6c687230b9e17443a081430b82147487f8037009900560998079024e0b7402d80e3000201c400a818d0532154c027878d00463cd40a18045006a13542e6802e802b00cc09380e300f222ac027804d00e6050c2e8863f00ca3f5426c84dd002a056c08d9389038a0612039c201019e3fec216816f0e5609fca874071826601e409382dd00b6038c00081b7026e22ac027804d00ca050cac682011f9a086a032c5d10c7e3f5490684d909ba1d8c0ad811b0e0606141cc874d06963502026c0e307fe013a01bd04f038d00be0e381a32c0a0332011c4d909ba068a008c04d024204cc0398023085e144c09a804d001e004424d82dd021617040ec84db20ae105416b807105fe3d8a011c133009a01d402682dd026a008c07580370d260c0c0178a7323da4fa201bc50501d604d428191ed00ca04042088131009a00bc2e08037064e46c417f868d036e0b94038943910ea0a1487f818d205e050a03ac2dd014d01ce099807300ea02ea039c2dd009b04cc057821f009e010c0118073001e0134071935d090a5ad210fc5c10312056c098421b9042128406b8eb680db0cc40369414827729641118a13131102060448087010204ecb214183a49e37640468dd482fb383c10d8e1082df046c49a410b821602ea0b2c453088202ca085c10b0cb104ee0be8a60820f014caca40e582b60a8a069c11b00be03360b281831869023e04c8089011e0faa057c13300eb049c0984047815e011c08380270a56426c2de80af020e011c03a80270a9e072c46e80d280eb02bc08380270a560332023c075008e05ba069d219020e0d8c09d8159076a0394069890c82df01d40b781cb015e153c0838027029b19bc6f04075815e46a410f8253044208ac2e080af020e009c24a892301260144ac081a500ea246432682f7213605341708bb30b9e1a1416e93b2845702bc110821f020e009c24a941d01fa0c7c0834221815e041c1648221064908968028f9f1c3508860578107043e094c013849500a2088413582fd05de041c1649581235208942c88919200a1d9a112c1070ca203442cd8ddf056e4942110c0af1135087e19480af068a041a057c0d1043e08840c38e7709a602bc3378fe88443049c099421f89a608f2057c329031202bc10f8c1e826f06340de8021026d004e1ca801284370e2c00942118912004a107c47d002508361b980128403120400941ff894610820f5c4a31f0d017e261805e83b7131c02f41c98992017a0e3c3a500bd07161d5805e8367140402f41a989fe017a0cec4af00bd060e27c805e82cb13f402f415b899e017a0a6c4cb00bd046e20b805e80bb07ac16c404780ba011a078c16501e1027e028899a80f3027c0a6402b85120b3a010c021013e1962010c85d0042027c098865900f2049c05d83ff2696128471f402189ce00ac05d80212252017a085c3ff00f1008601088ab00f2046c0324021833a0082035d0a72165003e007806b06264662007c09f002616540358313021601fc0ad85c72876017c208800f2c7a2e441aa91d92609003e007841d00d5056e8c6806b813e16540ad8f010306222403541838216056c0a5801303523ae42e3828100be4664208807f001e01ac0d98aa5153223cc0c141b39ede1c9c3a782dd174e546c5cd41a98b2a58f20adc06b27aa175a085c06b29ea397a074c595013d01ae085806b013e192c03f9317072649ec0af815b08823f146c780130b2a19bc09680e882bf0bac1c1415b813e192c1c9815b0746004a0adc09f00d6192c2ca807f06c60e6c2e2828d29da06a40358af1013d042e035810b013e192c00781b2825b53fc928406b813e009c007806b262e) (q (ReplayFast.packedGroup 6 0x2b2043c0870442041e011801f00160d9c0bd810f03c602ca043c5bf006f007c0118089006e0e0411f4037806e079c005801f002e349c0119235016602c40f1808704425252058c02300fe06fa043c457040500de0128089003e00dc058838108ae021a058c023047d021e01d870a806f013c0bd81f7038209d40448085010e041c1144025803e02240978381070606540ef8677004a09041374025803e02240978381070601fc01192351f8e069c01b80250382115c05682d7122902b606c8250804b007c044812f015a02c41c1807f0b12008c91a8569004900de2df81de804b009401b424188a6080c01d41df8112007c0978383015a02c42c48023246a077c2b481cb126e00969318241008237946c08e05004a37c2120c04d006a1094714403793121c1c01b8e791e7a3c840128f16825f02cc91a8565015a02c409741a78482069c01181e3047f48d405941e3810e007c05786b905a5069e028800f0112007c1c1859b016604f498e934c832f088c4c440af8b020b940ed819306fe0a8402e404d815e0134182412fa90609d2057ce15023602bc0978e15031a059405980df07ce134c921852c82cb069ca7f412f82f6008c2b48e1529fe02cc0b285810b1219dc971852d01b6390c6fa803b01be0f9c1418239032e0a4c09790a5054a371421781e31b71059610580de81b70fc43168165047d009e06d80272a590c1e2e285c90b35065e0cb8199220e37a2128c075060e3da47b0825104020a02183c0751c4209ae128815904d505a601a8159019e05a2182c0651c7d003617180d2800b00140064303800a287a0c1c005116100060c1800080a301440004243848600020a7c005029d0c0600292f6820b001408242ff800a2cc217ec00513f902de00280b681230014048416782ce0002134c26900010bee1c6800085ef00144a242f1800a438a177c00523ad09e6002827885db00144c742e595fe000203ec00500f90b860028b90813f0004002809e85b300144a342d7800a3c12169c00516420002168c00524490b3e00293bc8597001481642c9800a47f2163c00524a50b1600291c4858700144b642b9800a265a157c0050ead0aae6358000853f407c000429b800a54aa14cc00512710a5600287ce851b00146544281800a0bc213fc0050f0509f60028b1e84f70014b1e4277800a488213ac0050bad09ce002899084e30014224426fab660002136c00520a50646002819084d7001459e4263800a288a130c0051405097600292f284a3001441f424b800a2212124c005238109067d38000847b00147f54233800a145a115c00504e508860028ee8843f0014919421d8f02000210dd3a10001085e002932e83b74b6400041d9a25e00020e3d2af00010716002912c835f3dac00041a3a3b600020cad1cb0001064e7f98000831f1254000418d8cda00020c5c66b0001061e32880008303193c000417b8c9a00020bac0052a9505c60028c2a82df001454c416d800a30ba0b4c0051859054e002830e829b00146304147800a09ea0a1c005032504f6002818e826f00145524135800a2a9a099c00512a504c60028aa2825700145554123800a299a090c0051681047e0028274823719bc000410f8ce20002085c00513ad03ae0028a2081c7001462d40d3800a25da066c005174903260028ba8818304f406440bf800a314a05ec00509d502e62b294a8815f000452180a7842200d2040c005180501e6002938d27c101d6002830a80e706bc0f24071879a085a034c3e70705019e41094ff000219ac2ad80c080cb08440bb8f2e80b7000429e85bd0b22165443a8bb90315013e0028e5e80770014165402f800a46a40174035800a4662019c1bd02b2168a002c001068a0012013c55b096d001600280df006a06946cb40058002009c0278187000a00cc70a803b09aa052c84d81cb1bc229640de81b904463ed2019c04f004e061c019898900b600dc111814b198d016e00092dd06c61c1c7a6404fa63a00ee01381870066001401d8e14808b4da49b6403585ba0012013c027065200d410e93ef0089012e01b8e14808b385401a803300760012013c001006a0c940138045024e126402583631f9a156ca08925102d20b1407b404b80020114093802709320ca4192824102460c4c0a2844700960f9c9b986b9299e37b401f8e191c2a386c11c8dcf095605ea025c001004e12640a2844f24a101160008035008a0d8c194803326620c9499a8027028a012c24c838107ce43f2025c00106c605140028027092a111c6f095e7138901160198325065200d499a80451f9a5044ace404580021644194803326620c9499a80450ace19dc0a383e7008f0e0c0a240458002009c1948033266218ac29f82fb028900d60008045004e12640a5832506520904019800504ee020498e94ff05ba051407184472bcd00ce00093a9000216541b180331bc2072c47580bd028900ce000859506c6164c0078027036e00cc4a68035008e386426e886114b1011e8bc8144806b00d4194860903b100d60008595001e06dc019894d06c6164c0138187023e126452c8e1909ba046c0ad8185229a0512019c5c706b6085c5fb40058002009c3378001000a037c01980270932011c6cb4005800200cc0138499000a061c269804b206a44e484d920b02da013c0a294110069013e1f890a5215a) (ReplayFast.packedGroup 6 0xdc0028087007203d424c4039800a00e415a857d000a061c043806104bd00e60028187010e53942c6844f04bd00de004807f010e00a401780371c2a0b4400282bd0ad20a4c2c48ea7028a019c6cb8e031c1a04541178e1b1b620f8c2fc80b502aa01242338e19085e020201bc005030e0b0414482bd24a22084019c589028900be0148009000a061c043802f00660af415f8aa1043a41bc1438093089e008c0a280cb2d124ba473540338b060022017c009000a00a401781631a3d00be00480050052061c04380230af2160c2c08215057a2a840a281eb04be112cb44818503120f140cf402d800a021c16684450f3100a601482d7010e024c928844b0142365a014c009004653fc0a28589005200140438443059900a603f802329fe05142bd85891c2a00140c38227048e00a40a5808b008e2e72014c11f173a065c01b4009807a00246cb802f000a024c043802900120a340168187088607040198e0f052610bc6cb844f1b6202d42238e1902ae03bc3608713229a384c1978e1480670cdc01c90af02324c02016c029028a028c0a281cd0aca00e491a965103a100260498005005200248c84029805a021c0148067028900a6016803d1b2e166c0318029005f041401740298a9a365c6f0803d00d200cc0a5811f0052380a019c0950066385406b804480d300f48e180732849018e2b081448053047c0148005052637b45ce822d13120bb406b81c2805b024c0438447089e10bc6f0809b0a1600b201ec087012610bc074806300e2113c22380c11bc2026c016c005052601a41c1832b1c1e36c470c8d97005a00f40ab80b501de1b0423a8199033637b48e18dfa818323ac04d838280e30514031c093000a002407485f710420d8ca5492351b2e0ebc6f080c10602153c6e7827900e209c411e81ed040a35fc7018b9d1c1a08d403140c1810e365c0748363012a052c09e94e30896579a05cc3c5031102c617b90988137001404d82f7053d0286af38094812712640434085800a0214110934880bf15342cd401587fe0282002c087000a005403f805f089e024a02fc005010e385443b95050426005403f80e902fa02940c582191bda02c402f80cb078e04a405c85312bce24a205cc3c306c5017e70a817d2d1204fc02f83c71a2102c60ae8e7c802b001404380c10302063c227844b088a21dc0588145014a02e43de923506c603dc04b808502ba58dc15c81fd002a00045ce8d110496481c09f40b1800a021c060844f03020514011855b0432099406380f7012e0264b1b85f5016103863de81448183001407d80c7010e084c0c581b11c2a150c06040cb9a220722060c00501f6007407e80990702021c0638213031606c4054c59b0ab605f204ec223035605b2049c385070e007404c80fe811b2da417382bb02b622e2037c15b0575012e8c98382806710cc70a4005800a008c049800500fe043c019811f05a2011c09c8402808f01fc08f820705a238549288db11b9e504401e81490152051470785890b0237b470d83e3047211bc35690eb018235fa019ce15012600cc05d800500fe043c01b806f1c06023408889e2806f072c52c8de0806700140878093006602fc070807f006e008c0a58046806f00dc70a40478396284c6f0403785c6032a019c005006601fc0708120806700d401b800500fe021c23580e11312008c019814c806f001403f80e1026900160498005009600dc07483630e0e383a01bc093000a012c074803711d61f0402340759fda0512023c0e92cfa05141c1821f2322494201bc093021e001402580e9008e2e7401b9689057608cc14d812c806f024c002804b1c2a021c0c5800f028a057c81d8036808f07c40f7809b003e4274023404b9c2a012c6f682ab291600de706803705010016049810f013a01d4139800502960aac08f8ded03f20c0c701409d813a043a03ac14f0286001608784d500ea00147be881b03e21e840f791f30136383400f838304c2051403d83cd031100160a58ded00ea021c235811f1c1a098c13081dd000a09a20a7c10f09aa010c155814b060e047c0a18b9d0aca4d4c0a2414381c22622025c143029e012c1118afd1985053e4c48cd103ba2d720a1c1ab022207e44c440b180ea02c2097c3850289043e04980ec820b038404a40ed827a538a049c0ed01be365c0768051012603b402894e31c1a409c1784093ab02024c17a80d58306035401a40ed80a201d408781a3025e02e40a180231c1a0d8c13f814b020a378407689fa8287014403a81a32792384417f8e0c825f021c70a817d00a201d40d1818b05d60e140118e0d04d6383a087c10f00a20b0c706410f80a201d2058ce0d0e0a098a043c0b11c2a06540434107a54e03d40f040e184463852046ccc5134a096c0b84073a88a01cc6804087811a021c9e48e10811b385c0208e0e810f023470b4037835600da005c00b003e005c6938187010e00942a0801b00460e0c9218385013202b40d8845701c2050c17c40ad8a5a134c17e40899c42388c0468e1e80f301e488d812a804b022400f8025070602b42cd8087810e02ca056c01f011200941c180e9047d021e03e934c806f053c13e8b60804b00dc01285cd04e90096011801f00160d9c059801f01120e04083802300160d9c043803700fe0094971810f040602b2087c07f0b12008c3168457292a)))) (q (q (ReplayFast.packedGroup 6 0x6c1b18e2a802f001408d802300360d8c059858900fe005c00f8e0b0007047c7d182ef059635dc001401f8082013421280348037047402740178e0e05a412d8c731996033c67b400d9b46365410882c680171604003400180a2006400f80010046002c13a800d05f204f40a58786801b0014000818705520a94b1b8193035e08dc2bc802a801700140008187015e160469181f28003014400c800d017600040bb80510176003c71f801b04ed00060278001017e027c007805105a2005c00c814b0042498c0e5910f0ac6002c0414021801a01449c2400d803a007c00c8da3006a014424281d68003013c014802100020032010c029009e007c028828d002e006417c8027004204fc0168117001b0b74006402d800a0aa40d782a5005900a6002801f00a2013c1468017003202ec014817902660be415482a5004e06bc010813f022e00b6018802d01e60b5489281ce8003001400f801700320be41548027035e00843c9802d08b60002016c005055206bc0c3963723be4c4c12f402b88aa097a014c005003e006401482f90552086c28580008053001400f8019030e0be405982a9054a07cc0c994d3035d009e002816705522114062922b035d009622a8150803f0f9c0c38165000e00140c380af0096434a00dc3ff016d005e002800f030e0a9c0c9907d0b0642040d6801701860c7200bc005030e0a9c0c9907d035a06bc00b80250e02007c00d805103fe06cc0ce8216804b001400c82a7032641f4a178051027a0ab417c4017800a00641538193049a41f400b81af004a39d2010c051001e0b4412182cf027d007606b80348033046c00240118be20fc40ed400980760012003c005023602ca002c00900a2001400780d91c29001603e8007002200240078005030e006400e8027014a010cacb8021164e0b3c09f804e8043004491a802700560084014402b8012001483e82b7032500860048005030e009cb1b801900221ef491a8363000e0144043823b240a18b41598021035e112c036402780120044a54836300a2003c076814b1bc204ec70a401d80221ef40048005030e021c10d80270a0621ac1fa81a9008600ac00e8231067607fa015c0110012003c16594a9000a00ac10d40278012003c9d781da8033002400c81af00221ef40288087004e03c424c402780220d8c00487bd004e058405c4019801200443de8019004f059c0f54019810e002402881010931001e008800700320da4016805300ae0154008800900a2003c00281870ffe17242b282ef09aa1f7c013807b032204a43d1402d802252dca36402b856e00a65ce80be803b001402386aa80230514043800900a21264002858b0886111c00881a1035e0cfc07880ca80230024043804b0b02111c0ed400980560514004801d01d253fc6cb4009805600240d1801d01d20344008892304b205143de8029046603e401792508053007400480e9000a00ac0a2836322e21ef4008892301a2068c0c380291eca0214603862b006e01ac2ef817f2436477c928402b8012068c00e807f070e0e1499b802d048a00da008c0050012068c00e807f030e00ac0088033007a0ad41458144807b0044019801d00fe03a45ce836d11d601d2019c01d01d252a40194011805600240d1801d00fe03a4304801104660b1407080f88023007400280090056068c03f80e9030e09641338919007a0ad40f6828b002100f600e80091c2a181c0d1807f007a05f41c39337006d00f600481a3003a01fc9e4870480570344004801d00fe03a4016803d04b22464015860704ce051491a81ed0e0900ae00480050346007403f80d1007a09643d38919005a1aac0158045010a1c1415e8037235e4942022c01d0052051201ec02d003a03a40e59251028a00bc019c029173900be00290d9087208f2016c0090346007403f809b070d00a6074923506c641f4603401d803a00bc0148009005a166c0198045008e00f416580370b06018470d819f1c2a380c6f085f92352052c5094047a0520012022c1a3108a21e407c82b901a2395c8d48e031b9e370412d8125030500f6016802f01a2002401e8097008e01141389250808b00b4019819f1c1a052c022404781a2072c9288de102fe153a01ec033000a00b42cd802f01a2061c15781b1007a07a41588061008e0b249284061a9520512023ce0d008e015c0298d6900f60a52023c02f01a200240228f5724a101160179581034a0bcc06a403d800a071c15e824f02a500ce0048005005200b42cd81a3030e16242bd8581006e07644758b9d057209b40194037800a061c00481a301320bdc019c25f057900b600280090346061c011853d005a0e1c04c825f013500b60048023005e05142b28561005a41c4802803305960892019c029173a01cc70d402d800a05142b08565005214f4011811f03ca2e7200ec009034600740168023070a00ac0548e148057006c0028187042a49d4015402d800a0a242cd87bd006600b4141814480671ef4019859a805f00bc6cb8815001200a40178d9707ce166c0d180370b120e041658b9c806f00bc6cb94ff028900be0178037001100be01480090346021c01e802f0046365c03383e7025d00f608f854d0396378412e81bd13c2380a01cc14b06c500a60148008806f41c43fb402f823e0b64701402994a2134c15189368013013c0148009005e) (q (ReplayFast.packedGroup 5 0x84095800301d2008c09b80050032006c01a8211003f09a41248e46800704ac001807f026e001400c801f0069000e098803502b204c409a80190036166c00180270ec605ac300816f044638cc05d40278b8200d43a587230aa2184c01382010176082c0274027884e00d200fc0270c0e007a00dc01b026200d400c815904220a8c7159689009d009e2e38131006a00640ac82111c560624a54836307964ff200dc13301d204d40118137003215a401a801b00a2000415580bb012208041118f24803717dc00d401f8422391a00dc569003e0094002825704b6042c01a825300321704013801b0a7a08440f292631c8e159414b8006804f15a402f401f817e009403c801f161e29e40da8a91000a0a1459b401f84b6007a012cb1704b604aa00fc133026e439caf281228037258412d8130802f2c5c6798134802b042c099825704d100461ac8014801702740b8811101c5001600480a7003215a42e780050b36509443a91c3229a37dc2b6801e800b001400c80e90396002c0088deb0da606e40dd8a8c8023001449b400b800a03a40e580190cf6002c179825d1bd5002e2b486810b9e16ec005822b0c15002e00c8088800b00642b485cf0b8200148a680110b6218a431585490f6e074c921800b015a01945cb40058b9e001401285c12b4a00642b480a71c6a15b46fb80170036338c71187b705e605d2012c5c1003215a401240058b8200642b48005004b10bc0158011870e4cdc0474005804e03a4002953301990016008802f0ad217042e785b1229a569467185b3003219ec0028107005207140f0802501ce00c45428211172d00462e780270b8200642b480110b6a470c01787b701ce002c0148031150a08446fb8e2b172e15b48768e34806314e401a80d704221f5c96087270e561d3c36685550212034c4bd81730296220a008d5a50b5e0044017c0bd150d0046315862905be016407485c1002200643db845f26ea03d41f68fb2804f1744013802d95220b6c09a40278ba20b8c013402b841a083c71a402982b200d2013c2dd019100860008008800b0504002401f85f6001200dc2ad0009005e153800480230634002400b85520012001c0050036008c03f811b06c602cc2c480171be2002c0018e048017001400b811b0046006c1b180b300fe002c7148e2f015617e44c481f51bca009c6cd801f1c3a008400882f6803f0014011801b06c6005c0058e2f007e007c08d80b302f615a40248e2d01b60a0c104810280430014011801b06c6005c0138d9b003e046c059807f0041009e011881480430194002811b11d600ec8d483810542134c02e852c803f001400b811b0046) (ReplayFast.packedGroup 4 0x17dc001825b0ad2029c2cd8269000e17dc001825b002602ec028811f20e217f43b082e71f0a231ca0488ae800f17dc00c800304b6004c05d80510ad2029c00785cf000a2c342de853d00b650948a691c3002a21340a382c9000e1c24a318534802b3c742b68f40802715a405380110032004c2e780150446509443a91c3229a1aca00ac01101d200b2009c01101d200540538003001200040098b16802b004407480a70006001416d8a910027096c11185ff224d004600791b50005003e13a800f04ee000c74581270176004c00182db01ca052c26e80351506080400840138052008457080190a9a084414e80391c55003e007807f00262b8458981590a72006c108953f001e2b8481b943d0029006e007801315c2056400189ed23d61f14089401380fe0b8401380050c7e00240c38003062a00d40ac82110c8a006c8a287510d921c343c68729021a004c33f9037084e039c1b784d907ee0232013c0050a7246cc3c6874b0052154200ac06f118d000e0018027026203a409a811f006a084400a4027804e04cc01a81590006042c14c85590ea61b7c03f813504ae07ea013c137004e008409540278a7204cc01a815900060a642ac87530dbe1d2439e854d039618fc00285710ae60dbc0ea81fb04a6006406e401b8a720014106953c8007))) (q (ReplayFast.packedGroup 3 0xb8c00140018006001400480011279001649b800305c60044ade8005000601dc0748019023e15a400981b704220034723926326e63402009c0e90032047c108800d1bd6443c8c84011801e000c17480ea801f00d400180d7000602fc0de92bd0ea21d4c39486f50522185c0ac842a800702fc0018011000f008c17040038032004c05d8051001e00540018005161a03a40124003800e004c05d80510ad2029c0018e470162005c71140038006005412a80130176029c00780e913ca096490c80df1b45005600980bb00a2029c007801501d22c3400282690c0e391a00ac007002602ec0288569014e2c5c002801e800f) (q (ReplayFast.packedGroup 1 0xd40ac8003017e06f42ac87510e520014961828e800b007400140018006003c002800105ba0332000c0e90032000402788ab000a41c40058304800b) (ReplayFast.packedGroup 0 0x800704f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33251 : (runProg 6 (evenMask 217) (s33251,get4 s33251 0) p33251).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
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
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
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
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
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
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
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
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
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
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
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
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h4 h12 h28 h30 h64 h68 h76 h84 h90 h93 h100 h104 h106 h116 h117 h128
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s33251 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4295 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1056 117),Z5221,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2047,(R Z5571 u93 93),Z2047,Z2047⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z6825 u4 4) u68 68),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4906 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1239 57),(R (R (R Z5328 u90 90) u93 93) u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2253,(R (R Z5669 u100 100) u106 106),Z2253,Z2253⟩,⟨(R (R Z3233 u61 61) u64 64),Z7055,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4994 u100 100),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1588,(R Z5400 u90 90),Z1588,Z1588⟩,⟨Z2443,(R Z5788 u106 106),Z2443,Z2443⟩,⟨Z3613,Z7489,Z3613,Z3613⟩⟩,⟨⟨Z794,(R (R Z5107 u84 84) u93 93),Z794,Z794⟩,⟨(R Z1813 u100 100),Z5482,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u116 Z2645 116),(R (R Z6723 u4 4) u68 68),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4374 u93 93) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1121,Z5241,Z1121,Z1121⟩,⟨(R Z2131 u106 106),(R Z5596 u100 100),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2953 121),(R (R (R Z6851 u4 4) u68 68) u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4926,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1368,(R Z5345 u90 90),Z1368,Z1368⟩,⟨(R (R (R Z2294 u76 76) u100 100) u106 106),(R Z5696 u100 100),(R (R (R Z2294 u76 76) u100 100) u106 106),(R (R (R Z2294 u76 76) u100 100) u106 106)⟩,⟨Z3328,(R (R Z7132 u28 28) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R Z651 u93 93),Z5024,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1649,(R (R Z5421 u93 93) u106 106),Z1649,Z1649⟩,⟨(R (R Z2478 u46 46) u64 64),Z5829,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3707,(R Z7607 u104 104),Z3707,Z3707⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5136 u84 84) u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u117 Z1900 117),(R Z5513 u93 93),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),(R (R (R Z6743 u4 4) u68 68) u104 104),(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩,Z3963⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4472 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5269 u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2216,(R Z5615 u106 106),Z2216,Z2216⟩,⟨(R u57 Z3030 57),(R (R (R Z6875 u4 4) u68 68) u104 104),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4947 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1390,(R (R Z5363 u90 90) u106 106),Z1390,Z1390⟩,⟨(R Z2342 u125 125),Z5732,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3424,Z7203,Z3424,Z3424⟩⟩,⟨⟨(R Z701 u94 94),(R Z5064 u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1700 65),Z5440,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2542 121),Z5868,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3759,Z7714,Z3759,Z3759⟩⟩,⟨⟨Z885,(R Z5163 u84 84),Z885,Z885⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5531 u93 93) u100 100),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R (R (R Z6769 u4 4) u28 28) u68 68),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨Z269,Z4614,Z269,Z269⟩,⟨Z1205,Z5301,Z1205,Z1205⟩,⟨Z2237,Z5640,Z2237,Z2237⟩,⟨Z3071,(R Z6936 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z4970 u93 93),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5381 u90 90) u106 106),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2409,(R Z5760 u106 106),Z2409,Z2409⟩,⟨Z3524,(R Z7297 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5082 u84 84) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1757,Z5463,Z1757,Z1757⟩,⟨(R u116 Z2598 116),(R Z6362 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3826,(R Z7771 u104 104),Z3826,Z3826⟩⟩,⟨⟨Z940,(R Z5200 u90 90),Z940,Z940⟩,⟨(R u7 Z1986 7),(R Z5552 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2856,(R (R (R Z6796 u4 4) u28 28) u68 68),Z2856,Z2856⟩,(R Z4261 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4308 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1077,(R (R Z5225 u93 93) u106 106),Z1077,Z1077⟩,⟨Z2053,(R Z5580 u93 93),Z2053,Z2053⟩,⟨(R u116 Z2917 116),(R (R (R Z6834 u4 4) u68 68) u104 104),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4910 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1277 121),(R (R Z5332 u90 90) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u12 Z2257 12),(R Z5673 u100 100),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3255,(R Z7072 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z5000 u100 100),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R Z1600 u93 93),(R Z5405 u90 90),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2449,Z5796,Z2449,Z2449⟩,⟨Z3645,Z7508,Z3645,Z3645⟩⟩,⟨⟨Z804,(R (R Z5112 u84 84) u93 93),Z804,Z804⟩,⟨Z1817,Z5492,Z1817,Z1817⟩,⟨(R u116 Z2649 116),(R (R Z6727 u4 4) u68 68),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4384 u93 93) u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1127 u94 94),(R Z5249 u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5600,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2961 121),(R (R (R Z6858 u4 4) u68 68) u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4931,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1373,(R Z5350 u90 90),Z1373,Z1373⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5706 u100 100),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3339,Z7145,Z3339,Z3339⟩⟩,⟨⟨Z657,Z5037,Z657,Z657⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5425 u93 93),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2487,Z5838,Z2487,Z2487⟩,⟨Z3713,(R Z7633 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R u65 Z847 65),(R Z5143 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u117 Z1911 117),(R Z5518 u93 93),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2757 117),(R (R Z6749 u4 4) u68 68),(R u117 Z2757 117),(R u117 Z2757 117)⟩,(R Z4067 u93 93)⟩⟩,⟨⟨⟨Z194,(R Z4490 u100 100),Z194,Z194⟩,⟨(R u71 Z1171 71),(R Z5275 u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2221,Z5619,Z2221,Z2221⟩,⟨(R u57 Z3034 57),(R Z6891 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4952 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1427,(R Z5367 u90 90),Z1427,Z1427⟩,⟨(R Z2347 u125 125),Z5738,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3433,Z7220,Z3433,Z3433⟩⟩,⟨⟨(R u7 Z710 7),(R Z5070 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1706,(R (R Z5444 u100 100) u106 106),Z1706,Z1706⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z5970 u4 4) u68 68),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3775,(R Z7738 u28 28),Z3775,Z3775⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5176 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1959,(R Z5535 u93 93),Z1959,Z1959⟩,⟨(R u126 Z2815 126),(R (R Z6779 u4 4) u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4191 u90 90)⟩⟩,⟨⟨⟨Z288,Z4654,Z288,Z288⟩,⟨Z1217,(R (R Z5315 u90 90) u100 100),Z1217,Z1217⟩,⟨Z2241,(R (R Z5653 u100 100) u106 106),Z2241,Z2241⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6972 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z496 12),(R Z4974 u93 93),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5385 u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2428,(R Z5766 u106 106),Z2428,Z2428⟩,⟨Z3546,(R Z7348 u104 104),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5087 u84 84) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5467 u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2613,(R (R Z6550 u28 28) u104 104),Z2613,Z2613⟩,⟨Z3830,(R Z7808 u104 104),Z3830,Z3830⟩⟩,⟨⟨Z961,(R Z5205 u90 90),Z961,Z961⟩,⟨(R u7 Z1997 7),(R Z5557 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u117 Z2863 117),(R (R (R Z6801 u4 4) u68 68) u104 104),(R u117 Z2863 117),(R u117 Z2863 117)⟩,(R (R Z4268 u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4316 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u30 Z1093 30),(R Z5230 u93 93),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u57 Z2089 57),(R Z5587 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2941 57),(R (R (R Z6841 u4 4) u28 28) u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4915 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5337 u90 90) u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u12 Z2261 12),(R Z5680 u100 100),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7085 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z599,Z5010,Z599,Z599⟩,⟨(R Z1605 u93 93),(R Z5410 u90 90),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2453,Z5806,Z2453,Z2453⟩,⟨Z3658,(R Z7523 u28 28),Z3658,Z3658⟩⟩,⟨⟨Z808,(R Z5120 u84 84),Z808,Z808⟩,⟨Z1829,Z5502,Z1829,Z1829⟩,⟨(R u116 Z2694 116),(R (R Z6734 u4 4) u68 68),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4399 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1139 7),(R Z5258 u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2194,Z5606,Z2194,Z2194⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6863 u4 4) u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4939 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1378,(R (R Z5354 u90 90) u100 100),Z1378,Z1378⟩,⟨Z2323,(R Z5714 u106 106),Z2323,Z2323⟩,⟨Z3375,Z7149,Z3375,Z3375⟩⟩,⟨⟨Z680,Z5048,Z680,Z680⟩,⟨(R u1 Z1672 1),(R Z5431 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2504 u104 104) u128 128),Z5845,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3719,(R (R Z7692 u28 28) u104 104),Z3719,Z3719⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5148 u84 84) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1925,(R (R (R Z5522 u93 93) u100 100) u106 106),Z1925,Z1925⟩,⟨(R (R u117 Z2766 117) u125 125),(R (R (R Z6754 u4 4) u28 28) u68 68),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,Z4091⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4561 u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1177,Z5285,Z1177,Z1177⟩,⟨Z2225,Z5626,Z2225,Z2225⟩,⟨(R u121 Z3048 121),Z6897,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z440,Z4959,Z440,Z440⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5372 u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u126 Z2388 126),Z5744,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3489,(R Z7254 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5074 u84 84) u90 90) u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1724,(R Z5452 u100 100),Z1724,Z1724⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z5994 u4 4) u68 68),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3782,(R Z7745 u28 28),Z3782,Z3782⟩⟩,⟨⟨(R Z915 u90 90),(R Z5192 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1972 u104 104),(R (R Z5542 u93 93) u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2830,(R (R Z6784 u4 4) u68 68),Z2830,Z2830⟩,Z4204⟩⟩,⟨⟨⟨Z292,Z4674,Z292,Z292⟩,⟨Z1228,(R Z5319 u90 90),Z1228,Z1228⟩,⟨Z2245,(R Z5658 u100 100),Z2245,Z2245⟩,⟨(R Z3120 u128 128),(R Z6993 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z532,(R Z4979 u100 100),Z532,Z532⟩,⟨Z1554,(R Z5390 u90 90),Z1554,Z1554⟩,⟨Z2433,(R Z5772 u106 106),Z2433,Z2433⟩,⟨Z3568,(R Z7434 u28 28),Z3568,Z3568⟩⟩,⟨⟨Z758,(R (R Z5092 u84 84) u106 106),Z758,Z758⟩,⟨Z1768,(R Z5472 u106 106),Z1768,Z1768⟩,⟨(R Z2634 u52 52),Z6614,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3840,(R Z7823 u104 104),Z3840,Z3840⟩⟩,⟨⟨(R Z968 u84 84),Z5209,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2021 71),(R Z5561 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2868,(R (R Z6810 u4 4) u68 68),Z2868,Z2868⟩,(R Z4280 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4346,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1108,(R Z5235 u100 100),Z1108,Z1108⟩,⟨(R u121 Z2123 121),(R Z5591 u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z6845 u4 4) u28 28) u68 68),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z331 71),Z4922,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1361,(R Z5341 u90 90),Z1361,Z1361⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),(R Z5687 u100 100),(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,⟨Z3319,Z7091,Z3319,Z3319⟩⟩,⟨⟨(R Z646 u93 93),(R Z5016 u106 106),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u30 Z1620 30),(R Z5417 u90 90),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2463,Z5818,Z2463,Z2463⟩,⟨Z3677,Z7548,Z3677,Z3677⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5127 u84 84) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1871,(R (R Z5509 u93 93) u100 100),Z1871,Z1871⟩,⟨(R u116 (R Z2714 u84 84) 116),(R (R Z6739 u4 4) u68 68),(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,Z3931⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4415 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1148 7),Z5265,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2207,(R Z5610 u106 106),Z2207,Z2207⟩,⟨(R u57 Z3020 57),(R (R Z6868 u4 4) u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4943 u90 90),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1386,(R (R Z5358 u90 90) u100 100),Z1386,Z1386⟩,⟨Z2332,Z5722,Z2332,Z2332⟩,⟨Z3385,(R Z7164 u104 104),Z3385,Z3385⟩⟩,⟨⟨Z691,(R Z5060 u84 84),Z691,Z691⟩,⟨(R u65 Z1692 65),Z5435,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2509 57),Z5852,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3737,Z7698,Z3737,Z3737⟩⟩,⟨⟨Z875,(R (R Z5155 u84 84) u106 106),Z875,Z875⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5526 u93 93) u100 100),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R u117 Z2771 117) u125 125),(R (R (R Z6759 u4 4) u68 68) u104 104),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,(R (R Z4133 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4578 u106 106),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1197,Z5292,Z1197,Z1197⟩,⟨Z2232,Z5632,Z2232,Z2232⟩,⟨(R u121 Z3058 121),(R Z6912 u104 104),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z459,(R Z4966 u93 93),Z459,Z459⟩,⟨Z1461,(R (R Z5376 u90 90) u106 106),Z1461,Z1461⟩,⟨Z2401,(R Z5754 u106 106),Z2401,Z2401⟩,⟨Z3505,Z7274,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5078 u84 84) u90 90) u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1729,Z5457,Z1729,Z1729⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z6010 u4 4) u68 68) u104 104),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3787,(R (R Z7759 u28 28) u104 104),Z3787,Z3787⟩⟩,⟨⟨Z921,(R (R Z5196 u90 90) u100 100),Z921,Z921⟩,⟨(R Z1976 u104 104),(R (R Z5548 u93 93) u106 106),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u117 Z2852 117),(R (R (R Z6788 u4 4) u68 68) u104 104),(R u117 Z2852 117),(R u117 Z2852 117)⟩,(R Z4255 u90 90)⟩⟩,⟨⟨⟨Z296,Z4722,Z296,Z296⟩,⟨Z1232,(R Z5324 u90 90),Z1232,Z1232⟩,⟨(R u12 Z2249 12),(R (R Z5663 u100 100) u106 106),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7011 u104 104),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z541 u76 76),Z4988,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1578,(R Z5395 u90 90),Z1578,Z1578⟩,⟨Z2438,(R Z5777 u106 106),Z2438,Z2438⟩,⟨Z3574,Z7464,Z3574,Z3574⟩⟩,⟨⟨(R u12 Z777 12),(R (R (R Z5103 u84 84) u93 93) u100 100),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1791,Z5478,Z1791,Z1791⟩,⟨(R u116 Z2640 116),(R (R Z6717 u4 4) u68 68),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3860⟩,⟨⟨(R (R (R Z994 u4 4) u28 28) u52 52),Z5215,(R (R (R Z994 u4 4) u28 28) u52 52),(R (R (R Z994 u4 4) u28 28) u52 52)⟩,⟨Z2036,(R Z5566 u93 93),Z2036,Z2036⟩,⟨Z2888,(R (R Z6818 u4 4) u68 68),Z2888,Z2888⟩,(R Z4287 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4303 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1062 117),(R Z5222 u93 93),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2048,(R Z5575 u93 93),Z2048,Z2048⟩,⟨(R u116 Z2905 116),(R (R (R Z6829 u4 4) u28 28) u68 68),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4907 u84 84) u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1242 57),(R (R Z5329 u90 90) u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2254,(R (R Z5670 u100 100) u106 106),Z2254,Z2254⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7058 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z550 12),(R Z4995 u100 100),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1589,(R Z5401 u90 90),Z1589,Z1589⟩,⟨Z2444,Z5790,Z2444,Z2444⟩,⟨Z3620,Z7497,Z3620,Z3620⟩⟩,⟨⟨Z798,(R (R Z5108 u84 84) u93 93),Z798,Z798⟩,⟨(R Z1814 u100 100),Z5485,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 Z2646 116),(R (R Z6724 u4 4) u68 68),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4376 u93 93) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1123 u94 94),Z5246,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2145,(R Z5597 u100 100),Z2145,Z2145⟩,⟨(R u121 Z2955 121),(R (R Z6852 u4 4) u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4927 u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1369,(R Z5346 u90 90),Z1369,Z1369⟩,⟨Z2295,(R Z5699 u100 100),Z2295,Z2295⟩,⟨Z3333,(R Z7133 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z652,Z5026,Z652,Z652⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5422 u93 93),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5831,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3708,Z7608,Z3708,Z3708⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5138 u84 84) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1903 117),(R Z5514 u93 93),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2748 117),(R (R Z6744 u4 4) u68 68),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z4056⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4474 u100 100) u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5270 u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2217,(R Z5616 u106 106),Z2217,Z2217⟩,⟨(R u57 Z3031 57),(R (R (R Z6877 u4 4) u68 68) u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4949 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1391,(R Z5364 u90 90),Z1391,Z1391⟩,⟨(R Z2344 u125 125),Z5733,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3425,Z7204,Z3425,Z3425⟩⟩,⟨⟨(R Z702 u94 94),(R Z5065 u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1701 65),Z5441,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z5954 u4 4) u68 68),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3760,(R Z7724 u104 104),Z3760,Z3760⟩⟩,⟨⟨Z888,(R Z5167 u84 84),Z888,Z888⟩,⟨Z1955,(R (R Z5532 u93 93) u106 106),Z1955,Z1955⟩,⟨(R u126 Z2809 126),(R (R Z6772 u4 4) u68 68),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4166 u84 84)⟩⟩,⟨⟨⟨Z270,Z4618,Z270,Z270⟩,⟨Z1206,Z5302,Z1206,Z1206⟩,⟨Z2238,Z5642,Z2238,Z2238⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6942,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4971 u93 93),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5382 u90 90),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2411,(R Z5761 u106 106),Z2411,Z2411⟩,⟨Z3528,Z7303,Z3528,Z3528⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5083 u84 84) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z5464 u106 106),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u116 Z2599 116),Z6386,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3827,(R Z7787 u104 104),Z3827,Z3827⟩⟩,⟨⟨Z943,(R Z5201 u90 90),Z943,Z943⟩,⟨(R u7 Z1987 7),(R Z5553 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2859,(R (R Z6797 u4 4) u68 68),Z2859,Z2859⟩,(R Z4263 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4311 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1079,(R Z5227 u93 93),Z1079,Z1079⟩,⟨Z2054,(R Z5584 u93 93),Z2054,Z2054⟩,⟨(R (R Z2928 u104 104) u128 128),(R (R Z6835 u4 4) u68 68),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4911 u84 84) u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5333 u90 90) u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u12 Z2258 12),(R Z5677 u100 100),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3256,(R Z7077 u104 104),Z3256,Z3256⟩⟩,⟨⟨(R (R u12 (R Z570 u4 4) 12) u28 28),(R Z5001 u100 100),(R (R u12 (R Z570 u4 4) 12) u28 28),(R (R u12 (R Z570 u4 4) 12) u28 28)⟩,⟨(R Z1601 u93 93),(R Z5406 u90 90),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2450,Z5797,Z2450,Z2450⟩,⟨Z3651,(R Z7512 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z5113 u84 84) u93 93),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1819,Z5493,Z1819,Z1819⟩,⟨Z2651,(R (R Z6731 u4 4) u68 68),Z2651,Z2651⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4389 u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1128 u94 94),(R Z5250 u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5601,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2962 121),(R (R Z6859 u4 4) u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4935,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1374,(R Z5351 u90 90),Z1374,Z1374⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5707 u100 100),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3341,Z7146,Z3341,Z3341⟩⟩,⟨⟨Z663,Z5039,Z663,Z663⟩,⟨Z1659,(R Z5426 u93 93),Z1659,Z1659⟩,⟨Z2493,Z5840,Z2493,Z2493⟩,⟨Z3715,Z7639,Z3715,Z3715⟩⟩,⟨⟨(R u65 Z849 65),(R Z5145 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1914 117),(R Z5519 u93 93),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2758 117),(R (R Z6750 u4 4) u68 68),(R u117 Z2758 117),(R u117 Z2758 117)⟩,(R Z4068 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4494 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1172 71),Z5278,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2222,Z5622,Z2222,Z2222⟩,⟨(R u121 Z3045 121),Z6893,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4954 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5368 u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2377 126),Z5740,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3436,(R Z7222 u104 104),Z3436,Z3436⟩⟩,⟨⟨(R u7 Z713 7),(R Z5071 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1712,(R Z5446 u100 100),Z1712,Z1712⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z5974 u4 4) u68 68),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3776,(R Z7742 u28 28),Z3776,Z3776⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5180 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1968,(R Z5539 u93 93),Z1968,Z1968⟩,⟨(R u126 Z2816 126),(R (R Z6780 u4 4) u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4192 u90 90)⟩⟩,⟨⟨⟨Z289,Z4662,Z289,Z289⟩,⟨Z1222,(R Z5316 u90 90),Z1222,Z1222⟩,⟨Z2242,(R Z5654 u100 100),Z2242,Z2242⟩,⟨(R u116 Z3105 116),Z6978,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4976 u93 93),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5387 u90 90),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2429,(R Z5768 u106 106),Z2429,Z2429⟩,⟨Z3547,(R Z7354 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5088 u84 84) u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1763 u106 106),(R Z5468 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2629,(R Z6554 u28 28),Z2629,Z2629⟩,⟨Z3831,(R Z7809 u104 104),Z3831,Z3831⟩⟩,⟨⟨(R Z964 u84 84),(R Z5206 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2016 71),(R Z5558 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u117 Z2864 117),(R (R Z6802 u4 4) u68 68),(R u117 Z2864 117),(R u117 Z2864 117)⟩,(R Z4271 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4322 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1099 u54 54),(R Z5232 u93 93),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u57 Z2091 57),(R (R Z5588 u100 100) u106 106),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2945 57),(R (R (R Z6842 u4 4) u28 28) u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4919 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1341,(R (R Z5338 u90 90) u93 93),Z1341,Z1341⟩,⟨(R u12 Z2262 12),(R Z5682 u100 100),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7087,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z609,(R Z5012 u106 106),Z609,Z609⟩,⟨Z1606,(R Z5411 u90 90),Z1606,Z1606⟩,⟨Z2454,Z5808,Z2454,Z2454⟩,⟨Z3663,(R (R Z7526 u28 28) u104 104),Z3663,Z3663⟩⟩,⟨⟨(R Z809 u76 76),(R Z5121 u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1839 u52 52),Z5506,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 Z2697 116),(R (R Z6735 u4 4) u68 68),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4403 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1141 7),Z5260,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2196,Z5607,Z2196,Z2196⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R (R Z6864 u4 4) u68 68) u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R (R Z4940 u90 90) u100 100),(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨Z1379,(R (R Z5355 u90 90) u100 100),Z1379,Z1379⟩,⟨Z2325,(R Z5715 u106 106),Z2325,Z2325⟩,⟨Z3380,Z7154,Z3380,Z3380⟩⟩,⟨⟨Z682,(R (R Z5057 u84 84) u90 90),Z682,Z682⟩,⟨(R u1 Z1674 1),Z5432,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2505 u104 104) u128 128),Z5846,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3722,(R Z7693 u28 28),Z3722,Z3722⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5149 u84 84) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1928,(R (R Z5523 u93 93) u100 100),Z1928,Z1928⟩,⟨(R (R u117 Z2767 117) u125 125),(R (R Z6755 u4 4) u68 68),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,(R (R Z4126 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4562 u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1182,Z5286,Z1182,Z1182⟩,⟨Z2226,Z5629,Z2226,Z2226⟩,⟨(R u121 Z3055 121),Z6904,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u12 Z452 12),Z4963,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5373 u90 90) u106 106),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2390 126),Z5750,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3500,Z7266,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5075 u84 84) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1725,(R Z5453 u100 100),Z1725,Z1725⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z5998 u4 4) u68 68),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3783,(R Z7750 u28 28),Z3783,Z3783⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5193 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1973 u104 104),(R (R Z5543 u93 93) u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2833,(R (R Z6785 u4 4) u68 68),Z2833,Z2833⟩,Z4231⟩⟩,⟨⟨⟨Z293,Z4686,Z293,Z293⟩,⟨(R Z1229 u84 84),(R Z5320 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u12 Z2246 12),(R Z5660 u100 100),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u126 Z3204 126),(R Z6995 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z535,Z4980,Z535,Z535⟩,⟨Z1557,(R Z5391 u90 90),Z1557,Z1557⟩,⟨Z2434,(R Z5773 u106 106),Z2434,Z2434⟩,⟨Z3569,(R Z7444 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u12 Z770 12),(R Z5096 u84 84),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1773,Z5473,Z1773,Z1773⟩,⟨(R Z2635 u52 52),(R (R Z6713 u4 4) u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3854,Z7837,Z3854,Z3854⟩⟩,⟨⟨Z969,(R Z5210 u100 100),Z969,Z969⟩,⟨(R u71 Z2022 71),(R Z5563 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2869,(R (R Z6811 u4 4) u68 68),Z2869,Z2869⟩,(R Z4283 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4350,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1112,Z5236,Z1112,Z1112⟩,⟨(R u121 Z2125 121),(R Z5592 u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2949 121),(R (R (R Z6847 u4 4) u28 28) u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4923 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1363 u28 28),(R (R Z5342 u90 90) u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z5688 u100 100),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3321,(R Z7118 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z647,(R Z5018 u106 106),Z647,Z647⟩,⟨Z1637,(R Z5418 u93 93),Z1637,Z1637⟩,⟨Z2472,Z5821,Z2472,Z2472⟩,⟨Z3690,(R Z7568 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5128 u84 84) u100 100) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1894 u53 53),(R Z5510 u93 93),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),(R (R Z6740 u4 4) u68 68),(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩,Z3939⟩⟩,⟨⟨⟨Z88,(R Z4416 u93 93),Z88,Z88⟩,⟨(R u7 Z1149 7),Z5266,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2209,(R Z5611 u106 106),Z2209,Z2209⟩,⟨(R u57 Z3021 57),(R (R (R Z6869 u4 4) u68 68) u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4944 u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1387,(R (R Z5360 u90 90) u100 100),Z1387,Z1387⟩,⟨Z2334,Z5725,Z2334,Z2334⟩,⟨Z3388,Z7167,Z3388,Z3388⟩⟩,⟨⟨Z693,(R (R Z5061 u84 84) u100 100),Z693,Z693⟩,⟨(R u65 Z1694 65),Z5436,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2535 121),Z5856,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3756,(R Z7700 u104 104),Z3756,Z3756⟩⟩,⟨⟨Z877,(R (R Z5156 u84 84) u106 106),Z877,Z877⟩,⟨(R Z1946 u46 46),(R (R Z5527 u93 93) u100 100),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u126 (R u117 Z2800 117) 126),(R (R Z6760 u4 4) u68 68),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩,(R (R Z4135 u84 84) u93 93)⟩⟩,⟨⟨⟨Z247,(R Z4582 u106 106),Z247,Z247⟩,⟨Z1200,Z5293,Z1200,Z1200⟩,⟨Z2233,Z5635,Z2233,Z2233⟩,⟨(R u121 Z3059 121),Z6918,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4967 u93 93) u100 100),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z5377 u90 90) u106 106),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2402,(R Z5755 u106 106),Z2402,Z2402⟩,⟨Z3509,(R Z7278 u104 104),Z3509,Z3509⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5079 u84 84) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1732,Z5458,Z1732,Z1732⟩,⟨(R u116 Z2589 116),(R (R Z6014 u4 4) u68 68),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3789,(R Z7763 u28 28),Z3789,Z3789⟩⟩,⟨⟨Z924,(R Z5197 u90 90),Z924,Z924⟩,⟨Z1977,(R (R Z5549 u93 93) u106 106),Z1977,Z1977⟩,⟨(R u117 Z2853 117),(R (R Z6789 u4 4) u68 68),(R u117 Z2853 117),(R u117 Z2853 117)⟩,(R Z4256 u90 90)⟩⟩,⟨⟨⟨Z297,Z4726,Z297,Z297⟩,⟨(R Z1233 u84 84),(R Z5325 u90 90),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2250,(R (R Z5664 u100 100) u106 106),Z2250,Z2250⟩,⟨Z3211,Z7040,Z3211,Z3211⟩⟩,⟨⟨(R Z543 u76 76),Z4989,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1584,(R Z5396 u90 90),Z1584,Z1584⟩,⟨Z2439,(R Z5778 u106 106),Z2439,Z2439⟩,⟨Z3575,Z7465,Z3575,Z3575⟩⟩,⟨⟨Z782,(R (R Z5104 u84 84) u93 93),Z782,Z782⟩,⟨Z1802,Z5479,Z1802,Z1802⟩,⟨(R u116 Z2642 116),(R (R Z6719 u4 4) u68 68),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3861⟩,⟨⟨(R (R (R Z996 u4 4) u28 28) u52 52),Z5216,(R (R (R Z996 u4 4) u28 28) u52 52),(R (R (R Z996 u4 4) u28 28) u52 52)⟩,⟨Z2041,(R Z5567 u93 93),Z2041,Z2041⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z6819 u4 4) u28 28) u68 68),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R Z4288 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4306 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1070 u93 93),(R (R Z5223 u93 93) u100 100),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2049,(R Z5576 u93 93),Z2049,Z2049⟩,⟨Z2908,(R (R Z6831 u4 4) u68 68),Z2908,Z2908⟩⟩,⟨⟨(R u71 Z320 71),(R Z4908 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1248 57),(R (R (R Z5330 u90 90) u93 93) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u12 Z2255 12),(R (R Z5671 u100 100) u106 106),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7064,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z553 12),(R Z4996 u100 100),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1597,(R Z5402 u90 90),Z1597,Z1597⟩,⟨Z2446,Z5791,Z2446,Z2446⟩,⟨Z3633,(R Z7502 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z799,(R (R Z5109 u84 84) u93 93),Z799,Z799⟩,⟨(R Z1815 u100 100),Z5488,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u116 Z2647 116),(R (R Z6725 u4 4) u68 68),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4379 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1124 u94 94),(R Z5247 u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2151,(R Z5598 u106 106),Z2151,Z2151⟩,⟨(R u121 Z2956 121),(R (R Z6856 u4 4) u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4929,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1370,(R Z5347 u90 90),Z1370,Z1370⟩,⟨Z2310,(R Z5701 u100 100),Z2310,Z2310⟩,⟨Z3335,(R Z7134 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z653,Z5030,Z653,Z653⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5423 u93 93),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2481,Z5835,Z2481,Z2481⟩,⟨Z3710,(R Z7623 u104 104),Z3710,Z3710⟩⟩,⟨⟨(R u65 Z843 65),(R Z5141 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1905 117),(R Z5515 u93 93),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2749 117),(R (R Z6745 u4 4) u68 68),(R u117 Z2749 117),(R u117 Z2749 117)⟩,(R Z4059 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4478 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5271 u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2219,Z5617,Z2219,Z2219⟩,⟨(R u57 Z3032 57),(R (R Z6878 u4 4) u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4950 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1392,(R Z5365 u90 90),Z1392,Z1392⟩,⟨(R Z2345 u125 125),Z5735,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3427,Z7211,Z3427,Z3427⟩⟩,⟨⟨(R Z703 u94 94),(R Z5066 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1703 65),Z5442,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2547 121),(R (R Z5958 u4 4) u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3762,(R (R Z7736 u28 28) u104 104),Z3762,Z3762⟩⟩,⟨⟨Z897,(R Z5172 u84 84),Z897,Z897⟩,⟨Z1956,(R Z5533 u93 93),Z1956,Z1956⟩,⟨(R u126 Z2812 126),(R (R (R Z6774 u4 4) u68 68) u104 104),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4178 u84 84)⟩⟩,⟨⟨⟨Z285,Z4638,Z285,Z285⟩,⟨Z1210,(R (R Z5313 u90 90) u93 93),Z1210,Z1210⟩,⟨Z2239,Z5646,Z2239,Z2239⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6949 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z4972 u93 93),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5383 u90 90),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2413,(R Z5762 u106 106),Z2413,Z2413⟩,⟨Z3530,Z7308,Z3530,Z3530⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5085 u84 84) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5465 u106 106),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u116 Z2602 116),(R Z6534 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3828,Z7791,Z3828,Z3828⟩⟩,⟨⟨Z954,(R Z5202 u90 90),Z954,Z954⟩,⟨(R u7 Z1990 7),(R Z5554 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2860,(R (R Z6798 u4 4) u68 68),Z2860,Z2860⟩,(R (R Z4266 u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4312 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1082,(R Z5228 u93 93),Z1082,Z1082⟩,⟨Z2083,(R Z5585 u93 93),Z2083,Z2083⟩,⟨(R u57 Z2939 57),(R (R (R Z6839 u4 4) u28 28) u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4913 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u30 Z1294 30),(R (R Z5334 u90 90) u93 93),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2259,(R Z5678 u100 100),Z2259,Z2259⟩,⟨Z3257,Z7078,Z3257,Z3257⟩⟩,⟨⟨(R (R u12 (R Z571 u4 4) 12) u28 28),(R Z5002 u106 106),(R (R u12 (R Z571 u4 4) 12) u28 28),(R (R u12 (R Z571 u4 4) 12) u28 28)⟩,⟨(R Z1602 u93 93),(R Z5407 u90 90),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2451,Z5800,Z2451,Z2451⟩,⟨Z3653,Z7515,Z3653,Z3653⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z5114 u84 84) u93 93),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1820,Z5498,Z1820,Z1820⟩,⟨Z2665,(R (R Z6732 u4 4) u68 68),Z2665,Z2665⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4391 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1135 7),(R Z5251 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5602,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2963 121),(R (R Z6860 u4 4) u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4937 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1375,(R (R Z5352 u90 90) u100 100),Z1375,Z1375⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5710 u106 106),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3372,(R Z7147 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u30 Z664 30),Z5045,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u1 Z1663 1),(R Z5428 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2501 u104 104) u128 128),Z5842,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3716,(R (R Z7647 u28 28) u104 104),Z3716,Z3716⟩⟩,⟨⟨(R u65 Z851 65),(R Z5146 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1919,(R Z5520 u93 93),Z1919,Z1919⟩,⟨(R u117 Z2761 117),(R (R Z6751 u4 4) u68 68),(R u117 Z2761 117),(R u117 Z2761 117)⟩,(R Z4083 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4510 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1174 71),Z5279,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2223,Z5624,Z2223,Z2223⟩,⟨(R u121 Z3046 121),Z6895,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4956 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5370 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2382 126),Z5741,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3439,Z7223,Z3439,Z3439⟩⟩,⟨⟨(R u7 Z714 7),(R Z5072 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1714,(R Z5447 u100 100),Z1714,Z1714⟩,⟨Z2560,(R (R Z5982 u4 4) u68 68),Z2560,Z2560⟩,⟨Z3778,(R (R Z7743 u28 28) u104 104),Z3778,Z3778⟩⟩,⟨⟨(R Z913 u84 84),(R Z5181 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1969,(R Z5540 u93 93),Z1969,Z1969⟩,⟨(R u126 Z2818 126),(R (R Z6782 u4 4) u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4199 u93 93)⟩⟩,⟨⟨⟨Z290,Z4666,Z290,Z290⟩,⟨Z1223,(R (R Z5317 u90 90) u106 106),Z1223,Z1223⟩,⟨Z2243,(R Z5655 u100 100),Z2243,Z2243⟩,⟨(R u116 Z3106 116),(R Z6982 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4977 u93 93),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5388 u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2430,(R Z5769 u106 106),Z2430,Z2430⟩,⟨Z3550,(R Z7358 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z751 71),(R Z5089 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1764 u100 100) u106 106),(R Z5470 u106 106),(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,⟨Z2632,(R Z6558 u28 28),Z2632,Z2632⟩,⟨Z3833,Z7812,Z3833,Z3833⟩⟩,⟨⟨(R Z966 u84 84),(R Z5207 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2018 71),(R Z5559 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u117 Z2865 117),(R (R (R Z6808 u4 4) u28 28) u68 68),(R u117 Z2865 117),(R u117 Z2865 117)⟩,(R (R Z4275 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4330 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1103,(R Z5233 u93 93),Z1103,Z1103⟩,⟨(R u57 Z2095 57),(R Z5589 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2946 57),(R (R (R (R Z6843 u4 4) u28 28) u68 68) u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4920 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1355,(R (R Z5339 u90 90) u93 93),Z1355,Z1355⟩,⟨Z2274,(R Z5684 u100 100),Z2274,Z2274⟩,⟨(R (R Z3261 u125 125) u128 128),Z7088,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z629,(R Z5014 u106 106),Z629,Z629⟩,⟨(R u30 Z1609 30),(R Z5415 u90 90),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2459,Z5810,Z2459,Z2459⟩,⟨Z3672,(R Z7527 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R Z810 u76 76),(R Z5125 u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R Z1842 u4 4) u52 52),Z5507,(R (R Z1842 u4 4) u52 52),(R (R Z1842 u4 4) u52 52)⟩,⟨(R u116 Z2703 116),(R (R Z6737 u4 4) u68 68),(R u116 Z2703 116),(R u116 Z2703 116)⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4411 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1143 7),Z5261,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2198,(R Z5608 u106 106),Z2198,Z2198⟩,⟨Z3018,(R (R Z6865 u4 4) u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z389 1),(R Z4941 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1381,(R (R Z5356 u90 90) u100 100),Z1381,Z1381⟩,⟨Z2326,(R Z5716 u106 106),Z2326,Z2326⟩,⟨Z3382,(R Z7158 u104 104),Z3382,Z3382⟩⟩,⟨⟨Z687,(R Z5058 u84 84),Z687,Z687⟩,⟨(R u1 Z1675 1),(R Z5433 u106 106),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2506 u104 104) u128 128),Z5850,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3733,(R Z7694 u28 28),Z3733,Z3733⟩⟩,⟨⟨Z859,(R (R Z5150 u84 84) u106 106),Z859,Z859⟩,⟨Z1931,(R (R Z5524 u93 93) u100 100),Z1931,Z1931⟩,⟨(R (R u117 Z2769 117) u125 125),(R (R Z6756 u4 4) u68 68),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,(R (R Z4127 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4563 u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1193,Z5287,Z1193,Z1193⟩,⟨Z2228,Z5630,Z2228,Z2228⟩,⟨(R u121 Z3056 121),Z6909,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u12 Z453 12),Z4964,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u30 Z1449 30),(R (R Z5374 u90 90) u106 106),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u126 Z2394 126),Z5751,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3501,(R Z7267 u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5076 u84 84) u90 90) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1726,(R Z5454 u106 106),Z1726,Z1726⟩,⟨(R (R Z2584 u52 52) u58 58),(R (R Z6002 u4 4) u68 68),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3784,(R (R Z7754 u28 28) u104 104),Z3784,Z3784⟩⟩,⟨⟨Z917,(R (R Z5194 u90 90) u93 93),Z917,Z917⟩,⟨(R Z1974 u104 104),(R (R Z5544 u93 93) u106 106),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2834,(R (R Z6786 u4 4) u68 68),Z2834,Z2834⟩,Z4252⟩⟩,⟨⟨⟨Z294,Z4698,Z294,Z294⟩,⟨(R Z1230 u84 84),(R Z5321 u90 90),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2247,(R Z5661 u100 100),Z2247,Z2247⟩,⟨(R u126 Z3205 126),(R (R Z6996 u28 28) u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z538,(R Z4981 u106 106),Z538,Z538⟩,⟨Z1560,(R Z5392 u90 90),Z1560,Z1560⟩,⟨Z2435,(R Z5774 u106 106),Z2435,Z2435⟩,⟨Z3570,(R Z7449 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u12 Z771 12),(R Z5101 u84 84),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1787,Z5474,Z1787,Z1787⟩,⟨(R Z2637 u52 52),(R (R Z6715 u4 4) u68 68),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3858,(R Z7845 u104 104),Z3858,Z3858⟩⟩,⟨⟨Z971,(R Z5212 u106 106),Z971,Z971⟩,⟨(R u71 Z2023 71),(R Z5564 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2876,(R (R (R Z6813 u4 4) u68 68) u104 104),Z2876,Z2876⟩,(R Z4284 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4358,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1114,(R Z5237 u106 106),Z1114,Z1114⟩,⟨(R u121 Z2126 121),(R Z5593 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2951 121),(R (R Z6848 u4 4) u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4924,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1364 u28 28),(R Z5343 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),(R Z5691 u100 100),(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨Z3325,(R Z7123 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R Z649 u93 93),(R Z5019 u106 106),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1638,(R (R Z5419 u93 93) u100 100),Z1638,Z1638⟩,⟨(R (R Z2475 u46 46) u64 64),Z5823,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3691,Z7584,Z3691,Z3691⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5132 u84 84) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1897 u53 53),(R (R Z5511 u93 93) u106 106),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),(R (R Z6741 u4 4) u68 68),(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,Z3947⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4419 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1158 71),Z5267,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2210,(R Z5612 u106 106),Z2210,Z2210⟩,⟨(R u57 Z3022 57),(R (R Z6870 u4 4) u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4945 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1388,(R (R Z5361 u90 90) u100 100),Z1388,Z1388⟩,⟨Z2336,Z5729,Z2336,Z2336⟩,⟨Z3390,(R Z7178 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z696,(R Z5062 u84 84),Z696,Z696⟩,⟨(R u65 Z1695 65),Z5437,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5861,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3757,(R Z7707 u104 104),Z3757,Z3757⟩⟩,⟨⟨Z879,(R Z5158 u84 84),Z879,Z879⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5529 u93 93) u100 100),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R (R Z6761 u4 4) u68 68),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,(R (R Z4142 u84 84) u100 100)⟩⟩,⟨⟨⟨Z267,Z4594,Z267,Z267⟩,⟨Z1201,Z5295,Z1201,Z1201⟩,⟨Z2234,Z5636,Z2234,Z2234⟩,⟨(R u121 Z3060 121),(R Z6922 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4968 u93 93),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5379 u90 90) u106 106),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2404,(R Z5756 u106 106),Z2404,Z2404⟩,⟨Z3512,(R Z7283 u104 104),Z3512,Z3512⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5080 u84 84) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1734,Z5461,Z1734,Z1734⟩,⟨(R u116 Z2590 116),(R (R Z6026 u4 4) u68 68),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3823,(R Z7765 u28 28),Z3823,Z3823⟩⟩,⟨⟨Z926,(R (R Z5198 u90 90) u106 106),Z926,Z926⟩,⟨(R u7 Z1981 7),(R (R Z5550 u93 93) u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u117 Z2854 117),(R (R Z6794 u4 4) u68 68),(R u117 Z2854 117),(R u117 Z2854 117)⟩,(R (R Z4259 u90 90) u93 93)⟩⟩,⟨⟨⟨Z298,(R Z4904 u84 84),Z298,Z298⟩,⟨(R Z1234 u84 84),(R Z5326 u90 90),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u12 Z2251 12),(R (R Z5665 u100 100) u106 106),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3231,Z7045,Z3231,Z3231⟩⟩,⟨⟨(R Z544 u76 76),(R Z4991 u100 100),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1585,(R Z5397 u90 90),Z1585,Z1585⟩,⟨Z2440,(R Z5780 u106 106),Z2440,Z2440⟩,⟨Z3579,Z7475,Z3579,Z3579⟩⟩,⟨⟨Z787,(R (R (R Z5105 u84 84) u93 93) u106 106),Z787,Z787⟩,⟨Z1805,Z5480,Z1805,Z1805⟩,⟨(R u116 Z2643 116),(R (R Z6720 u4 4) u68 68),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3862⟩,⟨⟨Z1044,Z5219,Z1044,Z1044⟩,⟨Z2042,(R Z5569 u93 93),Z2042,Z2042⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z6822 u4 4) u68 68),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R Z4291 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4307 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1076,(R Z5224 u93 93),Z1076,Z1076⟩,⟨Z2052,(R Z5579 u93 93),Z2052,Z2052⟩,⟨(R u116 Z2911 116),(R (R Z6832 u4 4) u68 68),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4909 u84 84) u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1276 121),(R (R Z5331 u90 90) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2256,(R Z5672 u100 100),Z2256,Z2256⟩,⟨Z3254,Z7069,Z3254,Z3254⟩⟩,⟨⟨(R u12 Z559 12),(R Z4997 u100 100),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1598,(R Z5403 u90 90),Z1598,Z1598⟩,⟨Z2448,Z5794,Z2448,Z2448⟩,⟨Z3644,Z7503,Z3644,Z3644⟩⟩,⟨⟨Z800,(R (R Z5110 u84 84) u93 93),Z800,Z800⟩,⟨(R Z1816 u100 100),Z5491,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u116 Z2648 116),(R (R (R Z6726 u4 4) u68 68) u104 104),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4383 u93 93) u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1126 u94 94),(R (R Z5248 u100 100) u106 106),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5599,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2957 121),(R (R Z6857 u4 4) u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4930,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1372,(R Z5349 u90 90),Z1372,Z1372⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5705 u100 100),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3337,(R Z7136 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z654,Z5034,Z654,Z654⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5424 u93 93),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2484,Z5837,Z2484,Z2484⟩,⟨Z3712,Z7627,Z3712,Z3712⟩⟩,⟨⟨(R u65 Z845 65),(R Z5142 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1909 117),(R Z5516 u93 93),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2755 117),(R (R Z6747 u4 4) u68 68),(R u117 Z2755 117),(R u117 Z2755 117)⟩,(R Z4060 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4486 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5274 u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2220,Z5618,Z2220,Z2220⟩,⟨(R u57 Z3033 57),(R (R Z6880 u4 4) u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4951 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1393,(R Z5366 u90 90),Z1393,Z1393⟩,⟨(R Z2346 u125 125),Z5736,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3428,Z7219,Z3428,Z3428⟩⟩,⟨⟨(R Z704 u94 94),(R Z5067 u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1704 65),(R Z5443 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2548 121),(R (R Z5962 u4 4) u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3763,(R Z7737 u28 28),Z3763,Z3763⟩⟩,⟨⟨Z909,(R Z5175 u84 84),Z909,Z909⟩,⟨Z1957,(R Z5534 u93 93),Z1957,Z1957⟩,⟨(R u126 Z2813 126),(R (R Z6775 u4 4) u68 68),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨Z287,Z4650,Z287,Z287⟩,⟨Z1212,(R Z5314 u90 90),Z1212,Z1212⟩,⟨Z2240,Z5652,Z2240,Z2240⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6955,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z493,(R Z4973 u93 93),Z493,Z493⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5384 u90 90),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2426,(R Z5763 u106 106),Z2426,Z2426⟩,⟨Z3545,Z7309,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5086 u84 84) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1761 u100 100),(R Z5466 u106 106),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2611,(R Z6538 u28 28),Z2611,Z2611⟩,⟨Z3829,Z7799,Z3829,Z3829⟩⟩,⟨⟨Z958,(R Z5203 u90 90),Z958,Z958⟩,⟨(R u7 Z1995 7),(R Z5556 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u117 Z2862 117),(R (R Z6799 u4 4) u68 68),(R u117 Z2862 117),(R u117 Z2862 117)⟩,(R (R Z4267 u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4315 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1088,(R Z5229 u93 93),Z1088,Z1088⟩,⟨(R u57 Z2086 57),(R Z5586 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2940 57),(R (R (R Z6840 u4 4) u28 28) u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4914 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u30 Z1305 30),(R (R Z5335 u90 90) u93 93),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u12 Z2260 12),(R Z5679 u100 100),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7079,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R (R u12 (R Z572 u4 4) 12) u28 28),Z5005,(R (R u12 (R Z572 u4 4) 12) u28 28),(R (R u12 (R Z572 u4 4) 12) u28 28)⟩,⟨(R Z1603 u93 93),(R Z5409 u90 90),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2452,Z5802,Z2452,Z2452⟩,⟨Z3656,Z7518,Z3656,Z3656⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z5117 u84 84) u106 106),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1823,Z5500,Z1823,Z1823⟩,⟨(R u116 Z2693 116),(R (R Z6733 u4 4) u68 68),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4396 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1137 7),(R Z5257 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2189,Z5605,Z2189,Z2189⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z6862 u4 4) u68 68),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4938 u90 90) u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1377,(R (R (R Z5353 u90 90) u100 100) u106 106),Z1377,Z1377⟩,⟨Z2322,(R Z5712 u106 106),Z2322,Z2322⟩,⟨Z3373,Z7148,Z3373,Z3373⟩⟩,⟨⟨Z679,Z5046,Z679,Z679⟩,⟨(R u1 Z1666 1),(R Z5429 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2503 u128 128),Z5844,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3718,(R Z7688 u28 28),Z3718,Z3718⟩⟩,⟨⟨(R u65 Z853 65),(R Z5147 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1924,(R (R Z5521 u93 93) u100 100),Z1924,Z1924⟩,⟨(R u117 Z2764 117),(R (R Z6753 u4 4) u68 68),(R u117 Z2764 117),(R u117 Z2764 117)⟩,(R Z4084 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4542,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1175 71),Z5280,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2224,Z5625,Z2224,Z2224⟩,⟨(R u121 Z3047 121),(R Z6896 u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z436,Z4957,Z436,Z436⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5371 u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2384 126),Z5742,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3469,(R Z7253 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5073 u84 84) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1723,(R Z5449 u100 100),Z1723,Z1723⟩,⟨Z2570,(R (R (R Z5990 u4 4) u28 28) u68 68),Z2570,Z2570⟩,⟨Z3780,(R Z7744 u28 28),Z3780,Z3780⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5182 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1971 u104 104),(R Z5541 u93 93),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2825,(R (R (R Z6783 u4 4) u28 28) u68 68),Z2825,Z2825⟩,(R Z4200 u93 93)⟩⟩,⟨⟨⟨Z291,Z4667,Z291,Z291⟩,⟨Z1224,(R Z5318 u90 90),Z1224,Z1224⟩,⟨Z2244,(R Z5656 u100 100),Z2244,Z2244⟩,⟨(R u116 Z3117 116),Z6988,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z519,(R Z4978 u93 93),Z519,Z519⟩,⟨Z1553,(R Z5389 u90 90),Z1553,Z1553⟩,⟨Z2432,(R Z5771 u106 106),Z2432,Z2432⟩,⟨Z3564,(R Z7359 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z754,(R Z5091 u84 84),Z754,Z754⟩,⟨Z1765,(R Z5471 u106 106),Z1765,Z1765⟩,⟨Z2633,(R Z6566 u28 28),Z2633,Z2633⟩,⟨Z3835,Z7814,Z3835,Z3835⟩⟩,⟨⟨(R Z967 u84 84),(R Z5208 u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2019 71),(R Z5560 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u117 Z2866 117),(R (R Z6809 u4 4) u68 68),(R u117 Z2866 117),(R u117 Z2866 117)⟩,(R (R Z4276 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4342,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1105,(R Z5234 u93 93),Z1105,Z1105⟩,⟨(R u121 Z2121 121),(R Z5590 u100 100),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2947 57),(R (R (R Z6844 u4 4) u28 28) u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4921 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1358,(R (R Z5340 u90 90) u100 100),Z1358,Z1358⟩,⟨(R (R Z2289 u100 100) u106 106),(R Z5686 u100 100),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R Z3263 u125 125),(R Z7090 u104 104),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z632,(R Z5015 u106 106),Z632,Z632⟩,⟨Z1614,(R Z5416 u90 90),Z1614,Z1614⟩,⟨Z2461,Z5817,Z2461,Z2461⟩,⟨Z3675,(R Z7541 u104 104),Z3675,Z3675⟩⟩,⟨⟨Z811,(R Z5126 u84 84),Z811,Z811⟩,⟨(R (R Z1844 u4 4) u52 52),Z5508,(R (R Z1844 u4 4) u52 52),(R (R Z1844 u4 4) u52 52)⟩,⟨(R u116 (R Z2713 u100 100) 116),(R (R (R Z6738 u4 4) u28 28) u68 68),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,(R Z3927 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4414 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1146 7),Z5262,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2204,(R Z5609 u106 106),Z2204,Z2204⟩,⟨(R u57 Z3019 57),(R (R Z6866 u4 4) u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4942 u90 90) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1384,(R (R Z5357 u90 90) u100 100),Z1384,Z1384⟩,⟨Z2328,Z5720,Z2328,Z2328⟩,⟨Z3384,(R Z7163 u104 104),Z3384,Z3384⟩⟩,⟨⟨Z689,(R (R Z5059 u84 84) u93 93),Z689,Z689⟩,⟨(R u65 Z1689 65),Z5434,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2507,Z5851,Z2507,Z2507⟩,⟨Z3735,Z7697,Z3735,Z3735⟩⟩,⟨⟨Z864,(R (R Z5151 u84 84) u106 106),Z864,Z864⟩,⟨Z1937,(R (R Z5525 u93 93) u100 100),Z1937,Z1937⟩,⟨(R (R u117 Z2770 117) u125 125),(R (R Z6757 u4 4) u68 68),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4570 u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1195,Z5289,Z1195,Z1195⟩,⟨Z2230,Z5631,Z2230,Z2230⟩,⟨(R u121 Z3057 121),Z6911,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u12 Z456 12),Z4965,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u30 Z1450 30),(R (R Z5375 u90 90) u106 106),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R Z2396 u106 106),(R Z5753 u106 106),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3503,Z7268,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5077 u84 84) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1727,Z5455,Z1727,Z1727⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z6006 u4 4) u68 68),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3786,(R Z7755 u28 28),Z3786,Z3786⟩⟩,⟨⟨Z919,(R Z5195 u90 90),Z919,Z919⟩,⟨Z1975,(R (R Z5545 u93 93) u106 106),Z1975,Z1975⟩,⟨Z2850,(R (R Z6787 u4 4) u68 68),Z2850,Z2850⟩,(R Z4254 u90 90)⟩⟩,⟨⟨⟨Z295,Z4702,Z295,Z295⟩,⟨(R Z1231 u84 84),(R Z5322 u90 90),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2248,(R Z5662 u100 100),Z2248,Z2248⟩,⟨(R u126 Z3207 126),(R Z6997 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z540 u76 76),Z4985,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1566,(R Z5394 u90 90),Z1566,Z1566⟩,⟨Z2437,(R Z5776 u106 106),Z2437,Z2437⟩,⟨Z3572,(R Z7463 u104 104),Z3572,Z3572⟩⟩,⟨⟨Z774,(R (R Z5102 u84 84) u93 93),Z774,Z774⟩,⟨Z1790,Z5475,Z1790,Z1790⟩,⟨(R Z2638 u52 52),(R (R Z6716 u4 4) u68 68),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3859⟩,⟨⟨(R (R Z992 u28 28) u52 52),Z5213,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2035,(R Z5565 u93 93),Z2035,Z2035⟩,⟨Z2878,(R (R Z6814 u4 4) u68 68),Z2878,Z2878⟩,(R Z4285 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4371 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1118,Z5240,Z1118,Z1118⟩,⟨(R u121 Z2128 121),(R Z5595 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2952 121),(R (R Z6849 u4 4) u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z334,(R Z4925 u100 100),Z334,Z334⟩,⟨(R Z1365 u28 28),(R Z5344 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z5692 u100 100),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3326,(R Z7128 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R Z650 u93 93),(R Z5020 u106 106),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1640,(R Z5420 u93 93),Z1640,Z1640⟩,⟨(R (R Z2477 u46 46) u64 64),Z5827,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3696,(R Z7593 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5133 u84 84) u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1899,(R Z5512 u93 93),Z1899,Z1899⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),(R (R Z6742 u4 4) u68 68),(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩,Z3955⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4422 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5268 u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2212,(R Z5614 u106 106),Z2212,Z2212⟩,⟨(R u57 Z3029 57),(R (R (R Z6874 u4 4) u68 68) u104 104),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4946 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1389,(R (R Z5362 u90 90) u100 100),Z1389,Z1389⟩,⟨Z2339,Z5730,Z2339,Z2339⟩,⟨Z3422,Z7198,Z3422,Z3422⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z5063 u84 84) u106 106),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1698 65),Z5438,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2541 121),Z5867,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3758,Z7708,Z3758,Z3758⟩⟩,⟨⟨Z882,(R Z5159 u84 84),Z882,Z882⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5530 u93 93) u100 100),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R (R Z6764 u4 4) u68 68),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,(R (R Z4150 u84 84) u106 106)⟩⟩,⟨⟨⟨Z268,Z4610,Z268,Z268⟩,⟨Z1203,Z5300,Z1203,Z1203⟩,⟨Z2236,Z5637,Z2236,Z2236⟩,⟨Z3069,Z6928,Z3069,Z3069⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R (R Z4969 u93 93) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5380 u90 90) u106 106),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2407,(R Z5759 u106 106),Z2407,Z2407⟩,⟨Z3515,Z7287,Z3515,Z3515⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5081 u84 84) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1744,Z5462,Z1744,Z1744⟩,⟨Z2596,(R Z6310 u28 28),Z2596,Z2596⟩,⟨Z3824,(R Z7767 u28 28),Z3824,Z3824⟩⟩,⟨⟨Z938,(R Z5199 u90 90),Z938,Z938⟩,⟨(R u7 Z1984 7),(R Z5551 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u117 Z2855 117),(R (R Z6795 u4 4) u68 68),(R u117 Z2855 117),(R u117 Z2855 117)⟩,(R (R Z4260 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z4905 u84 84) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1235,(R (R Z5327 u90 90) u93 93),Z1235,Z1235⟩,⟨(R u12 Z2252 12),(R (R Z5667 u100 100) u106 106),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7049,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z545,(R (R Z4992 u100 100) u106 106),Z545,Z545⟩,⟨Z1586,(R Z5398 u90 90),Z1586,Z1586⟩,⟨Z2441,(R Z5787 u106 106),Z2441,Z2441⟩,⟨Z3611,Z7476,Z3611,Z3611⟩⟩,⟨⟨Z788,(R (R Z5106 u84 84) u93 93),Z788,Z788⟩,⟨Z1808,Z5481,Z1808,Z1808⟩,⟨(R u116 Z2644 116),(R (R (R Z6721 u4 4) u28 28) u68 68),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3863⟩,⟨⟨(R u117 Z1053 117),Z5220,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2044,(R Z5570 u93 93),Z2044,Z2044⟩,⟨(R (R Z2903 u52 52) u64 64),(R (R (R Z6824 u4 4) u68 68) u104 104),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩,(R Z4292 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33251 ok33251)
