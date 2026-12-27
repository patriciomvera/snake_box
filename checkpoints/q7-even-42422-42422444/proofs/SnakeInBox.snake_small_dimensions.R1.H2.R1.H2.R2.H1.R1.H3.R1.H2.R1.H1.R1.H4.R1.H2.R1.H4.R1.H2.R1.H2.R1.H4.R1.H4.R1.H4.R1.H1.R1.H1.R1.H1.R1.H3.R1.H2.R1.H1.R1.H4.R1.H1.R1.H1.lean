import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s10460 : Store4 := (node (node (node (node (node (lf 1204357) (lf 9003002018649834406084) (lf 131955086458956) (lf 1204357)) (node (lf 120956816408716) (lf 9076870067985174806694) (lf 120956816408716) (lf 120956816408716)) (node (lf 7583703085) (lf 25233924214) (lf 7583703085) (lf 7583703085)) (node (lf 14295867589) (lf 1736788) (lf 14295867589) (lf 14295867589))) (node (node (lf 9664798852) (lf 16711950553) (lf 136354743648356) (lf 9664798852)) (node (lf 11476983971) (lf 1080994217999302828) (lf 11476983971) (lf 11476983971)) (node (lf 105015777091751) (lf 3391821) (lf 105015777091751) (lf 105015777091751)) (node (lf 13758980291) (lf 102265050841116) (lf 13758980291) (lf 13758980291))) (node (node (lf 5436219409) (lf 14832803997) (lf 5436219409) (lf 5436219409)) (node (lf 2617548809) (lf 1085498367919390896) (lf 2617548809) (lf 2617548809)) (node (lf 532539) (lf 3359083) (lf 532539) (lf 532539)) (node (lf 7449862223) (lf 123156845821996) (lf 7449862223) (lf 7449862223))) (node (node (lf 116558232961156) (lf 6913040483) (lf 116558232961156) (lf 116558232961156)) (node (lf 97318390292621) (lf 2007253) (lf 97318390292621) (lf 97318390292621)) (node (lf 864796144030826654) (lf 3187075) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101206673) (lf 131953610063926) (lf 15101206673) (lf 15101206673)))) (node (node (node (lf 1597587) (lf 9076798002144061571270) (lf 125358553464916) (lf 1597587)) (node (lf 6375858207) (lf 1974501) (lf 6375858207) (lf 6375858207)) (node (lf 132504104607919) (lf 16376496348) (lf 132504104607919) (lf 132504104607919)) (node (lf 125908377182341) (lf 1884262) (lf 125908377182341) (lf 125908377182341))) (node (node (lf 112710479093893) (lf 122060556353738) (lf 134702523777060) (lf 112710479093893)) (node (lf 8338730055520019054755) (lf 7584211047) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 9076626847213796245654) (lf 3490133) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1495237412451287052) (lf 125354795368476) (lf 1495237412451287052) (lf 1495237412451287052))) (node (node (lf 14027202705) (lf 6510338127) (lf 14027202705) (lf 14027202705)) (node (lf 3959791659) (lf 2007267) (lf 3959791659) (lf 3959791659)) (node (lf 532509) (lf 3506539) (lf 532509) (lf 532509)) (node (lf 16040845519) (lf 136350985551916) (lf 16040845519) (lf 16040845519))) (node (node (lf 100066162565266) (lf 15369789603) (lf 100066162565266) (lf 100066162565266)) (node (lf 1062946280693858444) (lf 8121147447) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12953567416) (lf 3408255) (lf 12953567416) (lf 12953567416)) (node (lf 1745107) (lf 125356808634426) (lf 1745107) (lf 1745107)))) (node (node (node (lf 9463472261) (lf 66526426882133) (lf 125358687682646) (lf 9463472261)) (node (lf 12819095703) (lf 199018987405354) (lf 12819095703) (lf 12819095703)) (node (lf 1080961229026328720) (lf 3482023) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1777861) (lf 117660629778496) (lf 1777861) (lf 1777861))) (node (node (lf 1216014783430770704) (lf 1843421) (lf 828759097586614280) (lf 1216014783430770704)) (node (lf 125905692565667) (lf 131407076245678) (lf 125905692565667) (lf 125905692565667)) (node (lf 16644513974) (lf 3375461) (lf 16644513974) (lf 16644513974)) (node (lf 8707854109071898132676) (lf 8264961085922410414108) (lf 8707854109071898132676) (lf 8707854109071898132676))) (node (node (lf 14161191059) (lf 14967038111) (lf 14161191059) (lf 14161191059)) (node (lf 95669055742114) (lf 2023635) (lf 95669055742114) (lf 95669055742114)) (node (lf 4362592311) (lf 3482023) (lf 4362592311) (lf 4362592311)) (node (lf 132505178595533) (lf 9150620983040286703660) (lf 132505178595533) (lf 132505178595533))) (node (node (lf 102814874558611) (lf 195719848542276) (lf 102814874558611) (lf 102814874558611)) (node (lf 11879702695) (lf 7986798647) (lf 11879702695) (lf 11879702695)) (node (lf 13624713411) (lf 1409068) (lf 13624713411) (lf 13624713411)) (node (lf 14430134467) (lf 117660629778496) (lf 14430134467) (lf 14430134467)))) (node (node (node (lf 11074183301) (lf 14564384981) (lf 131956428636256) (lf 11074183301)) (node (lf 2885984291) (lf 16175177901) (lf 2885984291) (lf 2885984291)) (node (lf 12282388627) (lf 3178785) (lf 12282388627) (lf 12282388627)) (node (lf 972891882010476680) (lf 131955757547606) (lf 972891882010476680) (lf 972891882010476680))) (node (node (lf 1433759) (lf 15101305045) (lf 972878685588357156) (lf 1433759)) (node (lf 126455515504802) (lf 1657386792661942320) (lf 126455515504802) (lf 126455515504802)) (node (lf 104466155454634) (lf 3506533) (lf 104466155454634) (lf 104466155454634)) (node (lf 5436465227) (lf 105564659515436) (lf 5436465227) (lf 5436465227))) (node (node (lf 117108525670547) (lf 1013431976714764496) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288703019) (lf 1728691) (lf 3288703019) (lf 3288703019)) (node (lf 106115691405471) (lf 3424633) (lf 106115691405471) (lf 106115691405471)) (node (lf 132506252353741) (lf 116560447045686) (lf 132506252353741) (lf 132506252353741))) (node (node (lf 12550627475) (lf 130307497435301) (lf 12550627475) (lf 12550627475)) (node (lf 16040452267) (lf 16577781943) (lf 16040452267) (lf 16040452267)) (node (lf 55531042086981) (lf 1490998) (lf 55531042086981) (lf 55531042086981)) (node (lf 1744981) (lf 116561923440716) (lf 1744981) (lf 1744981))))) (node (node (node (node (lf 1335429) (lf 9003002018649834406036) (lf 136353133035596) (lf 1335429)) (node (lf 990878240020267148) (lf 1892581) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 62126769446957) (lf 206716307161176) (lf 62126769446957) (lf 62126769446957)) (node (lf 15369609413) (lf 1753174) (lf 15369609413) (lf 15369609413))) (node (node (lf 1155085) (lf 14967087259) (lf 131956831289446) (lf 1155085)) (node (lf 12013854883) (lf 1957999) (lf 12013854883) (lf 12013854883)) (node (lf 7010591510958326464662) (lf 3490125) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 113263389532354) (lf 105563585773596) (lf 113263389532354) (lf 113263389532354))) (node (node (lf 9731940489) (lf 14832738461) (lf 9731940489) (lf 9731940489)) (node (lf 3288653833) (lf 974947) (lf 3288653833) (lf 3288653833)) (node (lf 483373) (lf 3391851) (lf 483373) (lf 483373)) (node (lf 14966989007) (lf 125355869110316) (lf 14966989007) (lf 14966989007))) (node (node (lf 116558702747780) (lf 827491) (lf 116558702747780) (lf 116558702747780)) (node (lf 1062946280693907620) (lf 991351) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 860289795624386718) (lf 3416479) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 16174948497) (lf 136351656640566) (lf 16174948497) (lf 16174948497)))) (node (node (node (lf 1597603) (lf 9076770979996205891734) (lf 126458065109076) (lf 1597603)) (node (lf 10671579287) (lf 2040037) (lf 10671579287) (lf 10671579287)) (node (lf 106114751766673) (lf 210014640652382) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430101703) (lf 1966192) (lf 14430101703) (lf 14430101703))) (node (node (lf 112711552966797) (lf 122060556353690) (lf 134702523793446) (lf 112711552966797)) (node (lf 1351717) (lf 7584211023) (lf 1351717) (lf 1351717)) (node (lf 9076653869361651826838) (lf 3318163) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 114912724082885) (lf 126454307012636) (lf 114912724082885) (lf 114912724082885))) (node (node (lf 936845489248239752) (lf 15101321423) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 10994520702001000833058) (lf 2007251) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 368669) (lf 3375473) (lf 368669) (lf 368669)) (node (lf 1712209) (lf 9150404810258172526636) (lf 1712209) (lf 1712209))) (node (node (lf 117658348609682) (lf 15504007363) (lf 117658348609682) (lf 117658348609682)) (node (lf 3288719403) (lf 974951) (lf 3288719403) (lf 3288719403)) (node (lf 12953567408) (lf 3441023) (lf 12953567408) (lf 12953567408)) (node (lf 14295916739) (lf 126456320278586) (lf 14295916739) (lf 14295916739)))) (node (node (node (lf 10000343173) (lf 66526963769431) (lf 136353804124246) (lf 10000343173)) (node (lf 14966579351) (lf 199018181902378) (lf 14966579351) (lf 14966579351)) (node (lf 1080969475564880016) (lf 3383707) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1613961) (lf 136352327729216) (lf 1613961) (lf 1613961))) (node (node (lf 1302673) (lf 1810645) (lf 972878683709308936) (lf 1302673)) (node (lf 125905692565637) (lf 1974385) (lf 125905692565637) (lf 125905692565637)) (node (lf 16644571321) (lf 3391845) (lf 16644571321) (lf 16644571321)) (node (lf 8707854109071898132620) (lf 8486322014807327686684) (lf 8707854109071898132620) (lf 8707854109071898132620))) (node (node (lf 10403111059) (lf 1008928926440472734) (lf 10403111059) (lf 10403111059)) (node (lf 102266259726498) (lf 2023603) (lf 102266259726498) (lf 102266259726498)) (node (lf 4228341815) (lf 3252619) (lf 4228341815) (lf 4228341815)) (node (lf 15101206735) (lf 9150666019036560490540) (lf 15101206735) (lf 15101206735))) (node (node (lf 10537361555) (lf 195719848542244) (lf 10537361555) (lf 10537361555)) (node (lf 12819243183) (lf 16712130775) (lf 12819243183) (lf 12819243183)) (node (lf 13624729795) (lf 116559775957036) (lf 13624729795) (lf 13624729795)) (node (lf 14430134419) (lf 125357211287616) (lf 14430134419) (lf 14430134419)))) (node (node (node (lf 13221666949) (lf 136903762043093) (lf 136354475212896) (lf 13221666949)) (node (lf 2886000675) (lf 15906676941) (lf 2886000675) (lf 2886000675)) (node (lf 12550824099) (lf 3309867) (lf 12550824099) (lf 12550824099)) (node (lf 1663051) (lf 131956428636256) (lf 1663051) (lf 1663051))) (node (node (lf 1695919) (lf 15101305037) (lf 828759099599880230) (lf 1695919)) (node (lf 126456052375714) (lf 202317723467824) (lf 126456052375714) (lf 126456052375714)) (node (lf 104466155454618) (lf 3359079) (lf 104466155454618) (lf 104466155454618)) (node (lf 6376005711) (lf 112161729380396) (lf 6376005711) (lf 6376005711))) (node (node (lf 117108525670533) (lf 123709958095064) (lf 117108525670533) (lf 117108525670533)) (node (lf 3020251149) (lf 1108019663920054450) (lf 3020251149) (lf 3020251149)) (node (lf 105015911309487) (lf 3449251) (lf 105015911309487) (lf 105015911309487)) (node (lf 123709085556881) (lf 123157516910646) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 1286173) (lf 9003074083391570215076) (lf 1286173) (lf 1286173)) (node (lf 12819226791) (lf 16577650871) (lf 12819226791) (lf 12819226791)) (node (lf 11953868503918561476612) (lf 1523770) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1531272257522516036) (lf 123158993305676) (lf 1531272257522516036) (lf 1531272257522516036))))) (node (node (node (node (lf 1597573) (lf 9003002017000365523092) (lf 117661971955796) (lf 1597573)) (node (lf 120956816359564) (lf 1974503) (lf 120956816359564) (lf 120956816359564)) (node (lf 7583834161) (lf 25233924184) (lf 7583834161) (lf 7583834161)) (node (lf 15369674949) (lf 1835104) (lf 15369674949) (lf 15369674949))) (node (node (lf 112710479126669) (lf 14967005339) (lf 136355548954736) (lf 112710479126669)) (node (lf 15235080355) (lf 7584211047) (lf 15235080355) (lf 15235080355)) (node (lf 9076653869361651925158) (lf 3391829) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1679437) (lf 112160655638556) (lf 1679437) (lf 1679437))) (node (node (lf 11879456909) (lf 1826911) (lf 11879456909) (lf 11879456909)) (node (lf 3288637449) (lf 974931) (lf 3288637449) (lf 3288637449)) (node (lf 483357) (lf 3441003) (lf 483357) (lf 483357)) (node (lf 13893198023) (lf 126455380754476) (lf 13893198023) (lf 13893198023))) (node (node (lf 100615985488019) (lf 843875) (lf 100615985488019) (lf 100615985488019)) (node (lf 1062946280693907596) (lf 8121147495) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 106115691389105) (lf 3359103) (lf 106115691389105) (lf 106115691389105)) (node (lf 5839167571) (lf 105565599039546) (lf 5839167571) (lf 5839167571)))) (node (node (node (lf 106663500726404) (lf 1777753) (lf 131955623329876) (lf 106663500726404)) (node (lf 12819095707) (lf 2040049) (lf 12819095707) (lf 12819095707)) (node (lf 132504104607917) (lf 210014640652350) (lf 132504104607917) (lf 132504104607917)) (node (lf 15503909063) (lf 2031736) (lf 15503909063) (lf 15503909063))) (node (node (lf 774704907479523460) (lf 122060556288154) (lf 828752500516749320) (lf 774704907479523460)) (node (lf 6778298403) (lf 909415) (lf 6778298403) (lf 6778298403)) (node (lf 9076653868811560468630) (lf 3490145) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 112713566560397) (lf 131951865233436) (lf 112713566560397) (lf 112713566560397))) (node (node (lf 10134659219) (lf 15101321375) (lf 10134659219) (lf 10134659219)) (node (lf 102815948431523) (lf 2007219) (lf 102815948431523) (lf 102815948431523)) (node (lf 1564735) (lf 3441009) (lf 1564735) (lf 1564735)) (node (lf 62128917192781) (lf 9150503889449974857772) (lf 62128917192781) (lf 62128917192781))) (node (node (lf 102815008792731) (lf 15504007331) (lf 102815008792731) (lf 102815008792731)) (node (lf 7449485359) (lf 974935) (lf 7449485359) (lf 7449485359)) (node (lf 12953518256) (lf 3473791) (lf 12953518256) (lf 12953518256)) (node (lf 14295916691) (lf 131953878499386) (lf 14295916691) (lf 14295916691)))) (node (node (node (lf 10000375941) (lf 66526963769429) (lf 125359358771296) (lf 10000375941)) (node (lf 14966841503) (lf 16175177957) (lf 14966841503) (lf 14966841503)) (node (lf 12550856883) (lf 3162383) (lf 12550856883) (lf 12550856883)) (node (lf 1777873) (lf 126458065109076) (lf 1777873) (lf 1777873))) (node (node (lf 1433745) (lf 1810637) (lf 828753601907441700) (lf 1433745)) (node (lf 6912663591) (lf 202317723713616) (lf 6912663591) (lf 6912663591)) (node (lf 1531963) (lf 3424613) (lf 1531963) (lf 1531963)) (node (lf 8707854107422429315212) (lf 100067101294636) (lf 8707854107422429315212) (lf 8707854107422429315212))) (node (node (lf 14161207443) (lf 1585320401457315920) (lf 14161207443) (lf 14161207443)) (node (lf 1417261) (lf 1859795) (lf 1417261) (lf 1417261)) (node (lf 106115691405495) (lf 3375481) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101206733) (lf 102266795671606) (lf 15101206733) (lf 15101206733))) (node (node (lf 12550643867) (lf 1603336999258325028) (lf 12550643867) (lf 12550643867)) (node (lf 11745452199) (lf 16712130743) (lf 11745452199) (lf 11745452199)) (node (lf 15235375299) (lf 117659287601196) (lf 15235375299) (lf 15235375299)) (node (lf 1728707) (lf 126456722931776) (lf 1728707) (lf 1728707)))) (node (node (node (lf 13221798021) (lf 15101272277) (lf 126459138850916) (lf 13221798021)) (node (lf 11208532131) (lf 15906676909) (lf 11208532131) (lf 11208532131)) (node (lf 12550824083) (lf 3227973) (lf 12550824083) (lf 12550824083)) (node (lf 1486230763086635074) (lf 94568469331996) (lf 1486230763086635074) (lf 1486230763086635074))) (node (node (lf 113261375897744) (lf 15101304989) (lf 972878685722574886) (lf 113261375897744)) (node (lf 126456052433063) (lf 132507192107217) (lf 126456052433063) (lf 126456052433063)) (node (lf 104466155389082) (lf 3424615) (lf 104466155389082) (lf 104466155389082)) (node (lf 7449747535) (lf 116559775957036) (lf 7449747535) (lf 7449747535))) (node (node (lf 85771907383428) (lf 123709958095056) (lf 85771907383428) (lf 85771907383428)) (node (lf 3288703013) (lf 2040053) (lf 3288703013) (lf 3288703013)) (node (lf 105015911309471) (lf 3473785) (lf 105015911309471) (lf 105015911309471)) (node (lf 132505178579089) (lf 125356540198966) (lf 132505178579089) (lf 132505178579089))) (node (node (lf 2214830101) (lf 13208400242012121219110) (lf 2214830101) (lf 2214830101)) (node (lf 16040583343) (lf 2039929) (lf 16040583343) (lf 16040583343)) (node (lf 14295802051) (lf 1572928) (lf 14295802051) (lf 14295802051)) (node (lf 1531272257522515988) (lf 125358016593996) (lf 1531272257522515988) (lf 1531272257522515988))))) (node (node (node (node (lf 1335443) (lf 9003002018649834291348) (lf 123159530176596) (lf 1335443)) (node (lf 6375612447) (lf 2040039) (lf 6375612447) (lf 6375612447)) (node (lf 106114751783085) (lf 1121531563521802424) (lf 106114751783085) (lf 106114751783085)) (node (lf 15369543813) (lf 1867876) (lf 15369543813) (lf 15369543813))) (node (node (lf 112711552868493) (lf 14966939803) (lf 134702523547656) (lf 112711552868493)) (node (lf 15235113123) (lf 925807) (lf 15235113123) (lf 15235113123)) (node (lf 9076653869361651925142) (lf 3424597) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 44535388921925) (lf 116558702215196) (lf 44535388921925) (lf 44535388921925))) (node (node (lf 14026940557) (lf 6510338135) (lf 14026940557) (lf 14026940557)) (node (lf 1400875) (lf 811091) (lf 1400875) (lf 1400875)) (node (lf 532525) (lf 3457387) (lf 532525) (lf 532525)) (node (lf 14966972619) (lf 131952938975276) (lf 14966972619) (lf 14966972619))) (node (node (lf 118209782145171) (lf 15369789635) (lf 118209782145171) (lf 118209782145171)) (node (lf 1062944631225090188) (lf 8121147479) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 106115624272048) (lf 3383707) (lf 106115624272048) (lf 106115624272048)) (node (lf 14430150867) (lf 112162668904506) (lf 14430150867) (lf 14430150867)))) (node (node (node (lf 4630814725) (lf 53332287348821) (lf 136353669906516) (lf 4630814725)) (node (lf 14966579355) (lf 199018987405386) (lf 14966579355) (lf 14966579355)) (node (lf 132504104607889) (lf 210014640521278) (lf 132504104607889) (lf 132504104607889)) (node (lf 1035945575865442498) (lf 116561118134336) (lf 1035945575865442498) (lf 1035945575865442498))) (node (node (lf 918828891648401540) (lf 120960373571738) (lf 828753600028393480) (lf 918828891648401540)) (node (lf 6778363941) (lf 131957436039342) (lf 6778363941) (lf 6778363941)) (node (lf 136902151184567) (lf 3514795) (lf 136902151184567) (lf 136902151184567)) (node (lf 130305886871693) (lf 7527091322972686172188) (lf 130305886871693) (lf 130305886871693))) (node (node (lf 10403094675) (lf 14967038159) (lf 10403094675) (lf 10403094675)) (node (lf 102816082649251) (lf 2023651) (lf 102816082649251) (lf 102816082649251)) (node (lf 4362592315) (lf 3457393) (lf 4362592315) (lf 4362592315)) (node (lf 123709085573325) (lf 9150548925446248644652) (lf 123709085573325) (lf 123709085573325))) (node (node (lf 10671595675) (lf 1876069) (lf 10671595675) (lf 10671595675)) (node (lf 11879702699) (lf 974903) (lf 11879702699) (lf 11879702699)) (node (lf 5033730115) (lf 1277980) (lf 5033730115) (lf 5033730115)) (node (lf 1761491) (lf 116561118134336) (lf 1761491) (lf 1761491)))) (node (node (node (lf 13221601413) (lf 123709622509781) (lf 126458870415456) (lf 13221601413)) (node (lf 10625612834976808796176) (lf 16175177933) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12282388643) (lf 3293455) (lf 12282388643) (lf 12282388643)) (node (lf 1777801) (lf 131955623329876) (lf 1777801) (lf 1777801))) (node (node (lf 1695889) (lf 1810589) (lf 828759099465662500) (lf 1695889)) (node (lf 100617059360931) (lf 202317723713584) (lf 100617059360931) (lf 100617059360931)) (node (lf 4228341803) (lf 3457381) (lf 4228341803) (lf 4228341803)) (node (lf 8707854109071898083468) (lf 102266124582956) (lf 8707854109071898083468) (lf 8707854109071898083468))) (node (node (lf 1220629) (lf 1585320401054597152) (lf 1220629) (lf 1220629)) (node (lf 26941055131685) (lf 1859763) (lf 26941055131685) (lf 26941055131685)) (node (lf 106115691405487) (lf 3408249) (lf 106115691405487) (lf 106115691405487)) (node (lf 16174948557) (lf 112162400469046) (lf 16174948557) (lf 16174948557))) (node (node (lf 12550660251) (lf 195719848296484) (lf 12550660251) (lf 12550660251)) (node (lf 12819226795) (lf 16577781975) (lf 12819226795) (lf 12819226795)) (node (lf 1613893) (lf 136350985551916) (lf 1613893) (lf 1613893)) (node (lf 1728659) (lf 136352327729216) (lf 1728659) (lf 1728659)))) (node (node (node (lf 7231862348606289805445) (lf 136904298930389) (lf 131956697071716) (lf 7231862348606289805445)) (node (lf 11476967587) (lf 15906480301) (lf 11476967587) (lf 11476967587)) (node (lf 105015777091763) (lf 3244363) (lf 105015777091763) (lf 105015777091763)) (node (lf 13893214411) (lf 100066027552796) (lf 13893214411) (lf 13893214411))) (node (node (lf 3288604689) (lf 14832804045) (lf 972878686393663536) (lf 3288604689)) (node (lf 3288653861) (lf 132507192107185) (lf 3288653861) (lf 3288653861)) (node (lf 102816283967642) (lf 3457383) (lf 102816283967642) (lf 102816283967642)) (node (lf 6375989323) (lf 117659287601196) (lf 6375989323) (lf 6375989323))) (node (node (lf 116558702747794) (lf 123709823844560) (lf 116558702747794) (lf 116558702747794)) (node (lf 3020201997) (lf 2007269) (lf 3020201997) (lf 3020201997)) (node (lf 864796144299262110) (lf 3506553) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 16175079633) (lf 126456051843126) (lf 16175079633) (lf 16175079633))) (node (node (lf 120956816408724) (lf 15504007335) (lf 120956816408724) (lf 120956816408724)) (node (lf 1450033) (lf 206716307161176) (lf 1450033) (lf 1450033)) (node (lf 15369543875) (lf 1671244) (lf 15369543875) (lf 15369543875)) (node (lf 1531272257522401300) (lf 126457528238156) (lf 1531272257522401300) (lf 1531272257522401300))))))
set_option maxRecDepth 524288 in
private def p10460 : Prog := (q (q (ReplayFast.packedGroup 6 0x4ec15180a105b20b4c140823f045d0d2e171834a86270b8c1898482852b08dc14a41c7838e068a24bc075046e125c1164103854e040c26944d5839a1352273c10109a5139616b82690691138e030807e89c3071c12940cf807604e2054c0a9019e00f226ec18509b9137e13282a505210fc61df814707e1137612081e9063601d4100822f099e071c10c825289b70e14109838281df03bc022811089b300ec09d407180e20d2201dc11b023a003201bc03b006e044226bc0c70279120e153843688e70994156847309050d2e153834a89ab0a9c15a44a583ce1292096c155022a04b2269c47d08b513460f3821b0401113615482b4852b0a5422644cf8072025422a405780ae01fa24bc237065e034414d8496895f0b7c14d8444889f12bc1fb4359814204e21a4c13f089e04ea00ec23303d2007400c81c286730a641ac432386460d3c26641fb83f60ce213ac27506910fd61fa81470789133615682eb061513260578332895f051c1e443a7877a052c1d340df82f2037a256c14b073d0ea60a583a884f709ec1aa44ab842a105a24bc23500ea08ac16a82d9013e081c0d68080892b07bc24a448d828e0f0a012c02509190e8e0ec825c86930e740a383a2868b0b9418040db84e2036c24b432f846e12b2191c265055a0a3a13ac1490991034606884af095601d424640df868a0d24197832304ea037c0d444cb822a055409d44c982960ee2068c0070012034224bc4970351131e1188308898b07dc03c822a847f05cc0e281a2835708fc0d58464898707ac100820302e2016400644c181de034a25fc08d02bd12f6177815106190d4e1728353092512ee1d5814907e912e625b84b5896a0daa25bc2eb05520c2a193c327056e02fc13e41f383e60b6a0ffc21503fd025e04b830281970a9c065445f854e117a059c0b3040d12d618a845a88c7118c13944b385c60cca24fc13102d1104e1f68145075905ee24f817a841f08541078412893f05240a083a082f70e8c0a283e482df05bc0bd448b85c2127a1b1c23909150c6e119831a836f090c0db427f846e0d8a016c27f005912ae25584af005d12c60d181e902e2070a257c003000a0346068803b034512b603a822b05b204fa255c035006e034400581a28953073412a431b80ea0c6a253c1150249129610c8200894708740f4806288f70aec23d830488a30b64094427582f209d218dc1e9045509b6136800c81970b8c06542c9827e058a050c0a108a100b616782c905aa028c07880b8802f005c01640cb85ea0c2a018c0cb063600c2250c2d5059e082a21bc2e3061506de14f802b036d0c7e11983088633098413841b9821a05b20cec29d0611030e06180c1086d05ee0dc81a7033a05ec18c831e825b01ac096449f83ce0bec16d449d84c609c224dc23d04b91266040807f002a00ba24bc3230671125617d820889270a94132828e81cb0a7c01580e4892305fc0c3800c891f0cbc1a64329815e09da0fdc32903f51236030808289170874100448984c609ca243c237061103d607a80a101710276078809c890b0b6c053813e806303ac018448385d60c32240c0ef01a1025e04b835488ff098c199436383de0d8a13ac26304e911f615b847b86220d7223cc01900c111de07b803c88eb09ac17c82da88e70a440a680c7027111c60aa846f822a04e2236c24300560212235c0f302c50126024816c869707341a540498092097a193c26104e507f613d833083cb079410782ed03fa0c9c1b540638472080202fc0630002017a234c2a70619058607b816088cf092c0d1446583d20802231c32f0689011e023802e858f0c3c0f08271058e07ea230c1e90385113616f8308840b0614102436783ce080a1b2c23706c701d4115436186ae0c0a021c23505be010a133c26904ce0032114c1e904510d6e086816a86b30434160435385fe0c541a2435184c60a4a1a3c235045d06d614f81b4868300dc01a82ae867f09041844069812601a219ec15900790126079809500910cee04a833a814b08640f380a4867703f4226412b85ba0c22091c12305a604aa19ac35b06790cbe1ad833486430d8c190432d865e0cb2194c32f06510c8e1978322866f0d441a3432b86a20cfa192c351066d0c761b3834084f70d9c19d420385c2080a103c2df04f50816170820684030b8410041c385c20812021c29b061100460088042809301240e1803c83bf077c12f431b86560c6a18cc35306390c5e079815e804300cc010431586b60d62018c31700610c3e1b1832485db0bb4123830e812f0d9c1b283068043004c010403f807e025c01883150631010e0218020869f0da41a1c36306850c561b08314813b027405c431186220d3a22fc2e305ea0c3222ec1cb0361110e171844288b70b8c180431386ca0c4c1aa8300814b0b840c0823f0401028e05180a505b50bd617a8364860f0b8c18742f586260d54181412f85ea0b74097830688b30b8c181445785de0c3a0eec1dd05810c9e1ad832688ab04ec09e811b01a1042608781090079114e12180250101114607a80d086970c2c15a836506ce0d2a04fc13b027e027c227c0f701a111360e4803c889708ec0d94449847606da223c29f06111116121830886670c04139835703c30d8c19941d383a6078401e444386020c341aa844186ce0d920f6c2e9060507ae0f581ed0019) (q (ReplayFast.packedGroup 6 0x2be20a80af078108fe03a84ca845f08541cd40b585e202d20f2c2a503ca124a116c0ff03bd084e170833e80ab0b84092812901220154245806a841f0b1c1b0411d823a0032104c2e1063d03ae12080ea8037006c10041f3854e0a420e2c2e90601063e0e4818e83830f7405783b4831f03f4157408b870a091c1c1405380a6022a0b9c01300c102760e28173031d00b6016809d040d06f60e081bd04a907c614c80e2838f0aac124830a82eb0b54115822f02ea071a041c08306ed07be15a848f04e1059e221816709a507960d382b482cf05340b340eb83d6080204dc2a704ca116c22180eb09ce0d5c1ae808906860cac1888291026e026a0efc263064a0cdc0ef8272836b0a9c0da816b01fe134a05dc0a30175077e01480ab018e038a0b3c0ff02cd06fe130836906d60db40f0833506220c9a04dc2a905ca124c1328291089a134c0df827d0136076e020803082c30614085411b8056046a085c23308c900f608581070079047608e8160839f0214040804f08f1070e17d81f0828305041db41b5829a110a045c08b00d506be08680e881a703dc06941ad82520494048806a83531384117419b81fa0ac20b8c2df090d01ce11b81f700e605c40e3822e82e308dc11580730019031617c811d05b5030e062842d018610d202ac12900aa0b6a01ac0350066057a0b0c2fb03e5047608b8160818b031408e416182320032062c0c5017e10ba04bc0970725056612081eb001a0164101411d8876030c218411b848606d207cc14f088503ae25a843681bf055c19e40dd847a0c2204bc38f04220e42041c37304220dd2036c08300da001411e82d901be08040c081df05c208f404b4069841601a4104406d81060b8403681e501b901b604182e1000a08f404b806d0105037e041821d0009037600281e900ea0d2400580dc80db001403a831b027604fc229806d049611da06ec23d0636119c11740db84c60a3a065c1d50935027e153847d08b1020e0028171023a020a04bc2a1061101b603684ce810708f402bc07508b9008e0ed81cf00790016011800501961052002c09f01b609040758097022a046c16c80df000a01d413f822f048a093c041805b02b2015a06dc2ef012d027e06d8097813e025c075409f81d6027c065802300ea08dc09d814d0812037420840eb80460fca06fc0cb00460014210402381be008c07580f882b3083426140eb85b209fc1278075046e08bc041805b023603aa09ec10902d903e6177802281d7086426140df8046036e16c84ae810709040e18083035a12c2068c26b04d9025e04f80da8047008c1e08097014f0b8c03840978046001420d407184c6132202bc2e305fe0d542208307029a127a012c2e3012d008e012809f01b6008c03a813b027e01d4063800500ae084c107840480af053411b82e306060d5c1aa834308820d44183819b048a08b2012c0a700ae0bec01282e103ce04f2012c057014e01c403a81ef04fe08dc09d8349045e0944127815b0006002c0d180250079015e06d8075046e04ec0a680d1077a015c24b40d180ea04ec0a68237028e0fc406e83ee814f029c03a80eb04fd029e06d8075046e12bc09f81610596133c11680d1010206bc18440238046037c04fc075013e0d2409f80a1014d008e01182e101f2037c0f382fb027b01d424240f980ea008c0b084cf063503ae128816081bf008c06dc1e9095d02a610c8366804703ac002841b000a0a5406f80db01520b6416682d305ae04541e5800504c601d411b84af06ca08bc12284cf049e066c19183d10046115409e80f9018e0284149828107a6079411f4023829a055c22b803d06d2114c19083cd010205e401181a88153001403a8237027604fc04f8349029a028417980a780ea04fc053800b0276056411b827f03de093c11780a908a6068a179c057079d036e06f829502e2045416682d9000a0f8c002826300ea08dc2578365045e0914267824f03360bcc06d840285e7114c0f2803d084a055c26b829282e301d40b8834881bf001406f83c885df08dc03a811d08b9036615380d885270a9c177834f052103ae00280cb0841037e0a3800507ed036e0bc80df01b60a4a018c0eb00610a56002840e83cb0a5c22241a1822a0d642534071800e01c20b8c23708f503660578489091e036206ec05703c9036613182b701b20374231802984c60a42002c2dd00ea08dc014829505e609fc0f7824f045e12140d1811d000a05c403f84d100c100a611b807505ba123417981ef068e0684242803b00520202242c4850691123603a848d05b20d2400181f703d208dc2714295852a12ba068c23700ea034411644af846e01d41b2822f099e138224bc1e5077d0a560f48294891b01d41a38365033e133c129448384ca0bc415280b5816a09f21f9c0cb091a0fca23dc003000e138a22ec07f0102005403043cf83ca0f3a227c19b08b907c60f882da86970734080847a85eb0a9c26942b9833605dc0d8429580ea08dc14a4121824204e20b0c13f02c204ea14ac2d903ee0d2400184e281970a2c03a84dd095e0a5406584250836100c0e683c9092e0a9c12282f509960f8c177836d0622040415c42f5889e032e1c284dd095e0a5424b824506960854065807509ca08dc17182f5060e133421b814d0906108a1a5c24507f20d2c20642ef854e0bbc1854483827a) (ReplayFast.packedGroup 6 0x4e4085800b043200b2006c29d001a049200fc28300e6007c12882890136044200fc28300020a240b580ff003e01f408a847101ea129c17d8052803f03fc0398001012a017c03e84710996033401e80e100ae01e41338491032e007a01ec29d05be045423884cb02420334184807900ee088c248803d040e0b3c046818b0929025618283570686050c23881b9018e137c0ac407d813e104a039c2df024e02da02bc191024900ee08a8155034200ec167848a807704540aa84710142014a016c253034601ca006c02d014500061448213000206d41f040018512015c174828900fa0004180835d06220374006828309aa0592006c2e9017e0c02000c00100fa003401d824103f500ee144803b00af100409d8128807701f41448001001a051c09d828302ca0d2c1e2400d80fa084c17e8160800301f4174828900ae0374180835d06560c44000800d07f610041fc83e7042a054a006c28302ca13540d4400180fa084c11b800100ea05d4092818702fe124400680cf0076033404a81570591015e144807d05d2015c061830106ba051c188818909aa0f0202bc28900fa084c02b816703b906c60da840c80af08f402b40d182620342061c3bb0312100205dc45b06ba056419580b480fb0a2403e83e1017601f4206807d01860b7c09381b8818701f420c821503da02fe1ae832b050606a203ec0c300fa0e7c0f780be80fb030c05d83d90362030c1ed83d7042a0c141ae831106ae0d0c03e81e505060f7a0d8c0c3075e0ec410a81cd060a0d74188844d05060eca0b3c2fd054e04c40b340c385d20c04061813b06ba0c44141841709aa0ffa094c28307fd01f61af832d06ae0c3c10a807d03fd030e09d80c305060eaa061c14b05060b7c09383c4817f052c1da40bb830a02ec106810a81770614141828902520b7c17e80c3024a0b5416780bb017e03fc0d883e103920f7a0d8c30506ba0c441958165035204ec0c783fe835302d42114165883204ec20b40c3818612b41da40c385060a240948164817f030c09880be8187065c0614165837204ec0ac40c38262030a05bc37102960dba022c0f5016e011209ec1950935048607a8120827312040b281388277071413d84828247040409e40238046112a079c4bf0101014e029813a81e311342278352813b02740d840ed835208aa029c053024503460b6816908d603cc07840c583c20d0c24e82b901b5021e23a80d1018900fe0e68257049612a415d81bd01da021c01f40b584ca0ab405a4199853a082204ec09d033101f603e824a82a7054c22f421386f20ba41be830106aa11040a884bd08d20ab41c58285071108461c08215070907ee12484da82e30a740b840578002015a074c49d02ee128a073c0e7098203a20fbc1fb04e904b6118812c821f0a5c08741f5842a07d2004c24303ed00060048000829305241b741f188b6047c1ae4161843a05820a3c00503b901be0028146806700cc03741b383660e620a1c1f1073a050c1d0420f82860fa2105c241009907ee002814081530f540a183b4809b0bdc0c6821903ce0134054414787d2050c1e14141828e05041dc41f1829605141db41dd878e050c1f641d385c60c320dcc3c702960eb205cc0f5017105f608a847282b30f140a1814b07d600141d54111845e0e5a01cc03901e300cc08840b981e202e2096c24d04b903c607880e2823b05f40ac406f846e01bc24c408d899601dc096401b8036080a033c1d304bd018e033811c808f085c0314015847a05b40b481b908d60254046849b0126020400a804682c304c4024411f854e07c2024c049023d043e08781dc82270584002404581c6039c022811280ff023403f41f7888e01b20b7c16f056904ae14f812a83eb05e40b182c3058a07ec13841f1862208b415b400d865e0d94066800c83df0b7c093412f844204ba0f1c23308c1072617282a50279070e1d483c2834f069c15a411d85f6082c25082d903860472006c1f703ea003206bc30106ae0d0c09e80d7052106ce1088396834f069c14740178366005c0d8418f839a0aea05fc439087e02fc21e40fb849e03ec0c7406383ce018a025c2d7009503be0a982ec8003001c000406d84de01b2070c0e101dd06be08681f083370a640d74073846608a2000c00100e5063e168845082e708e410f8258817b03ec05e416382f2085410741618532084a0afc2eb055206fc25b4049847a01240b4413d88fa0c02094c21d02c1037614e82df01b9049e14e84c6823f08f412d40fd84c202d2049c23b074501a615481ee809b082c0268068810b087c085404b824e04a407d80928027072411b80950102057c042833b0026063c08482e1009e05cc0f1804a802703f404a82370102058c19d8095046e02040af8085009e0724112819b06120be400982db023e04f40c7416380ea058a0cdc1c90335004e068834100260af415f804a82bf03f404a8237010201d40af4029854e00a200ac081002a01fa064c0c909bd09ae14c820884af073415a425189560e52127c2d105b2049a0f7c26103dd049614e820681470b5c16781248127028c05c406b812601aa0a3c143028e0f9209fc13f011a04e2125c1cd04ad09260c284a4840b08e410e820483130a9c27340cf831203340674189801a01e426c4107853e041c01e8023033e112a059c29d031202ca123c1790939))) (q (ReplayFast.packedGroup 6 0xe22002c26f04360b7415981e70466042c00d8177002a0e240c6804d000e0014043400385fa000c17e8263003a0e2c00f845b09660d74055802f0015007617e800304c6007c25980ab03e20a7c0054003871a0df4011838904c6000c22d835706aa0d0c2208021054e0072011c263071a000c011837d068a0d5c1aa834308820ab40104023871a0d141ab834304c60b9419980ab003e0ab414880c7035e026c1c5401f803e0e3200ec285071500661438388802f03f40fe83188027053c0a8837b02fa0de2008c37f070a0a9c12b834d062a0d14007c28307110006007800105be08e402382790611003e1c182e7002201ec0c2800f00260dc41538122801f0e0c173837f070a136c17f802506ba0414007401187060b9c1bf800106de0614008838509b6073417f835f046600740f18145065a01741bd803904a900460c28239040a087400c801680130dfc14d828303060e241728011001208d41bf4011804608340c182830536136c11d81d50892004404e402385060e2410680a5042208ec0ea84b9048a0962010c1d301f20a440a6837b018e11ba003c00700c5005e02f805d00a2080200ac38700d20e2a009c01500260d8a00ac29d04d202c4103401385aa02cc0f5400d846a04aa004c2ff06ba0c44078400585b2045c08c801b0406017408e80ea8007084c01380030302005c0018027000a06dc08d80130355001600182e1002e009c17e8005001200540144005800a000c0528026800b008c00282850019001600b806d05c6005c013824305fa136c17f835703c212240558005052e0082002c14d05c6136c17f8355088211a41ab83c706860dec1c580c90711000e00b8027000a00ac121808100ea005c0138243000a00ac14f846d0102013c0e780610006039a009c191032a06da002c013002e00141088031006600b41db8153015100c60098211050a004c17182ff06ae078401884888067051c00b400d836a0032018c26f01760702010c13102d205b405e846b00fe0084184842908560304213402385fa127a009c017004e004c065824300560204047829f020e089c072816b01ee008a009c0130053005c17e806d01a1004e00b802703b2024c014802b06b6004c19c4029802e0bf4036801582620052013c029001500961af832d06ba0c4401f40178426116c1ab8031002e009414f835d023e078424480ab07160a7c086819b03be009c151833903a2037c1ad4031802e116c1ae8025053e047c2098025005f0a7c08681df0546075c19c4017802e116c1aa844106ba0c441ab834303c20b8c0a18135014e098c24481b9054e0c4c17a846903e60ad40208089013206ec018402d88b60d5c0f082630912077417182a701ad005e00b8025052e116c1aa844106ae0d0c11a814306120b34239828502b1005e012802d0546005a016c02503b208ec14b845b018a0d5a00bc1d9025a08ec14b810f0582005c0cf8108804b0094014c0ab05c611fa012c14900160df2007c311031d00360a381b88017009400580d508b60d5c1ae81e106860c440068033093a1224007802903f200b420082a702de036a016c45b06ae078424e834304c60d74188802c8053116c1ab81e109120d54220835d06220d0c171802f07f6100405681c7062600a4153846905ea022415a813703b500ce006802508b60d5c0f0803501d200ca01ac00d036a1002019c45b06ae078412381b0801b002c012845b06ae07841ae8299021a1274135800c805b00b41c5402f848e00bc26a8406801b077c1568285001900be20c81f5081900b615381a6804b00041c3400b8016007e0538370801b0ffc0bc840a8017002c00083c30002070c11f820e8017000400f800d00160b8c03880248017002c00f800d08b60d5422083c1005a050c054820b077e03bc1db402d8016007c00680b7041609040f4803300ea03b2012c3fd08b60d7418883c303861054016820f0226107a006c001003e0b8c0068071004900b6080818e804b000422d835703c20b8c1de83bb02c605e40578276801b01bc00683c2803f02dc17e813102d201240a6820d004a091409e400d88b60d5c0f081c30652052c1d381790749002e171845b06ba0cac000800b00e20f1405a83b48017116c1ae832b083a02d41ee4001850600040b8801e8003000400581f68003007c11e800b00020bf40068185043a0814124836300b6016409982d105aa0b6402a8125014200b401b824f01f600d401780f2806f01ac12d402d847a068409f802c801b007c06e800b02820a24006820d003e002c00082fd006e0bec11e81330342057401640378366025c0818082805b056c033400d8512002c00082df05fa00f401d829d0096049416b82cf04d20114099800d006e028c0d680650059012e01d800b05fa0a24000829d0322064c09984390866030421e8045808a02e201dc03b007b007c11e800b00020b7c0ce8115060a0d542208357068611cc1fa403b8016050200fc0010016007a006c133001900e612284c4803f007c22d403781720bec00680a3012200b6069831701c5007e1ab8355068611040bd817d0975002e00f81710015007e0058001051208fc0da81dc8017002c0008155051206d4209400d85aa012a005c01f030a0a0c000816b0016003401d81428017007c0cc801f030a0a24039816b000200e401b8143022a) (q (ReplayFast.packedGroup 3 0x3c005838b00260dfc0e680050019004e00780a5000f002c1c5828b070e004c04580068027002c1c5828b070e004c0e5800f002b05cc122800680270034007800b07160a1c1c4815f00d2022c0bb80848023000c1c3800b00220e2a007c00f070e000c1c6838100120dfc0bc800b07160054143838905d60aa418c8017037e0cc41bc830d063a04bc009837c802b003c1c38003071a0e04004837f02f2002c1c58385039a01a400c400f85160e34005838b0136003a006c28b070d00260218387001200540068370802b002c06c838a80130694005838b071a000c004838680170a341c6800305120e1a003c28702be) (ReplayFast.packedGroup 1 0x2c1c5800f000a0e340018387001200040084005801e002c1c58007001a0e141458387000a072c00a400d800e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10460 : (runProg 5 (evenMask 217) (s10460,get4 s10460 0) p10460).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h64 h76 h80 h84 h90 h100 h109 h116 h117 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u3 := (R (R (R (R Z3985 u12 12) u26 26) u76 76) u90 90)
  have u67 := (R (R (R (R Z3986 u12 12) u26 26) u76 76) u90 90)
  have u5 := (R (R (R (R Z3987 u12 12) u26 26) u76 76) u90 90)
  have u69 := (R (R (R (R Z3988 u12 12) u26 26) u76 76) u90 90)
  have u20 := (R (R (R (R (R Z4752 u12 12) u26 26) u76 76) u84 84) u90 90)
  have u53 := (R (R (R (R (R Z4795 u12 12) u26 26) u76 76) u90 90) u117 117)
  have u63 := (R (R (R (R (R Z4798 u12 12) u26 26) u76 76) u90 90) u127 127)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s10460 := ⟨⟨⟨⟨⟨(R u65 Z21 65),Z2183,(R (R Z5370 u26 26) u90 90),(R u65 Z21 65)⟩,⟨(R (R Z702 u80 80) u94 94),Z2665,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u20 Z1195 20),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u100 Z1749 100),(R (R (R (R Z4789 u12 12) u26 26) u76 76) u90 90),(R u100 Z1749 100),(R u100 Z1749 100)⟩⟩,⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R u100 Z2285 100),(R (R Z5406 u26 26) u90 90),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u65 Z849 65),(R Z2821 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1372,Z3672,Z1372,Z1372⟩,⟨(R u109 Z1902 109),(R (R Z4938 u26 26) u90 90),(R u109 Z1902 109),(R u109 Z1902 109)⟩⟩,⟨⟨(R u7 Z344 7),(R u126 Z2393 126),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u20 Z973 20),(R Z2928 u128 128),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z3801,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u7 Z1997 7),(R (R Z5201 u26 26) u90 90),(R u7 Z1997 7),(R u7 Z1997 7)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R u57 Z2509 57),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1105,(R u126 (R u121 Z2997 121) 126),Z1105,Z1105⟩,⟨(R Z1604 u127 127),Z3866,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u100 Z2074 100),(R (R Z5324 u26 26) u90 90),(R u100 Z2074 100),(R u100 Z2074 100)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2236,(R (R Z5376 u26 26) u90 90),(R u65 Z32 65)⟩,⟨(R u7 Z725 7),(R u116 (R u100 Z2704 100) 116),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1217,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z1217,Z1217⟩,⟨Z1758,(R (R (R (R Z4794 u12 12) u26 26) u76 76) u90 90),Z1758,Z1758⟩⟩,⟨⟨Z291,(R (R u109 Z2342 109) u125 125),(R Z6362 u28 28),Z291⟩,⟨Z859,(R u63 Z2830 63),Z859,Z859⟩,⟨Z1391,Z3713,Z1391,Z1391⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z4946 u26 26) u90 90),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩⟩,⟨⟨(R u71 Z370 71),(R u63 Z2409 63),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u53 Z1032 53),(R u121 Z2951 121),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z3808,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u71 Z2023 71),(R (R Z5206 u26 26) u90 90),(R u71 Z2023 71),(R u71 Z2023 71)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R u121 Z2542 121),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R Z1128 u94 94),(R u57 Z3022 57),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z3882,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R (R Z5334 u26 26) u90 90),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2245,(R (R Z5384 u26 26) u90 90),(R u65 Z62 65)⟩,⟨(R u71 Z748 71),(R (R (R u53 Z2741 53) u54 54) u61 61),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1231 u84 84),Z3335,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u116 (R u100 Z1858 100) 116),(R (R Z4829 u12 12) u76 76),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u126 (R u109 Z2377 109) 126),(R Z6829 u28 28),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z897,(R (R Z2877 u117 117) u127 127),Z897,Z897⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z3775,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z1971,Z4959,Z1971,Z1971⟩⟩,⟨⟨(R u65 Z422 65),(R u109 Z2440 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1072 u69 69) u117 117),(R u121 Z2956 121),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u63 Z1560 63),Z3830,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2059,Z5305,Z2059,Z2059⟩⟩,⟨⟨Z631,(R (R (R Z2581 u52 52) u54 54) u58 58),Z631,Z631⟩,⟨(R u71 Z1161 71),(R u57 Z3033 57),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u65 Z1692 65),(R (R (R (R Z4768 u12 12) u26 26) u76 76) u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2123 121),(R (R Z5343 u26 26) u90 90),(R u121 Z2123 121),(R u121 Z2123 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u100 Z2270 100),(R (R Z5400 u26 26) u90 90),(R u65 Z69 65)⟩,⟨(R u1 Z817 1),(R u126 Z2813 126),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u121 Z1277 121),Z3469,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u100 Z1866 100),(R (R Z4873 u12 12) u76 76),(R u100 Z1866 100),(R u100 Z1866 100)⟩⟩,⟨⟨(R u71 Z330 71),(R u126 Z2386 126),(R Z7527 u28 28),(R u71 Z330 71)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R Z2902 u54 54) u64 64),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R (R Z1495 u94 94) u125 125),Z3782,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u7 Z1981 7),(R (R Z5195 u26 26) u90 90),(R u7 Z1981 7),(R u7 Z1981 7)⟩⟩,⟨⟨Z473,(R Z2501 u128 128),Z473,Z473⟩,⟨(R u30 Z1078 30),(R u121 Z2963 121),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z1582,Z3860,Z1582,Z1582⟩,⟨Z2070,(R (R Z5317 u26 26) u90 90),Z2070,Z2070⟩⟩,⟨⟨(R u109 Z644 109),Z2605,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u71 Z1171 71),(R u121 Z3059 121),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1729,(R (R (R (R Z4784 u12 12) u26 26) u76 76) u90 90),Z1729,Z1729⟩,⟨Z2136,(R (R Z5363 u26 26) u90 90),Z2136,Z2136⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2185,(R (R Z5371 u26 26) u90 90),(R u65 Z22 65)⟩,⟨(R Z703 u94 94),(R u116 (R u100 Z2695 100) 116),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1197,(R (R (R Z3094 u28 28) u58 58) u64 64),Z1197,Z1197⟩,⟨(R u100 Z1750 100),(R (R (R (R Z4790 u12 12) u26 26) u76 76) u90 90),(R u100 Z1750 100),(R u100 Z1750 100)⟩⟩,⟨⟨Z247,(R u109 Z2325 109),(R (R Z5409 u26 26) u90 90),Z247⟩,⟨(R u65 Z851 65),Z2825,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1388,Z3677,Z1388,Z1388⟩,⟨(R (R Z1920 u69 69) u117 117),(R (R Z4939 u26 26) u90 90),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩⟩,⟨⟨(R u71 Z361 71),(R u126 Z2394 126),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u20 Z976 20),(R u57 Z2939 57),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z3803,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u71 Z2012 71),(R (R Z5202 u26 26) u90 90),(R u71 Z2012 71),(R u71 Z2012 71)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R u57 (R u53 Z2512 53) 57),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1124 u94 94),(R u63 (R u57 Z3019 57) 63),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z1605 u127 127),Z3875,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u100 Z2075 100),(R (R Z5325 u26 26) u90 90),(R u100 Z2075 100),(R u100 Z2075 100)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2239,(R (R Z5377 u26 26) u90 90),(R u65 Z33 65)⟩,⟨(R u71 Z742 71),(R u116 (R u100 Z2706 100) 116),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1222,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z1222,Z1222⟩,⟨(R u100 Z1796 100),(R (R (R (R Z4796 u12 12) u26 26) u76 76) u90 90),(R u100 Z1796 100),(R u100 Z1796 100)⟩⟩,⟨⟨Z293,(R (R u109 Z2344 109) u125 125),(R Z6410 u28 28),Z293⟩,⟨Z864,(R u63 Z2833 63),Z864,Z864⟩,⟨Z1392,Z3756,Z1392,Z1392⟩,⟨Z1951,(R (R Z4947 u26 26) u90 90),Z1951,Z1951⟩⟩,⟨⟨(R Z386 u80 80),(R u109 Z2429 109),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R Z1044 u5 5),(R u121 Z2952 121),(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z3826,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2030,Z5220,Z2030,Z2030⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R u121 Z2547 121),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R u7 Z1132 7),(R u63 (R u57 Z3029 57) 63),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z3883,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u121 Z2117 121),(R (R Z5335 u26 26) u90 90),(R u121 Z2117 121),(R u121 Z2117 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2248,(R (R Z5388 u26 26) u90 90),(R u65 Z63 65)⟩,⟨(R u71 Z749 71),(R (R (R u53 Z2744 53) u54 54) u61 61),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1233 u84 84),Z3341,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R (R Z4836 u12 12) u76 76),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩⟩,⟨⟨(R u71 Z320 71),(R u126 (R u109 Z2380 109) 126),(R Z6844 u28 28),(R u71 Z320 71)⟩,⟨Z909,Z2878,Z909,Z909⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z3776,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z1974,Z4961,Z1974,Z1974⟩⟩,⟨⟨(R u65 Z424 65),(R Z2452 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1075 u69 69) u117 117),(R u121 Z2957 121),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u63 Z1566 63),Z3854,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u100 Z2061 100),Z5310,(R u100 Z2061 100),(R u100 Z2061 100)⟩⟩,⟨⟨(R u109 Z632 109),(R (R (R Z2582 u52 52) u54 54) u58 58),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u71 Z1163 71),(R u121 Z3047 121),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u65 Z1698 65),(R (R Z4774 u12 12) u76 76),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2125 121),(R (R Z5346 u26 26) u90 90),(R u121 Z2125 121),(R u121 Z2125 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2271,(R (R Z5401 u26 26) u90 90),(R u65 Z70 65)⟩,⟨(R u1 Z823 1),(R u126 Z2815 126),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u121 Z1279 121),Z3524,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1871,(R (R Z4886 u12 12) u76 76),Z1871,Z1871⟩⟩,⟨⟨(R u71 Z332 71),(R u126 Z2388 126),(R Z7578 u28 28),(R u71 Z332 71)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R (R Z1496 u94 94) u125 125),Z3784,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u7 Z1986 7),(R (R Z5197 u26 26) u90 90),(R u7 Z1986 7),(R u7 Z1986 7)⟩⟩,⟨⟨Z484,(R (R Z2503 u80 80) u128 128),Z484,Z484⟩,⟨(R u30 Z1084 30),(R (R u121 Z2964 121) u125 125),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z1590,Z3861,Z1590,Z1590⟩,⟨Z2071,(R (R Z5320 u26 26) u90 90),Z2071,Z2071⟩⟩,⟨⟨Z652,Z2611,Z652,Z652⟩,⟨(R u71 Z1172 71),(R u121 Z3060 121),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z1734 u36 36),(R (R (R (R Z4785 u12 12) u26 26) u76 76) u90 90),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5366 u26 26) u90 90),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2187,(R (R Z5373 u26 26) u90 90),(R u65 Z23 65)⟩,⟨(R (R Z704 u80 80) u94 94),(R u116 (R u100 Z2698 100) 116),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u20 Z1200 20),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u100 Z1752 100),(R (R (R (R Z4792 u12 12) u26 26) u76 76) u90 90),(R u100 Z1752 100),(R u100 Z1752 100)⟩⟩,⟨⟨Z288,(R u109 Z2334 109),(R (R Z5415 u26 26) u90 90),Z288⟩,⟨(R u65 Z853 65),(R u53 Z2826 53),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1389,Z3708,Z1389,Z1389⟩,⟨Z1924,(R (R Z4941 u26 26) u90 90),Z1924,Z1924⟩⟩,⟨⟨(R u71 Z363 71),Z2401,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u20 Z982 20),(R u57 Z2940 57),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z3805,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u71 Z2016 71),(R (R Z5203 u26 26) u90 90),(R u71 Z2016 71),(R u71 Z2016 71)⟩⟩,⟨⟨Z531,(R u57 (R u53 Z2518 53) 57),Z531,Z531⟩,⟨(R Z1126 u94 94),(R u57 Z3020 57),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1637,Z3880,Z1637,Z1637⟩,⟨(R u57 Z2086 57),(R (R Z5327 u26 26) u90 90),(R u57 Z2086 57),(R u57 Z2086 57)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z2242,(R (R Z5379 u26 26) u90 90),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u71 Z745 71),(R u116 (R u100 Z2709 100) 116),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1223,(R (R u63 (R Z3233 u61 61) 63) u64 64),Z1223,Z1223⟩,⟨(R u100 Z1799 100),(R (R (R (R Z4797 u12 12) u26 26) u76 76) u90 90),(R u100 Z1799 100),(R u100 Z1799 100)⟩⟩,⟨⟨(R Z294 u69 69),(R (R u109 Z2345 109) u125 125),(R Z6796 u28 28),(R Z294 u69 69)⟩,⟨(R u20 Z868 20),(R u63 (R u53 Z2836 53) 63),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1393,Z3762,Z1393,Z1393⟩,⟨Z1957,(R (R Z4949 u26 26) u90 90),Z1957,Z1957⟩⟩,⟨⟨(R u65 Z415 65),(R u109 Z2431 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1054,(R u121 Z2953 121),Z1054,Z1054⟩,⟨Z1553,Z3828,Z1553,Z1553⟩,⟨Z2044,Z5266,Z2044,Z2044⟩⟩,⟨⟨Z628,(R u121 Z2548 121),Z628,Z628⟩,⟨(R u7 Z1139 7),(R u63 (R u57 Z3030 57) 63),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z3884,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u121 Z2119 121),(R (R Z5337 u26 26) u90 90),(R u121 Z2119 121),(R u121 Z2119 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2254,(R (R Z5397 u26 26) u90 90),(R u65 Z66 65)⟩,⟨(R u71 Z751 71),(R u126 Z2809 126),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u121 Z1274 121),Z3382,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u116 (R u100 Z1861 100) 116),(R (R Z4863 u12 12) u76 76),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩⟩,⟨⟨(R u71 Z321 71),(R u126 (R u109 Z2382 109) 126),(R Z7491 u28 28),(R u71 Z321 71)⟩,⟨(R u20 Z926 20),(R (R (R Z2899 u52 52) u54 54) u64 64),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1447,Z3778,Z1447,Z1447⟩,⟨Z1975,(R (R Z5193 u26 26) u90 90),Z1975,Z1975⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z2475 u46 46) u64 64),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1076,(R u121 Z2961 121),Z1076,Z1076⟩,⟨Z1580,Z3858,Z1580,Z1580⟩,⟨(R u100 Z2067 100),(R (R Z5313 u26 26) u90 90),(R u100 Z2067 100),(R u100 Z2067 100)⟩⟩,⟨⟨(R u109 Z635 109),(R (R Z2585 u54 54) u58 58),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u71 Z1167 71),(R u121 Z3048 121),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u65 Z1704 65),(R (R Z4775 u12 12) u76 76),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R Z5347 u26 26) u90 90),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u100 Z2279 100),(R (R Z5403 u26 26) u90 90),(R u65 Z71 65)⟩,⟨(R u65 Z840 65),(R u126 Z2816 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u121 Z1280 121),Z3635,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z1893 u5 5) u45 45),(R (R Z4921 u26 26) u90 90),(R (R Z1893 u5 5) u45 45),(R (R Z1893 u5 5) u45 45)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R u126 Z2390 126),(R Z7593 u28 28),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R (R Z968 u67 67) u84 84),Z2907,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R (R Z1497 u94 94) u125 125),Z3787,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u7 Z1987 7),(R (R Z5198 u26 26) u90 90),(R u7 Z1987 7),(R u7 Z1987 7)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z2504 u80 80) u128 128),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u30 Z1087 30),(R u126 (R u121 Z2992 121) 126),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z1591,Z3862,Z1591,Z1591⟩,⟨Z2072,(R (R Z5321 u26 26) u90 90),Z2072,Z2072⟩⟩,⟨⟨(R u30 Z664 30),(R Z2635 u52 52),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u71 Z1175 71),Z3071,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u100 Z1740 100),(R (R (R (R Z4786 u12 12) u26 26) u76 76) u90 90),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5367 u26 26) u90 90),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2188,(R (R Z5375 u26 26) u90 90),(R u65 Z31 65)⟩,⟨(R u7 Z714 7),(R u116 (R u100 Z2700 100) 116),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1210,(R Z3120 u128 128),Z1210,Z1210⟩,⟨(R u100 Z1754 100),(R (R (R (R Z4793 u12 12) u26 26) u76 76) u90 90),(R u100 Z1754 100),(R u100 Z1754 100)⟩⟩,⟨⟨Z289,(R u109 Z2336 109),(R Z5990 u28 28),Z289⟩,⟨(R u65 Z856 65),(R u63 (R u53 Z2827 53) 63),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1390,Z3710,Z1390,Z1390⟩,⟨Z1925,(R (R Z4942 u26 26) u90 90),Z1925,Z1925⟩⟩,⟨⟨(R u71 Z364 71),(R u63 Z2407 63),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1023,(R u57 Z2945 57),Z1023,Z1023⟩,⟨(R u62 (R u30 Z1515 30) 62),Z3806,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u71 Z2018 71),(R (R Z5205 u26 26) u90 90),(R u71 Z2018 71),(R u71 Z2018 71)⟩⟩,⟨⟨Z535,(R u121 Z2541 121),Z535,Z535⟩,⟨(R Z1127 u94 94),(R u57 Z3021 57),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z1654 u94 94) u128 128),Z3881,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u121 Z2112 121),(R (R Z5329 u26 26) u90 90),(R u121 Z2112 121),(R u121 Z2112 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2243,(R (R Z5380 u26 26) u90 90),(R u1 Z45 1)⟩,⟨(R u71 Z746 71),(R (R (R u53 Z2740 53) u54 54) u61 61),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1228,(R (R u63 (R Z3234 u61 61) 63) u64 64),Z1228,Z1228⟩,⟨(R Z1817 u67 67),(R (R Z4828 u12 12) u76 76),(R Z1817 u67 67),(R Z1817 u67 67)⟩⟩,⟨⟨(R Z296 u69 69),(R (R u109 Z2346 109) u125 125),(R Z6808 u28 28),(R Z296 u69 69)⟩,⟨(R u20 Z877 20),(R (R Z2875 u117 117) u127 127),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1427,Z3763,Z1427,Z1427⟩,⟨Z1960,Z4955,Z1960,Z1960⟩⟩,⟨⟨(R u65 Z418 65),(R u109 Z2438 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1060,(R u121 Z2955 121),Z1060,Z1060⟩,⟨(R u63 Z1557 63),Z3829,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2058,Z5283,Z2058,Z2058⟩⟩,⟨⟨(R u109 Z629 109),Z2560,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u71 Z1158 71),(R u63 (R u57 Z3031 57) 63),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u1 Z1666 1),(R (R (R (R Z4735 u12 12) u26 26) u76 76) u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R (R Z5342 u26 26) u90 90),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2269,(R (R Z5398 u26 26) u90 90),(R u65 Z68 65)⟩,⟨(R Z779 u12 12),(R u126 Z2812 126),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u121 Z1276 121),Z3388,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u116 (R u100 Z1864 100) 116),(R (R Z4865 u12 12) u76 76),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩⟩,⟨⟨(R u71 Z322 71),(R u126 (R u109 Z2384 109) 126),(R Z7512 u28 28),(R u71 Z322 71)⟩,⟨Z954,(R (R (R Z2900 u52 52) u54 54) u64 64),Z954,Z954⟩,⟨(R u30 Z1449 30),Z3780,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z1976,(R (R Z5194 u26 26) u90 90),Z1976,Z1976⟩⟩,⟨⟨Z440,(R (R Z2480 u46 46) u64 64),Z440,Z440⟩,⟨Z1077,(R u121 Z2962 121),Z1077,Z1077⟩,⟨Z1581,Z3859,Z1581,Z1581⟩,⟨(R u100 Z2068 100),(R (R Z5316 u26 26) u90 90),(R u100 Z2068 100),(R u100 Z2068 100)⟩⟩,⟨⟨(R u109 Z641 109),(R (R (R Z2586 u52 52) u54 54) u58 58),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u71 Z1169 71),(R u121 Z3058 121),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1712,(R (R Z4782 u12 12) u76 76),Z1712,Z1712⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R Z5350 u26 26) u90 90),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩⟩⟩,⟨⟨⟨Z87,Z2280,(R (R Z5405 u26 26) u90 90),Z87⟩,⟨(R u65 Z843 65),(R u126 Z2818 126),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1368,Z3665,Z1368,Z1368⟩,⟨(R u109 Z1899 109),(R (R Z4937 u26 26) u90 90),(R u109 Z1899 109),(R u109 Z1899 109)⟩⟩,⟨⟨(R u7 Z342 7),(R u126 Z2391 126),(R Z7693 u28 28),(R u7 Z342 7)⟩,⟨(R u20 Z971 20),Z2908,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R (R Z1498 u94 94) u125 125),Z3789,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u7 Z1992 7),(R (R Z5199 u26 26) u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z2506 u80 80) u128 128),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u30 Z1093 30),(R u126 (R u121 Z2996 121) 126),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R Z1603 u127 127),Z3863,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u100 Z2073 100),(R (R Z5322 u26 26) u90 90),(R u100 Z2073 100),(R u100 Z2073 100)⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R u116 Z2643 116),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1182,(R (R (R Z3092 u52 52) u58 58) u64 64),Z1182,Z1182⟩,⟨(R u100 Z1741 100),(R (R (R (R Z4788 u12 12) u26 26) u76 76) u90 90),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5368 u26 26) u90 90),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10460 ok10460)
