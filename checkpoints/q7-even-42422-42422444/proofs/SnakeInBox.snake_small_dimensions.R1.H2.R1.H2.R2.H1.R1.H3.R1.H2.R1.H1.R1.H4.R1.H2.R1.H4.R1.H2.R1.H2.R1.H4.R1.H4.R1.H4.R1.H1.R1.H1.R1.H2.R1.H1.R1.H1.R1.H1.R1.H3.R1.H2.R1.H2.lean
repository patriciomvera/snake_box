import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s24517 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1884262) (lf 155653) (lf 155653)) (node (lf 106114751783085) (lf 720660604922314760) (lf 106114751783085) (lf 106114751783085)) (node (lf 990910679573217428) (lf 7969903271426765963326) (lf 990910679573217428) (lf 990910679573217428)) (lf 8121147447)) (node (node (lf 11879456909) (lf 8633995055385167888428) (lf 11879456909) (lf 11879456909)) (node (lf 106115691372703) (lf 666609713080860684) (lf 106115691372703) (lf 106115691372703)) (lf 122059885199514) (lf 3293463)) (node (node (lf 990878240020267148) (lf 8265096213702441074752) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 7822338331541218279556) (lf 747685504442744864) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1876069) (lf 3318163)) (node (node (lf 3288653861) (lf 9150548947436481200212) (lf 3288653861) (lf 3288653861)) (node (lf 100344827939109294114897932) (lf 7305793449980110340134) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 7584194637) (lf 123156845821996))) (node (node (node (lf 1409392645) (lf 8486322014807327686684) (lf 1409392645) (lf 1409392645)) (node (lf 1466515) (lf 107756703219720) (lf 1466515) (lf 1466515)) (lf 122609976631495) (lf 16712130777)) (node (node (lf 14161240211) (lf 128654404042796) (lf 14161240211) (lf 14161240211)) (node (lf 141300197744801) (lf 7010528436916257636364) (lf 141300197744801) (lf 141300197744801)) (lf 14832803997) (lf 3195179)) (node (node (lf 14966595743) (lf 136352327729216) (lf 14966595743) (lf 14966595743)) (node (lf 127008023109831) (lf 7969876233336327274528) (lf 127008023109831) (lf 127008023109831)) (lf 16040911075) (lf 3457387)) (node (node (lf 128654538801323) (lf 128657088397396) (lf 128654538801323) (lf 128654538801323)) (node (lf 7449747535) (lf 7969876238833885413418) (lf 7449747535) (lf 7449747535)) (lf 1957999) (lf 116561118134336))) (node (node (node (lf 112710479126669) (lf 9150503880653881835548) (lf 112710479126669) (lf 112710479126669)) (node (lf 101717107859607) (lf 101166881308680) (lf 101717107859607) (lf 101717107859607)) (lf 66526426882121) (lf 17249018081)) (node (node (lf 100615985488019) (lf 7896125297933001785398) (lf 100615985488019) (lf 100615985488019)) (node (lf 14161584323) (lf 7969714097152671875092) (lf 14161584323) (lf 14161584323)) (lf 53332689952801) (lf 3473729)) (node (node (lf 106113677893777) (lf 125357748158536) (lf 106113677893777) (lf 106113677893777)) (node (lf 48933703852041) (lf 972874282441244708) (lf 48933703852041) (lf 48933703852041)) (lf 16175128777) (lf 3424633)) (node (node (lf 1062946280693907596) (lf 136354475212896) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62128917192777) (lf 7969903263730184568880) (lf 62128917192777) (lf 62128917192777)) (lf 1080995317645164718) (lf 116561923440716))) (node (node (node (lf 1433759) (lf 7379517379178834346028) (lf 1433759) (lf 1433759)) (node (lf 1414164371881738266) (lf 891817184522125320) (lf 1414164371881738266) (lf 1414164371881738266)) (lf 136904298930377) (lf 3326217)) (node (node (lf 15944730714125) (lf 125356540198966) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111478853827) (lf 7969876227838769135638) (lf 117111478853827) (lf 117111478853827)) (lf 1153045214430691488) (lf 3244363)) (node (node (lf 15235080355) (lf 8486511192379956658252) (lf 15235080355) (lf 15235080355)) (node (lf 13893198019) (lf 130849266335780) (lf 13893198019) (lf 13893198019)) (lf 13355929156955920744490) (lf 112160655638556)) (node (node (lf 16040468655) (lf 720652908340805640) (lf 16040468655) (lf 16040468655)) (node (lf 1728659) (lf 972886383511928902) (lf 1728659) (lf 1728659)) (lf 811091) (lf 125358687682646)))) (node (node (node (node (lf 1161964990027153412) (lf 1966192) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 132504104607917) (lf 87963346403336) (lf 132504104607917) (lf 132504104607917)) (node (lf 1761367) (lf 891820483728162884) (lf 1761367) (lf 1761367)) (lf 16712130791)) (node (node (lf 1543675923) (lf 8855392013067104190508) (lf 1543675923) (lf 1543675923)) (node (lf 105565935485086) (lf 693631310845132812) (lf 105565935485086) (lf 105565935485086)) (lf 6510321693) (lf 3391773)) (node (node (lf 2214846487) (lf 9150539929242110165056) (lf 2214846487) (lf 2214846487)) (node (lf 8412670172896167501956) (lf 7969786161343779700768) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 13134604257418382426148) (lf 3514795)) (node (node (lf 162730942447652) (lf 8855446078252865290324) (lf 162730942447652) (lf 162730942447652)) (node (lf 121509793800333) (lf 7969885243834116915238) (lf 121509793800333) (lf 121509793800333)) (lf 7315497005) (lf 131952938975276))) (node (node (node (lf 10000375941) (lf 8265006121918684200988) (lf 10000375941) (lf 10000375941)) (node (lf 1507506) (lf 118753161674760) (lf 1507506) (lf 1507506)) (lf 9076798002144061571270) (lf 16711884985)) (node (node (lf 10537312403) (lf 7379562420672666271798) (lf 10537312403) (lf 10537312403)) (node (lf 141300197630113) (lf 882806691430170636) (lf 141300197630113) (lf 141300197630113)) (lf 1576312652513787934) (lf 3522861)) (node (node (lf 12819095703) (lf 8633995070778330677320) (lf 12819095703) (lf 12819095703)) (node (lf 1035945575865450695) (lf 891803990382395428) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 16040911047) (lf 3408241)) (node (node (lf 26941055131685) (lf 123159664394326) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731143) (lf 101166881570864) (lf 7449731143) (lf 7449731143)) (lf 13503516619794991923246) (lf 128655746220096))) (node (node (node (lf 112711552835717) (lf 8855392004271011168284) (lf 112711552835717) (lf 112711552835717)) (node (lf 7010591510958326464662) (lf 909823886718533640) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 66526963769417) (lf 17248821441)) (node (node (lf 117659959222418) (lf 8265096208204882935862) (lf 117659959222418) (lf 117659959222418)) (node (lf 15235342531) (lf 7010456384819777716246) (lf 15235342531) (lf 15235342531)) (lf 12986944728738600517664) (lf 3178821)) (node (node (lf 864779649745649808) (lf 131954818023496) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 119310502125765) (lf 118759604551716) (lf 119310502125765) (lf 119310502125765)) (lf 16711983305) (lf 3539321)) (node (node (lf 3288719403) (lf 9150639028225121796196) (lf 3288719403) (lf 3288719403)) (node (lf 101553901350691461164236816) (lf 891817192172601406) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 1657386792662171728) (lf 126457528238156))) (node (node (node (lf 1187857) (lf 7896071249239915102252) (lf 1187857) (lf 1187857)) (node (lf 499741) (lf 891820483057057800) (lf 499741) (lf 499741)) (lf 1117015867454570696) (lf 3260685)) (node (node (lf 85837127663781805736280076) (lf 131953610063926) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 125908377182403) (lf 6125039693076896153626) (lf 125908377182403) (lf 125908377182403)) (lf 6778806307) (lf 3178833)) (node (node (lf 3020201989) (lf 8855464088253328293964) (lf 3020201989) (lf 3020201989)) (node (lf 1679437) (lf 8781415882289246978086) (lf 1679437) (lf 1679437)) (lf 131407411765419) (lf 125354795368476)) (node (node (lf 12819226791) (lf 882782497342062600) (lf 12819226791) (lf 12819226791)) (node (lf 102762974726248130400632852) (lf 118759604551760) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2023635) (lf 1753174)))) (node (node (node (node (lf 1335443) (lf 7822194192156302082076) (lf 1335443) (lf 1335443)) (node (lf 1080969475564880044) (lf 882793492458504200) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 52232641372183) (lf 972885277557784644) (lf 52232641372183) (lf 52232641372183)) (lf 16577781943)) (node (node (lf 10134659219) (lf 8634085127377715462188) (lf 10134659219) (lf 10134659219)) (node (lf 35738356162593) (lf 720652908609404940) (lf 35738356162593) (lf 35738356162593)) (lf 1843421) (lf 3277089)) (node (node (lf 4228112411) (lf 8486511185782886891584) (lf 4228112411) (lf 4228112411)) (node (lf 12027664488512367419458) (lf 909828290536620064) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 15369789637) (lf 3457381)) (node (node (lf 7181017131) (lf 8855464092651374805076) (lf 7181017131) (lf 7181017131)) (node (lf 1062962225558880396) (lf 7010555475006696325162) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 15906726061) (lf 112162400469046))) (node (node (node (lf 4899086345) (lf 105563585773596) (lf 4899086345) (lf 4899086345)) (node (lf 1499191) (lf 891803990382395400) (lf 1499191) (lf 1499191)) (lf 9076798002144061472918) (lf 892989)) (node (node (lf 117108525670533) (lf 8486367065097252634678) (lf 117108525670533) (lf 117108525670533)) (node (lf 1153027620231053472) (lf 891789697402585100) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 123710025162959) (lf 3391803)) (node (node (lf 53330676293661) (lf 8412670170690432434248) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933166964805) (lf 855777391849848868) (lf 48933166964805) (lf 48933166964805)) (lf 15503777959) (lf 3506545)) (node (node (lf 90673421238059478307651620) (lf 8855464099248444571744) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16040714443) (lf 7231979457584931782704) (lf 16040714443) (lf 16040714443)) (lf 132507192058063) (lf 116561655005256))) (node (node (node (lf 918828891648401540) (lf 8634085118581622439964) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 9076653869361651826838) (lf 104465953177608) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 119311441764553) (lf 3482023)) (node (node (lf 1270031589472165906) (lf 8265105215404137693238) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 1613893) (lf 6494001593950499291158) (lf 1613893) (lf 1613893)) (lf 123710025179297) (lf 3211591)) (node (node (lf 1008911880453079184) (lf 8412670172889455689804) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 118760746303684) (lf 891820483057057828) (lf 118760746303684) (lf 118760746303684)) (lf 131956832239816) (lf 3416479)) (node (node (lf 4228243499) (lf 131956831289446) (lf 4228243499) (lf 4228243499)) (node (lf 14430150867) (lf 999903583229689918) (lf 14430150867) (lf 14430150867)) (lf 17248952559) (lf 117661971955796))) (node (node (node (lf 5435957261) (lf 8855301941074556616748) (lf 5435957261) (lf 5435957261)) (node (lf 1564735) (lf 999906875724562440) (lf 1564735) (lf 1564735)) (lf 14967005387) (lf 3244303)) (node (node (lf 86322065875085) (lf 9150485886046581620800) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377215173) (lf 828753601236353050) (lf 125908377215173) (lf 125908377215173)) (lf 15369789635) (lf 3391829)) (node (node (lf 10847144912193109418018) (lf 9150621000632472748108) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 42336231399437) (lf 855785095410728998) (lf 42336231399437) (lf 42336231399437)) (lf 1062978719843958954) (lf 136349911810076)) (node (node (lf 1450033) (lf 693635708220506120) (lf 1450033) (lf 1450033)) (node (lf 119311307530389) (lf 1071975470918910040) (lf 119311307530389) (lf 119311307530389)) (lf 1728691) (lf 131956428636256)))) (node (node (node (node (lf 1089541) (lf 8855211860285916020764) (lf 1089541) (lf 1089541)) (node (lf 1466419) (lf 91262015537160) (lf 1466419) (lf 1466419)) (node (lf 135804653084887) (lf 972886377069412422) (lf 135804653084887) (lf 135804653084887)) (lf 1693419988264583256)) (node (node (lf 10403111059) (lf 125355869110316) (lf 10403111059) (lf 10403111059)) (node (lf 106115691389105) (lf 792710503452672012) (lf 106115691389105) (lf 106115691389105)) (lf 15101305045) (lf 3309863)) (node (node (lf 6375858207) (lf 126456722931776) (lf 6375858207) (lf 6375858207)) (node (lf 118210990497987) (lf 1071957877122252832) (lf 118210990497987) (lf 118210990497987)) (lf 61029808136231) (lf 3408231)) (node (node (lf 129204227498147) (lf 9150621005030519259220) (lf 129204227498147) (lf 129204227498147)) (node (lf 1695823) (lf 1071957877793341482) (lf 1695823) (lf 1695823)) (lf 15906676941) (lf 136351656640566))) (node (node (node (lf 9887652997286160605188) (lf 109961632350236) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 105015777091763) (lf 101166478606344) (lf 105015777091763) (lf 105015777091763)) (lf 48934106603593) (lf 2105565)) (node (node (lf 1252030385236402194) (lf 8265042165009354391606) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 5570601027) (lf 7969687075554907602964) (lf 5570601027) (lf 5570601027)) (lf 1008928926440472734) (lf 3350935)) (node (node (lf 10625756967207516225552) (lf 9150548940839411433544) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 48933166964745) (lf 855780690384781348) (lf 48933166964745) (lf 48933166964745)) (lf 16175128805) (lf 3506547)) (node (node (lf 97318390292621) (lf 8855491120846208843872) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192783) (lf 882802289357127728) (lf 62128917192783) (lf 62128917192783)) (lf 1080995317913796814) (lf 128656283091016))) (node (node (node (lf 1216014783430770704) (lf 128653330300956) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 16711688377) (lf 12348686344) (lf 16711688377) (lf 16711688377)) (lf 136903762043081) (lf 3178761)) (node (node (lf 86871888846994) (lf 8486511180285328752694) (lf 86871888846994) (lf 86871888846994)) (node (lf 55531042086981) (lf 101165136740374) (lf 55531042086981) (lf 55531042086981)) (lf 1013431976714764448) (lf 3408201)) (node (node (lf 2885984291) (lf 116561923440716) (lf 2885984291) (lf 2885984291)) (node (lf 13893214411) (lf 972886377069330468) (lf 13893214411) (lf 13893214411)) (lf 1925227) (lf 94568469331996)) (node (node (lf 7449600047) (lf 136355548954736) (lf 7449600047) (lf 7449600047)) (node (lf 1761491) (lf 107764488208452) (lf 1761491) (lf 1761491)) (lf 17248952497) (lf 131955623329876))) (node (node (node (lf 3288604689) (lf 8633977040986658373676) (lf 3288604689) (lf 3288604689)) (node (lf 35738356211759) (lf 972888576092618760) (lf 35738356211759) (lf 35738356211759)) (lf 122060556353738) (lf 3227925)) (node (node (lf 121506840682637) (lf 8265060184905422045248) (lf 121506840682637) (lf 121506840682637)) (node (lf 117111747289221) (lf 792721498568949792) (lf 117111747289221) (lf 117111747289221)) (lf 15504007331) (lf 3277145)) (node (node (lf 100067236438178) (lf 128656551526476) (lf 100067236438178) (lf 100067236438178)) (node (lf 59928820162573) (lf 101166210482214) (lf 59928820162573) (lf 59928820162573)) (lf 7315742821) (lf 109962706092076)) (node (node (lf 7583703085) (lf 882787994900283400) (lf 7583703085) (lf 7583703085)) (node (lf 121510599237781) (lf 7969876249829001691198) (lf 121510599237781) (lf 121510599237781)) (lf 958549) (lf 131956697071716))))) (node (node (node (node (node (lf 548869) (lf 131957099724906) (lf 548869) (lf 548869)) (node (lf 132503030849709) (lf 101165404733448) (lf 132503030849709) (lf 132503030849709)) (node (lf 972894631594852500) (lf 972881979022901310) (lf 972894631594852500) (lf 972894631594852500)) (lf 7986798679)) (node (node (lf 11879587985) (lf 8855355984270085161004) (lf 11879587985) (lf 11879587985)) (node (lf 864796144030826654) (lf 6124985642184786214924) (lf 864796144030826654) (lf 864796144030826654)) (lf 1810525) (lf 3326231)) (node (node (lf 990879889489035404) (lf 8486457142587358347328) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8412634141899923931268) (lf 7969741125347505913888) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 59930162520133) (lf 3408225)) (node (node (lf 2617548809) (lf 117661971955796) (lf 2617548809) (lf 2617548809)) (node (lf 121509793849541) (lf 882796791798988838) (lf 121509793849541) (lf 121509793849541)) (lf 7584194605) (lf 125355869110316))) (node (node (node (lf 2483134469) (lf 100066027552796) (lf 2483134469) (lf 2483134469)) (node (lf 12282388643) (lf 108856349065224) (lf 12282388643) (lf 12282388643)) (lf 118211661586583) (lf 16712130745)) (node (node (lf 7748434236364146507923) (lf 9150666019036560490540) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115288670369) (lf 7969759128750899150860) (lf 106115288670369) (lf 106115288670369)) (lf 14832738461) (lf 3309867)) (node (node (lf 10671579287) (lf 7822338331533634011208) (lf 10671579287) (lf 10671579287)) (node (lf 963883583378350274) (lf 891800692518862880) (lf 963883583378350274) (lf 963883583378350274)) (lf 15504007367) (lf 3285391)) (node (node (lf 128654404575394) (lf 131955623329876) (lf 128654404575394) (lf 128654404575394)) (node (lf 5302214727) (lf 855785096081817648) (lf 5302214727) (lf 5302214727)) (lf 62129856929895) (lf 117660629778496))) (node (node (node (lf 112711552868493) (lf 112160655638556) (lf 112711552868493) (lf 112711552868493)) (node (lf 135802102669479) (lf 855780690384781320) (lf 135802102669479) (lf 135802102669479)) (lf 53332287332425) (lf 17249018049)) (node (node (lf 118209782145171) (lf 8265060179407863906358) (lf 118209782145171) (lf 118209782145171)) (node (lf 15235326147) (lf 828753600833699860) (lf 15235326147) (lf 15235326147)) (lf 53332555735073) (lf 3506497)) (node (node (lf 123705863938193) (lf 126457259802696) (lf 123705863938193) (lf 123705863938193)) (node (lf 12101460473106039095364) (lf 104465953177636) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 16711999689) (lf 3449251)) (node (node (lf 129753983303820) (lf 9150621013826612281444) (lf 129753983303820) (lf 129753983303820)) (node (lf 101553310987325458780586000) (lf 972874282441506864) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1076488969238724782) (lf 117661435084876))) (node (node (node (lf 1695903) (lf 100067101294636) (lf 1695903) (lf 1695903)) (node (lf 1414163271698956314) (lf 104458973855752) (lf 1414163271698956314) (lf 1414163271698956314)) (lf 1008925627905638600) (lf 3178765)) (node (node (lf 18143888187405) (lf 9150620988537844842550) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907571876035) (lf 891795194960723990) (lf 125907571876035) (lf 125907571876035)) (lf 1859683) (lf 3391821)) (node (node (lf 12013887651) (lf 8855446073854818779212) (lf 12013887651) (lf 12013887651)) (node (lf 15772278987) (lf 1071975465952673828) (lf 15772278987) (lf 15772278987)) (lf 131407546245323) (lf 116558702215196)) (node (node (lf 11745452199) (lf 76968229961736) (lf 11745452199) (lf 11745452199)) (node (lf 1744981) (lf 999907981276201030) (lf 1744981) (lf 1744981)) (lf 679987) (lf 126458199326806)))) (node (node (node (node (lf 1204357) (lf 2031736) (lf 1204357) (lf 1204357)) (node (lf 132503030833297) (lf 747685501624123400) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232775721031) (lf 7969885260326791331908) (lf 52232775721031) (lf 52232775721031)) (lf 16712130775)) (node (node (lf 5570207763) (lf 116559775957036) (lf 5570207763) (lf 5570207763)) (node (lf 864796144030826654) (lf 6125012663782550487052) (lf 864796144030826654) (lf 864796144030826654)) (lf 6241820749) (lf 3178785)) (node (node (lf 4228128799) (lf 116561118134336) (lf 4228128799) (lf 4228128799)) (node (lf 1630279) (lf 855785095008075808) (lf 1630279) (lf 1630279)) (lf 107598678076771388835266596) (lf 3375461)) (node (node (lf 162730942447624) (lf 9150593983432754987092) (lf 162730942447624) (lf 162730942447624)) (node (lf 130305886822541) (lf 972868784883367974) (lf 130305886822541) (lf 130305886822541)) (lf 16175177963) (lf 136350985551916))) (node (node (node (lf 13221601413) (lf 8412580074508629049372) (lf 13221601413) (lf 13221601413)) (node (lf 12349489300) (lf 130849265975304) (lf 12349489300) (lf 12349489300)) (lf 8191327264458147414166) (lf 1153058410315055288)) (node (node (lf 117108525670547) (lf 7527136373262611120182) (lf 117108525670547) (lf 117108525670547)) (node (lf 869299194036617376) (lf 909828289194442764) (lf 869299194036617376) (lf 869299194036617376)) (lf 15101321431) (lf 3359031)) (node (node (lf 14966579351) (lf 112163608428616) (lf 14966579351) (lf 14966579351)) (node (lf 1035945575865442498) (lf 972868784883023908) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 16040911015) (lf 3441009)) (node (node (lf 26941055131661) (lf 9150621006130030886998) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449862223) (lf 972878686393663536) (lf 7449862223) (lf 7449862223)) (lf 132507192090855) (lf 136352327729216))) (node (node (node (lf 112711552966797) (lf 9150539909450900865052) (lf 112711552966797) (lf 112711552966797)) (node (lf 9076653869361651925158) (lf 96762392346632) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 12691792317210438565960) (lf 1157561459784024256)) (node (node (lf 117659959279767) (lf 8634031089679745056822) (lf 117659959279767) (lf 117659959279767)) (node (lf 14161633475) (lf 828750302432985110) (lf 14161633475) (lf 14161633475)) (lf 12986944727638820388896) (lf 3195205)) (node (node (lf 1008894837821505680) (lf 136352864600136) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 13490512069) (lf 130854232637476) (lf 13490512069) (lf 13490512069)) (lf 16712081609) (lf 3187075)) (node (node (lf 4228259887) (lf 131956697071716) (lf 4228259887) (lf 4228259887)) (node (lf 1728595) (lf 909831590682116158) (lf 1728595) (lf 1728595)) (lf 1657386792662171696) (lf 131955086458956))) (node (node (node (lf 1140957193) (lf 8265006130714777223212) (lf 1140957193) (lf 1140957193)) (node (lf 4362575917) (lf 909834881834975240) (lf 4362575917) (lf 4362575917)) (lf 1117015867454554312) (lf 3293453)) (node (node (lf 85837127663781805736230924) (lf 136351656640566) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 117111747322053) (lf 828750302701420570) (lf 117111747322053) (lf 117111747322053)) (lf 7181492323) (lf 3244369)) (node (node (lf 6778363941) (lf 9150611993433217990732) (lf 6778363941) (lf 6778363941)) (node (lf 44535388921925) (lf 828759099599880230) (lf 44535388921925) (lf 44535388921925)) (lf 1071986469458690250) (lf 126454307012636)) (node (node (lf 16040452263) (lf 891789696731021320) (lf 16040452263) (lf 16040452263)) (node (lf 102762974708232082422267924) (lf 122058139484240) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 2023603) (lf 125359358771296)))) (node (node (node (node (lf 1597587) (lf 8412490002516081475612) (lf 1597587) (lf 1597587)) (node (lf 1080961229026328720) (lf 891800691847462920) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122610110882003) (lf 1071964470836330564) (lf 122610110882003) (lf 122610110882003)) (lf 16577650871)) (node (node (lf 10403094675) (lf 123156845821996) (lf 10403094675) (lf 10403094675)) (node (lf 1441187619047702576) (lf 6125039685380314759180) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 1810645) (lf 3326241)) (node (node (lf 6375596059) (lf 9150593972437638709312) (lf 6375596059) (lf 6375596059)) (node (lf 12027736546106405347394) (lf 101165807829024) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 15906676933) (lf 3506533)) (node (node (lf 7181000739) (lf 9150611997831264501844) (lf 7181000739) (lf 7181000739)) (node (lf 1062970472097464460) (lf 7969786166841337839658) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 16175177957) (lf 116560447045686))) (node (node (node (lf 1188989885118226436) (lf 7527172387765978988572) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 34638307581975) (lf 91264834125832) (lf 34638307581975) (lf 34638307581975)) (lf 9076798001593970114710) (lf 761917)) (node (node (lf 14295474325) (lf 105565330604086) (lf 14295474325) (lf 14295474325)) (node (lf 1153027619828400288) (lf 693635708891643924) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 123710025162911) (lf 3440955)) (node (node (lf 10625612834976808796176) (lf 9150539933640156676168) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 40136939708425) (lf 972870983906312228) (lf 40136939708425) (lf 40136939708425)) (lf 131407143526599) (lf 3359091)) (node (node (lf 90673421184014633310388236) (lf 125359358771296) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14966972615) (lf 7969849220534656024624) (lf 14966972615) (lf 14966972615)) (lf 132507192058031) (lf 117661166649416))) (node (node (node (lf 918828892453732493) (lf 8855446047466539712540) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 9076653868811560468630) (lf 107764488110088) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 136903762043093) (lf 3514795)) (node (node (lf 10671595675) (lf 8486466144289054965814) (lf 10671595675) (lf 10671595675)) (node (lf 46734412161093) (lf 828753600967917590) (lf 46734412161093) (lf 46734412161093)) (lf 141302345490593) (lf 3227975)) (node (node (lf 1008911880453062800) (lf 8486457149184428113996) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1663051) (lf 107757508788260) (lf 1663051) (lf 1663051)) (lf 136354878750920) (lf 3441021)) (node (node (lf 7449468971) (lf 136354877866086) (lf 7449468971) (lf 7449468971)) (node (lf 1745107) (lf 1071961177267748926) (lf 1745107) (lf 1745107)) (lf 16175194289) (lf 123159530176596))) (node (node (node (lf 2214731785) (lf 9150449846254446313516) (lf 2214731785) (lf 2214731785)) (node (lf 4362592311) (lf 1071964470836232200) (lf 4362592311) (lf 4362592311)) (lf 14967005339) (lf 3260687)) (node (node (lf 121506572230797) (lf 109964048269376) (lf 121506572230797) (lf 121506572230797)) (node (lf 117111478853765) (lf 101165405175834) (lf 117111478853765) (lf 117111478853765)) (lf 15369789603) (lf 3424597)) (node (node (lf 100617059360931) (lf 126457528238156) (lf 100617059360931) (lf 100617059360931)) (node (lf 59928820162629) (lf 882806693175001126) (lf 59928820162629) (lf 59928820162629)) (lf 1071985919098699946) (lf 1277980)) (node (node (lf 4362477615) (lf 720657306387382280) (lf 4362477615) (lf 4362477615)) (node (lf 121510330785941) (lf 1071978769453793374) (lf 121510330785941) (lf 121510330785941)) (lf 135255098540210) (lf 136354475212896)))) (node (node (node (node (lf 872488965) (lf 9150359765465805717532) (lf 872488965) (lf 872488965)) (node (lf 450611) (lf 93461307228168) (lf 450611) (lf 450611)) (node (lf 122610110881943) (lf 999910174259544138) (lf 122610110881943) (lf 122610110881943)) (lf 206716307161204)) (node (node (lf 12013723795) (lf 8634112148975479734316) (lf 12013723795) (lf 12013723795)) (node (lf 106115691389089) (lf 855760899175383052) (lf 106115691389089) (lf 106115691389089)) (lf 15101305037) (lf 3457321)) (node (node (lf 10805829787) (lf 128655746220096) (lf 10805829787) (lf 10805829787)) (node (lf 127007083520195) (lf 7969849211738563002400) (lf 127007083520195) (lf 127007083520195)) (lf 13208400242012121219142) (lf 3457383)) (node (node (lf 129204361715875) (lf 126458065109076) (lf 129204361715875) (lf 129204361715875)) (node (lf 5436465227) (lf 7969849217236121141290) (lf 5436465227) (lf 5436465227)) (lf 15906676909) (lf 1490998))) (node (node (node (lf 9887797112474236461060) (lf 7822338307344378200092) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 101717107957927) (lf 882798990016725000) (lf 101717107957927) (lf 101717107957927)) (lf 66526426882133) (lf 1941725)) (node (node (lf 1252047977422446610) (lf 8855337975369133785142) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 5033746499) (lf 720657306655916052) (lf 5033746499) (lf 5033746499)) (lf 1843297) (lf 3375425)) (node (node (lf 106113677910173) (lf 117661166649416) (lf 106113677910173) (lf 106113677910173)) (node (lf 48933703852101) (lf 891809487940616228) (lf 48933703852101) (lf 48933703852101)) (lf 16711999717) (lf 3252619)) (node (node (lf 130304007577741) (lf 9150639026026098540640) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750395977) (lf 7969876242132420296752) (lf 53331750395977) (lf 53331750395977)) (lf 1080995317913796782) (lf 131954818023496))) (node (node (node (lf 1302673) (lf 131951865233436) (lf 1302673) (lf 1302673)) (node (lf 136352328261814) (lf 118759604551688) (lf 136352328261814) (lf 136352328261814)) (lf 123709622493385) (lf 3211529)) (node (node (lf 1286173) (lf 8634085132875273601078) (lf 1286173) (lf 1286173)) (node (lf 97926090784102505085681668) (lf 1071957876451164182) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 9445746397716005191840) (lf 3457353)) (node (node (lf 2886000675) (lf 8265105227498765598796) (lf 2886000675) (lf 2886000675)) (node (lf 13758980291) (lf 1071965570347876388) (lf 13758980291) (lf 13758980291)) (lf 61030076604459) (lf 100066027552796)) (node (node (lf 11879702699) (lf 101166210785318) (lf 11879702699) (lf 11879702699)) (node (lf 14430134467) (lf 972885284000301124) (lf 14430134467) (lf 14430134467)) (lf 1153054011731837104) (lf 136353669906516))) (node (node (node (lf 5436088337) (lf 8855337969871575646252) (lf 5436088337) (lf 5436088337)) (node (lf 4228309039) (lf 118753162035208) (lf 4228309039) (lf 4228309039)) (lf 122060556353690) (lf 3162391)) (node (node (lf 121506572181645) (lf 8633995066380284166208) (lf 121506572181645) (lf 121506572181645)) (node (lf 125907840311429) (lf 972865486348124192) (lf 125907840311429) (lf 125907840311429)) (lf 15772442819) (lf 3342681)) (node (node (lf 126455515504802) (lf 131955086458956) (lf 126455515504802) (lf 126455515504802)) (node (lf 51132458639373) (lf 972878685722574886) (lf 51132458639373) (lf 51132458639373)) (lf 7315742797) (lf 112161729380396)) (node (node (lf 62126769446957) (lf 891795194289242120) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311307415701) (lf 8781532989073698357310) (lf 119311307415701) (lf 119311307415701)) (lf 2023543) (lf 136354743648356))))) (node (node (node (node (node (lf 286739) (lf 1917034) (lf 286739) (lf 286739)) (node (lf 132504104607919) (lf 882790193923571720) (lf 132504104607919) (lf 132504104607919)) (node (lf 990909030104334484) (lf 1071961172301447230) (lf 990909030104334484) (lf 990909030104334484)) (lf 7986798647)) (node (node (lf 96767761850508) (lf 112161729380396) (lf 96767761850508) (lf 96767761850508)) (node (lf 105565935550638) (lf 828743704692031500) (lf 105565935550638) (lf 105565935550638)) (lf 6510321749) (lf 3162395)) (node (node (lf 1302559) (lf 8634031095177303195712) (lf 1302559) (lf 1302559)) (node (lf 8412670170696942895236) (lf 7969759139746015428640) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 59930162274341) (lf 3440993)) (node (node (lf 3288653833) (lf 8412724220483030745172) (lf 3288653833) (lf 3288653833)) (node (lf 130305886871749) (lf 7969876236634862157862) (lf 130305886871749) (lf 130305886871749)) (lf 7315693645) (lf 126455380754476))) (node (node (node (lf 4630618117) (lf 7527136358968959959068) (lf 4630618117) (lf 4630618117)) (node (lf 12282388627) (lf 111055640756232) (lf 12282388627) (lf 12282388627)) (lf 135804653068487) (lf 17249018073)) (node (node (lf 1220629) (lf 131952938975276) (lf 1220629) (lf 1220629)) (node (lf 141300197695665) (lf 7010555458514021908492) (lf 141300197695665) (lf 141300197695665)) (lf 1826911) (lf 3326251)) (node (node (lf 12819095707) (lf 8265060189303468556360) (lf 12819095707) (lf 12819095707)) (node (lf 1035941177416278210) (lf 972865486348484640) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 15504007335) (lf 3309935)) (node (node (lf 128654538793122) (lf 136353669906516) (lf 128654538793122) (lf 128654538793122)) (node (lf 7449731147) (lf 891813893100847152) (lf 7449731147) (lf 7449731147)) (lf 13503521126143666798638) (lf 123158187999296))) (node (node (node (lf 95118293049477) (lf 8265096193911231774748) (lf 95118293049477) (lf 95118293049477)) (node (lf 105015642841255) (lf 882802288551657480) (lf 105015642841255) (lf 105015642841255)) (lf 66526963769429) (lf 17248952545)) (node (node (lf 100066162565266) (lf 8486421108292781178934) (lf 100066162565266) (lf 100066162565266)) (node (lf 13624729795) (lf 972858889278717972) (lf 13624729795) (lf 13624729795)) (lf 53332287299617) (lf 3522881)) (node (node (lf 123708011454621) (lf 8855491107652069310536) (lf 123708011454621) (lf 123708011454621)) (node (lf 12101460469257547055112) (lf 108863999754276) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 16712081637) (lf 3473785)) (node (node (lf 129754184654988) (lf 126459138850916) (lf 129754184654988) (lf 129754184654988)) (node (lf 101553901283135817486237712) (lf 8781623053369664536624) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 1974385) (lf 123158993305676))) (node (node (node (lf 1695919) (lf 7527136367765052981292) (lf 1695919) (lf 1695919)) (node (lf 532541) (lf 972881979022753800) (lf 532541) (lf 532541)) (lf 1117015867454570708) (lf 3195149)) (node (node (lf 33537319477261) (lf 126456051843126) (lf 33537319477261) (lf 33537319477261)) (node (lf 117111747289283) (lf 972859988790345750) (lf 117111747289283) (lf 117111747289283)) (lf 6913040483) (lf 3457357)) (node (node (lf 15235113123) (lf 123158993305676) (lf 15235113123) (lf 15235113123)) (node (lf 15772246211) (lf 828755801064947750) (lf 15772246211) (lf 15772246211)) (lf 130307900137643) (lf 117658213859356)) (node (node (lf 12819226795) (lf 765688905285599240) (lf 12819226795) (lf 12819226795)) (node (lf 51132995625029) (lf 1071965575314260038) (lf 51132995625029) (lf 51132995625029)) (lf 13651122103079349665842) (lf 128657222615126)))) (node (node (node (node (lf 1335429) (lf 6715389547731715719196) (lf 1335429) (lf 1335429)) (node (lf 132504104607889) (lf 792721498568917000) (lf 132504104607889) (lf 132504104607889)) (node (lf 52232775720983) (lf 909834882237677636) (lf 52232775720983) (lf 52232775720983)) (lf 16712130743)) (node (node (lf 1812127763) (lf 117659287601196) (lf 1812127763) (lf 1812127763)) (node (lf 105015575691422) (lf 828747003226963980) (lf 105015575691422) (lf 105015575691422)) (lf 6241820701) (lf 3211553)) (node (node (lf 6375612447) (lf 8265105220901695832128) (lf 6375612447) (lf 6375612447)) (node (lf 56630151028807) (lf 882806692772347936) (lf 56630151028807) (lf 56630151028807)) (lf 13134604257418382180388) (lf 3391845)) (node (node (lf 162730942431240) (lf 123159530176596) (lf 162730942431240) (lf 162730942431240)) (node (lf 1062970472097464516) (lf 8781623047872106397734) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 15906726117) (lf 1409068))) (node (node (node (lf 13221666949) (lf 8486367050803601473564) (lf 13221666949) (lf 13221666949)) (node (lf 1458324) (lf 101166210138120) (lf 1458324) (lf 1458324)) (lf 9076798002144061571222) (lf 958557)) (node (node (lf 14295408787) (lf 7822284278442500816950) (lf 14295408787) (lf 14295408787)) (node (lf 1153027620231119024) (lf 101164465651724) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 15101321423) (lf 3522871)) (node (node (lf 14966841503) (lf 7896161336625625464904) (lf 14966841503) (lf 14966841503)) (node (lf 1646665) (lf 792726996127137828) (lf 1646665) (lf 1646665)) (lf 16577781959) (lf 3457393)) (node (node (lf 24741897609229) (lf 126458199326806) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198023) (lf 999900284157935664) (lf 13893198023) (lf 13893198023)) (lf 132507192090831) (lf 1572928))) (node (node (node (lf 774704907479523460) (lf 116558702215196) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 9076653869361651925142) (lf 972874282441244680) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 12691900407449987498056) (lf 3326211)) (node (node (lf 963870386419851410) (lf 8855392018564662329398) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 15235375299) (lf 7010483406417541988374) (lf 15235375299) (lf 15235375299)) (lf 123710025212121) (lf 3227973)) (node (node (lf 1008911880453079196) (lf 7896161338824648720460) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 14564270279) (lf 972881979022753828) (lf 14564270279) (lf 14564270279)) (lf 1117024664420122824) (lf 3219847)) (node (node (lf 7449485359) (lf 136354743648356) (lf 7449485359) (lf 7449485359)) (node (lf 5839167571) (lf 104465953325118) (lf 5839167571) (lf 5839167571)) (lf 1657386792527724592) (lf 136353133035596))) (node (node (node (lf 2214731789) (lf 8486367059599694495788) (lf 2214731789) (lf 2214731789)) (node (lf 4362575901) (lf 107757508788232) (lf 4362575901) (lf 4362575901)) (lf 14967087259) (lf 3162383)) (node (node (lf 88521223397525) (lf 7822320312737077985344) (lf 88521223397525) (lf 88521223397525)) (node (lf 125907840344261) (lf 7010483408616565243930) (lf 125907840344261) (lf 125907840344261)) (lf 15504023779) (lf 3342673)) (node (node (lf 1368103) (lf 125358016593996) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 7305703377987562766374) (lf 44535388921869) (lf 44535388921869)) (lf 1071986469458690218) (lf 128653330300956)) (node (node (lf 16040583343) (lf 76971182751752) (lf 16040583343) (lf 16040583343)) (node (lf 102762974726246480931749908) (lf 130854232637520) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1859795) (lf 126458870415456)))) (node (node (node (node (lf 1597603) (lf 8486276978811053899804) (lf 1597603) (lf 1597603)) (node (lf 1080969475564880016) (lf 87966299193352) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 119311441748167) (lf 8781623064364780814404) (lf 119311441748167) (lf 119311441748167)) (lf 1117028512710705334)) (node (node (lf 12013707411) (lf 8634103141776224976940) (lf 12013707411) (lf 12013707411)) (node (lf 1441187619047702560) (lf 828750301761896460) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 1810637) (lf 3211559)) (node (node (lf 4228112407) (lf 123158187999296) (lf 4228112407) (lf 4228112407)) (node (lf 12027736550504854511682) (lf 972878685319921696) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 129757741859012) (lf 3539301)) (node (node (lf 10994736874783114616866) (lf 125358553464916) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 8707854107422429315212) (lf 101166478917674) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16175177933) (lf 117659958689846))) (node (node (node (lf 1155085) (lf 7822320292945868685340) (lf 1155085) (lf 1155085)) (node (lf 11437512784544503578662) (lf 972868784883023880) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1777753) (lf 1711431637323710524)) (node (node (lf 14295408773) (lf 7527172402059630149686) (lf 14295408773) (lf 14295408773)) (node (lf 4765294659) (lf 6125012668180596998164) (lf 4765294659) (lf 4765294659)) (lf 14967038159) (lf 3473723)) (node (node (lf 10625756950164884652048) (lf 116561655005256) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 48933703852103) (lf 1071950177184858148) (lf 48933703852103) (lf 48933703852103)) (lf 135805726941383) (lf 3391859)) (node (node (lf 90673421238059478307651596) (lf 8634112177562782056544) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16040714439) (lf 8781505959779352690736) (lf 16040714439) (lf 16040714439)) (lf 131407411994831) (lf 123158724870216))) (node (node (node (lf 918828892453707908) (lf 123155772080156) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12953526455) (lf 108863999754248) (lf 12953526455) (lf 12953526455)) (lf 123709622509769) (lf 3547567)) (node (node (lf 10537361555) (lf 9150548930943806783542) (lf 10537361555) (lf 10537361555)) (node (lf 55530505183301) (lf 855785094336987158) (lf 55530505183301) (lf 55530505183301)) (lf 123709890961569) (lf 3260743)) (node (node (lf 1335331) (lf 8855392030659290234956) (lf 1335331) (lf 1335331)) (node (lf 1486230763086635074) (lf 972885277557686308) (lf 1486230763086635074) (lf 1486230763086635074)) (lf 136355549855944) (lf 3473789)) (node (node (lf 4228243495) (lf 131957099724906) (lf 4228243495) (lf 4228243495)) (node (lf 14295916739) (lf 891820490707484740) (lf 14295916739) (lf 14295916739)) (lf 141303419363505) (lf 125358553464916))) (node (node (node (lf 3288473609) (lf 105564659515436) (lf 3288473609) (lf 3288473609)) (node (lf 4362592303) (lf 108857020432392) (lf 4362592303) (lf 4362592303)) (lf 14966939803) (lf 3293455)) (node (node (lf 88521223348365) (lf 7822338327135587500096) (lf 88521223348365) (lf 88521223348365)) (node (lf 125907571875973) (lf 891797393983979546) (lf 125907571875973) (lf 125907571875973)) (lf 15772475619) (lf 3473749)) (node (node (lf 127005338427555) (lf 8855491109851092566092) (lf 127005338427555) (lf 127005338427555)) (node (lf 44535388872717) (lf 891813892429758502) (lf 44535388872717) (lf 44535388872717)) (lf 1941613) (lf 100067101294636)) (node (node (lf 62126769446959) (lf 972858889278226440) (lf 62126769446959) (lf 62126769446959)) (node (lf 117112149942421) (lf 7305793463174249873470) (lf 117112149942421) (lf 117112149942421)) (lf 991349) (lf 1835104)))) (node (node (node (node (lf 2483101701) (lf 94568469331996) (lf 2483101701) (lf 2483101701)) (node (lf 1499315) (lf 96760244764680) (lf 1499315) (lf 1499315)) (lf 135804250415303) (lf 1693419988264583256)) (node (node (lf 14161207443) (lf 126455380754476) (lf 14161207443) (lf 14161207443)) (node (lf 141300197744825) (lf 972854491231846412) (lf 141300197744825) (lf 141300197744825)) (lf 15101304989) (lf 3522857)) (node (node (lf 10805829783) (lf 9150666030031676768320) (lf 10805829783) (lf 10805829783)) (node (lf 127008023060679) (lf 7305793446681575456800) (lf 127008023060679) (lf 127008023060679)) (lf 13208400242012121219110) (lf 3391851)) (node (node (lf 95669055742114) (lf 8855491114249139077204) (lf 95669055742114) (lf 95669055742114)) (node (lf 5436465223) (lf 8781505956480817807402) (lf 5436465223) (lf 5436465223)) (lf 15906480301) (lf 109964048269376))) (node (node (node (lf 9887797121270329483268) (lf 8265060165114212745244) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 105015777091751) (lf 972870983906312200) (lf 105015777091751) (lf 105015777091751)) (lf 53332287348809) (lf 17181802716)) (node (node (lf 1252047979033116695) (lf 109963377180726) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 13356277955) (lf 6125039689778361270292) (lf 13356277955) (lf 13356277955)) (lf 53332690018385) (lf 3408193)) (node (node (lf 123705863954589) (lf 9150593976835685220424) (lf 123705863954589) (lf 123705863954589)) (node (lf 44535120437257) (lf 909823886718533668) (lf 44535120437257) (lf 44535120437257)) (lf 15504023753) (lf 3375481)) (node (node (lf 96768634470540) (lf 128657893703776) (lf 96768634470540) (lf 96768634470540)) (node (lf 62127843418185) (lf 891809488611885104) (lf 62127843418185) (lf 62127843418185)) (lf 8855513644349823500462) (lf 136352864600136))) (node (node (node (lf 1433745) (lf 136349911810076) (lf 1433745) (lf 1433745)) (node (lf 4228210715) (lf 130854232637448) (lf 4228210715) (lf 4228210715)) (lf 136904298930389) (lf 3227913)) (node (node (lf 18143888236565) (lf 8855446061760190873654) (lf 18143888236565) (lf 18143888236565)) (node (lf 97926681079912863791333380) (lf 7305793441184017317910) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1153045214564941984) (lf 3162443)) (node (node (lf 11476983971) (lf 117661435084876) (lf 11476983971) (lf 11476983971)) (node (lf 129206375243971) (lf 972888576092618788) (lf 129206375243971) (lf 129206375243971)) (lf 13355938164705535475786) (lf 105563585773596)) (node (node (lf 11879702695) (lf 666609712007053320) (lf 11879702695) (lf 11879702695)) (node (lf 14430134419) (lf 909835988728627270) (lf 14430134419) (lf 14430134419)) (lf 974947) (lf 1736788))) (node (node (node (lf 5436219409) (lf 109962706092076) (lf 5436219409) (lf 5436219409)) (node (lf 11732417495893667069982) (lf 999917870841004040) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 122060556288154) (lf 3227927)) (node (node (lf 990879889489084564) (lf 112163071557696) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 125908377182341) (lf 6494001599448057430048) (lf 125908377182341) (lf 125908377182341)) (lf 15772442787) (lf 3162463)) (node (node (lf 126456052375714) (lf 136353133035596) (lf 126456052375714) (lf 126456052375714)) (node (lf 100344827939109294114947140) (lf 999900283486847014) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7315742765) (lf 116559775957036)) (node (node (lf 4362477585) (lf 82468740972552) (lf 4362477585) (lf 4362477585)) (node (lf 121510330671253) (lf 891817185193279550) (lf 121510330671253) (lf 121510330671253)) (lf 8121147495) (lf 1867876))))) (node (node (node (node (node (lf 548883) (lf 136355548954736) (lf 548883) (lf 548883)) (node (lf 106114751766673) (lf 972862187813158920) (lf 106114751766673) (lf 106114751766673)) (node (lf 990910679573102740) (lf 8781623061066245931070) (lf 990910679573102740) (lf 990910679573102740)) (lf 7986667575)) (node (node (lf 1204243) (lf 8634031084182186917932) (lf 1204243) (lf 1204243)) (node (lf 105565935550622) (lf 7969660049559096819724) (lf 105565935550622) (lf 105565935550622)) (lf 6510321741) (lf 3195163)) (node (node (lf 2214846491) (lf 8855392024062220468288) (lf 2214846491) (lf 2214846491)) (node (lf 8412670172895966150788) (lf 828759099197227040) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 13134604257418382426180) (lf 3490145)) (node (node (lf 3288637449) (lf 8486511196778003169364) (lf 3288637449) (lf 3288637449)) (node (lf 112713566560397) (lf 891803991053746214) (lf 112713566560397) (lf 112713566560397)) (lf 7315693613) (lf 128654404042796))) (node (node (node (lf 4630814725) (lf 7822284264148849655836) (lf 4630814725) (lf 4630814725)) (node (lf 12416606357) (lf 5369004040) (lf 12416606357) (lf 12416606357)) (lf 122609976533143) (lf 17249018041)) (node (node (lf 1243008891726479364) (lf 136350985551916) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 141300197695649) (lf 7969786150348663422988) (lf 141300197695649) (lf 141300197695649)) (lf 12913153249393488019486) (lf 3391789)) (node (node (lf 14966579355) (lf 8486421118188385828936) (lf 14966579355) (lf 14966579355)) (node (lf 1035945575462789314) (lf 101166210138148) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 16577847527) (lf 3342703)) (node (node (lf 1417261) (lf 9150593984532266614870) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 909828291610361904) (lf 6375989319) (lf 6375989319)) (lf 13503521126143398363182) (lf 125357211287616))) (node (node (node (lf 112710479093893) (lf 8634031075386093895708) (lf 112710479093893) (lf 112710479093893)) (node (lf 105015642841239) (lf 891809487940616200) (lf 105015642841239) (lf 105015642841239)) (lf 66526426865737) (lf 17248952513)) (node (node (lf 117658348609682) (lf 112162400469046) (lf 117658348609682) (lf 117658348609682)) (node (lf 14161600707) (lf 5903651740395191353366) (lf 14161600707) (lf 14161600707)) (lf 12986944728738600517712) (lf 3547567)) (node (node (lf 123708011454609) (lf 128656283091016) (lf 123708011454609) (lf 123708011454609)) (node (lf 12101460473106039078920) (lf 111063023042596) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 16175112393) (lf 3506553)) (node (node (lf 1433647) (lf 8855491123045232099428) (lf 1433647) (lf 1433647)) (node (lf 101553901350691461298454544) (lf 882809992917844030) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 62129856716849) (lf 125358016593996))) (node (node (node (lf 113261375897744) (lf 7822284272944942678060) (lf 113261375897744) (lf 113261375897744)) (node (lf 499757) (lf 1071961172301299720) (lf 499757) (lf 499757)) (lf 1117012018962530504) (lf 3244301)) (node (node (lf 51129505521677) (lf 128655075131446) (lf 51129505521677) (lf 51129505521677)) (node (lf 125907840311491) (lf 720660605190799386) (lf 125907840311491) (lf 125907840311491)) (lf 7181475939) (lf 3490125)) (node (node (lf 1017911383730471075) (lf 8634103159368411021388) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 1053955576194228418) (lf 7010528451209908797478) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 131407411962059) (lf 123155772080156)) (node (node (lf 16040452267) (lf 792710503452475400) (lf 16040452267) (lf 16040452267)) (node (lf 102762974726248130400632900) (lf 111063023091786) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2023651) (lf 136353804124246)))) (node (node (node (node (lf 1597573) (lf 7084324429206577840156) (lf 1597573) (lf 1597573)) (node (lf 864788446912544912) (lf 101165807435784) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48934106488855) (lf 7969903274725300846660) (lf 48934106488855) (lf 48934106488855)) (lf 16577781975)) (node (node (lf 5570256915) (lf 8486511174787770613804) (lf 5570256915) (lf 5570256915)) (node (lf 1581121) (lf 7969687071156861091852) (lf 1581121) (lf 1581121)) (lf 6241755165) (lf 3244321)) (node (node (lf 2080595991) (lf 117660629778496) (lf 2080595991) (lf 2080595991)) (node (lf 56630687899719) (lf 891813892027105312) (lf 56630687899719) (lf 56630687899719)) (lf 15906676963) (lf 3424613)) (node (node (lf 1400875) (lf 8634103163766457532500) (lf 1400875) (lf 1400875)) (node (lf 990904631520952460) (lf 828759099868315690) (lf 990904631520952460) (lf 990904631520952460)) (lf 15906726093) (lf 109963377180726))) (node (node (node (lf 107762072780933) (lf 8633941003393546321948) (lf 107762072780933) (lf 107762072780933)) (node (lf 1507476) (lf 882796790993436680) (lf 1507476) (lf 1507476)) (lf 9076770979996205891734) (lf 893021)) (node (node (lf 10537312389) (lf 7896071254737473241142) (lf 10537312389) (lf 10537312389)) (node (lf 1153027620231119008) (lf 1071957875780075532) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 15101321375) (lf 3359035)) (node (node (lf 1318945) (lf 8265096218100487585864) (lf 1318945) (lf 1318945)) (node (lf 44535120453701) (lf 101166478606372) (lf 44535120453701) (lf 44535120453701)) (lf 16577781927) (lf 3482023)) (node (node (lf 26941055082509) (lf 8634103170363527299168) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972619) (lf 1071957878195994672) (lf 14966972619) (lf 14966972619)) (lf 132507192090799) (lf 112163608428616))) (node (node (node (lf 918820095555379332) (lf 117658213859356) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 9076626847213796245654) (lf 1071953475719790600) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 123709622509781) (lf 3350935)) (node (node (lf 1269787) (lf 116560447045686) (lf 1269787) (lf 1269787)) (node (lf 8338874188302428700867) (lf 101165136379926) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 141302345490649) (lf 3162439)) (node (node (lf 8265006124671624773776) (lf 8265096220299510841420) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14564270277) (lf 1071961172301299748) (lf 14564270277) (lf 14564270277)) (lf 136355549855972) (lf 3391869)) (node (node (lf 3154468903) (lf 9150639029324633423974) (lf 3154468903) (lf 3154468903)) (node (lf 12470386349580669698066) (lf 972881985465417790) (lf 12470386349580669698066) (lf 12470386349580669698066)) (lf 16175194349) (lf 1671244))) (node (node (node (lf 3288473613) (lf 8633941012189639344172) (lf 3288473613) (lf 3288473613)) (node (lf 4094009373) (lf 972885277557686280) (lf 4094009373) (lf 4094009373)) (lf 14832722075) (lf 3211535)) (node (node (lf 88521223397517) (lf 8265042170506912530496) (lf 88521223397517) (lf 88521223397517)) (node (lf 112713432342661) (lf 7969714100451206758426) (lf 112713432342661) (lf 112713432342661)) (lf 15772459235) (lf 3342675)) (node (node (lf 6912663591) (lf 8634112166567665778764) (lf 6912663591) (lf 6912663591)) (node (lf 51132458688581) (lf 7969786164642314584102) (lf 51132458688581) (lf 51132458688581)) (lf 1071986469458493610) (lf 131951865233436)) (node (node (lf 8781505959783715651750) (lf 972854491231649800) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 102762974726248130400518164) (lf 999917876880851032) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1859763) (lf 128657893703776)))) (node (node (node (node (lf 106663500726404) (lf 8633850931400998748188) (lf 106663500726404) (lf 106663500726404)) (node (lf 1080969475564863632) (lf 972865486348091400) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 122610110881991) (lf 8781560015069509140550) (lf 122610110881991) (lf 122610110881991)) (lf 2039929)) (node (node (lf 14161191059) (lf 8855464070661142249516) (lf 14161191059) (lf 14161191059)) (node (lf 1441187618913386528) (lf 7969714092754625363980) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 1810589) (lf 3227943)) (node (node (lf 6375596055) (lf 125357211287616) (lf 6375596055) (lf 6375596055)) (node (lf 113812943986883) (lf 999900283084193824) (lf 113812943986883) (lf 113812943986883)) (lf 1892455) (lf 3359079)) (node (node (lf 129204361732267) (lf 8634112170965712289876) (lf 129204361732267) (lf 129204361732267)) (node (lf 1062970472097415308) (lf 972878685991010346) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 16175177901) (lf 125356540198966))) (node (node (node (lf 42334217805837) (lf 8265042150715703230492) (lf 42334217805837) (lf 42334217805837)) (node (lf 11437512780695877238806) (lf 792726996127137800) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 53332287348821) (lf 2105581)) (node (node (lf 954848892909928580) (lf 7896107283534492270646) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 5033730115) (lf 828747003763834900) (lf 5033730115) (lf 5033730115)) (lf 14967038111) (lf 3244351)) (node (node (lf 87046201075363972919820304) (lf 8265105225299742343240) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 44535120453641) (lf 101166881308708) (lf 44535120453641) (lf 44535120453641)) (lf 9076870067985174806694) (lf 3473779)) (node (node (lf 90673421238059478307602444) (lf 126458870415456) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16040845519) (lf 7305793455477668479024) (lf 16040845519) (lf 16040845519)) (lf 131407411994799) (lf 125357748158536))) (node (node (node (lf 647199) (lf 126454307012636) (lf 647199) (lf 647199)) (node (lf 16711622839) (lf 111063023042568) (lf 16711622839) (lf 16711622839)) (lf 136904298930391) (lf 3383707)) (node (node (lf 10671579283) (lf 117659958689846) (lf 10671579283) (lf 10671579283)) (node (lf 55531042054213) (lf 891813891356016662) (lf 55531042054213) (lf 55531042054213)) (lf 1153045214564942040) (lf 3342663)) (node (node (lf 2617548835) (lf 9150539935839179931724) (lf 2617548835) (lf 2617548835)) (node (lf 12175328513094859710530) (lf 108857020432420) (lf 12175328513094859710530) (lf 12175328513094859710530)) (lf 136355549839560) (lf 3383707)) (node (node (lf 7449468967) (lf 136355146301546) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 909834889216999492) (lf 14295916691) (lf 14295916691)) (lf 16175177905) (lf 126458065109076))) (node (node (node (lf 5435957257) (lf 8265042159511796252716) (lf 5435957257) (lf 5435957257)) (node (lf 4362592287) (lf 972886377069330440) (lf 4362592287) (lf 4362592287)) (lf 14161633435) (lf 3326223)) (node (node (lf 121506840682645) (lf 7896125303430559924288) (lf 121506840682645) (lf 121506840682645)) (node (lf 125908377247941) (lf 747685501624156192) (lf 125908377247941) (lf 125908377247941)) (lf 15504007363) (lf 3490133)) (node (node (lf 127005875298467) (lf 9150639015030982262860) (lf 127005875298467) (lf 127005875298467)) (node (lf 51132727140365) (lf 909828290939273254) (lf 51132727140365) (lf 51132727140365)) (lf 7584194667) (lf 105564659515436)) (node (node (lf 4362477613) (lf 101165136265224) (lf 4362477613) (lf 4362477613)) (node (lf 121510599237829) (lf 882809985938522174) (lf 121510599237829) (lf 121510599237829)) (lf 958565) (lf 128658162139236)))) (node (node (node (node (lf 4630585349) (lf 7379517370382741323804) (lf 4630585349) (lf 4630585349)) (node (lf 1466531) (lf 12348325896) (lf 1466531) (lf 1466531)) (lf 119311441649815) (lf 206716307144792)) (node (node (lf 12013756563) (lf 8855491092258906521644) (lf 12013756563) (lf 12013756563)) (node (lf 106115691323553) (lf 828753600296828940) (lf 106115691323553) (lf 106115691323553)) (lf 14832804045) (lf 3162411)) (node (node (lf 12819112095) (lf 131954281152576) (lf 12819112095) (lf 12819112095)) (node (lf 127008023044291) (lf 882793493264105504) (lf 127008023044291) (lf 127008023044291)) (lf 13208400238163494748198) (lf 3441003)) (node (node (lf 1053937981860438178) (lf 9150639019429028773972) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 6376005711) (lf 882798990822244394) (lf 6376005711) (lf 6376005711)) (lf 8855504637150434525356) (lf 112163071557696))) (node (node (node (lf 95118293082253) (lf 8855355975473992138780) (lf 95118293082253) (lf 95118293082253)) (node (lf 105015777091735) (lf 1071950177184858120) (lf 105015777091735) (lf 105015777091735)) (lf 66526963769431) (lf 17249018097)) (node (node (lf 10256777044239291965458) (lf 7822338321638029361206) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 13624713411) (lf 828750302298767380) (lf 13624713411) (lf 13624713411)) (lf 53332690018337) (lf 3440961)) (node (node (lf 123708011454623) (lf 123158724870216) (lf 123708011454623) (lf 123708011454623)) (node (lf 48933166948361) (lf 96762392346660) (lf 48933166948361) (lf 48933166948361)) (lf 16712081639) (lf 3408249)) (node (node (lf 129754184655018) (lf 131956428636256) (lf 129754184655018) (lf 129754184655018)) (node (lf 62128917192781) (lf 7969885249331675054128) (lf 62128917192781) (lf 62128917192781)) (lf 1080995317913600174) (lf 1638472))) (node (node (node (lf 1695889) (lf 7084369473998944649260) (lf 1695889) (lf 1695889)) (node (lf 1414164371881738282) (lf 882809985133166600) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 136903762026697) (lf 3260681)) (node (node (lf 18143888236557) (lf 123157516910646) (lf 18143888236557) (lf 18143888236557)) (node (lf 112713432342723) (lf 882787995705966614) (lf 112713432342723) (lf 112713432342723)) (lf 1153045214564909216) (lf 3195211)) (node (node (lf 12013854883) (lf 8412724216084984234060) (lf 12013854883) (lf 12013854883)) (node (lf 15772262603) (lf 118753162035236) (lf 15772262603) (lf 15772262603)) (lf 13355938164705535475754) (lf 109961632350236)) (node (node (lf 12819243183) (lf 693631310173929480) (lf 12819243183) (lf 12819243183)) (node (lf 1728707) (lf 108863999836230) (lf 1728707) (lf 1728707)) (lf 974931) (lf 123159664394326))) (node (node (node (lf 10805715085) (lf 8412634126500250615852) (lf 10805715085) (lf 10805715085)) (node (lf 106115691372719) (lf 1071975465952673800) (lf 106115691372719) (lf 106115691372719)) (lf 120960373571738) (lf 3277079)) (node (node (lf 990879889489084556) (lf 7896161332227578953792) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8412670172896167502018) (lf 828753601639006240) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 8634112179769926238370) (lf 3244383)) (node (node (lf 126456052433063) (lf 8265105231896812109908) (lf 126456052433063) (lf 126456052433063)) (node (lf 100344827939107644646129676) (lf 1071957877524906022) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 7584194661) (lf 117659287601196)) (node (node (lf 7583834161) (lf 972859988789870600) (lf 7583834161) (lf 7583834161)) (node (lf 990910679573217476) (lf 7969885257028256448574) (lf 990910679573217476) (lf 990910679573217476)) (lf 8121147479) (lf 136354877866086))))))
set_option maxRecDepth 524288 in
private def p24517 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34fe049811b01da0362684c2bd084e342269ec071004a0dd401e4d0d8b1a3432050c0d9014211e264fc0831a7a327a681c12d097114d627e8d028a67004c04a8097065614cc29a85f29a7b0a8c0418c8901ea00a40dd804f1a36127c6994d3b894218f269cc2c9058e17ca69bc49b071934d639783009a670aa431e4d31854a18f2697c21d045134b61098647055d34ae1d9832a9a53006c19e8375006632fc01d4d278bb218f2692c12b0189348e2c7857098df31bc1494c938cf6324a690c1e10ba6084a68fc061029134762ca863c988704b46214d1b816e02541144d1988a20f4463f4d17898a0f0a68ac2b5062116b62d680669a2719943464d118e5e0c12687c3b70ea9310e0f68c429a1b13bc2b84d0b8b1615c2684c3b306451a8e0d686a29a0f0dd401d4ce5898a04d266dc05d00b60a2266cc01506051d5e3368cd88eab07b42e045a58e0216923a9c2bd06551d4615e83248e731ce4062474f856a0c4a3a6c12919191d2e2bf86348e8707b4144473b8b1e18f239cc09b04551a8e011815900721a8c0ca472f85860b042f94113822619b2393c251018d1c96314855484a3184c1254249849217ac12847218746336a215c42b08591c3e03b8ce48e13042405d450b8bee142a1f5c5f907d50fbe2fc83ee87db17e41f643e98bf20fa230dc5f50c35187e2fa861e87cf17e41f3450d8bee1432283c5f70a0d14262fb85088dc71d0c38746358ea218d236ec7510dc51a9e3a886a68d131d4434446798e7619e2336c74b0cd91b1e3a586dc8d8b1b1c36246a98d8e1aa234ec6c70d391c1e38487068def1c2437b46e78e121b9a38dc72f0e411c5e397871a8dcb1cbc37246db8e5e1b6a388c72f0e2119363ab864c8d731d5c38b43cf8d720f3a391c6b90e4d1bee35c86fa8ddb1ae437647018e021c9237cc7230df11a4639186908d971d3436546358e9e18d239bc7550c691cce3a986348bcb1ce42f246ef8e6e1792326c7330bc90f3e37783ce8013193400440b9811a02e263ac4a118e931f63058c7c988b0b146224d05823a3232681c4fb002d34063248c2699ff04740624cfd8b3a06fa67dc12109a2052a67cc4b90d0b0f6423f46738e961a1202cc67300b133160f08cc499ef13442174cf586960c92679c033062233c6367865899b7328466d4cef882202ea676c6d10dbf1d3436f4ceb8106052a674c08d021e326e02c8c9b0175339e01980030621339619e83c299c7329c09c4ce1811a02ea66fc05f0429337600d803c99b70e6c15d83370625336637483c499af079c0d246778cee016266ac3fb08d5334e00e803299a3197437546b785ce145234bc1f7123d19b6336805884fb1a5c39d86b704f91cd605984048d331d4439a85e48cd719ac34c434986920c8a667c2bd0645333600f80329997077c64c4cc9814a08b2366c73b0d99331e04886a08daf1ae436b4cc58ba60852661c6bf052d33060358039006632fe32e8666997b077c1444cbb84d607dc14b4cb9838a32de0e18cb583b60692358c7510d611a8e351866b8e0219aa35fc6f10d7d193e32786ec996705740f181a4996307740bc4caf8c3632b631a873f0ea21d3a34dc72f0d35194e32986f68e8307fc14946f18e861d0233ac67500b11abe3a886f08caf0a4c32b86ae995705141584c99824a0a32644c07f19311a860948c888cdf065402c866f0d411a7e3a5869e99531cec34b4ca78d1e197639d865c817f016464d80be994b018c14646658e9a1992645c5e519161c2a34ac6950e9a1a82651c1450565328636b864f80b2193c33b46718ce20162369c73b0da5327e07a8148993b07940d2467d8e7619f264dc67d0e7619c264cc0f5190519ee3a5867a990b016464286588173043c05c4c9783d2093a343c74d0d0d1b3e3a586ce8cdf1d343374c95823e077c14f828899271a2c09a4c9180f204cc02c8c850d15323e02d820e991b02440624c8b8eae1cca38ec7510e39322611f80c4990f07940d04c858e9619b2641c02900991cb602d865180ba0a32143c6510e590a16143806105093206031828898ff0bac356c49f07fd195632a86ac98fb114c3154c7b82be05842f946538ca61d1a63cc5fd0c3131a663486ae98ef087411546bb825a31b414446578cae1aea63ac3d108a631c2639c3d1094231c6059840098df1aec355c7570d5531b603284b898d7125431e46f38e861bca501ca51147209745014c698eae1cf2633c083041d3196106820500cd318e008801309fd31862518041028603fa62fc1e5033931762c7849506be0e3262dc5f908720f341f34c598016004c1804c578a4617ca62ac6410c8a155a629c05f00c6052a628c3250c1e0c8a627c00300020e7419a840f062202ec36a867f8e4619fa626c3251897148c29685f2989317dc2868c478c6a1c3c3a187528857183c21583ad064931161d6832298870edc0334c4189360e4a61fc5e70bda10b237ec74b0df930f604880b682a7126c1cb414d82a6016c0a64c3b8b3a18f261cc0830546085261bc1e10b8110c621885e9085530d62f88228986718d4149874f0ea21af2618c4a30c7930be0ae819c985b17d430d850918571cfc386c7510e1930a62ce8c27893618f2612c5f50892187a30ec5f50c021872611c3d507ae005a610c58303f6173260fc21b04e6099412f4c1d82de062230cc5f50c31) (q (ReplayFast.packedGroup 6 0x16346b444578c82115a59ec1e3185d29261db81e700cd28965248a25030a2cf2524c1810306292275cc3b3082e0d2275bc3bf098d3ad622d84d69d6705147104eb188a20ffa6d1c16b0b0e368a757c1dd02fd08ee11d817c8e3f1c7c30c4dc18b9a370430f4ead8cb200ca71ac15b1c69378e134884e938f378c4e385810afe259a4e3cde3138e16144ba4de38aee15ec2bc8968910f221c2c1899c95df1d8c3af84470ee12a3e5478de315dd3aae24c84009d53184c30883269287250c2d189469333184c213824e92e3266416c89709d4f0d0426283c69d4b0f4c23d4ea3824e365a750c5f30e5e3a7e27c80169d3b12142228de49c7b191c2ed4355856e0dac1aa4b3b8a5238f2594cb29030a2cea74dc10f192602e274cc58f09f60d742b54e97893a3a563228e648b7704a414545b98b7201942dd4e9380560132748c5850a0d38ae2fe84e51c56186a747c25b1d1b08741164e8b893e1012744c1811441282e0c08a0a807301b401c4a8f81c603745474e8783020a5a742c599186133be08b8cee9d0707ec13582969d0312841804e7f892a0e4a59dc183167539f6071806d007539ee2f684049427284450a832f142539e62eb8c3893fb0cbc4fe4a31946228bc1978a329cef06bc01e4e758322307a739c6530c3d39c62f885eb086539be2ff86189cdb04c42654e6b83062d7a734c33717d1399e1a08bde9ccb165c31e4e638b2e155a730cb13066e2c3a58ecb1d066e2c7a72fc4e70af2142272ec5ed0bce10ba72dc5570aaa13b428a4d539aa6196272cc4e50a0d395e5af8183171528061998bd893e70d7c2b549f18b3a012c1cb473589421cd24f0c2bb06a9277e249863c93bb277c4f989dd01be27c24efc9df13c2038450049df81c603744ef4e559c9e2952729c485099138162c38e049ca308241594e4f866e0cf45ea4e4d8b3618f25b6c3cd07cd0c4e15a831296532ca40c38b6c9c9706040c18a4c97e71b2c16d4be397c614645f94e49892e18f2723c0b3045d2cde0c28183166d39162cd8e439b0e08a25d2c1851749339e32f86d5066e339a720c5ed0be2059a71fc49702051b361aa82db0d9a1b8271ec3b50649170e02f805d0b8538ee63d81789c730b342f94e37857e00b400b4e35839e05c2719c0f11b2d38c624a83591a8d159e2f983b10ace0b341b34e2f82863882716c775006e1d6a715c73f0e1a141a714c3d11c4f184c2f94e1f8b0a387a712c2d71c47139c2834e21893a137270fc2d50a0d38661378e189c3b18ec70dc0ff01fa00a4028439586be0e52373c6e70e2538662c480371c2f1cdc37283809c2b184c2144e13844202b41164e118b4613ac2ae4e0f85c60bd400b4e0d8b0e09ac0b581f7036d382e01580549c132d945bb855b16fd381e24d86490e7538160b5850c9c0702dc1174e01877a172222cc4591bcd37fe10982b29bfb17c41154dfb82960aba22bc4571bcd17962f28df98dee0f9a6fbc5930c792ade2518392950b2afc55b80df150937d622d83fe954b18ec0e047018c02186a33ac499089e35ba2d3c5a70e0219d2540cabb01be2a0254dca9b035a06a45524a9b953606ac59c4df38c0232be2fa8cae9be3139c2844def8c7603fa290c5210be537b638d86b49bd71cdc388850699bb17bc11646558caa1d2265fc01b006632fc66e4de98ca60fa26f3c60b0c551bce37987329bcb17d46564de381c22a5a6f0c1e302ba05ea6efc02b00a137761d98c4c9bb7058c0b285f29bb30b041e883070a7a0c0267ac2bd19e9375e1b384951b31375612380c49ba7020c6e8c11f00cd373e0418dcd8242019a5edcbdb067a2fa25d0cba103b62eea6e5cc2b0c3537261ed8425059217ca638c49d089e0f446384dc789ce142a6e2c26b03f630ca6e1c5cb1b830a1c3a24dbf80360db401d4ae186820cf45704dbd83be083a6ddc1e500cd36e60f481789b6f13dc6dac6110be536ce0e8815b04fb08cc13e81709b63017c02e85be82b307240ac81a9032936be0918099019936b61d983289b1b0eb46c64dab889e11541804217837602040284211842e01741084da9855e03dc31e4da78946012c0814da583be0a326d1c4e50a113686321863c9b3f126431e4d9d893235526cdc49907fd36661ec847a9b2f024c06c4d9587a631fa6c9c3d307fd364631f8d8f8b1618f26c6c2c506490c2631f863c85ff0bfc00783089b171cdc14385cc9b1300ac1c382bf0601361e2f785149b0b190431e4d8389260f4c2004d8186be35026bfc6af0e1a141c2f083e69afb0b4462e4d7b87a610126bcc613049935de1788d7587a2100a6b9c64909ad35c632284e09adf0f442004d6d85ee14526b5c6450c7935a6277856a9acf19240a282ae9acb12541af84789ac71bdc3a386188de71bcc1f44d618c8e18f26afc4f309e2005a6aec3d308f11afe35f82948287050c09e80669ab702cc1164d5983f606d2656ccad0c311c7e378871e9aaf139c2b04d558c9218f264cc1e51931354e1d2866c9aa301fc0334d13892a11fa1a4c2bd06911bbe38b86ee807304cc68980389a9f00ac0274d4b8cca1b42527cd4b148607645274d4d89ea15aa6a5c1cd0396299a6a4c49d02050c4e00f8333062633c40194d47896a0f6423c4d458246026406c44df8b3a0e5226cc4df0c72136204fc09f01b1350e09180c49a830f6424884ab08f1) (ReplayFast.packedGroup 6 0x244a477c939088e111447746259296269422189c087af3e942b48199032e13bc2c885151f7e3ec429d85490b82017c1db8215038a01141eb801705823eaa1ebcc5909420f5c055863d0c4a1002762cec51e8529065b58b3714813ec67d28569092e3f1c2c884970c7a192c7d2819703323f140bc856909de3efc28a8fb51f6214f429380b3005a350418082c10e5e3eac26782271f223f265bd8a5b03062d227e2cfa50ad2125c7e28fc781aa0f8423f4fc58b223e942b484ef1f7e14540cc8fb51f6214f429380b31f7700b47dd83009f8708941164fc181f218f27dfc04b156d3ef64678c1f12153ede24b80d308fd3ec67d281990b2213bc28a8fb50b6a3ec47db8527008a005c7ddc21d0e5d3ee613282629f63065c2c884971f613ede12d822e9f6b383c2aa4d85893a36127d9c095012e17ca7d8c63d0206050c32549f793ee08cc5284faf824212e27d6c12101f9137e25184de9f57125c23c4fa58b2206fc2e98fa49f53026c2174fa787c211ea4d6c5ff0bfa26b27d2c1c3037e00fc0f082149f4716046574fa18096070a7cfc2bf0a293e762c887a3893a355221cc7a10f3a10e43d14f9b8f4210ec3d14f99888e1f727cbc77d088e1de27cac7dd1f27111c3df47d19f263e5422387d09f2b1ecc7c9c43b088224d23bfc77d08761dfa56fcadf0fb53e463ee87bf08721fa256fc7bd08721f9a56ecadf13f20cdc56e4429885e34942144f8f831e0d4c2b04b4780ba016c1454b2f965e2d2c2ad8b469f1b0af41934f8b89ce15727c4cf370c313e1e22a84e09ae311546b84c4982d631227c2c49d09c13d767ae81b69f07096c1144f8184b20aba7bfc4a108013df621f87e09ef711143ea4f798c8e31941594f778c1e17cc74fc4f71d3d3dd62ca82eb07193dce78c80169ee30b942024f0189ce15e47804df18af237c26b7c4511add3dbe1ed84f71e1130ae0b58c2b0c3d37c630c8c2b985637c27b6c43b0fbd3dae12d822a983b0b6416b89248d3b1c5434e8c1c9ed3095c1144f3d9e7a26fa7b3c4531add3d962518f609ec70b5c4ac4f618b2a0c227afc4e70abd3d7635487149eb713ac30285a31eb305bc28e4f578166040a4abc3ed0dee388a44ac95711293d561de837c9e873d0c3d84f459e8a1ed27a9c05f09713d460ff8dc08367063c0d94f4f83f2172a7a6c3db0be53d2e1df81f91b813d261a9838c9e8f095c63b4f4588721f7a7a1c43d0fa13d06057822c8e631c1c3984f399e7200ac0804f3f83f6172a79ec5a3136d3cee1d7836698b70b4c62d46f58dca1bd279cc0fd020201fc0284ed7801a00541804db589da36d2739c923090e24ba444c445088e1ed2443c8870aee15f444449a7931a112449a498b9ce60faa49cc939120125fe0fb829292731124476493786b20e32499c3af097124b649b8939125a24ca49ec4851dad24de4bf8937127925fe4bf898b088224ba49bc43b088e24da49ec93d0872269a4c0cb7b14b606145d54933930210f44994f378c0217f44724f3589d6168c2af4f3388d20ffa798c0b3094235ea797c1db0102084a796c43f08921eca795c7b508821f7a457c6010bfe22ba794c15101fd3c9e032805f04253c9607e810100fe0542791c1db033d23462ff860111a13c86790857b0afa2212790c8a10b1225e278ecf1d0afa15dc452489f913e15ec2be857711053c7e1e8845307fd3c764ea85831141226e715889a913f3c744ba8589113d3c762c0858311013c6e06284329e33184427c85f29e2f00a478ac08100993c462f685e91e213c4e1dd84c69e2305dc29b4f0f87fe0b446e54f0d98561862785c02d06053c2630785f29e0f3c1c4b2848f10a93c1e243848910853b2e2cb8eca9b9715e46e58e229c4b161c31a4df985ae3894389cdf90e253c1627985149e070b646bf4f0182d630b277fc30f08823bfc30c46b98d721cf277fc7450e2e146a77ec4e50bfa30b277dc6c519753be61ec8e149c73183c18e842892cf17f430d42cb859638e24abc57912ad225644a85870b0a220244ac8950b12259a4abc57d0af621fa422c3cb07d120f628a8547060120ee41e89571076121c42249578912123c4a7483d89161214246883c9097212c24789569def23d424788269deb07c40df496b8af615e44b54ef38b0a38aa778c2c5075a0d9a623cc470a113bbe30485369ddb04c43f54eeb88921eda774c06305153b9e098876c9dcb34fc26d4ee3824a0a22770c2ed13e13b7e1ed80169987330c30c4d578af2355a5d6c5dd0c311bde37b87128e3f17f438f8d68975318d439f861e960f2ea458384c1175924b621f844912593b761ee85f29db735fc39f4bdb97b6296a76cc64509b93b5e22283ee9dab01840a84ed38b46266a768c5370a860c8a767c2ed0a291afe35f861c9d9b0bec28a4ecb841238f2764c1db04293b1e39f86189273110c222843712713b1622184370f653b0e21f87d09d83046c0a74ebf84662dfa75ec1e70b7d38662478e189d4f01dc7534e9b80e63a6a673c07719cd3aee03981349b6704546d94533876a14ca390c0770e4139de0118e769c4b15e47124395892a0e52683c0711a0d374e0ef8dd29a5301c46944cc1803633026fac4991be908ee0af823a86ab0e6c1aa4e7d804239f24f8c4a313e139463238e509c2304740634dc78af2371a6b4c5771c21350e04c8d42985f))) (q (ReplayFast.packedGroup 6 0x3b32711c5791c4535b62cc8d6c80df01bc73b43958b1e0e5277dc4911df5384624b8fa69b27124c6c94391812238421c7c3910c760e3a805c1091fd9333619e8ccc99e7339c19b867f0e12001c0008cf29c4b17dc71250098bee18d2803c2070402019a391c02d18b202da26dc45b09b516a639185a89ff307fc6194c5b8916316a180c02d06013fbe110822a9fd707846e74fdb838a070c10081a49fb3018403185be9f8f15b459e85369ce7030c6a3c42f1e5610b2693c0c3049d24f67e88fd8924b09cc14948e7892e239a484c1451a91239e7d5847f1a8e049c03343d79ce61214245892484070f5c47382030b263f6c0e2420387ae239c69383d711ce080c2c981c51fd612842e98511127a3b74617890911e13b5602e8ed49f773cb400b48eb91d624827dccb7103062942693c5931a4e07127d8c3db059d080e2c981c3038a145410184f309de06927a6c6131e993b760e181c5040606926dbc21d1b6d239e76e8593134e244c4734f9f8b5e3fec2ed4f29832206c277dc4ab1b31239e4738593134d239e4738edd8b26125c0598ddf080a17b428a4ddf85fa3f1a656c2e907aa10125c9c5ab0ad9239e473880a9693183c76e4aa3823e336c0a8493d8b263fba484c5930a2a00b455148e791ce125c1eb859307263fac30f853917263fe424b83d7127a087c10e81a3195a24240978103044e11ac5a449098e8e1c1c77d8908927b2e4c7908feb0c3e1cfc35785931e8208b411480a904b624f46af8514927b029455382d11f7624f42fd8fb095432a6c5c88aa1035e2cc2553cf9b131a122c4b248e79fd614e430f87470e0e1cfc3588b93092e0f5c2c98ddf043217bc10f8221043a14547f882fb005a32b455381010206033c09788e71211377e7f5861f0e7e1abc3588b93092e0f5c2c98f41045a08a405280a904b63e7c1cb82d10a223fc449e82651bbe0f2c2f185f30486059c0c781a104c6017403080cf1e5124f648a893d12153e7e55184f109e63ffc00b4b939fd6125c2c9863d09de0f5c2e8861f0ada30bc39f8747031e1c1c35884ef0a2a0d7c5534b3387de1f72553c2bf060200b47a0810102060864067812f1f722422551c5931f3e20f254eca9d17262a9c0d68b40953b2a740d481af15452a7654e81ab166540167e88e269df73bec3a45003890a132a484c91511e623f47cd8908a003020c0a84fff815203540804fa781aa3e9a7fec1db0341389e1ec8e269feb01947fa4ffb83b607842b64ff9892e164c6934ff783b60672091c123018d06360fb818c991f01846474dbd99b636f27fac05f041d341e0128d069fe70dd44954ff1857e005a7f7c00d002a20f27f6c08901750f5e1eb8feb892e3f927f4cb8514de3f9e0c28bba9fcb164c6b04fe38ab606527d2c4ef1f4925fe135897e926724cc23f4f2b87660c92312c625114d23ae13988ea87af164c1eb851509e617bc7958f979e823e5a7f0c5f517513f7e27785149fbb087471347278e4e09225deca4b17720ccc5de4e619cc2283a796c49707c203547968fd59e7611fa796c49708f6035400b4f2b87ae164c278851499f3034c23d43d78a720f5a520c6111fa217ca1ebc3d7034e00ac2c98a410102176461880509483164c520849d0c8a3f542ed4bab857a3852520c02b1f8e244c1eb8d89148234345d58b490a220b442c98cf905ce385411680a50152005c12d8167048631ec1e5880b1bbf262c3ee4cf99b12069c6ef4bab80563f1c2354b378322246a473c26b04c209cc0c888e6948300ac7e38d890a220f5c0d385931482005410f8301045a128c0788fd5185e0684030806519f129062c981a31fae30ba50fca41143e2cdc5934b979e5a3caa04ec09d0be52d265d58b4903522e5a312c19113ad0f5e1eb802b0c4a02040288fdb8b2617646184fd98c263b727ebc5710b5e06727cbc22d1d0302a400b4625805618947e38d888c4b3e5c740851107ae00ac2c98fc71bbe128c1738fd50bb619143128e8f9f06385610f8221002d189601582d1043a34bc4788625014a02a400b8167048631ec1e58e8e9bbf00ac6ef805b00be170c2ed86390c8a38527e3c2e91f8d32b644988a710ea3c841328f9b0bea3cdc6564fd184463f427eac5d10c793f4e03183249f2f3a041eb85930342079c2ed86450056068402e80510946019403081a302c608b40788cf999f211f2747c8a71316222a740c51107ae164c61785710ba216bc6188e808c4b3e5c3124e81833a00540158e8094833a3c5204fa59f4a15b27e8c225002d3f3e0f5817a87af00ac1eb8d89057e3f1a7e5c48712113eb67d68f2487af0f5c1748fca9f9b2f342628b0a9f9700ac7e3c0b31f6924261dd84ca87af0f5c2c989091a4e269c484802b00960c0400a81bf034a0184032802b0096385618082c1057a316470a84b91f55385623588f101e233e470a80c508613f1606a847e9f6b384c116821f002d3ec61328de49f371214243895887af00ac02583d70b2613bc617856d1b120afc0cc8f439c26005a747c187030228b235fc27304ca1afa1ebc59307ae3a3c2e981be9d033a0431e4e8f8b26079c0d280150602174469d4d6b9f361eaa49cc61307ba08942f943d787ae151449c49a7893a35aa49cc3d70b2217442e9863d12120712489c625111322244d3490981f623c6747822e91df23bc47889090886) (q (ReplayFast.packedGroup 6 0x165c70e4f5d9eba1422884c2691bc9441e1df85c8984f127c7b045af8b2a191461345ad8b5e16b26f4c607087637a2745ce1504590be617c8e8aa20b07ec83847ed8fda1f5a6e6c3af1b993db631b82ac886f3b0c3f987db086e1f9a761cec31eda1f4a761c4451d85440e3e087c5088a1f32880cc53097143fe2f485f104993f3e7e7856ca1fb082415650fba1760cf453b50f989ea13bc2a650f78236052a82ec58b185e41742b550f5882e0ecc68150f385d20bf41fe8fb4a1e30884054822c9e6b15dc79a50ef8b361452799c4a11e65332666483eaa1db0d7c69150eb816a08b27dfc59d1f7d43a6114822f012a00a407d804f093e02da6e8c1ed1ba1083e1098d61041d437603c90dca1cf18e408150e58b7217041d88570a1c7163c6a650e1a1b232ca86fcc7b02f543760e6867099370e740848335081e326a3a7c39d065e1d3a86dc52919ea2cec2de854d0592163428a50bf857a42fa86cc5910389435e1b3849508f53c461118f111e313f8e039803283a7074c7f150d58dda0f0a68ac32f1a292ae61328ab8a1a714c40bd50d1876a0caa654c12901990d5e1cd82b706ad02fe0f683b500cd001608a82330ce202fc654800502e1433e04d809ca19b042c0e5866ca197074433850c9876e16fa863c12b018d431602e805f0b8133de67b84328a43149c29050c38a7a43062cd8e5aa17f0d2c59d50bd807e040a70ec5951c3942ee85d8a6f066e304285dc32f066629ea85cc7630ece11143b850b78f0616243e34a8d8b0e16143bd4a85951a2a1285ac91904e62392859c8e104e6245a858c41d082a17ca857c87504e6218a856c79b04e61eb2855c073026542a681b878a9af33f446bc50a78c2610b267cc49719f12ce6251838c965b2ce459681cb16612ce60e481d11671270e29b855292e325c44e14cbf80d632fa81fc36b207d328603b8341078e33440194c9b99363284852c0070621428e0bd8252a143233c139890aa13f235c139890ea13b0994479509b81ce38327b4c00d002a0c126e2c3d11e11367e1df84ca98d30f3421d83e895cf18746348c1e951f19146cf4a87951e2a1a55dc45b1d552ace248863c952716746184a918b063712540c21d1ed128765408ab293cf2a4457380e1157527960708a92835b27940d689e30352279a0d6c1ab035a287251bc49108fd286e06f81348cef1b5c33b49e593ca286c0d78a36a1330f6424050978b2e0c2273dc49f05ee39ec6b650958af6123c31a509380260f7c6899053a0a611e2413c9010912209a786cf0d1c4542460e1908f8102013a846c26f091218d2845c2d91c4533c62bf85ca8dcf16141c086e70a190f3e67881a080130f3c00450899916141a364c6cf0d91421e04181c4999b01dc66647ed888a1fb2842c4450fe1420e3088252a1030644131507f8b2213d42b64f598c0a3d62675c11b19d53bd61328273183e0a4c0c78ef4a0fb09946194fa99f5210a283dc1e902bf05e40af8228a0f305ac72f507783d238ea83acd131d4611e2794c2671e5135fe6bf8ec6848b17cc29b8c7b048933660068cd8848b07a41228178a0e700a402a507184d60a4a837c1e9047a38ea836ccb120d7087c1144bbb867a2eea80dc0a511e124961328924927b24f400b4feb876e3faa5b0c16f20352d6e03a807900fa28521d4c3a916b60e845ab43a9873a0ea45b04137898204da831c3d320892e4e01683fe95d70edc8314ac189ea2e4a546cac115d62a32834c093012e11ea833c4a108093ac61e88eb0a0cb16ac6a64ac181c62a32545c0e301ba2a2a33bc10b00f619da55ec60502de404255ccc1f04e6195a55ac5f9091a18d2541cab515052a1e5438ab901be2b0255acab501be2af2546ca9501ba2a32575c0e115d5418e0f685bea0c3376c0ce505f8212406282ec2c30605416e6ed8c5ea0b3185c2ab4ac982162b2282bc6910271415600d8032916f18042ff88b6a09f002c827426184360982829c12701b141463c680370f9d413e00983028047037c011803a9e4b19042704ce580f633920f1c15d03c605e2091cf25023a03f204cc099024541361d682c50655412e3d687f502621dca68bc3351a2d1c961a78724898f0eac1d084c6a04f163481350498c6e06fa823c597037d41161af8d12a087024406441eb83d605fa820c129019539be25684d68ca7194c737503f87360f1281ec57f0bee37942ee8c46a077350c21942cd8bda11ec23f82cd1e7508de11a8237022a02ea81cc5f10bd610b281bc781088a1df23bfc77f0f151bbe2c78da08a371bbc28d503585020aaa819c3dd085d31de12a8c76a01f09a431a4ba984aa34ba38dc71b201d27262fa848f04da2ea24bbc9c90b0a25da818c11b01b140be2ca859d042140b663d817c83430e8c15d831082cb06840ce81650ad540ae25f810d1d750a86150863ca05315a475e502789de15b2752c4931d49409656a84111791408e2438634a0432f4c28c8bc8a03f0d4c2b5501d8322158275bc4871d6d406e10d8234a03301cc0998ca70065405e2f785e7049d40562468de4a02728b428c8a549bd30f346f48618a023086c1398234a01f3d7c0c781bea01b17cc1f8822c8bab165c2ea81c49fff376c0d24ce7873a339a7d3c4971ffd2e4e2c58b9289bf012c26f4f8b8af23e2a7afc5791ebd3dd624f8f749d6719247594e778b3a) (ReplayFast.packedGroup 6 0x1ab2740c0af1d013b260418ec8a19f433c063519189ea16442b98b3d1ddd463e1998b82a07b122481e42db856a0b6a379c3cd0de534062cc8d0097e32f845bd851917e1328e3248ca2a31b0f348954dc18b0237028c5c0b31ab617c42005189853a18f28c3c5951ac145fe8bf822ca30b02dc116518393fe08cc532518186662c8a8bfc5f11d5545f60ff8cf0a2f7124457e5179892635ea8bbc5a31e7d45d62cd8d3a8b9302cc2e451738b2218f28b8c5fd0aee168c6e1516f809616740e24bad8b0a2eb2329c43b0ca6438624690e084c309941304dfd821a04d25a5c0b31bfa419a5a2cb450a322d2a8b6c6450bb53ad624c8eb4a1c310ec5b64f19830e28d2700c4891bc9206e13382691035079e2b5857103ce418260dc1e522212e9e032828c8b93128420343738b460dcc2e44b618b02380232ac27316c219544b34a1da1c206f24f3c9e714392a262ad8ba693cf279c07180dd15111d3e2b58fda8d531aa478c46c987b2311216ec3a107560e9460d402586ea009419782b50e9e1b2416e4e5d8c2610bc72e85f11279228e0fb81ff1145264e2fb85f9132542ae2ff90aa952f01c403d8a969e9b116c24c8406927b3d3449e515788162b5a60bc5f307bf0f841ef801695db0e741d0839b182d2b361d085c7078d2b26270812109ad2b1e1c48d4e832b056c0e7819492c7164427e81990ad904561198c02822304440878109022a2bb2088c963020e0444566496395922b1a125cb3d190e092a41fd157107e12244b14d4b9a2a352c69e515d881a169a2aec125013d0dce1b9836b0ab934b68ae8c3e9097123c24588349083212c246848b10811e563c9879908761e52338c06100b604a408e8d2d191d07260e4867099db0e8c67681a09ebb09ac2c381f702d63d72749c3931d260e328b5c5d3204d45a60cc8166a2cf447429b5165833213f40b34c6f8bee15fc8074abd84e631bc55e47058b0a1c128b1c4ed21dd25b62c0857f12d93a6e06f8e9aa2c3065c2b7515f8186028a8aecf2b1cb935e62db8d4c992f3f4464b4829905220c264bc613192e35e28adc3d11b354566244900ea2af121c247885284c309cc1305155909a12244c6482984e6208a215c3d90855209e413848d090a20a28a9c9a3090a26fa3f7c7eb0af21fba8a8c57912f110ae21584788fef1fdc401c7f90af2200a3fbc57f0aee1fda8a7c7c7229b15fc3e547a98f521fba8a5ca511686061c0c18ba31d5e2dc2215c3d90856366211cc2390509452677d84ab206213728a3c41b226335146cc4ee59df612ac77251118bd617c47ff4ca9813632a2886cea32062136285dd05308fd42ae30088d6a127127c68e4a1b820e286a79fc5831e7d3c0e2c28f02994f007c6534c9b80f6326a832c10901793ca61ad90929e3315f4794406d821242aa011c06d004539be2488e6e93c3004478c43a3874627821abc36b06ad415632391109a2b0e7468a4f2f8b3a31aa0dcc1b91e5d3dc624f8f709a6f165469b504780d64152814c209208d3f5e1d890289aef11446bb4d5d892635727cfc0f522193e1e2c590648bcb17e42f248e787b2239a7a5c58b1fad3b762cb8edc9e5b16247a5483d8b2620f277fc5ff1dfd3b463048ed09e33002c7964ce18b163e7a56fc7d115bd302e24d8f86926f125449b4c0984463c62557c2bd058e101253ac4bd179929b603f8d4e943701b450d45a7821e338208cc1190b4d29a653490bb06720cd41988a6c94d32abc534833f067629d2534cc09068229a2557caaf1815395672a8bde9e27179c2f790f29dcf190c8984d7f83d205fa37bc4e508761bda3d4cee70f512eb624382d9088a35fa382c5f50e66379437185dd1c3d1c0e2248f130e061c1438686f1175a387a76dcedb0c3d367e2438d9ea28b165c69d51438c0e0c3c272816f0a3d45063028b609d63128475846f78dee2db260cc489183144fe01f8084a20f18a458951018242440287ec581220d1bce2fc86f29f0b19247c24dc39b86186a781c48b1e0543ee13785830e653fe61368ff8983309b43994b998b2e355237bc6f70a0d2abe87d8c1893af191c87e41ab97322abc0d58bae93a7274c4ec85a313ad44f6307842e86c7239c1b1806719f312dc67c49318bee17e4498513b8a8e080a7a2c5710ad6079c2e04ec59d8a3d143e9442b9a8a10aa7e6cfcd179d44e62768f08a26f10bc0488428a26b077c109805b1b4944ce2898550a2630964897c2290bd618aa7efc58d0be23f7c1fa822c8e63172c39884c8a25b16347ef512b84361a6222cc64304b21162894d0ed0bda4112893c94b127e10fc49d4d0b8a6a342a567cb27168608cc5675125843a17ca789c4871e25448e0bb816699e70e746795121821204d27c0c6431f0107ae29581eaa23f099c132880ea23b34e4191511b801a004405b4d1f80ba347a88cc0af01523a7a88bc02d1a21445603f80529e6b12541cb4edf84e623ca653c33f2056329c7f14ded83223cd24abc2d912ad157e04b8ede84bf157c6f6825ea22716446d04f73843a36de6db8f72a223165c4ef510f9abe43ba886c07f221700a402750f39a720c9a74cc63b21e6361e6c3822c95fb19146c74af9a096053458a4af7895e33e24f9c58f13e5283600a819d0346079c74c4a0b89fa43b2504ca09141628340c18afc9417061c5054a0995f228240c28af69c3b)))) (q (q (ReplayFast.packedGroup 6 0xb468d481184d2099c4084fefa0863fbc064481784ce205a406c2691019205e1348816a4bb09941338866a31b099443448af8eba09bc3bb486984d21d723bec8af0c321cfc90f911f1e1a139c1688f3104ca099c2fa877d231a21a2437c26504ce21ba457c265115d496e1328269105d49662f49166a4af165c547524d8c1e17bc9268e1499f335047788cf89b2f47c41b380631b2e47d2183c72f005a0c1a3e0c2d705aa1f023f2c4410fc2372c3f252558c1e0c741e884510851494e2f9872f07ea0c02857d0b30b0e42ba55dcabb1be94946463848f1045493e856829291bb20c424788fc87cb17d42738dcb07ca1932466c8dd090a2332918cf312462356a926c31f0a6d3aae30b8435172e3aac56f524b937a12144d049b3932a12144d9524997563dda913c013063e489a17cc21f23ba0be470a5247886a138421b524593422ad442c52439bca4906300879aa47f1f7455a8772a19312243e24abb85e60b848ee8c2315753f668558cae9efb099c452481384ce09a44094f1b9fb2432478d4845908a17ca40cc26904ce2062415c26504d220aa3f5cf7d0fd547ce25091f2a47b1fac24487689c73115471c4e1b80b6386a91dce75111548de6a192369ed7116c76f8f6a99f312ac67c50418196410408e82aea077116c6c98d951cde484c17083669c730f642558e3893130b443294853a0764262424c853109212244c44853890a123442952398ed2123c3e351fd88a235d2574c61704b52a2e8568bce950709948fe49e595062a2c4f28ae88deb17f437a51f3816635ba4a8c95123e6257a40ac26704d2205242bc857156a266a416d239102a09ac416523984da09bc43651858026003c8c252379de210c291ac55d024a365c115522f894248ba919c0b3169608ac918c2f305c23852917c60f063a11441e891371add48b6463848b119d48ae850848b166f231c13988fc91b72cdc43a48c9a456230c24588c89197236c24288caa457121c24288be9c232454242890a99f333e41ec8e111e3548a633882af025a10ca2f2c2d90bc9489e1ed84289f5317c47d4522591be11144675223845208bc0578e14a443099c1328874825304b40948430a43f0994133885e9def3bdc426848b10853bde246848f12b1209677b848d091620923c9c793091a1d6a903c13f240d487631890ab0c321cfc6f186af16da4424426521b832225e2716ce2d0f2148662bc88a082330eac08c51af843e46ba90bc2d911f9234e0988cba8deb17fc30088d286ff1bd41bf51d58956475290ac2fd05d2005a909d1f11b05484641c848f1255423649f8839211a21f24a2c2e9043e4772438c26504ce21c243dc59918d521e643c89450afa21ea43cc5770b0621e242ac48d090a215285dc4912175344e1ef80d71a25431e04890c6a41f2f5c26c520d838606fc040910a82f737840bd51ff9f6602da842c043072539ce1ee8e729f77389c2798fba930f47fc4b0848b130d1f6684287d8a1cb4394813520b88aa35047378366a413166c0e2520189e248020bdc17b03ba06fa4e8c9d1077e26da903c4af09b94816222843b12b53f3e6f08fcea4072a1c3b94e738c2639ca900c4f323b924de49b84b898c713c469647e398c63eca3ebc7d708761f8a8ffc485090e254a8fec26710d93dee7bd87eaa047161481151fb87be120288fc269223d47e6133889ca3ef0f4421951f59d4a0ebc8f851f38916261270dc13b092e034c70d4cf987b233e28f8c3d3092647be85d809308fd3d4e02d8f52a3db185c47851eb87a617ca8f3c00d23cd47a60ec81cd1765479e11691e580523b728eec0b523b9478e25c812708fd2e4e5c98400a3c31fa421d87dca3bf1fa421f87f4a35b46b40334ef989563be28eec0ad002d476e2568eb292a3121c24289509e130f7c7b942818502019a497c26d1569157e2af8f0890970f6c7bb4837812602da41ac837125e20d2419c8331096248a8ecc2d11e61475e02283028ca3047c328814aa3ab12648ea515b889e456a8eac44f09ad474e2488d54925f20dc244892ea3a309bc71245038a0644aa8e7c48f201d473624d84e0a397099c71251c982d61aa28e3c3650ad53dae0598f6b1d55471602584a301fd470e7b58400a383192c6184cab8c9232aa7c2c26910713b7e0a28f848b6b16d42db8066915346fc76f88a8a37f09cc45e51a5a34a35328decddb034546ee69c8c4c8d3b1a746d151b9876644728dbc489195d2f661e88f7697af017c03181489557040c015821686e30dc4554caab06da0dac5544aab97ae0dd45554371955a2f9c1b88bd8a31712848c54fd39fa632328dac129086546ce0df81c32363020410a41239a86048a7b5c0b31ed5433e8678252a2cf17b42f891669c5f01847174f6b8be23daa8d7d11b045946b60a384e0a35702040294f5d806e3d728d4c16b1b4607dc34e47198e3a1c628d3c2d90f5d322e10d8c8aa34b311429b4833891a122c4194837891a121441b40a1814211f2717c0631c5d3c0e273912a9d230e7c1e147138b3a36822efc48b05b22eb42ee85df0e263a42763cf031d8d468e1a98f869f8f13d47e34fa189461bba354c6a91cbd1c562ce8fa08d531aa438a51a184ce1cca8cfc5fd195d4676705912ca33714d42f942cd892614d4166519982621ed28cbc2d911d946562c78c6a82a716540a9519385ca) (q (ReplayFast.packedGroup 6 0x146e12c86430a363e0415691010106052c08d8ea48a372ea412c92350a363a924ecc5ef059d1e5e8ee822a861f3e444ec880b0f7e2ea440487dd061e14ec3f483cd1c321e5c3c98df89c330f3430390890ff90c3e40487dd04b22ea42a88f0d1a02386418787e89c3317e43ad87911c321dd2187c3cd0bf2181c10d880109d6168c187509583f24722844c5f90aee139c16b821b211127664ec825910151ca61e085cd0e521abc62d87fb10f61f324ecd0951296276484a84631d8a2fa41e089c093b3276484ac4630c8644ba727cc350489294e727832f14a52e9e0328ca48a3704b45d38d02861f0c3c28d501595d60912579caf301be2ab27c9c33d16193d7e0f085bc9c330ef41698e1892530dc44944f158aae3c3e72283fb0fc13c367228eeba4be08ba75bc2590c8618ac30485e90932366c6cfd1330c79358e1599135055d324624c846107a235bc3058f1f069644da23fc831091a242a136c3d304da0afc23f49579e523f42480d16f0e2a076c7ff46cd9aae3d7c15b83a50d991fae47c82d9120110ee2ff843a8d530f344ab450782d607dc35444c78c361bc4861443b8876358c3f543ed8e1a1abc28385e107d907361df858121fa367c75b85cd098e07340868c909cef10ec76346b78b3a08b473b85ef0d6d39de1168e8b0bde39da6a0cefb1a8212ac91b4e9585aa465a747c2030c951fae3f58b6c99bb09cc3a04cad995a35ec17e8fb4929b253c21f894c94af01740d24a3994ae29742ad8a38925f01dc01947ef9c8a08a417182f51c291fae63482d1014a337487747e19d3243341168cad05fa385234cc599045a396c1738e148af7166472d4441a1e208b42f7821f1c1e43ba18cc2f9045509b61e98fd51d490026402879b001218043d6861b0e921b143c690ad12fd002630080090b361eb4105c20b0c35002600483190f5a1dcc13685790ff909b6300861b0e7e24bc3ee4009801210d430b826d1d2a09b4300861b0e7e1c34220915b05a2388c3fe44418c0200242bd86990fc211043db4699886a3c322bdc7fd0d3209b630b826d219a0ba417e8e8e84db0c643008009086a1eb43f583d10af63c541368f0f1be615e477587ee9e1f120c787923c9e2b1d9c224875e8af7180430d873f0bea34642bd877304da32bc84a90c88fd710d43f58f0d9b960b446c94e95a2fe43344a28f828d33180430b869904323e0a3c1c2f1219915ee2bc857a8633002421a86170f063a543ee8f9311e20c647c14e95a3c2002218cc0af06311e0e25080b323851a6630d873f0bea139c6e5869905a21e0a615c4911d29002640280090f3515f62be8c2a9dc33b841014e759c2a08a2700c4ed1b891e864a28228801300243d087ac9be30b9c9114009801220225d6c31f167311ac2144ab58bd611ac7d44925a2de3b2438a486b96960ba49114293a1660a4a3d0c6010c321d24362804e8f070f2c6fa404f83fe2492004c6010c321d24362861704b600243c1804f0f4221ac136878d03ee493a435c6010c321cfc3588e750c2e013c40e47a18c2e096c0048783009e1804418886b223e1ddc3d0857d202921ae30b825b00121e0c027886b115f164c547486b8c0220c445787770afa3802027c8f11c8a08a44a2804e8f4b0ba470a47838012185c89d457b8af61f1a027c8f1235e479468d40098012013c3d286010c321cfc35887828f4b1e94027479f830a2e8a3bec9f11fe23efa15cc61704b6391a027c91700130ae4004804f0c0237c488f861d0e921b1439e86ab0c0209cc808818105250ae602780090af2180430c873f0e1a1c7472f8e2305a2447c3be912b05721e7c5d68d3706a6355c55a8b388f3f180430c873f0e1a388c1688e5f0af2447c3be912b0572191438e85f5212a45e48f880b506a63e2c2d0879f0b2a054c78a85da8efb05ac40742b982d621aa105c73f0e921ac43628ef4809f002430b825b11e208a410f82211dba00a400b820b1e52013a105c59700ba082c0c9d111037d002630b860103263e0c9038f0d0432096c1688b4b0efa10243008f0d0c3a1cfc2fa84e70d320ae439e857900120f941328df2801318047868df1004e139c004477d8c02187439f873d0d6215e43be8df307ca48ea903c1930f4b18743a486c50e7e1ac42cb8ef48327180430b825b0c321e9439f870d0e3a397c7238193175b05ac4338ec710c9064e71182d103251e9630b825b0c02391c2cb84e70af2186439f870d0e3a388c16884df134e1e943cf8bad0f411afe35f8260a25712247f047e38fc602da6f6c867120e37b448150db8bd63ea259cc19110cd064e2ca8b3906a6236c6ab408f84ce2192004c61d0e7e1ac430085f504c22b9c0c9912b011e0022700ce010f490c662f58fa90632385273dcd1f1aa11e9e6b692011cf51e0e73a87828d7f037435f40eb8f4e03aa866ce13221e43bc2f790ea85f317c417c4c638922481a566c4ed18c5177e22285de80fb01f456646558bfa195268bc07b1a2d04de03d813699e701cc6794ddf9bbe3cc2794c4951e51278600989e0932717d44c94ca9848e32a27b8c3d51ee1430e2fb873292af16144ab5075876a436a7d2c53921850d8e1ec836280f301e4866400583aa00127c7c49520e91f5e3eb87fe9a2f0e7468b4137821a04da776c5911f49137e38a8f8f09bd1e9e3d485790ed31da477687a6a4bf) (ReplayFast.packedGroup 6 0x16ac71e41b98c422b7c23381ed0aae155487c858d225a2d0477581b9054e0a8c31e8383045a17ac29586b714da48221c1c7630e46149c1c1856a837307b431085570aaa2d04896858d15be119c0dc8d890e520714518822d0bd614ae7e3852b165528c60f686210aae44b40dc872921f2155456f84670ec622de2978b2a8e5307b43108557225a362477585551682163487c8adf08ce46bc5d481f1196234c41c18723045a17ac29b8fd7038611bc45b8a87170106e60f686210aae155456f8467185e14ac595862108ce07b42ab912d21f2155461785270ec62b7c68691af0b1a35e40ce86b71dd607c469881b90e52136423689f5950e2e043af472983da18842ab912d1dd6163468681b9185e0a940f8846721f21554293876315be2ea48d78d79033a1adc2958b410a021ca485589f512921ebc2c08e4e93eb28c42d88b810306201e4fa8a1701c627ba394c8070f9a16043944b818ede1dc43b083bd1b8118868d78ba903da09643218ee7045208bc775862108c617c42f78d1b225a003c2a88be109aa051c09f91130b6a09145c08c45055a3fdc2b942458c863bbc1228cb105592f8677384630c862ea47c086a903be318c1464a5b97c239a452d4c5b96ea0cdc5bc4bdb80be3d125a0cc450a5230ba45bc7bd0f761de43af87b1116e160c137848d195d1aa612c864305650c3e56f8b2a83db07b48d78ba9061e1aa47738adf16820a8c5958b6f82fa05e42988539231e1efc2d787b896831aa47738adf1dd62a265ed87be8d5307b45d4830f08ce096429f8545177608bc2ca85d7014a3db45448b4110661aa25a0ceeb14010e266588db9056107b6721825908ce2b7c8d78ba9061e07b429c817d07122cae5958e4b145206145a04b2b96de3c645954763805a47fa1c4ce4304b2119c56f830f03da2ea48d7853902fa164c14c83891f1a1d8c116822101921efc3cd8a310b62060c8c147639c86096418781ed1752164c29c83890a2200b462d45b194522d7c19b8b588713119c28a8f1314d21efa0f6ce4304b2119c56f8cd7235e2ea418786470aa61efc6d982b11b721d8c17f8fe90b2a18f471e83890b6202140f64763861e191c158825908ce2b7c5d48a69188a14a42968e3d0c7616545d3832322ce4474009800f20a6089c02a87629b670c3c32385d71b6631ac17f4fe9844e00b48c283049b67390c12c829908ce2b7c8d78ba919621efc66b81a3051e2e2c6d9822d044203243cd8b55230536ce2a9846715be2e2c28b90431b662d5672b8183067a2d527c9c02d0609390e5d4830f0c8e0acc1578229045e3bac2eb85d320da17ac2f780a51a36390c31e800f1f263b9c2a98537174e0c8a7c9c48308ce118c29f8a89093628043544cd7a35e0c3c8148cd71d95395681489d7183608a26ffc3231caa314a3dcc2ff14d11aa63dc87b70f661ec435487ae98b718548ff4bbb88ce118c26a830883db07b4033812524052e765dd8bc2971728d45c2833d17152e267c98b1295132e9c1944a399512061451c4a89971e2a245d7492782de249a518ca3517120cdc5c541cf839e075c0ea8b9c93d727ac51848798a5a29a2187c30f10091d96009800f016d064e877859b03263552187c30f0c2e2b7c6ff82552156186437890590eca340432491af0bea21e444f81a318b60b44289863d090648743994c5b913e185c85584671cb618ec44382a3222a3bdc30b8adf08ce2a748848758910f192427048798b36474a3b2c30f0c2e2b7c6ff861f0e7e1abc3788255215621e416890590aaa3fa42fa8887113e20ec62d8b6d22121d92443d0590c2e187c39f86af05a20bec34c80a5211a18bc1f78886a11b187c39f82d10bea4234319923ea11b1cfc35786f107de316a422c0a5044e211262dc8110e6521e6187861720b215ec72d85750aaa37fc7f482550c2e2b7c30f873f0d5e20ec92188791022378c62d87ce9fd313b47f490ee83273f6c0158389158e423c69a805d03253fa62cd8fe91a6248240df8d89235e06940308065097202827f4c59b235e3f6c0158389158e362462c805b1ea603648fd4763950e3fa43af876305a61d8243cc61715be187c39f85f510f13f56296911c9c9f20d47c24db3947a28d44ff8db314c921e643c908c9bff0c3c82c86170aaa13b42338adf1e1a34bc114822f1a3617c4110800f005a396c2bd863b1bfe44347ea8d729bff18dc2ba82290bd617c46ff8f6d20ee26026ffca2303e20abc0ef8dff0646393c53485a1116e370c3dd518f80ba01840a54f859f0a3792515c32314d1289e2948a689447020c0a5806104251ca63de88070fce1f6c39487f2944314b469c80169433288c51589e31432289c510851900492e1e5118a27065e28825c0d077174e3b424f6c29f1ac527ae4f5833d066e2e024f5d18f170d27a64f489ed065e27aa89aca3d14fe156c53c5111948a0cbc52350c980e604e2535ca3b14e6156c5354ae3867a0ccc57150c3805a08ba328c6510559399e6cd85ed0bd2399c53450898536138275bc30f0a36202a733c4991af6089c806911d1cab0ecc6b94be78932294e2898d54940339545298a0114b10c661fd82e5063110f63f9843d0fcd2e565f68be70ab62e5252ace6714b20cd452a4e678672399a6fcc0651bfd146e6fc851a9287250c4a44e19975236926ffc05f18a637fa6fcc45d1d6d))) (q (ReplayFast.packedGroup 6 0x15142f58f65045602cc17f4347804a0d1c8c580250406055c3238d1d05fd0d1e0ab80250942128c10182fe82af0d1c0ab8025080609645a58463028a359c5d48ed9025a2e9c7bc4403804a3cc423343478c8e055c0128f311dce2b7c101863d0bae06e63df8a690f42154a0cec5450405055e24b802480ab0e248c78178804b00943df40378c420152012c1b91c260094323819d04b2055c1a38435087a12648bf80b5044e0fd47328647087a12646c78df70aa60b448498ea11c1617ec3f2878b0ff61dc43e6816b091e00dc4f183410dcd0d1e0ab82d10372067412a80250c8e09641a3846907ee2f9c732880b2156186439f870d0f1a100670287fc868f055c01281b9068e191c849800d002a33647da83fd1bed0d1e0ab81b91c2648540dc819d068e00940ab8e1304b2154c2018b931ac2100400b85d7044e22dc3974403892606e21f9c5ab1f8d055e012819d04b206e420180150c42154c27c8157086a10f424c8d9b0bd22a3c1f88a8682af00942018015037206740068fb507e6096410f86210aa613e40ab900d0bae14bc296827c87e7009420183f30c43164c78243f38806003401281b9033a00547da821f04b2154c31083f31ac2175c53487a18a622caa310c55309f221e42f94403833a09640dc802500aa154c1a38e130c4211a420180b5044e28845344621833a09640dc802500aa154c1a38e13093235ec05a82271d3e2a3c2a985d7144217cc297827d93d6188408ccb87030228c202ac5930a2a17bc278827c804b009408c821f002a00340ce82590372155c2aa85130a223ed41fa83fd07f61ca421e80550be500960128d9303711e5e0b38a490a6d009608c821f033a09642ab84f30aaa06e48068fa5004a17ec3d38435129617d430c86f110fa48444a490fb107100960dc819d023200540068fb5004a0fec1fe83f504b2155c2aa85130e5210f4287472984b2294c2ab450f843e00440068ea100ab34c445b4025833a09642aa802500aa0fc62988a6880ab067412c81b9004a046400a85570aaa3e9453483231cce019402f8213087a2caa012c19d04b2155c89681b90f4e046400685551f4a015472d85170a1e140400a8fb5043e0fc480685210a5e14b40b38ffd13d60094310cb290e52061419b8bb8804b27ac4f48a1903022ef45228025148d0d863dd87af077e1ed208cc1b9033a0d8408c43a993ce060c4f2436184b2155c17e82e91e850d1e2f883d504fb47741164157833a09640dc846907f2355208cc1b9033a09642ab8e5b0f4e143c2ba863b195a02d41138c2307fe17cc21a85fb0232252c9088f848233067412c85550372155c72d863b195a089c28780b5184617cc29785fb07fe11a421a8e131442477416785210f4e3e9402a86370a2e44b428082550192188430c87450db627ac4fd815704fa0a6c26881190e5227a43e282331c5904660a3829b019227ec1b081c7075227a452f8a71068e29cc4fe807102310ea61d48233030a060c7168a98875306145d8427d819227ec4f584bb051e0ac426e8085025a0ebc0338dbb038e1e340d681cf8e520ea40848b1c82af27ec4f584bb051e0a8c14c8f2309ba073c23a81110f2e1e8450c815704fa1f16530832f14c51e86199833d17fa2ac457a8b2304663a6a3cbc9eb039e0ea452f8a0504ba28ea1d4cb1d00e64324345866d03060ea2394c333165115ce31d84dc8ac7295452d451b8e521fc41de87c4833b146c0dc8ba9045208bc2f885eb0bde06743238d8f15ba0fe41fe8ee7225a154c2c585ab2349067628d822f037206742ab87a1225906760dc822f016a08a410f85ef0bd617c45d486431dce2b7422e83fb07f244b48898da10aa21e5c2b18c450a5215cc0ce905b231e3e022b1c5ef0be20b3c2b18eee95c7078c0f5902691730efc45c47139fbe36d228dcba9045e06e4389822915c625141fd8ee70a3612646aa80b5043e1e5c172859f057a17bc2f585f10c922b744e1c5cf13850d863248c6306c2019a571cbbb15c6287a5ddc1b90a3612646aa85d70e26146c5d486491ac606e411485f11b3613441178b979a7e3a92571c51b045217c42f58ba90c922b76836907705592a2662d8a2c950f19246fb85cf0aa614dc6ff84e093f72b7457189fa93fb29142e38a728a3706e45d4822f0a3627f41fe8d610c8e175c536c651056527f628d89fd037208bc3238ba908d20fe46d085d714671944354451b837208a4117851b07f62514519451b8a3627f6773843d151127ee4fe89fa887b10f48934a31948e2ef41978a448e2706e472a87130c9212647268a3308ba3c52389c1b91caa1c4c2cd8a3114673b9c2ab4a319caa146e234851b03711c4e114821f0bd617c47ed8713037e306c7ff918f05551c4e114822f016a17bc72a8207211e43a46b687130aad1e5e70a87968e530eec1e087ca887b2e5c21e46219d6e2012293d12d1fe234320f6c1ed14660cfc5c141ed86820cec51741b983da06e45d485270c4228c412c846715be1ca40f58b2a94632ea43238229055a17bc51846218a4e46bc0f681b90b1608242e98bbb1dce1882293d1af175206e432381ed0712149c12c846715be2cac0f681b9235e149c12c82090ba618867fb86208a4f191c2c58e51056608a42e98ff70a4d28c608f8ce105191ca62c58e3c8c432b0481385528a4f17bc2b643838b16) (q (ReplayFast.packedGroup 6 0x32423584911bed0326029808904b204641528227006e1c8c12a82a3235e0e2414c829b0aaa396c7d284ed04fa18ec27089130192078483a811594d21882064c60f0a6e108c3108b8b0192146c08a879a853714e42eb83470a2900de700803680a70464152825904aa02242a985570c1e082410285d70ba6083414d822d0be238ec9268c6b00a600bc4ef82fe8707300c19e8bf88537046412c85570bae35842a9808904aa0a6c1fc849108d50b9629190b08537089c1ec827d8c1e315c89b425d940e28f412e8a64835b249c45a41a989da055a0c9c79b02de20020abcb491096005a0aac33d066e2eda0a3c4f51b8904660aa81191a0204640aa825904aa02240ab844f235e06a42aa860f09da09f411685f104420b940c981a3035a0a6c0a3813f19fe33dc294853106420fda0d6c27d0112055408c815704b206a42aa822d0be20884172844f235e183c2768193034610d4324825505620e24350855d0706105c2008e0b0f7e1e340d683a90ede07e45c044018ae614521c1c60f202a10ca172c58d23a509f608c825902aa055c0d4855509da0224307822707b217ca0d4c6490112164c0d4822d0be217ac2f782211bee145471e84cd09aa42fc15886a1086506a62c9844f0c921c8c28a85ed0bce13c46fb8e3d099a135459d82b1198e10ca0abc11902aa192412c82550112055c2aa860f035209f41168fa90a62096459587bf1f32202a13ec15501120954324811902ae06a4391912d1a81073e54e87788353022424c872922b5055e29c8593068e14544578723045a17ac1728fa8823309642ab81550b5e055c8d781550352046411685f10bd617bc110864904b2095404485530706073c14d8147027e33fc26a8cf71cca14a429883210801073e12c85530c92095404482b107121a840e7863b1386105c26e41cf9aaa38f42668529086504660d481550112046426884d51a7e366208cc1550352096412a808902ae46bc3df82ff0c9212ec14782b10712331c13e85db0c76137420b84b313d627ec14681c7039e046213ec7bf0aa60bfc294827c8353055c8d781550c92095404481a90c76165c2c585cf1ae62b2427084b10536051c5b7840183460fde0f78066835305540ab82ff04b2154c32481a882af055432491d50111055612c808902aa055c3d3846b235e0bec323887a85f715ec17382fb1c2a005c1168091159a2d242aa43478bda17bc2f384f1159a08b47e99136868b1654172d0bf0bb5055e12c834502ad09b6009830482af096412a815708d60b920d4c7bf144e176a0abc15504b2424c2ab415584b20554116822102ae11ac1a181a9054e40c42ab917907ee363c13641a984b205540ab846b068606a41a2c6470aad0d0e74c8cac8353055411682b10aba095410f805504b2055c23584350bde17ac04487bf03520b441fb863d0aae270c1a38e65061600ac2008343068a0ea43b083bb0ecd100636d87450802309440544018db21c342008892868f08b410f82211fe21a120d4c15504b2055c8bc846a82af0554116821f04b209540ab8913068e0a9c0d443478112095412c8155045a055c48983470bd63ea415886470f4215521a3c5eb0be241bc59541579b0605560ab815486330ffc31d851482af089c12c80890c6e191c0ab87231cb5055e1e88e13016a3ddc2aa415584b2055c23580b51c2602241e8822702a9055e12c825502ae0b9648991af035301545954157816a384c04483d1044e09640aacf77006f15542a98df707fa00da088cba905190226012811104b202240aa81a908c6055c172430f825a38ba172c2591ace328c0ef84a30dde2ea49118015193a1c546658c61042506a618c8b4a82ab044412c822f17520094057811102aa09646b38ca3028a361410b8ccb1bdd0556012811104b2022472384628223009404484670166128465682e481133b9c04440c995ca2b844ff40a7a3160bfa044c347004a02240538df105c9029e044802502ae155c8c58edf087a029c28d8be881130d1c168802502ae155c2aa918b0a262b7c04484a305f60b9c69886991c2a029405480c9165614bc75083cb0f7a262c3d840c9804a0d1c0ab85570a26462c56f80890946462469882e705f61a64740815504aa410c74282a70aaa143c0d48d8901e2044418781e30a6207ac2d8843b16b6032221dca4d17860cdc5df430fa3160c3a0d4c4a3156e11dc07f40c981922bb40c38a3d226a293c0d4866e8193061c53d4089868e055c2ab8513004a462c3d18089014f0f5c56f86210f7a1ec421d87b28113009412a81570aae462c1a38c590192144c56f87a30aaa036c37382a500da02bc11388b71a6901b6147851b14f62b945af8ac5003a022405386790d1e01b40c38b2505462f0a373c02502ae155c1a384038a2639221a3c157068e18dc72d4347804a0b9474282e502ae00942e48edf125a100c1a38e4d0c410d1e0ab83468c431ebc3dd87bd0f6a3cb43bc440382ae155401285c91dbe24b453485311716146c7358a7a868f18ec72d42e58aae055e0ab834705ca15140ab8025068e0b942018f6505fd100e12c8e4685cb0094233846901662424101802b05ca0c0c15e840285cb02cc1728fb48807080c059890900560c0c1618c77028a191c66c83891ab617ac4e18a8e868f055c0128403068d16ae25084a305fd100e32382590c56) (ReplayFast.packedGroup 6 0x22d440f825d0b0209a46c5425d917622e445a40398a36441c5568af3007107865118d62835b36947c04055806e0454044864318fa04448d7805503c2287c01b80890c8631f477585511c8a37e4117912d235e068c02a81ed0c8631f468d800f0aa244b41b38029140224a45ca8e09155206b20f0c2290bde17c43218c7d235e182c1228a33045e190c63e8d1b005208a411085f10c1607840f681651e36401c2c881c3096e3f5c42941ed8c8634840418d62839f20fc40c8de4822b04540888554822b02243078115006e08a42f88119039e11ac4898fc8839f04442aa8037045e045408880370aae08a410f8089039e0c7c8ee41cf845217bc05680890c1e41b41e884290a6e0fec78781e1225a3c9c2df4115806e08bc08885550112183c08a8111006e11ac489855709da3ecc61a84290a622602094c33316ad045601b822f022a087c0568111006e02248ee85550bde17ac1e8831f08520fec2ab8e5b225a3db480a855d1d49045601b8228822300dc6978111006e0224305853f0c8e31f408a82290be208840b28129001e380a0b2cba718a63e02094c2050412191c63283250371045608886a9231e00dc32382ad023e0a32088c115041a191c01b812900c637ec08a812900c608140884129822a00dc1048205041a019c33881650c8e022409482af08d6373c0e7412982520454102820d0412019c044812d024a42641ec82c503da314482d4129822a059401b808902520824102820d00ce19c432382af08d6373c218412981120814106806708d604a20b2c115040a191c01b816500c6314c08882ae82cb00dc0b2822e842f430c5d541ed9de22b046c641b98ce248a46e7843282cb045401b8209040a083403386710112191c0b282af1b9e06e40e7d0390451059608a8205041a059403341b987f2175c6b041a98f2205bc3e44165824a04b4752415783da2e2a08acba90c8e00dc53640c99a0a1ce2029c05301920cfc1a08bb88193292c19d8a4480a72e745264037806e096402984a3230e0324680855681e7089c88b40c98192014c044825504b200dc25191871d0a0a9c2bd82f7122611ac152829d0b3210242aa80f3070e1e842aa8517022a2cac0f181eb02ae061c5ae8b5f16b22cb457d8b4d02161c820abcbb316122f045e18bc5177e042c8f48720822b29345328a1714ee29e453d81cb073a0aec33b831481e7128c55b80ff08ea350c3d084308193014c01b84a3230e09642ab4053806e022413e80370192377c12c846b0112096401b80c9022a080c02980f30546095411685eb1f522eac0158e3e81e702a405980af044e0c04425855480a7022412c80370192080c12a90c100a63b7c75987a3082610642c682fb00db02a405782271abe17ca029c08904aa096401b81150546032410180531e62244c23580db1b0e18ec07e8d4300da1882029cf3108d602a40578227221e357c89685551cb63ff402981a90c76085c0b380ff0a62350c2398430819304541518037019216ac17f8d3101662aaa064c259011200dc08a80f30aae032475940f3822a095412c8089006e075423589130aae0814104829902ae08b43df85f10bd638ec8308b8b0aa6175c2e98d31249a00bc0798b5504b9055e1138089006e075412c846b022a082410280af0152154c2eb85d322323ddc0ab87bf14d21b2429881651c81045601b8255011206e408a81cf0f46163417d808918e212740a280af044e34d444384191d65073e0448259006e06e46ef846b04aa045448981cf045a17ac7d48bab005638fc1538402839f377c76b8c59015e089c6af855f02fa2caa08ac1b9006e09540448115039e1e8c2c682fb845a17ac67c41cf837200dc7988259122611ac08a82fb04aa022411685550bd61e847d44115806e06e417d8f3104b2095404480a9015e089c6af910f225a14542aa81a91eee045476f84131d6504562aa846b1226045409d814119fe03d43d085550c1e29a4218879703c6073a08ac91308d618dc2aa82b1190e059c298811485f7096410141b984b2155c01b81b90b560bfc04480a7089e02cc12c82550c8e39946c78f39045a350c2f583470f7e0bec17f4347882e3bc46ae42fb85a247dc25282fb068d0e2639f870d1c090d1e44a87cd0fe61e2c3fd848704ce312217dc3470e7e1c343fe8e231c0a0bea1a3cc250fe90bee4488703110106e601b81b904b202240ea846b04fb19240a2849d095613720eac3d10e6906e612c8089006e31cc76f8913037104660ee8e3a819312cc2588c6480a7183c2f98523085100de08c825904aa02240298037045a0d0c10f81d51a0211ac06482fa83ab0964044811900a600dc1a1822d054a0754235827d0a261244698427d844217bc28a863b2291075608c82a504aa0a8c01b822d043e0e242f785eb00a60d0c14c81f104b202247d480c90aaa14a4926827d0a2600ac69881d50e9e11bc248891313e907562f58fa9043e17bc0f88ff70ada3bc40ea84d908da27d4577829b875227720eac91303aa188428d8e5683ab201c5328a7b13de28f45148a35226a075454b86a284fb43bc8d5802e819317ac7d482210a720a6c15e8cf51e56018c0629038806f014c08c82a510f6022412c8119054a014c113803705461c8c064846b04fa155472d860f09da18ec2f9841309b909f608c808904b20a940298227006e))))) (q (q (q (ReplayFast.packedGroup 6 0x19de0b581aa8ce335a438c8f5a8cdf1c0435c8f5a8ca7096c7864651a0d605f22e9ce590ba61c2a310c18f15cd181e2c289548c0709cc7fc45e58bca235430188e28bcb181430389aa889f0bf489641679c2602d422789df0b3e045429a81668a1705ac2858da312e1175e3928b2a8ba71aac8a0451d83f2370a275c495230d073e44f883b086e1bd430c87450e2e37940e78815102e168c275851d02de45c40fc87748acb15943fd45bf8b7e1e242c0877a8b7f16242c187ca8b67384c92a4155977a055488845b1845a163c2f885eb0bde0d7c0f345738b3217bc7668e14859f0b3c00b42cb9b2e0b2c8f845658f32086c2b2450b8a16371c27289ce8acb1e643e687ff0fce1f6c30284e5079a179228dc199053d059e2b2816686c3146c1b0455f85d24772293c4ef0b1a488c11482bf058217ac0f3443b805202da026c04d010210ea289c5fd10010ea604b849107510b3e1ef82ce8a1f2a3485b44dd8a6a471c00b4115822a477226ad01d13a913362ee81aa88df11bc39f8483223e4914259cf490e3d12c642a915488df268c246885a88db37b4482443d85f63cfc445426184c210f460f4457869e3172227c3d3092602cc8f7443d831e033c894443b8b8645b2215ca13163a0cf48c04429843622ca209c7cf0fba177c3fa44038c361cfc6578e250afe2292200caf700cd0fde41490a1213e194c47543db87f60eaa06bcb21164a0cf450b40a381ae028a1ebc7b1234e1eda1d5c7651f250ea68348f3b23dd0dc6564814909c10cc605a820c82330dc41988118870711d4829437197ea297c19c8bf885fb0bf43d24331867e0cc4530434784ca1eaa1a2c0651dd10cce17d84851e7a492a18bc5f113b103de27d8a0d01ed0c5648a827311bd0c3e0e180fb0c79023e132808e85f7268c76989a0859f0d9416742b394ce2fec19e8c0485470b1418b8f44853f42440df4299895610aa13ecdf311c1097631c862a848b18ec26b420d98462aea102cc011736156c60341eda29e16042c287f883cb300c532833717fd07862f785f1128a0c620dcd1990f3906b61c18a64822338545068110835717dc623419d9712283a0b2c58b1e9615aa08cca6506662ffa08ac36523e104462f780f71c2903e61b290ba81ef0d7469140c9926611ea05fc0bf0b0616042bf887e817f02fc44b858912d102fe2c28587110502263a287371f12206a02ac81d114a31bc44c4037885a0d3421940198b261452002cba9000a006401b8d670c920c3c6518e191acd006600280370112006406480bf10d643c42cd8e45186a08bc1149223057a17ac59c8da101ee0152064c6471cca082472889d701f22a9409d81e5051902fe00280890aae31d400c864315260bfc01b860b24460054009800f07b6154474f831f048a3ec41d880bf027605046e89007055902fe30586a91f0202fc1038c43236900660028019033a00dc1178005006e0064911800f0232190c74280c9056605040288015055a317c044853b186a182c816801301ee149c6d08513174e1d540888a011de20452088c943035621f2064c037045e006408c8f27000a00dc91180151fee190c74280891bce10d429d8c350c1640b4007801310d6149c7af81ad025e04ec0648c9f053e03b46d4851302223bc40b28e09165e060c5014111913e07c421984a514020f5c4a18111127d06b601b86431ac5046600280370032488c0448c3510d61554009860f1759006600c8119006e191c15682b3000a04ec14681e9143d045608a816586e225e208cc0370452006400280370112155c2a886430d520ab40a0907b174e3744926800f244500e64c282d312bd00660028037011208bc11492230be217ac00c8205041a00e416288e68073191c01c8ba70bae36a200cc037000a08a42f585f1045e02bc05492231c8e022400c81190aa207b4926413f85aa0b5c4a741118e62252202acf810e9a10cc09680be803317ac2f88b39063e1532002cba9000a192401b8019055a41ec50f4019800a1924044801900aa04fc63284b1006e032422b82290be217ac81c8cf709aa0c846fb855280ab022401b80050c9201541574019803200dc11780050c9204447268f0d07fa4332088c005006e022422b8556803300dc0028649011200641568055a46a3bea00cc037000a19244f68037045e00143248089055e34fc77d4005806e34bc00c800500aa190c2ca8c6a817f06b43544055800a006401b80550c863cba02ac64303c219446b140199752001401b801900aa191c2ca8111068a0acc156811f02ca36340dc80bf0bb506e603f838e82cb001402a8647006e044415685950566047c14685b30bb5045651c8e08822300dc1178055006e082400c80051e2e165411482171e69015600c8005006e08a410b857b0aad00e610282090c8e06e46324019806e00640448ab504510066002849f230e1e9c2ab40059752044408a80550112190c01b8de7082e107c63e822f1a36003c59d8165064a145c29d85311466022401b822f0c8631f468d80291dd620ec20481f100320a7c002893104ba2b3c0188039030627da01cca9f1fe62dca018cad9179a08cc5bc40058a362fb45f58ad914b22f345bc83ab0062001200cc089006e05943218c7d045e346c0f09007020a069c01480191bce0a3c7c0812500720d848838ad914b22bcc82f425d9176) (q (ReplayFast.packedGroup 6 0x9f20a9d11f1dee227c7f0408989de16342a3834f04222cac6f08fcf02e64392026c1151f2a185c044820d0af6166489681810bce17b48de80551752447c08a8237009a0534235904b15f2187c5668b050e92090446d86c50e3101360a98645093601340059148841b022489680551752045413e40898112045402a8ba9043a083411691af0e46068c16582379f2a447c30b8467135a16bc0a6904b046e236c58242cb8a22389a13ed11f1dee3c847f04237829a412c57d8a17030e330a106c6170aa9022602a8ba9022a185c7ca88f10aaa163427786e72236184c7e7808908ce2caa0e7c05503572ea48f64167a096282208ac055043a045430884ed23d5045602a8ba9022a1e9c0b38f21223e17d40d5915b20963c1c65786350e4217f435e8cbb123106ae02a821d1752045411680b5015a1e9c30b81671e42447c4d68d5f0a2a060431b8caf20763c1a0c0c5150b26155208ac05505e20ba40b387a71752087408a85111c5104566cb83d31e423aac08a911f1fc1059e02a821d0e26185c02a87a709de44b42c682f101b2155208ac773091e1f3a06ccba9043a34bc1168a8f07fa494c0a6904b0c7a090c2ec8a08817f17a423c8419084a0d42045c8cf134619bc4d040558c2e00943d38055000a14f42a382ed1e6e44b4680861b0e7e17d40b28f1d0c6a215c92287930cde212202ac617004a1e9c004912d05a20bb402a808b1166208c43188cf117a111c30f87490d8a32ec0988d8111bd022e30b80250f4e002489682ed05a2015407b857309de1564300861b0e7e1d1439e87490d5e1c5c35586c5017e0364045844710fa23cc8df897e81b320a406c408b8f4e02fc204848d07ce0fbc1e585e10bc6022c2f9860f0d2a171408a823502de24644bf889c822b42d4454816f1eb2147c11b81d9061a169434040bfa14202fa02ad0ab0c361cfc3a486b10d5e1b1430b83f70fa202fc06c848d00a9036640e897f106102fe445897f1215009601280bf01b20594287811502ce3bdc783864923a9059e65785dd0c0206ac0b58862822b143c409923904f9036628780d91e0e48e446e92511dee180430d87490d8a1cf4355873f0e1a447c8ad82d10a1a493c0c0901081b3447c2878caf0bba180446388b3104623847ae8862817f02fc06c800502ca3bdc29e8f37022a32ba0b2c26704d2207208ac5470b7d03660048ae30b1a44b4277919d050a096c08a8c590e461d3450f8829191e3fec63380d9150904562a38564817f00941e880bf000a384c6bb82f108a202d46af8318817f0024571828504b642b43a640899fee45aa012c025101501561f790e1121e1afc46b402582ce04540128089000a02fc8f08ef72156150402a40bf800a150405f40898a1e1ff477b90ab0bea47846578089102220543888ec71b462212012c165004a059c08a80050be2087c55d90ab0a8208320b2c02502ce045400285f1043e2aec287816521563c1c65741659026205477e816b0f1904560b38025043e17bc2f58009022a0b2c2c5816511e21bdc1f98541188904560048025043e04544784167804a088410f85f102ce001429e8e0f0a8e44b418381cf1dee227c85d83531fb2206435088150ce2205a183c5ef0442087c0028e0f0a2a18ec31b85470be2101419882271ac644045cb41678442087c142800904b644b42278e0f08ce2b7c545402590160c1c0128013045a3e0c26d80a50706191c0b384831076363c1d44167a156143c25781668a5f266c39a899487070c1c1168f830706136e002853d09b600142a386a289b744b437387230a7a1852183ce13004b202c01283071f06001429e8541070512be40886a11bd2378a1c1c0bf21563bdc8f080548597447c05f90ab1dee059e8f08de480ab01546574025901600941838f830a820012012c307045a0b2c01285fb1f060834002849307a619240b390310706136a106c0bf1e0e477c7ec805580aa18620b3d1f51d4a001424980b50c92083422d84af02ce05d48d640258a7214f4297802504b615961088a1e80ab1cfc319826700a9142e29e800488cb27340b588a6860f185411680a50596189418391af0eca13fc2f983cb08ca21042b287fb0bca22544c987d70efe1e542728c8b0a15119677b89932156478430c873f0d5e0fa44ca89a11e06233a183c22d0c2a0b2c31283070e9e1d948d7817d000a153c2c5917b08ca10dc5958ff70ade0d423a7c22d0c2a0b2c31286f7850a446c12d817d0dee23ac3a646f782fa096c14286f70e9b3ee45a146258c2a08b41658f83000a1b9c2a391af034605f42dc86a313a6189439ccb69166a060c51f46a3913e42ac77b86a3195d0b2e05a91eb0a6a0b2a37bd0b321421bdc16c8b368def42cc85790b5213e428477b86f68e6f2e44598818116cd1cd66d1888a8d47206435086a3102d1cc623b8fbe8e3f1c7c7f044fd89fa477237ac59b22361bd465a920c8deb446c90486f50e53295c8854721995e17f43c2471fa33e1fb238ccb031d0e2bea381c59909da1d8c28a46f5837e06f42cd80290fc51b9e277876322591a562cc86e6832b1a540ca46efa22a138234cc8a3123a228c34c46e79d9e15522b7d04d0add1b6e2c1851c8adf43442b746d98a7a15cc173857a8d93087c7c146b99ed60012354c96b12ed1a8e33788148d43099c406469983f221ca33cc7830aa9) (ReplayFast.packedGroup 6 0xde30b803700aa377c87880fd227643bc0448005175214f43f784411c1e0d3c1138edf022a054c0264169888a1fd2026c03700aa03f40448ba921e243bc0028e0f0fde110411381150c2e14f479b913b069e3b7c6ef861b0e7e1abc05282ed05a2013455383ee822b2b8c8b4408980aa022408a80fd1bbe05a20b9cde102e646ca0b4c21d0301045601b8089043a08b4052805501fa43bc30b913b21e2377c08a821d1e8203f489d90f10946012c34a892501fe1cc47b941158c3e1d14143821d05a205a44d1890b12b216047a881ff077a172c49a85a10a7a383c4b1811482d3187c39f86af07de262c24583cd1c4e2572044c03700aa03f4877861721e2377c3648e0f1f2a185c02a803701fa44ec7c190f121de1b2470785550db20024776818f0be20a1457182d11bbe166c30f873f0d621abc7de8e490c962bdc04492091d92439c052822707de48ac3a64089807e01142da84dc80ab185c044821d006e17bc87782fd00aa151c002865281b3235c48786bf109d022602a81690a8e1e9c06c85af111202220b4c03700aa08b42cd816923ce06d400a8d97223506d60d28edc82d300dc02a822d225a151c0b487228317242c4cd8655119d03662a38004811300dc11680550a72166c30b808923ce03648d7817b1dba06942a385af029a412c235818a834b1ca414f40d98012015401b859b0f4e1e0c866851101b1022601b822d00aa14e42cd8617225a151c0448cd502d246bc0a6904b02f6062e57d8b030306285a0b4d12d005a166c3d3851b0abd022602a8547225a00dc116859b151e16bc3914055806e0154866912d21de13b430b85ef0bce13cc11680891c8a166c37a8d0109c63cbc14e82a519fa2ea40c781a5196a463c15886391e6e186c39f871d071a0d4c40285610aee2022044c59b02f608b432986f50112094c04880b7005232dc9044115921626844cd89a303fe45c202ac03700aa00143c182ed175214f479b808b9dee1f3c3b9880904d23e8a02ac617006e23c4016859b00aa17bc2f384ed1abe13bc2798679012200240bd86f504a6022666d8c9d19fa01b60ef821480ab185c01b88f1005a166c02a853d00da1e9c2af82e9053e06646cb406d91e2194c39186110e05015601b861711e200b42aa8679069e0d2c32991af016e024472e91e10c2e00dc33c865311e200b405b85550d2a0d2c8d7834f012239744d6861b0e7e1abc05282d11dee2cca026c08b133500de01b8ddf00aa13b429c804d043a2ea46978611045a022489685150a7a15d42cc8f950c3e1cfc357806d108a023e24587ce811300dc6ef8089011e0bb47ca408f809a087411680550c2213b429e925281130b4401b804d043a08b405280551bbe1f744c583cb1b6901b64d1925d1fc2187c39f86a71342242c4458959032235641bb8f50809b0154026912d0a160022026c0550a16013202ac0370c2e44ec30b8055225a00dc6ef806d043a2ea47a0822d014a023c04491e11c4e13c47dd408f81fa1a52044c089011e122c4bd861f110a1d1414388fd12e645dc4bc408f913e187c3a282870e7e1c7435783ef07d23f842f0886f011e2a0c1b9887080db015489680371bbe185c07e869500da10d40b4800881fb17bc27884f31f2d01b602a912d006e377c28a86370c7601b40c58f890e7e1a9c3588aa70c66086444f8009028a358c1138115121203f42458035019e22140da908112e906d60fc921b0369062e44f8fe1039e3df205fc4551dbd01b602a85150c7644b444f80370012001430b8f371bbe08b405286190e7e1abc38e8115031618540368aa707d21c7c2f080bf06a6073c26a88a4839f099c8fc88a10cde218a0c5c03700aa44b40048ddf04523d041168f370c321cfc357889f022a386c60b85f3108a2a9c0c58cab1ffa3abc720418b990e0a340f48e4080db18ec31b84551dc9015601b8617227600dc02a821d1bbe144403681819c4e4782036c2d1006e015410e822d014a2ea4697861f0e7e1abc6ef806d01120fac1e582110a2217cc12185d68113187c3a282870e7e1c74236843d134501b602a8ba90c2e02242aa4055806e377c026800505ea0bb41718e15045a02a46af883d009a00dc6ef8055086a01b40b4cedf02a748943ec87ed0cde2012036c055009a001417a803705c6385411680a924460bb4196828f1e6e377c06d858d15c61e8c91290370fb21fb430d87450d3607e40b78189031605a424b8e1b1c9234c406282a71412417c5684055809a185c01b8ddf000a0bb4171922300aa0bd470a822d1e6e186439f889f022a1abc16880a507de2a9c32483eb079601b49058614822b3cdc17d89a30a3a222a02ac037000a0b8c911858d15c61c9459582a51c91013601b86170012096c2934037806e14f408a8f9500aa045401b8539009a054c3088703039d054e5d48152809b01545d480370a72084430b84ed0c22045410e8e270b1a119c5a0852a806f013402a8ba9223e045430b8181225a151c11b8f1d23c2083430986950bda20042fe8caf090612c42558036846f01340c08547225a045402a8ba902a6166411b4037a26200da11bd11f1e3a187c7f0873f08de215a0c0c04d00aa2ea488f811505da06044008ef71e42467a106cef7113e467c400418180aa04540c0804d05ea087427791e1235e24f20c0c04d05da01545d481150112))) (q (ReplayFast.packedGroup 6 0xbbc023839487cb25f416c89a487532d445a98337170d073e0e78f62853f376c14f43979aca27cc87690451ea6049c524435da40a253218dc893090a222a18cc3dd22bd0c1e054877c8597140417f830706c23042154c5d91525044606c8009004e185c0888fbf06ba096c91141118c2e036412d8009004e3e0c11780af022106ce025858f0946249438a8da701fe06640498ab71c6e0e5a06cc0d909d6022a06cc08b004e03640d98a93055245ba0d9cda7015202bc1659223002a1df20b4c1690fb9036601384a3000a185c06c86491c0e051435c8c0b248e42ac30c873f0f1a1c3483c880481b3009c002923106321e3406c873f0366268c18d89be8367036439f83a909ea161c2c78745050e1a9c3868027094607e4702816b19e20b441cb85a1006a06cc2b643a98b0e1c342808f370a5e368c8fc8e9d136d0c6606c873d0e7e009c00283a9086a0c6417585c88633185c85492250c02086c8e5831907ca492a1d4c027000a48c41d443d7869a14da1d4c0d90e7e0c641d491cb0f190ea6242924b0afa224a18dc48523950c66386888b20f22682151c31b0545036630f861b0c020362165c59d094634c48b742638c2e440a06cc8df244a112421f88bd1a32235a02ac5870ced009e06c8617004e009402a864b1e5e0f9c1654055804e002402a84f501b200944f990ed1b0216840c790ab0c361cfc3a286b1050e0c6413086b1231a247c418842918de098c23f80cf20c50c66474917d11650b2e01380d90c361d14143873f0d620094004805509ea27cc2d082cb04c2247c36d8874859723a44598f3f10c50156013861701b2015432580251e5e0b2a02ac025004e0364004849b0b1e0d7c02a85ed0bde47bc11642cb804e3cdc30d873f0e1a0024012818b0596186c39f86b104c10b2e4728da310c5062e48c8da310e903660138009004a0d7c7c38f370c361cfc35886af07ae0b2c13e8c5d05a20c641c9818b1d8621545b680d907dd0c660128027001231741688f370c361cfc35883a904c20094013800904fa209c1f58e2b105a0c621f5c0270b0e21d21d4cf370c361cfc386802707510f5e0138009004a0d7c28086171f0e154a1d4c3a910c63cdc30d87490d8a1cfc3868da31976208409888d8875322c46d1885e84fb365422d827c87270d7c24a858f07b238c43428d65024e0e4c02180670b5a45821c1c4e51dfd0b2e3229194846f13d42c7849506ee0d7c79490e321da066400b82cb210a16d2013d241004a08dc30d873f0e1a1c741eb8dcb1cbe009c1d4838287af0fac1c18805004a09f40024383870618c431985f70c361cfc807877287070fac1c183d70afe20221f5c025046e0f563248c28846f08dc1f383d51e021e321f3c5dd0c02218c46f88230d42161c244867687ab08dc002802507aa34648ef838302ca09f44508859137a27540b5903c87ab059411b838307aa0f5e6578855109a46dc4c643d58c5e100a1c1c4eb004909a62c38268846f00140128649046e0f54920838287ab126c1758eb508b637d47a684e108e232241c7438382ca139c2bc861b185a32bc39f8383091a1c3483c888a846f009470388048413167410482368753167424f83e3000a0cb41b48f290d9a0be40c782291a6206fa1bbc04905de0e5213ec35f0b1e0f4c68c82eb1aba4114093893684831884560402584820094132827d0049054e0a98cb8804b1f3c1bb8f07004a161418c82d11fc210d46c9437786ee123c3b94377804a161418c82d106ed0e0e0b5881c86ef456c65783738bfe1fa2012c585004a20ec18c82d90fb90096012808b1dee161418c82d9039e213448589c9195e10d42ff85fd1306266c18e8ef88663161416c8318804b0094132802504fb022c434402584fa0cc446386010c361cfc3a486b10d8a231c04580090c2e0092198c27d011623f213ec27d091e0cc404580090c2e208c300861b0e7e1d2435886c5004b00942c88ef484fb161418c82d905aa37cc46788bd04fa32ba198c08b0662123c41843318b0a37cc04588b2863317d426385dd1bd50c36224870485a71f1c3ea82d30f6d0c1e3e083d685eb02941f642f188b61264324908885c7087486d42cb8016344a158c0131ce5022627c8088854b0f548c9428da3223532134c16b0369077e2c2914c827f476c200408b800a022c918828c8117077c0028ba9006e17d4783813f011609f430d873f04d225ec421896d201d09a601b808b1752001413e861b0ffa1cfc2fa858504d1022e09f808a853b003400a8e8a827f04fc82a828d8482104c0efcba924821f3c09f80051752185c0ef8f6b0482186c39f870d1f3a1f748458804848732646f741df8c92001409f824303be40ea13ecf370b6642aa134d1cf0ee5090e09f8c2b01172ea43cd86010115090601b87fc846f3b2c2d0871a8447004c0548e8a83bf16446ce41b5899a32ba09fcba90c2e06d409f8413154e00dc28785f511323dec30f86f1234104fe30b813f006e1ff43c681df0e7e1c3470287dd05b21f3a106c701119d077e380879a839f0b6416a8934836b00149188024827f1ae40124039827e00e20d2c5f50c6905ee02f8db122cd05ce0b9817a83032d847aa85a1203d054e01481a4822b019464040a1a426360c6c982bf1b2d0226111912280ab0d7c4f984951e8a0edc03180a0809b2f245e6833714a1) (q (ReplayFast.packedGroup 6 0x12110cbd11792102c5e742058f9e20241df87f483db001414241eb8b063d3a0f3c257005d031624e8afc8183031c80280c48147030405141e385c608b20d5c0b303c606ac0f2c0d90011078e0f183d309ea184489241e381b20ae20dbc421189906b624e84d6833f17dc2c4870d0d4e18d4702837b036d05f618e860f226d05ee1cd836b0e1d05d633d86cf08220e9c8528cee8233007c0198ccd00e62c0207cc0f902321dda054c061015104660ff81f70f1103e60fc86968153016c10a40a7832e070a017c00504b6046429d800504b600bc05386292315029e054802f045a087c2f8800504b6189c31480f90b56029c31e902f070a0e2c0818fb70f7e05d47378ccf03c905d6762815100ba05e459540f9800a02a4116825b0c521efc11c90ad1f2206b2017c00504b618a4002802f02ea096c31381190a7602a429f82391b063b1407c90ad0422067a07cc005029a3b148568b1b1e5e0b2c3b4402f82ea02a48bf85f1000a096c31381190a7614fc304802f0a6238ec68f91cd05fe29a40bd406d997206fc040806c805f001412d8175015245fc110821f0bde17c431381190a7614fc304823902fa1efc01791bd01f218ec2cf853f239a0dc45eb8db11e523b4207cc00522fe18f424d82ff215a08440ab8a69188a14a41598a250e6e156c402402f83c618ec2c786ef05fe00bc07c801683c718f40f3849b188a1ee20bed17f044214ec29f800505fa0bfc0bd85f114d2311485d417b92621e7441987bb03da1e3c301875e82eb08b4054c00504b618a4002825b023205f405982270c1214ec3139117015205d41f88175016614ec21e80b30c12445c24e8a692372135a0bac53b016600140ba81e303d614c4292817b1d8a22a4142819f97662d340c38a6482f718242f980b3222e36140bd849d239a135c07a8471071d05ee24e853f1e4a135c07a8471037a0a320bacb2b01663e42054c17d0166001412d81190c12089c29d91170a7e08ec88e8a6902fa0464002911904b6189c29f8211152608ec0598609044e14ec88b80af015205ec0f18cb103d605d4187907f002a39e445482850c760d9c2708ec5040a251a0bdc6090be6001411d911d04223bbc662817b22ca0b3a0bec00504b618a4002825b0232089c304817d1c2602d474f91ea82fb001412d86270232089c29d8609222e1d9429f800502fa3b140cf8a690a620c8c595823b80ca337a0cfcec5029a22a484e8931106a0a1458d8b4d0f3a2fe45328769030e0ff20bec53b0c1205f488b87650922135c2568a2a82fb46bc29f800511520a140be849b0e7630ec108887d034647342208d1f153605e439b417d8a7e001484e879d126222a441984910c7a15d461981ff0f750466002825b0c52001408c87bf04b608ec0be8d83044e02d40cf8c270606188c39741198f7e001412d823b02fa04647b282ff0652118c002825b14d2067c8268dad0be23eaa194c17d04760464002825b1eca0bfc3df8629093a101453441198f7e001412d823b02fa04640028329092a3d8208cc00504b618a43df823b02fa00142d782ff02310ca62318ec505fe0a1485681ac823304646d6920f0651101e26087b487fb141461943438206104c08042fd8c8230a2136c00b04d90a6e0418214847715440bec00504b61514002825b0c520a6c002825b02fa166c3138e4882fb0bf414d817d000a08448c5800504b644cc6c2822d1d8a08ec59542fd8536462c0be800504b600b411386230c4e3a1469a429b800a096c314817d000a096c20384ef0b1a2b8c17e86230c4e39341fe8343045a106486c81c31d923fec10a829b013f016c04f4419958e36245ed43fd87fa1d8a17ec0050422101c57184ef02fa096c311862705fa106421ecec5165510662c68ab285fb0bf417b92530459101e0be8f8d000a101c21e859b0fc21adc8d78cb90056423c20c443d800a05f4203843904223e3420cc41903cb0a147c890ad03c910e617e822c880f00140be825b0c4e00b4002825b080e188c28891fe880f0ff46cf417d800a096c314817c82330a1408c419f94d2188c879417d82fa101c0cf4119a15a046220cc5b9050a250c4548bb5169e061c533419f800a096c2a28627225a08b42f7823b0a2a18ec2cc819f08323b1421e441989ae36b4534419f8b720a144a188a91f22301a0bec00504b6089c896817d016602a405786230c52151488790f314d221f44a182110b720a144548c07176a07dc21c417d800a096c314819f225a089c002825b0c46151487985b914d2250c21f90cd08323b140be8a7f16c6060c5c6443f8a8a00146c9911b1d8a05f421f419f800a096c3208545225a364c3b2911b064e29a40cf859b1852054a0cfc00504b619040cf844199124734839419f90fa001410889430b72446c0be864109223c941b88d1f168e067c39c88a9153510fe1088b2a880f3a64203429b800a48240e1829b03e2063c3ad8ab90eb910f61b08e5714f50f9e08e83e68193125c06444298946461a151c2a3059d0aae0989002808740d415581c504fe010a20cc59b1e09104e08d90008493184c1244319844a0c62202cdad209a0c9c163847888071684199840189de27ca1fbc5f720450fce4cf848513750a36146859e8087010c0334249844a349a0e0c2491eda0aac65980ef03810fae4e0848513490f9e04c80c8872b) (ReplayFast.packedGroup 6 0x15a05ec409003a01d402f805b00ba354454f90470cb219ec05e8ad30b4e2bc42ae81411dc502f600e824701363492021c05f00ba039c5b88a2d0216010c54f840900ea2de4034801b00f22dec26280571fc6196432f867b0cda1a4413c8a1b1d7602f457880db1a8a2b4a021cb79010201fc5168b6b15fe01e40218b7a80f3105c0e48b7480af13146718fe2803b01d45bc806903f206bc5bd8a2d01aa2a7c040807f16d62bfc262805716e601e4130801d02f63f8c5b8865f0522042c82b426187420e741cd8b7f16ea2ddc2108425070e159a0bdc07901aa2a7c02b8b73005606bc5bd8a2d00fe2bfc5bc84c501022dac0fc807500d200747f18ca10cc217142e386ed16fe0f0c68783691bb2148200ec01d145901e60d78b7b145a035454f807f15fe2de4262808116d605ec5ba839d00f22dfc2e38ca1003b0074593407996f205ec5ba839d01aa2a7c0d78b7b145a01fc57f808116d607e4021826116e1010e08580790085098602f805b1a06124427086490e8505ee02b8b7300be057615e834b0645015e0d78b7b145a035454f807f15fe2de4262808116d607e403a80c90232197c33086910dda01f40bd8b7f16ee0b140ae805721920a3c1488b71168e26642948d2a84bf01d410dc13b197d04ce1cd8b7681ab07e402f805d01ce28b400d81af16f607e403a8b79098a3f8c32d865f0cc2199434886ed14362bc406a836d0265035603a8b7900d200ec1e1839b01a906be02f81f900ba086c5ba819b010a039e57f8dcf143d021654f8a2d00362de41ce807500d204bc0d780850cce1a3c37086eb03e2411c32c80e70786286c128c36d04972bc4099c47516ed039e5bc839d00d2276c26180e706da0de45bb847515e2037c08381330cda09d483e40e780d200ec1d180d481cb411c32d86cb0cb21b3c00d839d06ea34a469e8d151cfa0f1416d80e501ce160c37941c98812106c6798ad2819301fc57f808116d628b45bc8b75073a01d4034805f00ba007c18980330a2e1964330865d0d8e1bb406485c50b8e2dfc68785bd16e2156408590cb06ae2d942b48b7681932de403f8aff01022dac1ce807500d240fc5bb847515e2041c03c90dd03922dc45bf80c916c9086e0fc805f082e0d347ea8dac83f70d3420e8415237507e60fc8b7d16f213040e041f996fa066c54f81b303832bfc0418a1e836728b40868b79073e06bc37f84a8835f01d432e90468133102404c419b8102287a0c8c0df15e1057603a8b7900d20f1c03e85c516fe14a4862413b835e2c9a03acb7900ea2dec071c341145903560578b7680eb2a2402f80d50a5201d206aca8916f201a402f80d516fa03dc5b98cf506920b94204841f15a6045c09d8b6b0102020c54f8aff0982038c561802d2499038e0718c93201504ee0f88a1e81ef034c5bc40d596f22a2475c8b7301a70cf451640c98ad2306c23885210b8502be06f847515e101be0378b2680eb28b45bc8a89067a33d45b940438dd21a2c03a84c5027207fc753404181aa010c0578191008207dc55c40af81ee010411880c901a6002455384b1015e3d941f940f78082010c06980d503f62ae40c8924a81ab032470840d3954e010406480430962034c70889b304c2100435a85a1050e3cfc8a985452275034e0208aa70192010c1af80d51f0e384406982610d661b8c6d140d5a2a6010455380c9008618cc70881fb04e6195c130404180820a32069c9b7090a266a020c0410192034c70880d52495034e25880c9154e163c06940d5808607dc2588aa7034e03241088559032203543258e8522a6010c84a89b281ab183410e825704962e3a069ca812381010625880d32276010409d924a8083034c258913b09062a9c02181a70b2a032407b835f01aa3e1c2a98457072a39fc68585350572010459e89f3033633144738437165504ee06480431c22141c4d940d3954e1654258863f186103265538ba901920364069850b1365034e09d80d30192185c2a7413b885212c2069c4831fca454c2418fe50806032402181eb0e561bc430f89670fd903261f580c9000a15240028543130e08e4021862d12a22a042728da311921c2c10d86050c9a3e6c0d9848b079a256a064c2591502120c2588da10b323d947d08043000a150c09d80af01a6232c06481f902d61a7209dc4b1000a150c32884831b42166411c8fef1eca3e84021862f0c66064409d815d119a139c10d85b906662b6c75f825e8277010c84a84831b4216644d940d3935e12144c740c9936a12144cb40af933a12144dc404389620c6c553804306b23efa021c48309620b2c18d8aa7015e095412882b3054e010c30989008087167406491c50086034c80340c982760a8469983e703820322153c59d1c92012c1ec8477238a040415082a7072243fa159c31b154e3efc258425189622a9c159831a815f0b2c2588aa7063602bc12889b301b20faa167c54300090b2e5538251063612c4154c59d23820aa48b742b987be3f1400b425184a20c6a06ac0d507c24112128c4b1154e2a4c7df835b04a10ace1af8fbe851b233c24288de84a3189c91141b39f361f4a0aec991090a26c207ecfd104a102be0578549000902be0258ee10b361adc87892090e2a03f428a80af05da0b9c0028555002e06cc11d86c902ba3af4520900524b100fe31c8637007e421c85e423988b2)))) (q (q (ReplayFast.packedGroup 6 0x252403d801d145a007c66690190cb2197c1478691026a0ee433681c703ea08545b540999c3a0c2203ac03300a211aa02dc00301ee2dca019cb7b00a2244c5bd80511d8a00cc30b8b7b00062dcc00e84091bce190c5bc833b145a333432c865f0d9e19ec37c8d15089a2dd4262842715fe2b4c09085a7029e03b45784033945a2df45bd8033097a2de2019cb7b00062dcc19f87b4800700cc02880031d8a2dea019c05108c6000e028803300060bfc235854506c22de2001ca2d16f200cc0348b75066e000c57f8079080e2df2001c06916ea1024673867f00ee0cdc1ce8099005a014400180b70dae03d43309047153d00ce204806916ea00745bd8a2d067201d41b480ab0cfe2de41ce809f00ee2bfc00186d30dae1bac33083c3208e12f454f8b7d01ea0484002814e80070da40348b75005a014400e81a106222ddc0018d8900662a7c32d805b0cca2bc401d85a701b630f4569409f873a0ce468b86eb0da6197418880031fc501d60348b750672014400e8301057e2ddc03a81a1153e1b547cf8d4f01e21a4457f80db15e2041c6728b78813301a402880970122026404f8b7b085e182c48940ab99ce2de204fc09900a209b4235860b0a223eca04cc05101222b4c0348b750132118c5bd4099881e24ec19c8a2c80d300b40344059857a488a011c66900e6128c1b4801d164e008c0c390bf153e2dac5bf8d89041e0b740e3805880d30af473a405b81da0014760405196f201445bd806901c61ed402d8b7501560af45bc8a2d00a22dec034809915a6038c00e84c5097a2bfc5be83b302420c8c204809f15e2169c33f865f208e2a7c07a814a815701446c9409980a22dec5bc80e300a22dec5bc806900b62dd404c8b7d097a1ed204ccd091b25016e04c840900a22dec5bc839d0616007402d8ad3086212dc25a8067038e326c57f8a2d00ee33a4578809f81da3a8a02dc0511b2600b404c8b7b16f2007404f84c5097a2bfc5be81211a0a12d40a8805b00ce09fc07e409f80a22dec5bc833500d21ed204cc05116f62de419a8069012a24ea034c0511b260264196805116f62de41f182eb069628b45ba8069153e3e7c57f84c5012a1f7a034d0470cbe198434886ed00d2102c2078b7d15a60e4457f84c51436094468b4069a08e197c37c86590cf601d42258b77098a12f457f8b7d072211d40348ad281330cb40288b7b16f20f8c2048d1901322dd404f80b101563ac41708a2d19ce19fc37c844b098a12f457f8b7d024203b457885a715a60b34060409f80a202645ba8409065a2dec5bc83e3003a28b467386f90896131425e8aff16fa04840a540998696364a04ac40b081e2df4042d0c715a501465bc83e307f62dcc042805106d228b4069801f199a196c36582db069a2dd2042cb7907f62dcc03fc0d30f7d014602883fb16e62de400e84510f860dd454f80b3221501461fd8b7316f20f8c2048051065a0d345ba82b5010a28b400f807f199902161fd8b73003a0dd454f8f9f22162bfc06d80f115e228b4083807b0812333432c865f0ce61a4409a84c116fa020686380cc80a30fec5b98b7907c601445ba8c45145a2ddc19e801f199a0dac15b807e80a30fec5b983f916f20cbc028407f97e6196a028c01d0f5e11a41b08375153e00a484b805080fb3e7c54f407586720172034c5a715e101761e7904680b70b041618fdc80870e841cf8b7f1fd62df200ec05b00ba2bc400e8a9f01be070200ec043003a17c402e847b092a18ec2408af100b6036c03f8aff01ba2b0c01490731c2a087c1b2815280bb007402d80db013d016e0e0804316fa2de4260805b03662a7a02dcb7900862df41cf801d00d2016c040807f16d62bfc260810d00ba01d45b88291039604dc34586fd0226129c04c8af080eb026c6ea405d96f2010c5be807f15fe13040408b6b145a01d4034805f15a64484347868b0d2619740ba86ed02322dd403e8b7319ea14a45bf4043803a01d45bc804300ba2bfc04a808516e628b408c801f0cb2196c3398665017a2bc40578d072032038454f40af815e2a7c02e8aff017a2bc406e8ac3005200740428b73019201d451681190cb21b1c5bc835516ee0b1470a40bd810a2dcc03a805d145a046432c86c701aa2de2057c08516e601d402e8a2d023219643638aff16f202bc05e40e181022dac1488b7119520336068808d15a502160428a2c812b042c0848b7119522b4a042c05d15fe010c5bc805f012a2b4c0428b7b019a05745ba40cd881e33ca042c05d15fe3ae45ba819b0109025600e804300b6026c10e80cc80bb039c5b9805f00ba373c5b5805b1aa22a7c516801d00ea2de482386590d3e097c1b4836d16ee0afc23a8f3b15e2156409d8cc101c22b0c04a802d002e058c593815916c9039e02f805d1b9e2dac02d8d51153e28b403a8b7906ea086a021cb790812010c5b98a2d199a1964367867b0d8e34545ba842715a6169c57880d588ea02f61aa8b7680872de402183a1073a2dfc85f8b748087102400e8b79008602f45bd841708362dd45698a2d00f2339c57f867f09a2169c578855d02822a8a05ec043003a28b405e8ad3048e1cb205ecb79017a2bfc2628271081201d403489db02120354341867d0dda1bec3478ea70786112c09c8ce50b02122c7fc40d5817a2bfc084840900ea2de403490650e1208c40008285051e) (q (ReplayFast.packedGroup 6 0x2ea410e8d5b0f5a30643b94057806e151440540518f3e2942021c2f705d6154a019c183168900a649089c102622172011c57f0ff9007652e8185175d006e8098a5c800f19440004003867e01cc6428050800308bc001802300362dcc0008ad301222de40558d93145a010c21d8a9e80032de4516800101262bc40198b7500362dcc0038ccd074219645bf867b0a6610242d3400180362dcc0118b7b00020cfc516400180ae2bc402c8a2d15fe006c5b980230006000425d801d00a2197c3488a1b153e00a488580b7054a0be4114405980362dcc0018001003a016c5be84d316f202ac516804300b22a7a02dc05715e2008c5bd915d0cfe197c516801b16e633345bc4059990630a488540579a7e015c01184d90001015e0018ea280a3007c7f1403396f2006c5b9839d000e28b200dc00109222de40198b7500462dec001801d066a006c375865d00a22ddc02b8a9f208e28b202bc3872215006e0198b7500462dec19a839d0006000425d8a2d00ee006c02b83c3153e2ddc1b490470cbe1a4437c8025089a1024205840f16fa2b4c23a839115e2286c57f4057800212ec03b801b017a0f0a028c02316f60cd43698075034100ce5168b7900662a7c15e802300060004021836d16ee0eb41a582990645010e0118b7b0682411c33086ed0cbe1a4432d866500d6000425d83c3073e0e6c5be8b7708ea01bc5788b6b1436010c57f403380462dec5bc8a2d00ee0d04040801b80062de400e910b00462dec00084bb00ee0d0400d4023804600cc5bc807f069a008a019c06916e5008e0008a2d09762dd40118b7915120e7403b800716e60fec0198369012900ce0038b7300ee000c00084bb003a353c1808a9f057e411c5bb866106da4352011cb7516f228b41ce8099000f000c00084bb01563334668870e8007000425d80db00062a7c07a80f115fe2bc4083800716e62de403d81350d1e197403c400780062a7c07a8aff01e22bc408380db000212ec5bc807b026a1a3c32e8007145a2a2402b4007945a000c54f80f515fe03c45788107000212ec06d8b7900f604d4347865d000e015a00dc369070e04cc1e14007857a000c54f80f515fe03c45788107000212ec06d8b7900f604d4348832d00360d0431b8b7b07f6133c18091c50045000e00080db0976000c5b98a2d000e2bfc5bc803300b22a22019c06b208e021c32f8b7d0d2237f200dc49d09c2388475c8a88800f000c5b9802d01b60004076813d028a2bc40038ad31df60e42003c08d021e28b40358b79003619ec00380bb073a0e6c2048b7516ee0d2c622401b96f228b400d806b0cc619646df803b208e2ddc1b4832d06822a2415f8b7b1b563112003c10f0cf619b405c81c704f608c41418b708007036c5168d2916f100065bc805b16f600042628aff015e2b4c5bc805b16f600042628aff00a22df4001832d01622dd42078a2d19ce19fc2d38af108ea2ddc676805d06d201f2000c03316e62de40018001015e2b4c003839d013d001e0288b7d0002016c5bd80070812103c5ba83b31f5d001e00080b116ea001c0878084817b0db454f40b180662dcc1a58002810b34fc578400780b62dec5bc8003065a313c0038659125e28b2003c6cf0cf60c4400380ba80032de457f803316e600b4001832d145a00040588085153d02c603d801d22160da41c38b770736025604083c2800328b45bc8aff00a22df4001832d01b6021c0008a9e810f01ec823865b0cbe19943488dbf1436092a000c0db145a016c5bd8b7900060cb40788af1020e3394347868d0cba1a1c7f1800101a101d6204809480a3016c5bd8b7900060cb402880db145a01dc0438aff205601d43474087810e2b4c057cd2f1a09021e5bc805b16f600cc5b98087000501465bc805b16f600cc5b9802d0006014461e8ad3010f28b41968087013f0d2c5ba408780ee045c62781751d590216028883703221d9a040c6eb00eb197402bccd3164d00ce02d8b7b16f2015c5be84bd073e00cc57f8a2d199a329c33080db0dda02ac3874033803a01d402b8b7d00b62dec5bc803315a6457433f865f00f333345164033803a04740194057803a015c57f812116f200ce51680330295015e168805b0006015c569812b06a20ecc21384b880af28b40848b7900b62dec262807b00060cb400e801f199a015c32f8661051e1a44376912101b602ac38783c9074207fc5bf8cc516d5016e5bc805b145a027c5b98aff00f6000c1968ccd0cc21bb404080ab00f22df42608e9080f301e40438084815700741b4837522162a7a043c10916e6000c04380af01562a7a057c079199a1984376865b0cca01ec21a832d01ca037c5ba8af10766049c25c40ab80a21d940148e74810f333432c867300a234a454f8029016e20dc04380d115e1020604f8b73199a197c34886590ce62bfc03d80db1a522a7c0788af1020e04d42608b7d00f2020204fc34f0005016e5bc800300b602661a78b7280b728b400e8077199a196433d803319f6052c5be811d0236047c1cf8ad315e22dc405c827b022500ce06d80f5013d000e028801d00062dcc0198a2d00b62bfc231840916f2333432c86cf0cf634545ba841f15a6169c03acaf101da43da02dc05b00ea00140dc875e80eb28b403a800316e6036c5bc8099013f34a454f409981a6036c097801d01e203ec5788099020e) (ReplayFast.packedGroup 6 0x38ac30c89030e7e1d1436e807506fa468c483406b822203642ef88fc809b00fc06c861711de010408888f90fd626342c28eda807f013404c803f0222036447e80d900e2242a01fc0d9007e013408880270c2e23dc035890d0bbe23fa04cc099004d0136013804d0133036430b806a80e317fc73b404d807e099402081110bea42ac30d873f0d5e02641ae8fe1118e25644ae8b6d079a140a01fc04d007e01c405088df0bbe233a050c2650c02010404cc585195d01c68f98026807f01342c280d9004e010c038803f1d6248bc1688e2b10d901c602680d900e22452026c0d9022223f401391f302220134463865512e501362a0811103be099402081111be6231a021c04d00861dca026c04d01320b441c4861f086a31cc8ef40999e620136133804c80e3177c485404d808209a2021c16b04de161c0da84890fe900f604c8cba805709fc1404021804201e400583d10056341402183fb007a44f402692570a990136015803f0299010e015803f22b60532015c00b04b6008401f8079001600ac1fd803d009a1efc14288eb008501360138941050a42cc021cbc9179e0cd45e6402b805600fc005915b014100ae010802b007e01e400580431282009c4a5404380f22a5401f81a708122c4c0218b0f066a352c58a83db1619010e0ce803d857a3c2a010c00b00f200fc33a8d830142053412d802b004239843df4021807e19d40a680790812069c20f841700423bc46c68147042e45e2010cb1115962c5c08b8abf152a0084589807106da00f4333867d1fd900ae01f8079001600ac7cf804d017a456c02140bd87f63c2c15e85630f7d0136005825a8057002c12d8675007e01e4005814d0056010e050819d0f7d00ae0a6904f19b200ac00b82bd0f7e412c730403f80f2002c1e884a1007e02cc33a90670202012c021860f009a048c7d6843301820af406d404d80f20012021c07918ea010c1018554808701e40268c7500861532026c3d1016600fc2508101009601e433a8c750016096c0918fad0182036c5578e71045500fe0598079000a002c03c803f009a128433a80c1017a16740258343038903062508f670cea01e47479174817b002c2508f6704b60f4433a807901b60d0c50e8a1e809b12847b3800904b619d41e8906705a23dc417482bd0d5202f40818ed502360a2c02687be817b00d43df87cd0ff61fcc24385f707760d1c70b403f89423d9c1e890670cea01e48b9864b227602f401f800f057e174482e403f87a2419c03c803f060502f62508f670cea02f48b940a18052009c3b44087810e035c19d80a0810f0334508407980f20bcc1708fb523e601e417982e11a32477404385910a35021e8f98451010d01e62288d928087191c8a2400b808647cc02180d108a208741e8807907fe2e4c170800b1502030468c80d5043a184c1e88e2901a6165c2a740798086034468c80c10c260f4431d807881a3114468c80d5043a030430983d11ade03448fe8e291efe18ec17980bb17b2034a06dd1d720cd010e10e822d01aa010c5408e6280870874875861307a2037c0218c7b23b9010e06f91dd01c2010c309821d1c52037c06d83d109f2376c6968d8d038606fc1fc838d1e62423a070c0430c2608741298e29202e037c1e8842f23ee0fe4096863d231247746ed8cbd2091037e10e8e2901aa2a0427b855281b7087430983d107f610bc85382bd1e56002e1e8800b1b6d010e06a8a81043a184c1e880c301b600b43978db700860c0a03cc07902a5036e79880da81bb0ea45c3833d0251036e24991471b25035610e822d043a480471440d389fe01e6006829e807f164469d8045007e01e41b140d185c247f2066c0d706820282060c0c11d1903267a388f081830f447ee84fb09f902f61c9864a8177002c7e1409384ae23c2005c00b0186184c049834b2065024e1a7800b8026002c0568f928017002c1ee80c3044a004c3098093192e092489c90de81270f7411280931b6a0ac2049c25701263bec66a40b98066006a058c60f244d026e67f809b169102be0e28243037902ae6bf8eaf05590136475804c81471d743ad876f01461daa053c3d1226d028e0ff8abc8143035c50a833f163d027e3ac877702621e0204cc26b0b0e1a9c84d900880d301a40778bd6812b17dc3a5408d8b0a122c16c82f50459021e1e98c7f014102161af91e31ac902062a5800480ff111c76d4069823601a203ec3e1014501e62c880a680ef05b45aa40758b020a1c37287111c3e0b54271818080d303bc73d405980b2117c405405980b201a4404406f86d20092034c54700d21ff2035c25b246501a6918805d00d601a421a806f100a187c3a285790412463403a406f8c3e1cfc0b2806f0af201d6895877280df1db43c3848923a101ae035802500d606ac40087cf23b23bca035c35f1ee901a622d87f480b3116c02c87f480bb48c4012405b9752036202cc059086a200463c873f0e1a00dc3fe857f1cb20b442bf85f51e6245643b9405980b214f421a805b0bfe116c3fe857f04fa18643a387070e8a0a1c2e287cf040a121c7a891090399016e22887e880b311443f484350bfe18643a2828700b2017402d84350f9e124c402880103d60bac259859d0f19016e02c805a80bb17fc30c8745050e43f402dc8050b46200202cc4350bfe186437885c50bea14f43fb87fd03ca))) (q (ReplayFast.packedGroup 6 0x18d4016c0bf2459007e2bc85870afe229424e8afd1141004e00980a10186009c005873f0e1a00f400f880f019a41e470288251afa20ba00fc03d0a0200b4910881d004e002c3a486c50e8a1a6c39f86a70e1a161c0b58e0512fe368c65d81f700a63834284819f0362062400f8073007613a40e8866b02e100f6013800b0e921b1439f80d1007a009c069848d1115034e005873f244214042fa86350af2222c28788a11b0222344c48c5c81a3242c2468875019b002c8e5873e819341e448d40c780b20282061c059004902fe11880d9215a185c1188f830432180430d873d0d560a1411a816d15d21d32057c45b2315022e442848b1115019e300861b0e921b143198cdc808b1114264402b9d6612b400280bf018612740a28eb3018e32ac65182f10c92491c89f8edf1732153c0968f9d15d60f544e3802b00ce27840f480af011600d402289cd1d3e0f5c2f485eb045a02947198a3706a60f944d2897d09160dfc1f740c7893a35540dd82070402051407f813f08e63aca061c4611dcd030653483510f7d028600680a080b301646ca40bd8c622ea407540a1806e006204fc96511a6221200cc6170ffa008400c8556813b073c3df40998afe181a049c6011165021e50087be80ff05ac0cf402f801a00ba03bc3bd0f7d017e16b87be80a705ac0c64039873e1d5a016c231004e245c32a86010462009c30d87490d8a00b44158292805b180411880270c361cfc3588009138a07fc4e58ac1031e307a014c1951c69006600681e50b1600344d380268023002c0d2873e8017002c1b9861a801700440058675001a02cc68c80248017004400580190f1a010c3fe4019803200a2008c0290022187c71c8f948053144c30d40198a7a0032009c043112500460b4861e801b1efc697801104ae004c00680290b5e00644d380251015006669782570026003400880930052015c2a985af003208742e78f11005a009479884671ede3a02016c013001a34bc12b80290b2e015c23280dc805300142ab8e5b006e166c34c821102a9004600880198026003453440119a5e095c009800d000a11a423581d5001605342158029006e0042009cd2f04ae02647468d2f002608746ad861104ae014c88b4013805a184400983ab016e13b47d94013805a087405683f51b6d0046014809f00861da2006c013001a006400882bd1d5208740028039199e019408a90d304a500e615e8ea9043a001401c8065022a0c848514039857a24e401c83248033004c15e8ea9043a006404e807f08463f7200cc01300323e3403f803989da00e200cc013001a030c008c2bd000a006400b400d80260af4754821d000a0034008807709f205846af83271b1a0c946888cd91ab6017c03181150016127c74987270b2a095c2aa407780220af4754821d00ee01fc21185f280ff333c03180c680ef01dc00682bd1d520874002811504a609340bb8257064e202c7148037060901de008800d057a3aa410e8325064605dc5ec824f060a095c02940758a76014e01b880a8073384c1364019805a0322009c03900260b24007821d058e36dc69c860d00ea00642a940398072001403f8115043a07ec19140399a5e01fc11f823d04ae0874002805300c6047c0968323189a021c26c8c3f02ae0f4448988f11656244c0028dbd21de02848d789f100ee29ec5378a7d098200e2050ce812095014e697807f047e3aa410e80bd00a63774216405380a602f2049cd2f000a024a029c4210bda34bc59d807f04ae014c00c80c109b231540508083048a176a029c0050aae15548b18037197a1a6402940c19a5e095c1e8891300fe08f40028cbd165502f603f80050646019414440a1800a136462a81ad029101fe754821d00fe0c8c19380630a62148c867407f9a5e095c03f83210133154c02b855480ff0c9410e8c4b0a62108c84140758c1a14b42aa4071922e485c485406b868a340a027c17703323902003c259059e001a026c4c517d500fe14e81a28043140430b80d9004e044401f804d0942013c2c2807500420f4c79982d10f7e01c424384490776187c39f87470dba1c1c1c0806b099501c6280803f0c2e03640f28075009a009c088802107a63ccc027858505a238ac2c888d10c361cfc3a486b10d8a01c44888ef511b101d602785850086009c026803f00ea21dc16a8e2b0356223a03ac04f00860364026803f090e01d4430921f061901d6300802710fa121c2c284a105aa11241dd861b0e7e1d1c36e870707023f2c035c035025e3d5a027c0430222221401f87bf004e044402680d907a612842808617004200fc02784691725013e0138617007e013406c81110a0200840f283d31e66013c2248cd9209e16447f885350ad615c42d0818f00d60e0c47e807115ce2312038c04d0356009a035c8f715ce2302027c0d9009a044428086170042234430d87450e2e256c4619143004e013408881ab12c10136088804d12ca0444026898d007e3074020858500fe1efa026c04f0bbe00fc088892b009e0b5c222861f0e7e01343a486c500823b6c35885750222010c4428ef5118d013e026803f022201ac49188bf0caa112408888bf0c3a1d2436281e512a60904027895480d701ac01f87be80d70134020826506190136020803f0222079406c80430c2e23bc026806b11ea219c45688ed0b0a3a542c886010776) (q (ReplayFast.packedGroup 6 0x11600480430c8609c415682af04720034022910119d630d424040458012010c0028ee7069a002402180051dce488c114834f062d010e01b90ac804b00945e6400d801219040068461225d0036002800d215a0024006864100861824315845d0a760014142874d007614c46588f69010d010e006803d800a42b4002800d050a452a01dca511686061c5d140399c8e003c01740179b9a0184636400f8012182c2298ee7006e0f4463a8043001e324403c854b029a08448168166801f010c22980370c1600f405383d1001e0af401c8750801f114c77380370086182c01e80a7015a02d463a803b07a23c7c356863b0c7231f411385511a72313400b8ff5001d010e22980370c1600f405383d102fa02c419080431e3e18e463e82271899010e22980370c1600f405383d1015a02d4924403d89263d9a01dc453007610e46ba403b8c16114c1e880b5015a357c0f085f28073018c6468d46802f0a7c00b40379502002201ac0770b9900b604e82d280570cb41884027866e1efa012c33d0f7d008619f87be803f0f043df401986821efa00ac4430f7d004e6e481b68023099455e400f8bb60ed406040098012202a005c59109ea065c7fd85b703dd002601b87fd001e002402e80a080130044007800b01b2002405f88aa80130044005800903ca164400788c70c02082a008c00b01b2185c008848b06620994049861b0e7e0b64245858520360fb2008c00b01b2242c1328585004e00240108e970bea083439f8635119e019c4d1400b9752004c008800b0e7e003c2fa81df0f5a099404786348027003c4ac80151752004a00ac21d002a3d04008800f0132002c39f871d0e1a17d431a801913c22684711836f1aae3e2c0c782fb01123c2200cc01500121404005873f00220fdc4c6802b043a3d0405085910032145c77982d1045a088c0b9853522ca0a8c7404019802a266c10e80091e82088c784804f1ee50056007802480230024007802500b6002c39f86af0de217d410e822d1e82088c0528011008200540468c6904c60fa41f783cb0a022574038861304ca466c8a88732802b003c004805b0022002c39f890b131a09941fb89588027099448540119d2e0092007c11100120284008800f002a016410e822d060e1d92008c1110026028402c821d0012002c39f871d0e1a167430b80190af2139c71182d109be08b48d78cb90092005c04b80111f1e087411680910b3a15e427384df00b246bc65c8ba90a020d4c6ab818f19fa01b48d881dd2106153a008c1110012002c39f870d00321c742bc84e71c460b4426f80a100b22ea400883531aae063c67e85d91e5d004669b8041231a004200cc61700120444005873f0142004c00c80590b3a17d400f8c2b23a6496c016862f248900b692d86f10e7e14040168732803f002405080590c2e044400c91af003e012400b821d006a0e1c11680971f1d00d605081110026185c004800b0e7e006400f8059235e012400b8039008200d410e86890de216742fa849507c213ac1c6925b0f520d64399803b00fa00f486b80cf01d2216201ec475063212e201dc7a90082002c3a387070e7e1a242808617014a41a405e84a510a242e472988468073028402c804100161cfc2808ba924b60044016c0951005007e00980090142016430b8111003246bc2ce8cb8803308742ce85010946012c9118f4104aa00646208c2b1f4e005c49280ff08ee30242a7401984aa0aa2009cc5d0142007c004811100260b7c17780590032128c0258c3b1d163a042ea8962803302ec05b8e8a8027028416f82ef0012007c2d78111092a0d7c2758013057208dc00c401f8a02185c2a780090142044410e861109ea17cc0278377182d006624a895707be41146b28397010a351435d85e700ca437c12940138332282a004c05b0f1a007c009800b0e8a0a1c0048f3f00590026009800b0e921b143a282870f1a010c25d800900320da4050832d003e488407c9071052e0764085802d18420e8403d864f078500b60048808803f1e340218013003e002c39f870d014238e40c5401f8f1a007c009800b0e7e1abc3868617121e028410e80591ad6242c1e680c918ba0b44664401f8f1a010c25d80090031004e004878d008612ec08880188013002400984bb008620740048013097601bc050802700161d2436287470e0e010c2e2922110ea122419684bb0c2e04c404f8297052a01640f981fd04ee222c85482ab00720112004c009003e014c01d92210bea00b402092190c6900b62d78009003e00ec910803c8013014c016800b0e921b143a2869b00761a9c386922100861274050821d00aa002483c816b12fe368c65d81f71c1a0624138812f033e00d40b68ed91ae225bc6a490c7210501562d78042803f031c0d5805300761c342808895003e476402a401f803e010a02ace23113500f628085f50079014e06280430f1900f6287808b0c6900ee39f800b005b079406280208013127432280a11b1e0024005821d0e7e1c34057890b011a219483c88fa8033004c00c801f00161d243628745050e1cfc10e802d1216023447e402d805a25ec04689a2805b0284196802d110a3cfc61091051d060e8403d83c303b2042c327402da442023444580f900fd007e05780a08033185c28080191ed6488400f873f0c361e342ee802d00a9007e00f92210bea) (ReplayFast.packedGroup 6 0x10072200400285c5006e00ec3cd80030021001600080451011000601b80510076001c0ff82650e821b04143800d0f9e001c2e280010aa2099400285f9006e005c030848d1522002c3fa80090f19002e002848d000e09943a086c30e0e005400f8e6c8003001c00080750046099400381ff000a17e40218c330906013401440078076001c01a8808800f001c400880900ae1ff401b879b23521e3424a804e800f2004007800b00ae00dc00380130036007401585850ba5003e404803700a2015c01380250ffa017c52f804317f2006400780208057003c04e4029801e010200bc0171d09001e0078006804f003c17f401d801e256200dc00f119d004e00789948017003c4d14005801e1f72000c039005e0004002803900ea00d4015851705fe015406085310a46004c00e802d004e00cc0188c3900b6374c0ed8059034e071c0058ef10036297c51d8a6b005208c411989f90136032a00dc01918262e7c606815b03a6156c1d2801a8067291400c8bb8805b2e0c00c8a2e804f004c01c8075000a0bfc0c28e88804b00dc0f6401d8002004c015803900ea001417f80c10a6229bc5c28fe7000200d401c800500ea0bfc02a8013005630540608531170a075c60883a10a2e07c40188c3900b6374c5d081a70016056c7788c0f03a6156c00dc5a90d49004e03a8039005a001601c8035002600dc0f6803d000a0024000803900ea00d40158025006601445d980191485004e000801b007201d40098037009600745498035006200ac02480f3008e009c0f685b1007e14c4294832103de050c0298aa10f1900ce018802500662cfa023c1e3004d004e01b8001005600e40608063063e0c84291809b00ba004c07a80471d15004e000804b1862163c2518101071e089c0098dd680bb0004015804900ba0e3c23b84750859018e01c802680ab14a4000802b0181014e02a8007002a2caa021c02b0001008601b81ed004201445fb4021806e010c0298c030042298a029c00700be014a00bc04b0001000e001801680c3000c051405d800601a202dc0030475002617e800880b3000c054405580060c52029c0032165014600190ac809f425c004404d9e4a0022025c6270011012630480088087000c142403d8006053201dc0030f5900e62a18008806b14fc004403180060842015c6290011009600180f8800b000c002401d87163f02007c025001e124c1e9802b07fe00bc1708d830012124c00080590c4e45cc6cb400f8012003c00e8549004d0076012802f000600ac6c1849307a60ffc02c8e0b05c2007407c8211006200ce3c6816b0ff900c654c90510ee5007602c8493003a365a017c00f004d00ae004800f08be009e0178000804b00240598d8308be00e200ecd910011006e0048001001e01640f3400d8b0200d2003c0032141001668f829a8007002412c80019a5e00240008003050a0b3c40040018062003400485430062057c004801d007a14fc0f6800714a20014000801b178e014411d8bcd199e009a00ec03d03da001c018800f00362f1c3a6800902f214ec7b4401b83da001c0128a508007001c00181ed0a2e452a001c009000608e41428517006200360bf80070e99000e00485170062001c00e801b1dce152c00185c1068a0edc1da82208007002400d8ee7003a00c428b817f0002001c006802b209a00cc03583b309723ebc5e98bcf17961d4c0828b0b03ae0e945e3800314a100ce0048517003a006c015904d006636bc240847d0bd20972019c01d003600ac28b800700662f3c56a840d17a100ce0048031209a3b9c1a2828b0656049416384808057002477380310a2e05fc0008007001a40842dd806b0075006e018851702fe00ac1a6801b0062145c0bf8033000100ae00e80310a2e001c01580450b82018c1db83b5019640945e8402b808a00c428b8048803b00c428b801d008600ac0228049994a1702022c54b001100ae004854b0a2e001c2e085b907320ec41da8559179a2f2c5e482bb069e00ac5e386d10dbe0d5a021c0090062001c0068ee70a9617044d48345076e012200ecfef0062145c0bf8001000e0034021804500962f4c56d90f517da2f9400d8cf30039012e0008007001a075c28c834d20422b5c1a78d0300362f545ef83af003a01cc6668bdd0212354a022c0090062145c0bf8001000e0034773806b135240841d98faf1f99010e0068043069a26a4022804b009a2fba025c4bf09822fa2022c0090a9600c428b817f0002001c022804997a229d45e7404580123b9c0188b470516085408f8b07030a283a021c0310a2e05fc000800d17c626a400d801d09822f7c28c8bec803b001c810801d161e32545d2401d8a322c6464a801c807700045f88be3081a455a018c009006241ec000803b059e064a01dc2850063001c018800103ba00ea018c00702da1d32013c0271791005e3d681ff1011001e004800d04e2010c3218239055e0ab40418045002e0024021864304e20abc0038497045217c423d8d3f045d001e00480430c8609c415682af010600348c780070102084a003c0090086190c13882af055a00340028ee719d6314c1678239008a413401b80ab08be275c61b822f04521d942f890d706be001c0d4803101722392018c009008600dc00386430472410416780ab04e200340b789d10061))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24517 : (runProg 6 (evenMask 217) (s24517,get4 s24517 0) p24517).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h12 h20 h28 h63 h64 h68 h76 h82 h84 h90 h93 h94 h104 h109 h116 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4045 u12 12) u63 63) u76 76) u127 127)
  have u67 := (R (R (R (R Z4046 u12 12) u63 63) u76 76) u127 127)
  have u5 := (R (R (R (R Z4047 u12 12) u63 63) u76 76) u127 127)
  have u69 := (R (R (R (R Z4048 u12 12) u63 63) u76 76) u127 127)
  have u29 := (R (R (R (R (R Z4825 u12 12) u63 63) u76 76) u93 93) u127 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s24517 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z4897 u12 12) u63 63) u76 76) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1210,(R Z6764 u68 68),Z1210,Z1210⟩,⟨(R Z2185 u122 122),Z7783,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z363 71),Z5264,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1585,(R Z6887 u82 82),Z1585,Z1585⟩,(R (R u109 Z2347 109) u125 125),Z3428⟩,⟨⟨(R Z703 u94 94),Z5610,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1760,(R Z7418 u104 104),Z1760,Z1760⟩,Z2560,Z3756⟩,⟨⟨(R u20 Z971 20),Z5759,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1950,Z7605,Z1950,Z1950⟩,(R u62 Z2786 62),(R (R Z4777 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4961,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z6798 u68 68) u82 82),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,Z2226,(R u116 Z3105 116)⟩,⟨⟨(R u65 Z431 65),(R (R Z5309 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1642,Z6973,Z1642,Z1642⟩,(R u126 Z2393 126),Z3519⟩,⟨⟨(R u71 Z740 71),(R (R Z5652 u63 63) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1808,Z7464,Z1808,Z1808⟩,(R u116 Z2640 116),Z3806⟩,⟨⟨(R (R Z1073 u69 69) u93 93),(R (R Z5785 u63 63) u127 127),(R (R Z1073 u69 69) u93 93),(R (R Z1073 u69 69) u93 93)⟩,⟨(R u7 Z1987 7),Z7663,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2825,(R (R Z4828 u12 12) u76 76)⟩⟩,⟨⟨⟨Z288,Z5010,Z288,Z288⟩,⟨Z1375,(R (R Z6829 u28 28) u68 68),Z1375,Z1375⟩,Z2250,(R u126 Z3302 126)⟩,⟨⟨Z531,Z5455,Z531,Z531⟩,⟨(R u65 Z1694 65),Z7078,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2463,Z3617⟩,⟨⟨Z798,(R (R Z5697 u63 63) u127 127),Z798,Z798⟩,⟨Z1836,(R Z7518 u82 82),Z1836,Z1836⟩,(R u116 Z2698 116),Z3860⟩,⟨⟨(R Z1126 u94 94),(R (R Z5852 u63 63) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2047,Z7719,Z2047,Z2047⟩,(R Z2876 u127 127),(R (R Z4849 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5210,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R u29 Z1470 29) u61 61),(R Z6849 u68 68),(R (R u29 Z1470 29) u61 61),(R (R u29 Z1470 29) u61 61)⟩,Z2285,Z3359⟩,⟨⟨Z657,(R (R Z5498 u63 63) u127 127),Z657,Z657⟩,⟨Z1740,Z7268,Z1740,Z1740⟩,(R Z2506 u104 104),Z3665⟩,⟨⟨(R u65 Z853 65),Z5733,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u109 Z1908 109),(R (R Z7560 u82 82) u104 104),(R u109 Z1908 109),(R u109 Z1908 109)⟩,(R Z2744 u61 61),(R (R Z4740 u12 12) u76 76)⟩,⟨⟨(R u71 Z1165 71),(R Z6716 u68 68),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z7750 u28 28),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R u57 Z2945 57),(R (R Z4870 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R (R Z4902 u12 12) u63 63) u76 76) u127 127),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1223,(R (R Z6779 u68 68) u82 82),Z1223,Z1223⟩,⟨Z2189,(R Z7798 u104 104),Z2189,Z2189⟩,(R u121 Z3046 121)⟩,⟨⟨(R u1 Z389 1),Z5274,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z6918 u82 82),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,(R u62 Z2364 62),Z3452⟩,⟨⟨(R u7 Z710 7),Z5615,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1764,Z7440,Z1764,Z1764⟩,(R Z2582 u52 52),Z3763⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z5771,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z1968,Z7614,Z1968,Z1968⟩,(R u62 Z2792 62),(R (R Z4781 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4984,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R Z6802 u68 68) u82 82),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,Z2236,(R u116 Z3117 116)⟩,⟨⟨(R u90 Z472 90),Z5431,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1652,(R Z6993 u28 28),Z1652,Z1652⟩,(R (R Z2425 u45 45) u63 63),Z3534⟩,⟨⟨(R u71 Z748 71),Z5659,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1816 u67 67),(R Z7494 u82 82),(R Z1816 u67 67),(R Z1816 u67 67)⟩,(R u116 Z2645 116),Z3827⟩,⟨⟨Z1077,(R (R Z5801 u63 63) u127 127),Z1077,Z1077⟩,⟨(R u7 Z1996 7),(R (R Z7692 u28 28) u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z2851 u63 63),(R (R Z4834 u12 12) u76 76)⟩⟩,⟨⟨⟨Z292,Z5018,Z292,Z292⟩,⟨Z1388,(R Z6833 u68 68),Z1388,Z1388⟩,Z2259,(R u126 Z3306 126)⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z5466,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R u65 Z1701 65),Z7179,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2477 u64 64),Z3632⟩,⟨⟨(R Z805 u76 76),(R (R Z5706 u63 63) u127 127),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1846,(R (R Z7527 u28 28) u82 82),Z1846,Z1846⟩,(R u116 Z2706 116),Z3864⟩,⟨⟨(R u7 Z1132 7),Z5858,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2056,(R Z7734 u28 28),Z2056,Z2056⟩,(R (R Z2899 u52 52) u64 64),(R (R Z4854 u12 12) u76 76)⟩⟩,⟨⟨⟨Z334,Z5238,Z334,Z334⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z6856 u68 68),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R Z2293 u76 76),Z3376⟩,⟨⟨Z676,(R (R Z5507 u63 63) u127 127),Z676,Z676⟩,⟨Z1746,Z7294,Z1746,Z1746⟩,(R u57 Z2516 57),Z3689⟩,⟨⟨(R u20 Z876 20),Z5740,(R u20 Z876 20),(R u20 Z876 20)⟩,⟨Z1924,Z7577,Z1924,Z1924⟩,Z2761,(R (R Z4745 u12 12) u76 76)⟩,⟨⟨(R u71 Z1172 71),(R Z6723 u68 68),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2159,(R (R Z7759 u28 28) u104 104),Z2159,Z2159⟩,(R u121 Z2956 121),(R (R (R (R Z4875 u12 12) u63 63) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4927,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1230 u84 84),(R Z6785 u68 68),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2207,(R Z7808 u104 104),Z2207,Z2207⟩,(R u121 Z3059 121)⟩,⟨⟨(R u65 Z415 65),Z5294,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1614,(R Z6932 u82 82),Z1614,Z1614⟩,(R u126 (R u109 Z2377 109) 126),Z3472⟩,⟨⟨(R u7 Z719 7),Z5633,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1787 u3 3),(R Z7447 u28 28),(R Z1787 u3 3),(R Z1787 u3 3)⟩,(R u116 Z2589 116),Z3780⟩,⟨⟨(R u29 Z1032 29),Z5776,(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R Z1973 u104 104),Z7634,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u126 Z2807 126),(R (R Z4802 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4990 u63 63) u127 127),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1341,(R Z6811 u68 68),Z1341,Z1341⟩,Z2240,(R u62 Z3192 62)⟩,⟨⟨Z484,Z5438,Z484,Z484⟩,⟨(R Z1656 u94 94),(R Z7017 u104 104),(R Z1656 u94 94),(R Z1656 u94 94)⟩,Z2432,Z3591⟩,⟨⟨Z774,Z5666,Z774,Z774⟩,⟨Z1820,(R Z7503 u82 82),Z1820,Z1820⟩,(R u116 Z2649 116),Z3831⟩,⟨⟨Z1098,Z5840,Z1098,Z1098⟩,⟨(R u71 Z2019 71),Z7697,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2857,(R (R Z4839 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5038,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1392,(R (R Z6839 u28 28) u68 68),Z1392,Z1392⟩,Z2270,Z3335⟩,⟨⟨(R (R Z621 u5 5) u45 45),Z5474,(R (R Z621 u5 5) u45 45),(R (R Z621 u5 5) u45 45)⟩,⟨Z1712,Z7216,Z1712,Z1712⟩,Z2487,Z3644⟩,⟨⟨(R Z809 u76 76),Z5711,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z7539 u82 82),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,(R u116 (R Z2715 u84 84) 116),Z3875⟩,⟨⟨(R u7 Z1143 7),(R (R Z5867 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2112 121),(R Z7738 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u116 Z2909 116),(R (R Z4859 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z5244,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1553,(R Z6860 u68 68),Z1553,Z1553⟩,(R u109 Z2332 109),Z3385⟩,⟨⟨Z683,Z5596,Z683,Z683⟩,⟨Z1752,(R Z7322 u28 28),Z1752,Z1752⟩,(R u121 Z2541 121),Z3708⟩,⟨⟨(R Z943 u3 3),Z5745,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1931,(R Z7588 u28 28),Z1931,Z1931⟩,(R Z2770 u125 125),(R (R Z4749 u12 12) u76 76)⟩,⟨⟨Z1182,(R Z6732 u68 68),Z1182,Z1182⟩,⟨Z2166,(R Z7765 u28 28),Z2166,Z2166⟩,(R u121 Z2963 121),(R (R Z4886 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4934,Z35,Z35⟩,⟨Z1235,(R (R Z6793 u68 68) u82 82),Z1235,Z1235⟩,⟨Z2221,(R Z7823 u104 104),Z2221,Z2221⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨(R u65 Z424 65),(R (R Z5302 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1637,(R Z6948 u82 82),Z1637,Z1637⟩,(R u126 Z2386 126),Z3505⟩,⟨⟨(R u7 Z725 7),(R (R Z5646 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1793,(R Z7452 u28 28),Z1793,Z1793⟩,Z2632,Z3786⟩,⟨⟨Z1056,Z5781,Z1056,Z1056⟩,⟨Z1977,(R Z7651 u28 28),Z1977,Z1977⟩,(R u126 Z2815 126),(R (R Z4811 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z5001 u63 63) u127 127),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1368,(R (R Z6819 u28 28) u68 68),Z1368,Z1368⟩,Z2244,(R u126 Z3202 126)⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z5447,(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨(R u1 Z1668 1),Z7064,(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R Z2452 u127 127),Z3613⟩,⟨⟨(R Z783 u12 12),Z5678,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1827,(R Z7513 u82 82),Z1827,Z1827⟩,(R u116 Z2693 116),Z3840⟩,⟨⟨Z1105,Z5847,Z1105,Z1105⟩,⟨Z2038,(R Z7707 u104 104),Z2038,Z2038⟩,(R Z2872 u127 127),(R (R Z4845 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z5053 u63 63) u127 127),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u90 Z1433 90),(R (R (R Z6843 u28 28) u68 68) u104 104),(R u90 Z1433 90),(R u90 Z1433 90)⟩,Z2276,Z3351⟩,⟨⟨(R (R Z646 u69 69) u93 93),Z5489,(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨Z1729,(R (R Z7252 u28 28) u104 104),Z1729,Z1729⟩,(R Z2502 u104 104),Z3653⟩,⟨⟨(R u1 Z817 1),(R (R Z5716 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u109 Z1899 109),(R Z7548 u82 82),(R u109 Z1899 109),(R u109 Z1899 109)⟩,Z2719,(R (R Z4734 u12 12) u76 76)⟩,⟨⟨(R u7 Z1149 7),(R (R Z5872 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R (R Z7743 u28 28) u104 104),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,(R u116 Z2922 116),(R (R Z4865 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z5254,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1558,(R Z6870 u68 68),Z1558,Z1558⟩,(R (R u109 Z2342 109) u125 125),Z3415⟩,⟨⟨Z693,Z5601,Z693,Z693⟩,⟨Z1756,(R Z7400 u82 82),Z1756,Z1756⟩,(R u121 Z2548 121),Z3729⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R Z5749 u63 63) u127 127),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1940,(R (R Z7592 u28 28) u104 104),Z1940,Z1940⟩,(R u62 Z2777 62),(R (R Z4772 u12 12) u76 76)⟩,⟨⟨(R u20 Z1195 20),(R Z6756 u68 68),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2175,Z7772,Z2175,Z2175⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4891 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4898 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1212,(R (R Z6769 u28 28) u68 68),Z1212,Z1212⟩,⟨(R Z2186 u122 122),(R Z7787 u104 104),(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z368 71),Z5265,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1600 u93 93),Z6888,(R Z1600 u93 93),(R Z1600 u93 93)⟩,Z2348,Z3430⟩,⟨⟨(R Z704 u94 94),Z5612,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1761,Z7419,Z1761,Z1761⟩,Z2566,Z3759⟩,⟨⟨(R u20 Z973 20),(R (R Z5760 u63 63) u127 127),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1955,(R Z7607 u104 104),Z1955,Z1955⟩,(R u62 Z2787 62),(R (R Z4778 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4965 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u121 Z1276 121),(R (R Z6799 u68 68) u82 82),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2230,(R u116 Z3106 116)⟩,⟨⟨Z436,Z5310,Z436,Z436⟩,⟨Z1649,Z6978,Z1649,Z1649⟩,(R u126 Z2394 126),Z3524⟩,⟨⟨(R u71 Z742 71),Z5653,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1813 u67 67),(R Z7469 u104 104),(R Z1813 u67 67),(R Z1813 u67 67)⟩,(R u116 Z2642 116),Z3823⟩,⟨⟨(R (R Z1074 u69 69) u93 93),(R (R Z5787 u63 63) u127 127),(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,⟨(R u7 Z1990 7),(R Z7688 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2826,(R (R Z4829 u12 12) u76 76)⟩⟩,⟨⟨⟨Z289,(R (R Z5011 u63 63) u127 127),Z289,Z289⟩,⟨Z1376,(R Z6830 u68 68),Z1376,Z1376⟩,Z2253,(R u126 Z3303 126)⟩,⟨⟨Z535,Z5457,Z535,Z535⟩,⟨(R u65 Z1695 65),(R Z7097 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2469,Z3618⟩,⟨⟨Z799,(R (R Z5701 u63 63) u127 127),Z799,Z799⟩,⟨(R Z1839 u52 52),(R (R Z7522 u28 28) u82 82),(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R u116 Z2700 116),Z3861⟩,⟨⟨(R (R Z1127 u82 82) u94 94),Z5855,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2052,(R Z7723 u104 104),Z2052,Z2052⟩,(R Z2877 u127 127),(R (R Z4850 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z5221 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R u29 Z1472 29) u61 61),(R (R Z6851 u68 68) u104 104),(R (R u29 Z1472 29) u61 61),(R (R u29 Z1472 29) u61 61)⟩,(R Z2290 u76 76),Z3372⟩,⟨⟨Z663,Z5501,Z663,Z663⟩,⟨Z1741,(R Z7273 u104 104),Z1741,Z1741⟩,Z2507,Z3672⟩,⟨⟨(R u65 Z854 65),Z5735,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u109 Z1911 109),(R Z7563 u82 82),(R u109 Z1911 109),(R u109 Z1911 109)⟩,Z2748,(R (R Z4741 u12 12) u76 76)⟩,⟨⟨(R u71 Z1167 71),(R (R Z6717 u68 68) u82 82),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2136,(R Z7751 u28 28),Z2136,Z2136⟩,(R u57 Z2947 57),(R (R Z4871 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z4903 u12 12) u63 63) u76 76) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1224,(R Z6780 u68 68),Z1224,Z1224⟩,⟨Z2194,Z7799,Z2194,Z2194⟩,(R u121 Z3047 121)⟩,⟨⟨(R u1 Z396 1),(R (R Z5276 u63 63) u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1604 u127 127),Z6919,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u62 Z2365 62),Z3469⟩,⟨⟨(R u7 Z713 7),(R (R Z5616 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1765,(R Z7444 u28 28),Z1765,Z1765⟩,Z2585,Z3775⟩,⟨⟨(R (R (R u20 Z995 20) u28 28) u52 52),Z5772,(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨Z1969,(R Z7623 u104 104),Z1969,Z1969⟩,(R u126 Z2800 126),(R (R Z4782 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4985,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z6805 u68 68) u82 82),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,Z2237,(R Z3120 u122 122)⟩,⟨⟨Z473,Z5432,Z473,Z473⟩,⟨(R Z1653 u94 94),(R Z6995 u28 28),(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R u109 Z2428 109),Z3572⟩,⟨⟨(R u71 Z749 71),(R (R Z5662 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1817 u67 67),(R Z7497 u82 82),(R Z1817 u67 67),(R Z1817 u67 67)⟩,(R u116 Z2646 116),Z3828⟩,⟨⟨Z1079,Z5809,Z1079,Z1079⟩,⟨(R u7 Z1997 7),(R Z7693 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2852,(R (R Z4836 u12 12) u76 76)⟩⟩,⟨⟨⟨Z293,Z5019,Z293,Z293⟩,⟨Z1389,(R (R Z6834 u68 68) u104 104),Z1389,Z1389⟩,(R Z2264 u12 12),(R Z3315 u127 127)⟩,⟨⟨(R (R Z544 u67 67) u76 76),Z5469,(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨(R u65 Z1703 65),(R Z7192 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2480 u64 64),Z3633⟩,⟨⟨(R Z806 u76 76),(R (R Z5707 u63 63) u127 127),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u116 Z1847 116),(R (R Z7530 u28 28) u82 82),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u116 Z2709 116),Z3866⟩,⟨⟨(R u7 Z1137 7),(R (R Z5861 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2083,(R Z7735 u28 28),Z2083,Z2083⟩,(R (R Z2900 u52 52) u64 64),(R (R Z4856 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5240,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u62 Z1515 62),(R Z6857 u68 68),(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R Z2294 u76 76),Z3378⟩,⟨⟨Z678,(R (R Z5508 u63 63) u127 127),Z678,Z678⟩,⟨Z1749,(R Z7297 u28 28),Z1749,Z1749⟩,(R u57 Z2518 57),Z3691⟩,⟨⟨(R u20 Z877 20),Z5741,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1925,(R Z7578 u28 28),Z1925,Z1925⟩,(R Z2766 u125 125),(R (R Z4746 u12 12) u76 76)⟩,⟨⟨(R u71 Z1174 71),(R Z6724 u68 68),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2160,(R (R Z7760 u28 28) u104 104),Z2160,Z2160⟩,(R u121 Z2957 121),(R (R Z4883 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4931,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1231 u84 84),(R Z6786 u68 68),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2216,(R Z7811 u104 104),Z2216,Z2216⟩,(R u121 Z3060 121)⟩,⟨⟨(R u65 Z418 65),(R (R Z5297 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1628 u28 28) u64 64),Z6933,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R u126 (R u109 Z2380 109) 126),Z3475⟩,⟨⟨(R u7 Z720 7),Z5636,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1788 u3 3),(R (R Z7448 u28 28) u104 104),(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R u116 Z2598 116),Z3782⟩,⟨⟨(R u29 Z1041 29),Z5777,(R u29 Z1041 29),(R u29 Z1041 29)⟩,⟨(R Z1974 u104 104),Z7639,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u126 Z2809 126),(R (R Z4803 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),Z4991,(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨Z1358,(R (R Z6813 u68 68) u104 104),Z1358,Z1358⟩,Z2241,(R u62 Z3193 62)⟩,⟨⟨(R u90 Z485 90),(R (R Z5442 u63 63) u127 127),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R Z1658 u94 94),(R Z7054 u82 82),(R Z1658 u94 94),(R Z1658 u94 94)⟩,Z2434,Z3593⟩,⟨⟨(R Z779 u12 12),Z5670,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1822,(R Z7508 u82 82),Z1822,Z1822⟩,Z2651,Z3833⟩,⟨⟨Z1099,(R (R Z5842 u63 63) u127 127),Z1099,Z1099⟩,⟨(R u71 Z2021 71),Z7701,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2858,(R (R Z4840 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5039,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1393,(R (R Z6840 u28 28) u68 68),Z1393,Z1393⟩,Z2271,Z3337⟩,⟨⟨(R u109 Z629 109),Z5476,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1723,(R Z7217 u28 28),Z1723,Z1723⟩,Z2490,Z3645⟩,⟨⟨(R Z810 u76 76),Z5712,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1871,(R (R Z7541 u82 82) u104 104),Z1871,Z1871⟩,(R u116 (R Z2716 u84 84) 116),Z3876⟩,⟨⟨(R u7 Z1145 7),(R (R Z5868 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z7740 u28 28),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,(R u116 Z2911 116),(R (R Z4861 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z5245,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u29 Z1554 29),(R Z6862 u68 68),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u109 Z2334 109),Z3386⟩,⟨⟨Z687,(R (R Z5597 u63 63) u127 127),Z687,Z687⟩,⟨Z1753,(R (R Z7357 u28 28) u104 104),Z1753,Z1753⟩,(R u121 Z2542 121),Z3710⟩,⟨⟨Z954,(R (R Z5746 u63 63) u127 127),Z954,Z954⟩,⟨Z1936,(R Z7589 u28 28),Z1936,Z1936⟩,(R Z2771 u125 125),(R (R (R (R Z4750 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R u20 Z1187 20),(R Z6733 u68 68),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2169,(R Z7767 u28 28),Z2169,Z2169⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4887 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4935,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R (R Z6794 u68 68) u82 82),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2222,(R Z7834 u104 104),Z2222,Z2222⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨(R u65 Z427 65),Z5303,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1638,(R Z6950 u82 82),Z1638,Z1638⟩,(R u126 Z2388 126),Z3512⟩,⟨⟨(R u71 Z733 71),(R (R Z5649 u63 63) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1794,Z7457,Z1794,Z1794⟩,(R Z2634 u52 52),Z3789⟩,⟨⟨Z1062,(R (R Z5782 u63 63) u127 127),Z1062,Z1062⟩,⟨(R u7 Z1981 7),Z7656,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z2816 126),(R (R (R (R Z4812 u12 12) u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z5002,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1369,(R Z6821 u68 68),Z1369,Z1369⟩,Z2245,(R u126 Z3207 126)⟩,⟨⟨(R (R Z515 u3 3) u12 12),Z5451,(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨(R u1 Z1672 1),(R Z7068 u82 82),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2454,Z3614⟩,⟨⟨Z787,(R (R Z5679 u63 63) u127 127),Z787,Z787⟩,⟨Z1829,(R Z7515 u82 82),Z1829,Z1829⟩,(R u116 Z2694 116),Z3854⟩,⟨⟨Z1118,Z5848,Z1118,Z1118⟩,⟨Z2041,Z7708,Z2041,Z2041⟩,(R Z2873 u127 127),(R (R Z4846 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5055 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z6844 u28 28) u68 68),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,Z2279,Z3352⟩,⟨⟨Z652,Z5490,Z652,Z652⟩,⟨Z1734,(R Z7256 u28 28),Z1734,Z1734⟩,Z2503,Z3656⟩,⟨⟨(R u1 Z823 1),Z5718,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u109 Z1902 109),(R Z7551 u82 82),(R u109 Z1902 109),(R u109 Z1902 109)⟩,Z2735,(R (R Z4736 u12 12) u76 76)⟩,⟨⟨(R u71 Z1158 71),(R Z6409 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2123 121),(R Z7744 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z2928 u104 104),(R (R Z4866 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z5255,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u29 Z1564 29),(R (R Z6874 u68 68) u104 104),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R (R u109 Z2344 109) u125 125),Z3422⟩,⟨⟨Z696,Z5604,Z696,Z696⟩,⟨Z1757,(R Z7407 u82 82),Z1757,Z1757⟩,(R u121 Z2550 121),Z3732⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R Z5751 u63 63) u127 127),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1942,(R Z7593 u28 28),Z1942,Z1942⟩,(R u62 Z2780 62),(R (R Z4773 u12 12) u76 76)⟩,⟨⟨Z1197,(R Z6757 u68 68),Z1197,Z1197⟩,⟨Z2177,Z7775,Z2177,Z2177⟩,Z3018,(R (R Z4892 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R Z4900 u12 12) u63 63) u76 76) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1217,(R Z6771 u68 68),Z1217,Z1217⟩,⟨(R Z2187 u122 122),(R Z7790 u104 104),(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u57 Z3033 57)⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R (R Z5267 u63 63) u127 127),(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z6891 u28 28),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,(R u62 Z2360 62),Z3441⟩,⟨⟨Z705,Z5613,Z705,Z705⟩,⟨Z1762,Z7430,Z1762,Z1762⟩,Z2579,Z3760⟩,⟨⟨(R u20 Z976 20),Z5768,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1956,Z7608,Z1956,Z1956⟩,(R u62 Z2789 62),(R (R Z4779 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4980,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u121 Z1277 121),(R (R Z6800 u68 68) u82 82),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2232,(R u116 Z3114 116)⟩,⟨⟨Z440,(R (R Z5311 u63 63) u127 127),Z440,Z440⟩,⟨Z1650,Z6983,Z1650,Z1650⟩,Z2401,Z3525⟩,⟨⟨(R u71 Z745 71),Z5656,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1814 u67 67),(R Z7479 u104 104),(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u116 Z2643 116),Z3824⟩,⟨⟨(R (R Z1075 u69 69) u93 93),(R (R Z5788 u63 63) u127 127),(R (R Z1075 u69 69) u93 93),(R (R Z1075 u69 69) u93 93)⟩,⟨(R u7 Z1993 7),(R Z7690 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R Z2849 u63 63),(R (R Z4831 u12 12) u76 76)⟩⟩,⟨⟨⟨Z290,Z5014,Z290,Z290⟩,⟨Z1378,(R Z6831 u68 68),Z1378,Z1378⟩,Z2254,(R u126 Z3304 126)⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z5459,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R u65 Z1698 65),(R Z7163 u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2472,Z3619⟩,⟨⟨Z800,Z5702,Z800,Z800⟩,⟨(R Z1842 u52 52),(R (R Z7524 u28 28) u82 82),(R Z1842 u52 52),(R Z1842 u52 52)⟩,(R u116 Z2703 116),Z3862⟩,⟨⟨(R (R Z1128 u82 82) u94 94),(R (R Z5856 u63 63) u127 127),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨Z2053,Z7729,Z2053,Z2053⟩,Z2878,(R (R Z4852 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5236,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z6852 u68 68),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R Z2291 u76 76),Z3373⟩,⟨⟨Z666,(R (R Z5502 u63 63) u127 127),Z666,Z666⟩,⟨Z1743,(R Z7283 u104 104),Z1743,Z1743⟩,(R u57 Z2509 57),Z3675⟩,⟨⟨(R u65 Z856 65),(R (R Z5737 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u109 Z1914 109),(R Z7568 u28 28),(R u109 Z1914 109),(R u109 Z1914 109)⟩,Z2755,(R (R Z4742 u12 12) u76 76)⟩,⟨⟨(R u71 Z1169 71),(R Z6719 u68 68),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2141,(R Z7753 u28 28),Z2141,Z2141⟩,(R (R u57 Z2948 57) u61 61),(R (R Z4872 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4922,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1228,(R Z6782 u68 68),Z1228,Z1228⟩,⟨Z2196,(R Z7803 u104 104),Z2196,Z2196⟩,(R u121 Z3048 121)⟩,⟨⟨(R u1 Z398 1),(R (R Z5284 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z6922 u28 28),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,(R u62 Z2367 62),Z3470⟩,⟨⟨(R u7 Z714 7),Z5618,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1771,(R Z7445 u28 28),Z1771,Z1771⟩,(R Z2586 u52 52),Z3776⟩,⟨⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R (R Z5773 u63 63) u127 127),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R Z1971 u104 104),Z7629,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u126 Z2803 126),(R (R (R (R Z4783 u12 12) u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4986,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R Z6808 u28 28) u68 68),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,Z2238,(R u62 Z3189 62)⟩,⟨⟨(R u90 Z476 90),Z5433,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R Z1654 u94 94),(R (R Z6996 u28 28) u104 104),(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R u109 Z2429 109),Z3579⟩,⟨⟨(R u71 Z751 71),Z5663,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1818,(R Z7501 u82 82),Z1818,Z1818⟩,(R u116 Z2647 116),Z3829⟩,⟨⟨Z1082,(R (R Z5810 u63 63) u127 127),Z1082,Z1082⟩,⟨(R u71 Z2016 71),(R Z7694 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2854,(R (R (R (R Z4837 u12 12) u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z5020 u63 63) u127 127),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1390,(R Z6835 u68 68),Z1390,Z1390⟩,(R Z2267 u12 12),Z3327⟩,⟨⟨(R Z545 u67 67),Z5470,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u65 Z1704 65),Z7193,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2481,Z3635⟩,⟨⟨(R Z807 u76 76),Z5708,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u116 Z1852 116),(R Z7535 u82 82),(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u116 Z2713 116),Z3868⟩,⟨⟨(R u7 Z1139 7),(R (R Z5862 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2086 57),(R (R Z7736 u28 28) u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R Z2904 u52 52) u64 64),(R (R Z4857 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5242,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u62 Z1516 62),(R (R Z6858 u68 68) u104 104),(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R u109 Z2325 109),Z3382⟩,⟨⟨Z679,Z5588,Z679,Z679⟩,⟨Z1750,Z7298,Z1750,Z1750⟩,(R u121 Z2535 121),Z3696⟩,⟨⟨Z917,(R (R Z5742 u63 63) u127 127),Z917,Z917⟩,⟨Z1928,Z7581,Z1928,Z1928⟩,(R Z2767 u125 125),(R (R Z4747 u12 12) u76 76)⟩,⟨⟨(R u71 Z1175 71),(R (R Z6726 u68 68) u104 104),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2161,(R (R Z7762 u28 28) u104 104),Z2161,Z2161⟩,(R u121 Z2961 121),(R (R Z4884 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4932,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1233 u84 84),(R (R Z6788 u68 68) u104 104),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2217,Z7814,Z2217,Z2217⟩,(R Z3069 u127 127)⟩,⟨⟨(R u65 Z421 65),Z5299,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z6936 u28 28),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,(R u126 (R u109 Z2382 109) 126),Z3500⟩,⟨⟨(R u7 Z722 7),(R (R Z5637 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1791 u3 3),(R Z7449 u28 28),(R Z1791 u3 3),(R Z1791 u3 3)⟩,(R (R Z2611 u82 82) u122 122),Z3783⟩,⟨⟨(R Z1046 u5 5),(R (R Z5778 u63 63) u127 127),(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨Z1975,(R (R Z7647 u28 28) u104 104),Z1975,Z1975⟩,(R u126 Z2812 126),(R (R Z4804 u12 12) u76 76)⟩⟩,⟨⟨⟨Z247,Z4992,Z247,Z247⟩,⟨(R Z1363 u28 28),(R Z6814 u68 68),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2242,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R u90 Z486 90),Z5443,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u1 Z1663 1),Z7055,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u109 Z2438 109),Z3594⟩,⟨⟨(R Z780 u12 12),(R (R Z5671 u63 63) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1823,(R Z7511 u82 82),Z1823,Z1823⟩,Z2656,Z3835⟩,⟨⟨Z1100,Z5843,Z1100,Z1100⟩,⟨(R u71 Z2022 71),Z7704,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2863,(R (R Z4842 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z5041 u63 63) u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u90 Z1421 90),(R (R Z6841 u28 28) u68 68),(R u90 Z1421 90),(R u90 Z1421 90)⟩,Z2273,Z3339⟩,⟨⟨(R u109 Z632 109),Z5479,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1724,(R Z7248 u28 28),Z1724,Z1724⟩,Z2493,Z3647⟩,⟨⟨Z811,Z5714,Z811,Z811⟩,⟨(R (R Z1893 u5 5) u45 45),(R Z7542 u82 82),(R (R Z1893 u5 5) u45 45),(R (R Z1893 u5 5) u45 45)⟩,(R u116 (R Z2717 u84 84) 116),Z3877⟩,⟨⟨(R u7 Z1146 7),(R (R Z5870 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2117 121),(R Z7741 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z2913,(R (R Z4862 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z5246 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u29 Z1555 29),(R (R Z6864 u68 68) u104 104),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u109 Z2336 109),Z3388⟩,⟨⟨Z689,Z5598,Z689,Z689⟩,⟨Z1754,(R Z7378 u104 104),Z1754,Z1754⟩,(R u121 Z2544 121),Z3712⟩,⟨⟨Z956,Z5747,Z956,Z956⟩,⟨Z1937,(R Z7590 u28 28),Z1937,Z1937⟩,Z2772,(R (R Z4769 u12 12) u76 76)⟩,⟨⟨Z1191,(R Z6744 u68 68),Z1191,Z1191⟩,⟨Z2171,Z7769,Z2171,Z2171⟩,(R u62 (R u57 Z2966 57) 62),(R (R (R (R Z4888 u12 12) u63 63) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4936 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z6795 u68 68) u82 82),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,Z2223,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u65 Z428 65),(R (R Z5306 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1639,(R Z6955 u82 82),Z1639,Z1639⟩,(R u126 Z2390 126),Z3515⟩,⟨⟨(R u71 Z736 71),Z5650,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1799,Z7461,Z1799,Z1799⟩,(R Z2635 u52 52),Z3803⟩,⟨⟨(R (R Z1070 u69 69) u93 93),Z5783,(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,⟨(R u7 Z1984 7),Z7659,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z2818 126),(R (R Z4826 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5005,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1372,(R Z6825 u68 68),Z1372,Z1372⟩,Z2247,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R (R Z518 u3 3) u12 12),(R (R Z5453 u63 63) u127 127),(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨(R u65 Z1689 65),Z7069,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2459,Z3615⟩,⟨⟨Z788,Z5691,Z788,Z788⟩,⟨Z1831,(R Z7516 u82 82),Z1831,Z1831⟩,(R u116 Z2695 116),Z3858⟩,⟨⟨(R (R Z1123 u82 82) u94 94),(R (R Z5849 u63 63) u127 127),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨Z2042,(R Z7713 u104 104),Z2042,Z2042⟩,Z2874,(R (R Z4847 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z5056 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u29 Z1461 29),(R (R Z6847 u28 28) u68 68),(R u29 Z1461 29),(R u29 Z1461 29)⟩,Z2280,Z3353⟩,⟨⟨Z653,Z5491,Z653,Z653⟩,⟨Z1735,Z7265,Z1735,Z1735⟩,(R Z2504 u104 104),Z3661⟩,⟨⟨(R u65 Z849 65),(R (R Z5724 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1903,(R Z7553 u82 82),Z1903,Z1903⟩,(R Z2740 u61 61),(R (R Z4738 u12 12) u76 76)⟩,⟨⟨(R u71 Z1161 71),(R Z6713 u68 68),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2125 121),(R Z7748 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2939 57),(R (R (R (R Z4867 u12 12) u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u7 Z344 7),(R (R Z5257 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1578 u63 63),(R Z6878 u68 68),(R Z1578 u63 63),(R Z1578 u63 63)⟩,(R (R u109 Z2345 109) u125 125),Z3425⟩,⟨⟨(R Z701 u94 94),(R (R Z5607 u63 63) u127 127),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1758,Z7412,Z1758,Z1758⟩,(R u121 Z2551 121),Z3750⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5752 u63 63) u127 127),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1945,(R Z7594 u28 28),Z1945,Z1945⟩,(R u62 Z2781 62),(R (R Z4774 u12 12) u76 76)⟩,⟨⟨(R u20 Z1199 20),(R (R Z6759 u68 68) u104 104),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2180,(R Z7777 u104 104),Z2180,Z2180⟩,(R u57 Z3020 57),(R (R (R (R Z4893 u12 12) u63 63) u76 76) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4901 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1222,(R Z6775 u68 68),Z1222,Z1222⟩,⟨(R Z2188 u122 122),Z7793,(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R u57 Z3034 57)⟩,⟨⟨Z387,Z5273,Z387,Z387⟩,⟨(R (R Z1602 u93 93) u127 127),Z6897,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,(R u62 Z2362 62),Z3443⟩,⟨⟨(R u7 Z707 7),Z5614,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1763,(R Z7434 u28 28),Z1763,Z1763⟩,(R Z2581 u52 52),Z3762⟩,⟨⟨(R u20 Z982 20),Z5769,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1957,(R Z7613 u104 104),Z1957,Z1957⟩,(R u62 Z2790 62),(R (R Z4780 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4981,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u90 Z1317 90),(R (R (R Z6801 u68 68) u82 82) u104 104),(R u90 Z1317 90),(R u90 Z1317 90)⟩,Z2233,(R u116 Z3115 116)⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z5312 u63 63) u127 127),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1651,Z6988,Z1651,Z1651⟩,(R Z2423 u45 45),Z3528⟩,⟨⟨(R u71 Z746 71),Z5658,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1815 u67 67),(R (R Z7491 u28 28) u82 82),(R Z1815 u67 67),(R Z1815 u67 67)⟩,(R u116 Z2644 116),Z3825⟩,⟨⟨Z1076,Z5800,Z1076,Z1076⟩,⟨(R u7 Z1995 7),(R Z7691 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z2850 u63 63),(R (R Z4832 u12 12) u76 76)⟩⟩,⟨⟨⟨Z291,Z5017,Z291,Z291⟩,⟨Z1379,(R Z6832 u68 68),Z1379,Z1379⟩,Z2256,(R u126 Z3305 126)⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R (R Z5463 u63 63) u127 127),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R u65 Z1700 65),Z7173,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2475 u64 64),Z3620⟩,⟨⟨Z804,(R (R Z5704 u63 63) u127 127),Z804,Z804⟩,⟨(R Z1844 u52 52),(R (R Z7525 u28 28) u82 82),(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u116 Z2704 116),Z3863⟩,⟨⟨Z1129,Z5857,Z1129,Z1129⟩,⟨Z2055,(R Z7733 u28 28),Z2055,Z2055⟩,Z2888,(R (R Z4853 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z5237,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z6855 u68 68),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R Z2292 u76 76),Z3375⟩,⟨⟨Z667,(R (R Z5505 u63 63) u127 127),Z667,Z667⟩,⟨Z1744,(R Z7293 u82 82),Z1744,Z1744⟩,(R u57 Z2512 57),Z3677⟩,⟨⟨(R Z859 u82 82),Z5739,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R Z1920 u69 69),Z7569,(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z2757,(R (R Z4744 u12 12) u76 76)⟩,⟨⟨(R u71 Z1171 71),(R Z6720 u68 68),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2157,(R (R Z7754 u28 28) u104 104),Z2157,Z2157⟩,(R u121 Z2955 121),(R (R Z4874 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4924,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1229 u84 84),(R (R Z6783 u28 28) u68 68),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2198,Z7804,Z2198,Z2198⟩,(R u121 Z3058 121)⟩,⟨⟨(R u1 Z405 1),Z5293,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1606,Z6928,Z1606,Z1606⟩,(R u62 Z2368 62),Z3471⟩,⟨⟨(R u7 Z716 7),(R (R Z5624 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1773,(R Z7446 u28 28),Z1773,Z1773⟩,(R u116 Z2587 116),Z3778⟩,⟨⟨Z1023,Z5775,Z1023,Z1023⟩,⟨(R Z1972 u104 104),(R Z7633 u28 28),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u126 Z2806 126),(R (R Z4801 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z4987,(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R Z6810 u68 68),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,Z2239,(R u62 Z3191 62)⟩,⟨⟨(R u90 Z483 90),Z5434,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R Z1655 u94 94),(R Z7000 u28 28),(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R u109 Z2431 109),Z3589⟩,⟨⟨Z758,Z5665,Z758,Z758⟩,⟨Z1819,(R (R Z7502 u28 28) u82 82),Z1819,Z1819⟩,(R u116 Z2648 116),Z3830⟩,⟨⟨Z1088,Z5839,Z1088,Z1088⟩,⟨(R u71 Z2018 71),(R Z7696 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2855,(R (R Z4838 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z5028 u63 63) u127 127),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1391,(R Z6838 u68 68),Z1391,Z1391⟩,Z2269,Z3328⟩,⟨⟨Z599,(R (R Z5472 u63 63) u127 127),Z599,Z599⟩,⟨Z1706,(R (R Z7205 u28 28) u82 82),Z1706,Z1706⟩,Z2486,Z3642⟩,⟨⟨Z808,Z5710,Z808,Z808⟩,⟨(R u116 Z1858 116),(R Z7538 u82 82),(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u116 (R Z2714 u84 84) 116),Z3874⟩,⟨⟨(R u7 Z1141 7),Z5864,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2105 u45 45),(R Z7737 u28 28),(R Z2105 u45 45),(R Z2105 u45 45)⟩,(R u116 Z2905 116),(R (R (R (R Z4858 u12 12) u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5243,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u62 Z1520 62),(R Z6859 u68 68),(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u109 Z2330 109),Z3384⟩,⟨⟨Z680,Z5591,Z680,Z680⟩,⟨Z1751,Z7303,Z1751,Z1751⟩,(R u121 Z2538 121),Z3706⟩,⟨⟨(R u20 Z926 20),Z5743,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1929,Z7584,Z1929,Z1929⟩,(R Z2769 u125 125),(R (R Z4748 u12 12) u76 76)⟩,⟨⟨Z1177,(R Z6727 u68 68),Z1177,Z1177⟩,⟨Z2162,(R Z7763 u28 28),Z2162,Z2162⟩,(R u121 Z2962 121),(R (R Z4885 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4933,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z1234 u84 84),(R Z6789 u68 68),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2220,Z7822,Z2220,Z2220⟩,Z3071⟩,⟨⟨(R u65 Z422 65),Z5300,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1632 u28 28) u64 64),Z6942,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,(R u126 (R u109 Z2384 109) 126),Z3501⟩,⟨⟨(R u7 Z723 7),(R (R Z5642 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1792,(R Z7450 u28 28),Z1792,Z1792⟩,Z2613,Z3784⟩,⟨⟨Z1053,Z5779,Z1053,Z1053⟩,⟨(R Z1976 u104 104),(R Z7648 u28 28),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u126 Z2813 126),(R (R Z4807 u12 12) u76 76)⟩⟩,⟨⟨⟨Z267,Z4995,Z267,Z267⟩,⟨(R Z1365 u28 28),(R Z6818 u68 68),(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2243,(R u126 Z3201 126)⟩,⟨⟨(R Z488 u76 76),Z5445,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u1 Z1666 1),(R Z7058 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u109 Z2440 109),Z3609⟩,⟨⟨Z782,Z5673,Z782,Z782⟩,⟨Z1825,(R (R Z7512 u28 28) u82 82),Z1825,Z1825⟩,Z2665,Z3839⟩,⟨⟨Z1102,(R (R Z5846 u63 63) u127 127),Z1102,Z1102⟩,⟨(R u71 Z2023 71),Z7705,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2864,(R (R Z4843 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z5050 u63 63) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u90 Z1424 90),(R (R Z6842 u28 28) u68 68),(R u90 Z1424 90),(R u90 Z1424 90)⟩,Z2274,Z3341⟩,⟨⟨(R u109 Z638 109),(R (R Z5480 u63 63) u127 127),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1726,(R Z7250 u28 28),Z1726,Z1726⟩,(R Z2501 u104 104),Z3651⟩,⟨⟨(R u1 Z814 1),Z5715,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1894 u5 5),(R (R Z7547 u82 82) u104 104),(R Z1894 u5 5),(R Z1894 u5 5)⟩,(R u116 (R Z2718 u84 84) 116),Z3881⟩,⟨⟨(R u7 Z1148 7),(R (R Z5871 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2119 121),(R Z7742 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u116 Z2917 116),(R (R Z4863 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z5251,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u29 Z1556 29),(R Z6865 u68 68),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u109 Z2339 109),Z3390⟩,⟨⟨Z691,Z5599,Z691,Z691⟩,⟨Z1755,(R Z7398 u82 82),Z1755,Z1755⟩,(R u121 Z2547 121),Z3713⟩,⟨⟨Z958,Z5748,Z958,Z958⟩,⟨Z1939,(R Z7591 u28 28),Z1939,Z1939⟩,(R u62 Z2774 62),(R (R Z4771 u12 12) u76 76)⟩,⟨⟨(R u20 Z1193 20),(R (R Z6754 u28 28) u68 68),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2173,(R Z7771 u104 104),Z2173,Z2173⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4890 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4954,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R (R Z6796 u28 28) u68 68) u82 82),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,Z2224,(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨⟨(R u65 Z430 65),Z5307,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1640,(R Z6961 u28 28),Z1640,Z1640⟩,(R u126 Z2391 126),Z3517⟩,⟨⟨(R u71 Z739 71),(R (R Z5651 u63 63) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1805,(R Z7463 u104 104),Z1805,Z1805⟩,(R Z2637 u52 52),Z3805⟩,⟨⟨(R Z1072 u69 69),Z5784,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u7 Z1986 7),(R Z7662 u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2821,(R (R Z4827 u12 12) u76 76)⟩⟩,⟨⟨⟨Z287,Z5009,Z287,Z287⟩,⟨Z1373,(R Z6828 u68 68),Z1373,Z1373⟩,Z2248,(R u126 Z3301 126)⟩,⟨⟨(R Z519 u3 3),Z5454,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u65 Z1692 65),(R Z7072 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2461,Z3616⟩,⟨⟨Z794,(R (R Z5692 u63 63) u127 127),Z794,Z794⟩,⟨Z1833,(R (R Z7517 u82 82) u104 104),Z1833,Z1833⟩,(R u116 Z2697 116),Z3859⟩,⟨⟨(R (R Z1124 u82 82) u94 94),(R (R Z5851 u63 63) u127 127),(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨Z2044,Z7714,Z2044,Z2044⟩,(R Z2875 u127 127),(R (R (R (R Z4848 u12 12) u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5209,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R u29 Z1469 29) u61 61),(R Z6848 u68 68),(R (R u29 Z1469 29) u61 61),(R (R u29 Z1469 29) u61 61)⟩,Z2282,Z3355⟩,⟨⟨Z654,(R (R Z5493 u63 63) u127 127),Z654,Z654⟩,⟨Z1739,(R Z7267 u104 104),Z1739,Z1739⟩,(R Z2505 u104 104),Z3663⟩,⟨⟨(R u65 Z851 65),Z5732,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u109 Z1905 109),(R (R Z7557 u82 82) u104 104),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z2741 u61 61),(R (R Z4739 u12 12) u76 76)⟩,⟨⟨(R u71 Z1163 71),(R Z6715 u68 68),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R Z7749 u28 28) u104 104),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R u57 Z2940 57),(R (R Z4869 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z362 71),Z5262,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1584,(R Z6880 u68 68),Z1584,Z1584⟩,(R (R u109 Z2346 109) u125 125),Z3427⟩,⟨⟨(R Z702 u94 94),Z5608,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1759,(R Z7413 u28 28),Z1759,Z1759⟩,Z2556,Z3753⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z5754,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1949,(R Z7596 u28 28),Z1949,Z1949⟩,(R u62 Z2783 62),(R (R Z4775 u12 12) u76 76)⟩,⟨⟨(R u20 Z1200 20),(R Z6760 u68 68),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R Z2183 u122 122),Z7778,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u57 Z3021 57),(R (R Z4896 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24517 ok24517)
