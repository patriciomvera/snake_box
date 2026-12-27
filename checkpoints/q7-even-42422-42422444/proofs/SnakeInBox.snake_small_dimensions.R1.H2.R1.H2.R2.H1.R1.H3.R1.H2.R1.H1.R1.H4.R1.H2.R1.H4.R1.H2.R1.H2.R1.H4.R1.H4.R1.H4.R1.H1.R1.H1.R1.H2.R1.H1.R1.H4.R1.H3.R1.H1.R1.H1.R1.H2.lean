import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s16312 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008923972329013334) (lf 90117) (lf 90117)) (node (lf 15369674949) (lf 8560262124484747264048) (lf 15369674949) (lf 15369674949)) (lf 131407277777095) (lf 125351036895239)) (node (node (lf 385035) (lf 7674539163777948139528) (lf 385035) (lf 385035)) (lf 15906513037) (lf 991351) (lf 116558702215196)) (node (node (lf 18143888187405) (lf 792710503452639244) (lf 18143888187405) (lf 18143888187405)) (lf 103367511432038939215151174) (lf 3178785) (lf 8043735273822407524396)) (node (node (lf 15906218125) (lf 8191246163922941165590) (lf 15906218125) (lf 15906218125)) (lf 6510338127) (lf 3457387) (lf 1008916274136809536))) (node (node (node (lf 1597579) (lf 126458870415456) (lf 1597579) (lf 1597579)) (node (lf 8486466157489772093574) (lf 8191327255104513048646) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 128108608659657) (lf 119854821228551)) (node (node (lf 3288473613) (lf 7305658325498614562824) (lf 3288473613) (lf 3288473613)) (lf 14966989007) (lf 761917) (lf 125351036895272)) (node (node (lf 35736342749213) (lf 7674737324360576057356) (lf 35736342749213) (lf 35736342749213)) (lf 66526963769431) (lf 3359031) (lf 8634085127377715462188)) (node (node (lf 1450156) (lf 891803990382395424) (lf 1450156) (lf 1450156)) (lf 1004422578034032798) (lf 3506553) (lf 1008926169741606976))) (node (node (node (lf 1613957) (lf 6124949611188743929864) (lf 1613957) (lf 1613957)) (lf 57730333745221) (lf 7315742765) (lf 954848888546983964)) (node (node (lf 115459056910483) (lf 891817188951375880) (lf 115459056910483) (lf 115459056910483)) (lf 1008921229322158224) (lf 3350935) (lf 117655797940264)) (node (node (lf 1417349) (lf 999890383049900052) (lf 1417349) (lf 1417349)) (lf 1008925627905638600) (lf 3195211) (lf 954873077803057206)) (node (node (lf 4362575917) (lf 1044943972181000224) (lf 4362575917) (lf 4362575917)) (lf 1859683) (lf 3539327) (lf 8412679177889687191624))) (node (node (node (lf 221195) (lf 972852292208459784) (lf 221195) (lf 221195)) (lf 12175328513094792527882) (lf 16040935630) (lf 10469425180)) (node (node (lf 1269787) (lf 8560199052099731406856) (lf 1269787) (lf 1269787)) (lf 1744981) (lf 3260687) (lf 1026915279751790636)) (node (node (lf 1333122667527872520) (lf 1044953867785797652) (lf 1333122667527872520) (lf 1333122667527872520)) (lf 6241820701) (lf 3490139) (lf 1026940568519524406)) (node (node (lf 13624729795) (lf 8191291208715307974694) (lf 13624729795) (lf 13624729795)) (lf 13134604257418583777378) (lf 116557292929064) (lf 981901275053113428)))) (node (node (node (node (lf 155659) (lf 14362280022) (lf 155659) (lf 155659)) (node (lf 8412670170696942895236) (lf 972886383914582086) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 9076843046387410583718) (lf 1105984)) (node (node (lf 81605370723245044590002182) (lf 792708304429383688) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 1062963874826322060) (lf 974951) (lf 123155772080156)) (node (node (lf 120956816408716) (lf 7231871351402665394188) (lf 120956816408716) (lf 120956816408716)) (lf 135804653084887) (lf 3326241) (lf 116559775957036)) (node (node (lf 7449485359) (lf 8560262110191096102934) (lf 7449485359) (lf 7449485359)) (lf 6376087583) (lf 3309935) (lf 963886874261880896))) (node (node (node (lf 7158066364012550996100) (lf 128658162139236) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 48933166964805) (lf 8560289163674697580624) (lf 48933166964805) (lf 48933166964805)) (lf 15638233288) (lf 123153356161035)) (node (node (lf 5435957257) (lf 8560036922513145774088) (lf 5435957257) (lf 5435957257)) (lf 16040714439) (lf 1941725) (lf 119852807749672)) (node (node (lf 53330676293649) (lf 882787994900283412) (lf 53330676293649) (lf 53330676293649)) (lf 66526426865737) (lf 3408193) (lf 1026915281094344748)) (node (node (lf 3691405347) (lf 1044928579017981984) (lf 3691405347) (lf 3691405347)) (lf 53332689952801) (lf 3375485) (lf 119854821228608))) (node (node (node (lf 319495) (lf 7453115184498247565320) (lf 319495) (lf 319495)) (lf 48933703852041) (lf 1941739) (lf 7379472334386467536924)) (node (node (lf 10182981046450943836164) (lf 7305793433487435923464) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 6107619411) (lf 3178761) (lf 1053965465221333032)) (node (node (lf 30239321546787) (lf 936856480001851412) (lf 30239321546787) (lf 30239321546787)) (lf 12765561280206010400794) (lf 3342673) (lf 109959216431158)) (node (node (lf 175926223011888) (lf 855780697364103206) (lf 175926223011888) (lf 175926223011888)) (lf 7181459523) (lf 123154362793995) (lf 8412724213885960978504))) (node (node (node (lf 1269899) (lf 675614713043927048) (lf 1269899) (lf 1269899)) (lf 15772246211) (lf 974931) (lf 981870486714056732)) (node (node (lf 120407194837147) (lf 8560262102494514708488) (lf 120407194837147) (lf 120407194837147)) (lf 119311307530437) (lf 3195157) (lf 900814488306450476)) (node (node (lf 10994736874783047434250) (lf 891795194289324054) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 14832853149) (lf 3375457) (lf 1026943867054456886)) (node (node (lf 46734143692867) (lf 7453376411968333201450) (lf 46734143692867) (lf 46734143692867)) (lf 128108474425541) (lf 327687) (lf 1008922872817385556)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8634103167064992415834) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56630687883331) (lf 8560181070686570725444) (lf 56630687883331) (lf 56630687883331)) (lf 66527500755045) (lf 13422362635)) (node (node (lf 1302667) (lf 909801896485847048) (lf 1302667) (lf 1302667)) (lf 5436465227) (lf 7986667575) (lf 126454307012636)) (node (node (lf 6375612447) (lf 7305676342096147333132) (lf 6375612447) (lf 6375612447)) (lf 8191327264458147414166) (lf 3457321) (lf 8412679162496524402732)) (node (node (lf 26941189365801) (lf 7305658335394219212826) (lf 26941189365801) (lf 26941189365801)) (lf 123710025162959) (lf 3391859) (lf 1053958868151468096))) (node (node (node (lf 1409392645) (lf 15436021862) (lf 1409392645) (lf 1409392645)) (lf 57729796874311) (lf 13355938164705535475786) (lf 15435874315)) (node (node (lf 9731940489) (lf 7453250292487068925960) (lf 9731940489) (lf 9731940489)) (lf 53331750363153) (lf 25636552798) (lf 13422362664)) (node (node (lf 3422871587) (lf 999881586956746772) (lf 3422871587) (lf 3422871587)) (lf 14564384981) (lf 3457347) (lf 11543707692)) (node (node (lf 1396146124410372118) (lf 1044931877552914464) (lf 1396146124410372118) (lf 1396146124410372118)) (lf 123710025212121) (lf 3473789) (lf 1053967664244621376))) (node (node (node (lf 1368199) (lf 675614712372822024) (lf 1368199) (lf 1368199)) (lf 8560262142083443769540) (lf 1957999) (lf 94568469331996)) (node (node (lf 10256632915856606773254) (lf 8191237149027105013768) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 14698586323) (lf 3293449) (lf 15435874344)) (node (node (lf 88858040197222780681601030) (lf 999907975236206612) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 999920078253801626) (lf 3490133) (lf 1035944469373550646)) (node (node (lf 1597507) (lf 7305793449980110340134) (lf 1597507) (lf 1597507)) (lf 15369789603) (lf 954848891969896476) (lf 126457259802696))) (node (node (node (lf 9887580933094851559428) (lf 7674521149379438624776) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 14027415749) (lf 13651122103079349665842) (lf 7822320292945868685340)) (node (node (lf 14698143899) (lf 972854491231715340) (lf 14698143899) (lf 14698143899)) (lf 118761551708356) (lf 3211543) (lf 1008900880973955116)) (node (node (lf 1053936882281627786) (lf 7674593214670058078230) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 1810645) (lf 3514795) (lf 1053967664244621366)) (node (node (lf 13490495683) (lf 7674728336952530599984) (lf 13490495683) (lf 13490495683)) (lf 15638241477) (lf 9060679720) (lf 126458065109076)))) (node (node (node (node (lf 1597573) (lf 1053962167626055770) (lf 1597573) (lf 1597573)) (node (lf 98531217821735768159698950) (lf 7969903275824812474438) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 66527500738633) (lf 1026938372113596502)) (node (node (lf 1695903) (lf 6272640657369000624136) (lf 1695903) (lf 1695903)) (lf 6375989323) (lf 1693419988264583256) (lf 963864884028997672)) (node (node (lf 12819095707) (lf 8560081960708442816524) (lf 12819095707) (lf 12819095707)) (lf 53332287348821) (lf 3391789) (lf 8634058105779951190060)) (node (node (lf 35737416572945) (lf 7674737332057157451802) (lf 35737416572945) (lf 35737416572945)) (lf 8265145767599913156766) (lf 3408249) (lf 1026938369496236096))) (node (node (node (lf 1122437) (lf 1071953476190060592) (lf 1122437) (lf 1122437)) (lf 57729259986953) (lf 1071986469458493610) (lf 15704612970)) (node (node (lf 1543675923) (lf 7305703361494888349704) (lf 1543675923) (lf 1543675923)) (lf 15101206735) (lf 3252619) (lf 14227767336)) (node (node (lf 1859747) (lf 122052099178516) (lf 1859747) (lf 1859747)) (lf 123709622493385) (lf 3227975) (lf 125351036977206)) (node (node (lf 1556650) (lf 936856480001851424) (lf 1556650) (lf 1556650)) (lf 141302345441489) (lf 3383707) (lf 15704342592))) (node (node (node (lf 9740205138888510980100) (lf 882780298318872584) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 8560262142083443753096) (lf 7449927759) (lf 981870486713974812)) (node (node (lf 1237129) (lf 7969885227341442498568) (lf 1237129) (lf 1237129)) (lf 14430134467) (lf 3244301) (lf 94562295398444)) (node (node (lf 26940786663433) (lf 972891874627551252) (lf 26940786663433) (lf 26940786663433)) (lf 6241869909) (lf 3490135) (lf 1008923970718318646)) (node (node (lf 97322144410151951708749891) (lf 7969885243834116915238) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 15772442819) (lf 85770967646236) (lf 117661971955796))) (node (node (node (lf 10537246853) (lf 6125012661583527231496) (lf 10537246853) (lf 10537246853)) (lf 14832722117) (lf 16510632146) (lf 7896161312436369653788)) (node (node (lf 18143888236565) (lf 7674521151578461880332) (lf 18143888236565) (lf 18143888236565)) (lf 52232775721031) (lf 3326231) (lf 7896107278036934131756)) (node (node (lf 11068532865974057410602) (lf 7674728322658879438870) (lf 11068532865974057410602) (lf 11068532865974057410602)) (lf 53332690034775) (lf 3457381) (lf 15704342582)) (node (node (lf 14295834821) (lf 8191246178216592326704) (lf 14295834821) (lf 14295834821)) (lf 61029808136231) (lf 11543830572) (lf 8634058128869695373398))))) (node (node (node (node (node (lf 155653) (lf 8634103164865969160278) (lf 155653) (lf 155653)) (node (lf 14295801989) (lf 891820491110137924) (lf 14295801989) (lf 14295801989)) (lf 9076870068535266394310) (lf 1105974)) (node (node (lf 647179) (lf 8559982879317617229832) (lf 647179) (lf 647179)) (lf 14832672909) (lf 8121147495) (lf 8412679153700431380508)) (node (node (lf 33537319477269) (lf 891789696731185164) (lf 33537319477269) (lf 33537319477269)) (lf 103367511432038939215151126) (lf 3211553) (lf 8265096202707324796972)) (node (node (lf 1062946280693907596) (lf 7674755344256643710998) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 6510338079) (lf 3195245) (lf 1026930672914726976))) (node (node (node (lf 1335443) (lf 1053965466160939104) (lf 1335443) (lf 1335443)) (node (lf 8486466157489704943750) (lf 8560262136579375169606) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 128108541542600) (lf 1026943869403299936)) (node (node (lf 5435957261) (lf 7453232278088559411208) (lf 5435957261) (lf 5435957261)) (lf 16040730831) (lf 1711431637323710524) (lf 442408)) (node (node (lf 53330676293663) (lf 8191246158425383026700) (lf 53330676293663) (lf 53330676293663)) (lf 66526426882121) (lf 3408183) (lf 123156845821996)) (node (node (lf 11879678096) (lf 936839987327189024) (lf 11879678096) (lf 11879678096)) (lf 1843297) (lf 3539321) (lf 1026940568519524416))) (node (node (node (lf 1105927) (lf 6493884492663606050824) (lf 1105927) (lf 1105927)) (lf 48933166948361) (lf 7315693613) (lf 1008892084880736284)) (node (node (lf 46731190509587) (lf 909831587460890632) (lf 46731190509587) (lf 46731190509587)) (lf 1728595) (lf 3449251) (lf 14630469672)) (node (node (lf 1876141) (lf 882802288551657492) (lf 1876141) (lf 1876141)) (lf 1794139) (lf 3244363) (lf 963880277192015926)) (node (node (lf 4362575901) (lf 1044949469739221024) (lf 4362575901) (lf 4362575901)) (lf 6913040483) (lf 85770966892555) (lf 117661166649416))) (node (node (node (lf 352267) (lf 999873890375335944) (lf 352267) (lf 352267)) (lf 14698537163) (lf 16040902862) (lf 900805692213428252)) (node (node (lf 10404098780955983101962) (lf 7969930263337716285448) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 51133264076869) (lf 3293455) (lf 1053936877918666796)) (node (node (lf 1400875) (lf 1044957166320730132) (lf 1400875) (lf 1400875)) (lf 15101305051) (lf 3277151) (lf 1053962166686400566)) (node (node (lf 14161600707) (lf 8560226090190170095654) (lf 14161600707) (lf 14161600707)) (lf 13134604255219359170628) (lf 117656804573224) (lf 8412724220483030745172)))) (node (node (node (node (lf 286731) (lf 8412724223781565628506) (lf 286731) (lf 286731)) (node (lf 47833655337027) (lf 7674737355146901635140) (lf 47833655337027) (lf 47833655337027)) (lf 9076870068535266164902) (lf 524299)) (node (node (lf 1187979) (lf 104462731706376) (lf 1187979) (lf 1187979)) (lf 1062970472298791052) (lf 974935) (lf 8486529180390187106332)) (node (node (lf 120956816408716) (lf 7305658327697637818380) (lf 120956816408716) (lf 120956816408716)) (lf 118211661586583) (lf 3162407) (lf 954857687056285740)) (node (node (lf 3154468903) (lf 891797393312579610) (lf 3154468903) (lf 3154468903)) (lf 105784551419033653416149022) (lf 3342703) (lf 981901273039798336))) (node (node (node (lf 872488965) (lf 1053967665184194660) (lf 872488965) (lf 872488965)) (lf 57729259987013) (lf 1925227) (lf 15301640199)) (node (node (lf 3288604689) (lf 6494019600652427411464) (lf 3288604689) (lf 3288604689)) (lf 16040845519) (lf 17181802716) (lf 524328)) (node (node (lf 10625756950164884652048) (lf 891795194289242132) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 66526963769417) (lf 3440961) (lf 126455380754476)) (node (node (lf 3691405331) (lf 882802288551657504) (lf 3691405331) (lf 3691405331)) (lf 12986944728738600517712) (lf 3391869) (lf 1026943867054456896))) (node (node (node (lf 581639) (lf 7674476113383164837896) (lf 581639) (lf 581639)) (lf 57729796874249) (lf 15906726061) (lf 7895981168451274506268)) (node (node (lf 1243039678052057092) (lf 7453367386077380771848) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 5839151171) (lf 3211529) (lf 15033172008)) (node (node (lf 30239724216359) (lf 999906875724562452) (lf 30239724216359) (lf 30239724216359)) (lf 122610245001371) (lf 3375445) (lf 981901273039798326)) (node (node (lf 175926223011872) (lf 7305703377987562766374) (lf 175926223011872) (lf 175926223011872)) (lf 15504023779) (lf 1105931) (lf 8634085142770878251080))) (node (node (node (lf 1400971) (lf 6493929528659879837704) (lf 1400971) (lf 1400971)) (lf 15772377291) (lf 974899) (lf 1008892084880932892)) (node (node (lf 10537361555) (lf 8560289124092278980616) (lf 10537361555) (lf 10537361555)) (lf 121510599237829) (lf 3227925) (lf 954857684640202796)) (node (node (lf 129204227498147) (lf 936831191234117654) (lf 129204227498147) (lf 129204227498147)) (lf 15101305045) (lf 3408225) (lf 1035951066443415606)) (node (node (lf 55531042054213) (lf 7674737340853250474026) (lf 55531042054213) (lf 55531042054213)) (lf 15638241507) (lf 1105960) (lf 8634103163766457532500)))) (node (node (node (node (lf 1106053) (lf 125358956118106) (lf 1106053) (lf 1106053)) (node (lf 56630687948871) (lf 7969930296323065118788) (lf 56630687948871) (lf 56630687948871)) (lf 57731273498665) (lf 13422911560)) (node (node (lf 1695883) (lf 936823494652723208) (lf 1695883) (lf 1695883)) (lf 5436465223) (lf 16577781975) (lf 128653330300956)) (node (node (lf 2080595991) (lf 7231916387398939181068) (lf 2080595991) (lf 2080595991)) (lf 9076770979996205891734) (lf 3162411) (lf 117659287601196)) (node (node (lf 35737416622121) (lf 7305703371390492999706) (lf 35737416622121) (lf 35737416622121)) (lf 122610245099727) (lf 3473779) (lf 14227767360))) (node (node (node (lf 4630618117) (lf 15704457322) (lf 4630618117) (lf 4630618117)) (lf 44535120453641) (lf 13355929156955920744490) (lf 15436177510)) (node (node (lf 11879456909) (lf 7674611221371986198536) (lf 11879456909) (lf 11879456909)) (lf 1513254010252492816) (lf 2105568) (lf 963886874261880872)) (node (node (lf 6644097059) (lf 972862187813158932) (lf 6644097059) (lf 6644097059)) (lf 123709622509769) (lf 3227973) (lf 116553870213174)) (node (node (lf 1396180759362289702) (lf 108864402407456) (lf 1396180759362289702) (lf 1396180759362289702)) (lf 123710025179345) (lf 3506557) (lf 15301640256))) (node (node (node (lf 1630343) (lf 74768938336264) (lf 1630343) (lf 1630343)) (lf 7969930299079227113608) (lf 7449960551) (lf 85766202376220)) (node (node (lf 10256777031044682629126) (lf 8560172030501967134728) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 14295916739) (lf 3326217) (lf 15704342568)) (node (node (lf 88859811084653856798556166) (lf 1044943972181000212) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 990912328639266970) (lf 3359063) (lf 14227767350)) (node (node (lf 4765294659) (lf 7674728331454972461094) (lf 4765294659) (lf 4765294659)) (lf 15772475619) (lf 963856091224653852) (lf 128656283091016))) (node (node (node (lf 9887652990688889487364) (lf 7969669054559328321544) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 14832771275) (lf 2023651) (lf 7896107269240841109532)) (node (node (lf 14698111123) (lf 999876089398591500) (lf 14698111123) (lf 14698111123)) (lf 120960574963908) (lf 3227927) (lf 1026915279751872556)) (node (node (lf 1417261) (lf 7305703369191469744150) (lf 1417261) (lf 1417261)) (lf 14832803997) (lf 3375461) (lf 15301640246)) (node (node (lf 14295802051) (lf 8191237171017337569328) (lf 14295802051) (lf 14295802051)) (lf 1062977070778040516) (lf 94567328645164) (lf 128657088397396)))) (node (node (node (node (lf 1204359) (lf 14630715482) (lf 1204359) (lf 1204359)) (node (lf 127008023060679) (lf 8191264204709729747014) (lf 127008023060679) (lf 127008023060679)) (lf 66527500738601) (lf 14362402902)) (node (node (lf 927828394321723526) (lf 6494001586253917896712) (lf 927828394321723526) (lf 927828394321723526)) (lf 6375989319) (lf 1693419988130267224) (lf 981879282806915112)) (node (node (lf 14966579355) (lf 891817189219811340) (lf 14966579355) (lf 14966579355)) (lf 48934106603593) (lf 3522861) (lf 119858310889516)) (node (node (lf 91880723694654925561987088) (lf 8191246166121964421146) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1008928926708973726) (lf 3424633) (lf 1053959967663112256))) (node (node (node (lf 13221568645) (lf 630578715964833800) (lf 13221568645) (lf 13221568645)) (lf 48933703852101) (lf 1062978719843958954) (lf 1106040)) (node (node (lf 1812127763) (lf 7453277314084833198088) (lf 1812127763) (lf 1812127763)) (lf 15101206729) (lf 3285391) (lf 1008923970718318632)) (node (node (lf 11476983971) (lf 792724797103849492) (lf 11476983971) (lf 11476983971)) (lf 15101272277) (lf 3342663) (lf 126450682822710)) (node (node (lf 1556634) (lf 999906875724562464) (lf 1556634) (lf 1556634)) (lf 1013431976714764496) (lf 3408255) (lf 128650914381888))) (node (node (node (lf 13490004101) (lf 891787497707831304) (lf 13490004101) (lf 13490004101)) (lf 1663051) (lf 13503516619794991923246) (lf 1008892084880850972)) (node (node (lf 1777815) (lf 8191246156226359771144) (lf 1777815) (lf 1777815)) (lf 14430134419) (lf 3162383) (lf 954857684640120876)) (node (node (lf 57727649128487) (lf 999913472794427412) (lf 57727649128487) (lf 57727649128487)) (lf 6241869853) (lf 3359067) (lf 1026938369496236086)) (node (node (lf 13356277955) (lf 8191246172719034187814) (lf 13356277955) (lf 13356277955)) (lf 15772442787) (lf 94567060045864) (lf 8265123246295321624660))) (node (node (node (lf 11611119757) (lf 7231817306008113594376) (lf 11611119757) (lf 11611119757)) (lf 13624713357) (lf 991349) (lf 8043735265026314502172)) (node (node (lf 18143888236557) (lf 7305604284502109274124) (lf 18143888236557) (lf 18143888236557)) (lf 52232775720983) (lf 3195163) (lf 109962706092076)) (node (node (lf 11068532865973856059404) (lf 8191237156723686408214) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 6510338139) (lf 3359079) (lf 128650914381878)) (node (node (lf 15369576645) (lf 8560181059691454447664) (lf 15369576645) (lf 15369576645)) (lf 108203214755541699262988326) (lf 11543085067) (lf 8412724221582542372950))))) (node (node (node (node (node (lf 286725) (lf 125358687682646) (lf 286725) (lf 286725)) (node (lf 15369543813) (lf 909835989131280454) (lf 15369543813) (lf 15369543813)) (lf 9076870068535266394278) (lf 442379)) (node (node (lf 647199) (lf 747672307484590088) (lf 647199) (lf 647199)) (lf 1062970472298791108) (lf 8121147479) (lf 8265123215508996046876)) (node (node (lf 85837127663781805736280076) (lf 972854491231813644) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 103367511405016791359471638) (lf 3244321) (lf 8412670155297269645356)) (node (node (lf 3288719403) (lf 8191291199919214952470) (lf 3288719403) (lf 3288719403)) (lf 6376087639) (lf 3244399) (lf 13422362688))) (node (node (node (lf 1597587) (lf 15033368672) (lf 1597587) (lf 1597587)) (node (lf 1646665) (lf 8560289158177139441734) (lf 1646665) (lf 1646665)) (lf 15638249700) (lf 15033491552)) (node (node (lf 2214731785) (lf 7674593206973476683784) (lf 2214731785) (lf 2214731785)) (lf 13893198023) (lf 2105581) (lf 116553870213160)) (node (node (lf 35736342732817) (lf 8560181039900245147660) (lf 35736342732817) (lf 35736342732817)) (lf 53332287332425) (lf 3350935) (lf 1008900882584829996)) (node (node (lf 1450128) (lf 1044926379994693664) (lf 1450128) (lf 1450128)) (lf 53332690051105) (lf 3187075) (lf 1053962166686400576))) (node (node (node (lf 73735) (lf 7231754255613330292744) (lf 73735) (lf 73735)) (lf 57729259970569) (lf 1639370194860933164) (lf 10469310492)) (node (node (lf 46731190509573) (lf 936853185225162760) (lf 46731190509573) (lf 46731190509573)) (lf 5839167571) (lf 3514795) (lf 119854821228584)) (node (node (lf 1876101) (lf 936845484885409812) (lf 1876101) (lf 1876101)) (lf 12765570287955625001034) (lf 3211601) (lf 1008916274136809526)) (node (node (lf 4094009373) (lf 1044953867785797664) (lf 4094009373) (lf 4094009373)) (lf 7181475939) (lf 9060024331) (lf 119860189937736))) (node (node (node (lf 614411) (lf 1044909887320129544) (lf 614411) (lf 614411)) (lf 15772278987) (lf 958547) (lf 954848888547180572)) (node (node (lf 85232590831888008332066826) (lf 8560226073697495678984) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 102762974726248130400632900) (lf 3326223) (lf 11543167020)) (node (node (lf 10994466657705893576714) (lf 7305604289999667413014) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 14832853205) (lf 3318163) (lf 14630469686)) (node (node (lf 15235342531) (lf 8560289140584953397286) (lf 15235342531) (lf 15235342531)) (lf 13134604257418382426180) (lf 123151745089547) (lf 8634085149367948017748)))) (node (node (node (node (lf 548875) (lf 8634085152666482901082) (lf 548875) (lf 548875)) (node (lf 47834058006599) (lf 7969885260326791331908) (lf 47834058006599) (lf 47834058006599)) (lf 9076870067985174806694) (lf 13422362631)) (node (node (lf 1187975) (lf 882780298318970888) (lf 1187975) (lf 1187975)) (lf 1062970471896088716) (lf 974903) (lf 8634103132980131954716)) (node (node (lf 14765236364) (lf 7674593209172499939340) (lf 14765236364) (lf 14765236364)) (lf 135804116066455) (lf 3227943) (lf 8043744281021662281772)) (node (node (lf 7449468967) (lf 972862187813208090) (lf 7449468967) (lf 7449468967)) (lf 123710025195735) (lf 3482023) (lf 1008922871206674496))) (node (node (node (lf 1409359877) (lf 15301804132) (lf 1409359877) (lf 1409359877)) (lf 40136939708425) (lf 61030211084387) (lf 15301640203)) (node (node (lf 5436088337) (lf 7231889363602151653384) (lf 5436088337) (lf 5436088337)) (lf 1712209) (lf 210014640652382) (lf 8053588008)) (node (node (lf 10625756967207516225552) (lf 936831191234035732) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 123709622509781) (lf 3522881) (lf 128654404042796)) (node (node (lf 30239992635415) (lf 891809487940616224) (lf 30239992635415) (lf 30239992635415)) (lf 12986944728738600517664) (lf 3416479) (lf 1053965465221333056))) (node (node (node (lf 1122439) (lf 8190984947447971807240) (lf 1122439) (lf 1122439)) (lf 57730333745161) (lf 1941733) (lf 8264916049926136627228)) (node (node (lf 1237015) (lf 7674728314962298044424) (lf 1237015) (lf 1237015)) (lf 5839151123) (lf 3227913) (lf 123153356161064)) (node (node (lf 56628540153895) (lf 936857579513495572) (lf 56628540153895) (lf 56628540153895)) (lf 999920078253867210) (lf 3391829) (lf 1008922871206674486)) (node (node (lf 1441187618913386528) (lf 7674638259462424887334) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 15772459235) (lf 9060679691) (lf 123158724870216))) (node (node (node (lf 1663115) (lf 7231799291609604079624) (lf 1663115) (lf 1663115)) (lf 129207314768067) (lf 811091) (lf 1026906483658850332)) (node (node (lf 120407060603027) (lf 8781695088973470040072) (lf 120407060603027) (lf 120407060603027)) (lf 990910679573217476) (lf 3277077) (lf 963864884029161516)) (node (node (lf 15772000427) (lf 6494001593950499291158) (lf 15772000427) (lf 15772000427)) (lf 1843421) (lf 3440993) (lf 15033172022)) (node (node (lf 55530236715013) (lf 891817191635730480) (lf 55530236715013) (lf 55530236715013)) (lf 15369789637) (lf 327691) (lf 125358553464916)))) (node (node (node (node (lf 1138821) (lf 1026940569861783642) (lf 1138821) (lf 1138821)) (node (lf 98530627489893313900199942) (lf 8560226106682844512324) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 66527500755017) (lf 14228185172)) (node (node (lf 1302663) (lf 999873890375434248) (lf 1302663) (lf 1302663)) (lf 6376005711) (lf 13872496543863466164312) (lf 10469965852)) (node (node (lf 6375596055) (lf 7305703363693911605260) (lf 6375596055) (lf 6375596055)) (lf 9076798002144061472918) (lf 3195179) (lf 963864886311043116)) (node (node (lf 35737416605737) (lf 7305793443383040573466) (lf 35737416605737) (lf 35737416605737)) (lf 122610245099679) (lf 3252619) (lf 116556286296128))) (node (node (node (lf 4630683653) (lf 891787500862357512) (lf 4630683653) (lf 4630683653)) (lf 57730333745223) (lf 1071986469458690250) (lf 15704342535)) (node (node (lf 14026940557) (lf 855780695350837256) (lf 14026940557) (lf 14026940557)) (lf 1513262256791076880) (lf 3195139) (lf 981901273039798312)) (node (node (lf 1368227) (lf 999883785980035092) (lf 1368227) (lf 1368227)) (lf 15101272279) (lf 3162439) (lf 117653516058678)) (node (node (lf 1396180759362191382) (lf 127556100358176) (lf 1396180759362191382) (lf 1396180759362191382)) (lf 141302345490649) (lf 3539325) (lf 125352379449408))) (node (node (node (lf 1122313) (lf 747672307484491784) (lf 1122313) (lf 1122313)) (lf 8560226109437932765320) (lf 7449960527) (lf 954848888547098652)) (node (node (lf 14429642899) (lf 7453376393276635529224) (lf 14429642899) (lf 14429642899)) (lf 14295916691) (lf 3178765) (lf 128650914381864)) (node (node (lf 11208507526) (lf 936859778536783892) (lf 11208507526) (lf 11208507526)) (lf 1810525) (lf 3408215) (lf 116556286296118)) (node (node (lf 5033730115) (lf 8191237165519779430438) (lf 5033730115) (lf 5033730115)) (lf 15504007363) (lf 1026906486276390940) (lf 13422755912))) (node (node (node (lf 9731940485) (lf 8559964864919107715080) (lf 9731940485) (lf 9731940485)) (lf 15906513099) (lf 2023635) (lf 109961632350236)) (node (node (lf 8043492070650799079562) (lf 7231799293808627335180) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 120960776315076) (lf 3277079) (lf 1053936877918748716)) (node (node (lf 26941055131661) (lf 7674638250666331865110) (lf 26941055131661) (lf 26941055131661)) (lf 1810589) (lf 3391845) (lf 125352379449398)) (node (node (lf 15369543875) (lf 7674737344151785357360) (lf 15369543875) (lf 15369543875)) (lf 1892455) (lf 1026915282369413164) (lf 14228062292)))) (node (node (node (node (lf 1335431) (lf 125359358771296) (lf 1335431) (lf 1335431)) (node (lf 7896134315035445444742) (lf 7969930297422576746566) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 57731139051561) (lf 117656804851798)) (node (node (lf 1140957193) (lf 855775197792616456) (lf 1140957193) (lf 1140957193)) (lf 7449862223) (lf 893021) (lf 11543085096)) (node (node (lf 12819095703) (lf 7305793435686459179020) (lf 12819095703) (lf 12819095703)) (lf 66526426882133) (lf 3178801) (lf 981879284820557868)) (node (node (lf 11215841098488869093392) (lf 792724797103849504) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1008928926708908190) (lf 3449251) (lf 14362001472))) (node (node (node (lf 1155205) (lf 5682227753418909384712) (lf 1155205) (lf 1155205)) (lf 57729796874309) (lf 1941613) (lf 983051)) (node (node (lf 10403111059) (lf 7674638242969750470664) (lf 10403111059) (lf 10403111059)) (lf 14027399313) (lf 3318163) (lf 1053959967663112232)) (node (node (lf 1417379) (lf 882796790993436692) (lf 1417379) (lf 1417379)) (lf 14564368585) (lf 3457353) (lf 524342)) (node (node (lf 12752076954) (lf 936857579513495584) (lf 12752076954) (lf 12752076954)) (lf 1153045214564942032) (lf 3441023) (lf 983104))) (node (node (node (lf 900799099506311300) (lf 909801896485748744) (lf 900799099506311300) (lf 900799099506311300)) (lf 58829174300739) (lf 131407411994831) (lf 1026906483658768412)) (node (node (lf 1777801) (lf 8560181037701221892104) (lf 1777801) (lf 1777801)) (lf 14698569923) (lf 3211535) (lf 981879282806997036)) (node (node (lf 1333122667527872550) (lf 1044949469739221012) (lf 1333122667527872550) (lf 1333122667527872550)) (lf 6510321749) (lf 3391835) (lf 1053959967663112246)) (node (node (lf 14161584323) (lf 8560181054193896308774) (lf 14161584323) (lf 14161584323)) (lf 1876069) (lf 94560953106443) (lf 8412697198885266473044))) (node (node (node (lf 6346382602072256233604) (lf 7305604282303086018568) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 15906513093) (lf 958565) (lf 8265096193911231774748)) (node (node (lf 33537319477275) (lf 7969687071156861091852) (lf 33537319477275) (lf 33537319477275)) (lf 48934106488855) (lf 3244315) (lf 900814491527741484)) (node (node (lf 11611234445) (lf 7453376400973216923670) (lf 11611234445) (lf 11611234445)) (lf 53332690001999) (lf 3457383) (lf 983094)) (node (node (lf 13490495621) (lf 7674755358550294872112) (lf 13490495621) (lf 13490495621)) (lf 131407277777123) (lf 11543863340) (lf 8634085150467459645526))))) (node (node (node (node (node (lf 548869) (lf 126458199326806) (lf 548869) (lf 548869)) (node (lf 125908377182341) (lf 936857586895552582) (lf 125908377182341) (lf 125908377182341)) (lf 8781695141208057757862) (lf 125353654517824)) (node (node (lf 647215) (lf 765686706262507528) (lf 647215) (lf 647215)) (lf 990906280788394124) (lf 8121147447) (lf 8412724189696705167388)) (node (node (lf 14765236378) (lf 999876089398689804) (lf 14765236378) (lf 14765236378)) (lf 122610110882003) (lf 3277089) (lf 8634031084182186917932)) (node (node (lf 3288719399) (lf 8560226081394077073430) (lf 3288719399) (lf 3288719399)) (lf 6376087631) (lf 3285391) (lf 109959216431168))) (node (node (node (lf 1597603) (lf 126459138850916) (lf 1597603) (lf 1597603)) (node (lf 44535120453701) (lf 8560262142076933308496) (lf 44535120453701) (lf 44535120453701)) (lf 15638249672) (lf 123154362990688)) (node (node (lf 3288473609) (lf 8191102041038283653128) (lf 3288473609) (lf 3288473609)) (lf 14966972619) (lf 2105565) (lf 117653516058664)) (node (node (lf 53330676293661) (lf 8560226075896518934540) (lf 53330676293661) (lf 53330676293661)) (lf 66526963769429) (lf 3375425) (lf 125355869110316)) (node (node (lf 11879678096) (lf 891806189405683744) (lf 11879678096) (lf 11879678096)) (lf 53332690018337) (lf 3219847) (lf 14630469696))) (node (node (node (lf 188423) (lf 7305541231908302716936) (lf 188423) (lf 188423)) (lf 57730333810761) (lf 15906726117) (lf 774704901438930972)) (node (node (lf 1243008891726479364) (lf 999903580008464392) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 6107603027) (lf 3383707) (lf 1026943867054456872)) (node (node (lf 125355869618308) (lf 891820483057057812) (lf 125355869618308) (lf 125355869618308)) (lf 12765570287955625000986) (lf 3244369) (lf 13422362678)) (node (node (lf 1564830) (lf 8560054953404329705510) (lf 1564830) (lf 1564830)) (lf 7181492323) (lf 117656804573195) (lf 981894677983346760))) (node (node (node (lf 1155211) (lf 1071931485487005704) (lf 1155211) (lf 1155211)) (lf 14698504387) (lf 974947) (lf 963856087936139292)) (node (node (lf 10671595675) (lf 8191327221019652587528) (lf 10671595675) (lf 10671595675)) (lf 102762974726248130400632852) (lf 3178773) (lf 94566053494828)) (node (node (lf 10994736874783114616842) (lf 882787994900365334) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 1810651) (lf 3342687) (lf 119854821228598)) (node (node (lf 1613893) (lf 7305703380186586021930) (lf 1613893) (lf 1613893)) (lf 13134604257418583777348) (lf 125351036780555) (lf 123159530176596)))) (node (node (node (node (lf 286739) (lf 1008926171352268890) (lf 286739) (lf 286739)) (node (lf 56630687899719) (lf 8191246189211708604484) (lf 56630687899719) (lf 56630687899719)) (lf 1908841) (lf 13422878792)) (node (node (lf 1695889) (lf 891787497707929608) (lf 1695889) (lf 1695889)) (lf 1062970472298741900) (lf 7986798679) (lf 125354795368476)) (node (node (lf 2214846487) (lf 8560036924712169029644) (lf 2214846487) (lf 2214846487)) (lf 9076798002144061571270) (lf 3309863) (lf 8265105209906579554348)) (node (node (lf 1450033) (lf 1044919782924877850) (lf 1450033) (lf 1450033)) (lf 123710025195679) (lf 3359091) (lf 1026937269984591936))) (node (node (node (lf 4630585349) (lf 128658296356966) (lf 4630585349) (lf 4630585349)) (lf 48933703852103) (lf 61030211084363) (lf 15301959780)) (node (node (lf 5436219409) (lf 7305676339897124077576) (lf 5436219409) (lf 5436219409)) (lf 53331750412361) (lf 25636552814) (lf 981894675969933352)) (node (node (lf 2886000675) (lf 972859988789870612) (lf 2886000675) (lf 2886000675)) (lf 119311441764553) (lf 3547567) (lf 1053936878858616876)) (node (node (lf 65424633159703) (lf 936845484885409824) (lf 65424633159703) (lf 65424633159703)) (lf 12986944727638820388896) (lf 3441021) (lf 123153356161088))) (node (node (node (lf 1237127) (lf 8559919828922833928200) (lf 1237127) (lf 1237127)) (lf 99135754527527676485877828) (lf 1941677) (lf 8412490002516081475612)) (node (node (lf 47832446984211) (lf 7969876220142187741192) (lf 47832446984211) (lf 47832446984211)) (lf 14430150867) (lf 3260681) (lf 15301640232)) (node (node (lf 30239724199971) (lf 972886377069330452) (lf 30239724199971) (lf 30239724199971)) (lf 999920078253867162) (lf 3424597) (lf 1026937269984591926)) (node (node (lf 175926222913568) (lf 7969786164642314584102) (lf 175926222913568) (lf 175926222913568)) (lf 15369789635) (lf 85771235541020) (lf 125357748158536))) (node (node (node (lf 1155085) (lf 7305586267904576503816) (lf 1155085) (lf 1155085)) (lf 8634058124478159274122) (lf 811059) (lf 10469507100)) (node (node (lf 14698127515) (lf 936825693675880460) (lf 14698127515) (lf 14698127515)) (lf 120960776315090) (lf 3162391) (lf 981879282807078956)) (node (node (lf 15771984035) (lf 7305658333195195957270) (lf 15771984035) (lf 15771984035)) (lf 15101304989) (lf 3490145) (lf 123153356161078)) (node (node (lf 11953940559313576148996) (lf 7305793455477668479024) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 130307766132933) (lf 1138728) (lf 1026937271326900308)))) (node (node (node (node (lf 1204357) (lf 128657491050586) (lf 1204357) (lf 1204357)) (node (lf 98531217785703672605851654) (lf 8560262135479863541828) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 66527500754985) (lf 1008923973335646294)) (node (node (lf 1695879) (lf 1044909887320227848) (lf 1695879) (lf 1695879)) (lf 5302214727) (lf 1693419988264583272) (lf 954857684640038952)) (node (node (lf 10671579287) (lf 7674638245168773726220) (lf 10671579287) (lf 10671579287)) (lf 1777753) (lf 3309867) (lf 8412697176895033917484)) (node (node (lf 35737416605713) (lf 7453376403172240179226) (lf 35737416605713) (lf 35737416605713)) (lf 1008928926708973774) (lf 3375481) (lf 1008923970718318656))) (node (node (node (lf 9463472261) (lf 891789699885613068) (lf 9463472261) (lf 9463472261)) (lf 48933166964745) (lf 1071986469458690218) (lf 15704342539)) (node (node (lf 14027202705) (lf 7231916385199915925512) (lf 14027202705) (lf 14027202705)) (lf 14027448521) (lf 3227907) (lf 1008922871206674472)) (node (node (lf 1400995) (lf 118753161642004) (lf 1400995) (lf 1400995)) (lf 14564384969) (lf 3211591) (lf 123151745286198)) (node (node (lf 12819194011) (lf 891820483057057824) (lf 12819194011) (lf 12819194011)) (lf 123709890961617) (lf 3359103) (lf 15435874368))) (node (node (node (lf 9740061023700435124228) (lf 792708304429285384) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 8560262142083443769480) (lf 7449960495) (lf 963856087936057372)) (node (node (lf 963857191810515078) (lf 7674737322161552801800) (lf 963857191810515078) (lf 963857191810515078)) (lf 14698602707) (lf 3195149) (lf 983080)) (node (node (lf 126455045701766) (lf 999910174259494932) (lf 126455045701766) (lf 126455045701766)) (lf 6510321755) (lf 3424599) (lf 981902372551442486)) (node (node (lf 5033746499) (lf 7674737338654227218470) (lf 5033746499) (lf 5033746499)) (lf 15504007331) (lf 10470088732) (lf 8412679184486756958292))) (node (node (node (lf 10537279629) (lf 693629111553441800) (lf 10537279629) (lf 10537279629)) (lf 14027415693) (lf 1859795) (lf 900805695434719260)) (node (node (lf 1286173) (lf 7305586270103599759372) (lf 1286173) (lf 1286173)) (lf 1761367) (lf 3293463) (lf 11543248940)) (node (node (lf 11068316686594672508940) (lf 7305793441184017317910) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 1826911) (lf 3424613) (lf 15435874358)) (node (node (lf 125908377182403) (lf 7969885249331675054128) (lf 125908377182403) (lf 125908377182403)) (lf 57731273252903) (lf 11543085063) (lf 8412697199984778100822)))) (node (node (node (node (lf 1597575) (lf 1026943868396666976) (lf 1597575) (lf 1597575)) (node (lf 8486430125394151096454) (lf 8560226107782356140102) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 66527500509225) (lf 14630838362)) (node (node (lf 2214731789) (lf 7231871349203642138632) (lf 2214731789) (lf 2214731789)) (lf 14027448519) (lf 892989) (lf 94566053412904)) (node (node (lf 14966841503) (lf 7674728317161321299980) (lf 14966841503) (lf 14966841503)) (lf 53332287348809) (lf 3309873) (lf 8412724198492798189612)) (node (node (lf 11879678096) (lf 882796790993436704) (lf 11879678096) (lf 11879678096)) (lf 1008928926440472734) (lf 3473785) (lf 117655797940288))) (node (node (node (lf 13221601413) (lf 630578716770140168) (lf 13221601413) (lf 13221601413)) (lf 44535120437257) (lf 7315742821) (lf 1138808)) (node (node (lf 14161240211) (lf 882809989696618504) (lf 14161240211) (lf 14161240211)) (lf 15101206673) (lf 3326211) (lf 14362001448)) (node (node (lf 1876131) (lf 936839987327189012) (lf 1876131) (lf 1876131)) (lf 15101272265) (lf 3162443) (lf 8053588022)) (node (node (lf 1392794) (lf 999907975236206624) (lf 1392794) (lf 1392794)) (lf 1153045214564909264) (lf 3506559) (lf 116561655005256))) (node (node (node (lf 106507) (lf 936823494652624904) (lf 106507) (lf 106507)) (lf 12175256455500754599946) (lf 16040935654) (lf 1035913683047727132)) (node (node (lf 14496743560) (lf 8191264170624869285896) (lf 14496743560) (lf 14496743560)) (lf 14698569875) (lf 3244303) (lf 1008900880973873196)) (node (node (lf 1333122667058085896) (lf 999917870841004052) (lf 1333122667058085896) (lf 1333122667058085896)) (lf 6510321693) (lf 3440987) (lf 14362001462)) (node (node (lf 15235326147) (lf 7674755353052736733222) (lf 15235326147) (lf 15235326147)) (lf 107598678076773038304280644) (lf 3624206347) (lf 8634058127770183745620))) (node (node (node (lf 253963) (lf 7453178234893030866952) (lf 253963) (lf 253963)) (lf 14027366541) (lf 958549) (lf 8412670146501176623132)) (node (node (lf 15944730714125) (lf 747674506507845644) (lf 15944730714125) (lf 15944730714125)) (lf 52232641372183) (lf 3522845) (lf 7896161321232462676012)) (node (node (lf 11879686285) (lf 7674737329858134196246) (lf 11879686285) (lf 11879686285)) (lf 6510338135) (lf 3391851) (lf 963880277192015936)) (node (node (lf 125908377215173) (lf 8560226095687728234544) (lf 125908377215173) (lf 125908377215173)) (lf 135805726957799) (lf 123154631229494) (lf 123159664394326))))))
set_option maxRecDepth 524288 in
private def p16312 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x10d210bc36f021900be017822d042e14d629a805887270e4c16b834c950b113c14643bf867e0eee1df84a7077505a60c5812f14861324289816894ff0b5c1b1838d0699169e22385a694b30ee42554a5787b629fa0f2c3730955078e0f281e308f128d614f821e94670bec06945b9858e0d1205bc0b7034916d6224843a8b6713bc54345b1879a0fca2d7c3d3087516b619782cf14f116ae095807109ae140a238c1dd04110aae155846283b3076423845a7879a10ea2d2c4eb09b10c2e54e812a82730c2c09c44fd89fa031a2cec4cb09ae01c20c0c181095504e609c814689fb13bc27340e581a613f4072459583a6085a2c9c449095516461f882088b1b128c0efc52d039507760ef81dd08f114e602f853882a301240a8458b85322a2a2c4c40f14b1150608785408a1f043c2874005821e00122c3c05f0b21015e1248a56808b011402b4059808a01621f1c47d07c50f9623e83e481c70184071407380be01ca072c06101c9085e025821684c3019413042158096085210cc04b0431054e024815281a7011c06940d1808e034212fc06504bd01c602f807085cf11fc173416980c605a224bc47b092d126e23d849a85cb11fc172416780c6059a2bbca3514650f9e23e83e687bf11f41ef43e188fa0f822abc59d0aad15c62ce85768a7f16b42c945198b5a146225bc595096d13ae2ca84ea89ef169427b452f8b4a14fa296c52f0a59146e297851a89ff14bc27f456f8ae215ba2b0c5710ac115662b885588aa315c42a841d98b1a07622c0c58d0b0115f62c6857c8a7b163429e45798b1a15e225fc5b9097d15ee2dc857a8a4b14942c545678a4a159a2a4c5250a9115962b285888ac7161c2b145078b0e141a222c5a7088912d62d384b4894716d425145a98b66128a2c9c5ab0945163e2d484a28b0716c425145318b5e128a238c59308e112fe2c78470888b160c22241d98a620762008c4bf002112de25b8010896b12d4008415580a205520abc05102ad05c60358170843f014c10f40d7809e035a03ec06700f90176026805c817f01a405f40f580d203d2110c05304410876029821c873707841cd4a7f87b200a228ec02d014e13a428e4a43814e1472111c05304451c361bf870c8a8302e40684135826a051a270c21b0625022627080888a732a4c03944ed8b0e13b229ac5350991147e23d8a4289bf169c2a044db8112147c06940078112136c26f85a50b2a132429c8059000e085253ec6d108a61b4a2c8c02b00e5139627280888a1f011406944f789b602220a8ca7f02a5003e2d6859108e100160528159030e011427b85650a1e05440078005150913de02284d109ee29f227ec4f309f92a260088089151212d228bc5650a2d14ce2ca85328a77149429d4a939526022226ec4dd011113a627480c6955b133426c4aa586ae0b241bc834682cb018c0b2415d952e0574288859e952f11ec55240b380ce02cc0bf8a969557166c29544c189821522554c497154f128c2cc85ad0b5514462c68510898b13142a84a6194c20eb20d3c0b302fe069a552c481092d2a8e2dd855d8b5a1572550c487092e06cc0ad81c88b3716742cd44e389c602222a6c5ad0a992a7e245837f096113a627485a709952a460588a908a271694289450d8b2a143254ec505099b1654266451d80920564016805689af169c26b419d8a3a0672525c4710946292c2c74a9b8b6e12c254cc47b14ee16de2518a4b0b6d131e26385b709612a5e01e807c8a2b169c28a4a8d80922a3254ac08900e22a4e26d85a509a92a46033803700f9130604484c109c92a3e26f80888743165429c42a7854e0e82546c12f02a52a2e0eb82ff043129f602b800301a112ee25d808889e71654279451f89e6165426f44bb8976138225ec4bd0a3d13be2d284ee89eb022453e84c8897712ec27a80d08a17169428544fb8b4e13ea29ac5a50a692a262d384dc950f14040954a8581a2015c27785a509912a0e2818a818b4e13a22bfc5ad0afd29fe2878089097a138a25cc4d9097213ac063451d8112147453ec5a509b529ee028813502a9290e2408a4294f307e41b882ec898b13142d04a77890212c2261c59b098629d629581c894e704dc01e814694e312342584a6b859e29aa290c5b90a4129be08f81c694db0b3c1988a6b86e60bba24cc47b093129a61b384aa8a9f16742a7455b8b72156a533c3010a96154e2dc855294cb11241b3826b0509298e1d58a618b3616742b64a5f891a06ca52ec47f06360b141724a5b837e01ac09b817084df01b415281e104dd296652c88e30462236252cca5711ca08d446b4a57848e08bc46e4a558b0e13d2529c4a30aee16742d74139827211e21cdc053054a08721cbc36d05150c561b6828e86230c5423a831081330e6c04c839694a3128c0e485ab0b5a14a2527c145027e00a2526c3750955292e2dc85a8949311ec24b83e1148f16642bac5ad0ae929161ab83469487125c520c4af147f165c51ec5b90b6d02fe05f80f4947711dc23a815508111ffe51d87e7063a1ffa51dc321064e1f6251cc47b090e126251bc79303821c2251ac1c3038a1bda519c66f03821942518c2d305aa00a2516ca2d145f11043694a2d82861a72515c35706f21e0616483448eb31d6419083230f011d663bf832b0f2d1d0e515874306561d62515c32106461d1224ac47b0929) (q (ReplayFast.packedGroup 6 0x2ec0a8895b044a08b411b82331292256404b809511060faa05dc225045e08b411b823301760c244a4895905630cec1f540bb80a2013c021895f12b62504498894b076e0ee449c827d04e202ec49a8b43069a0ba41f540bb8176043c052827104fe255c479829701f60ac2184c04d009e0c1e1d980de845f0ec40268225012e023425f822f167e23ea117c04d10c60ec425f8225003e004c0a8885f144a08bc1f6886104120c1c18483e908f112fe027804d066a037a1f7c04d00a221540468187034a215a098c133026212fa1d8c04d10c6013c11280df12460ec41d983b50676217c5128b3f07de12aa491c04d166e218a205c225012e023402683a3034e102c47dc2c110bd239e11588cc8b230f1421f83e0862711dc23983128817069c1128097011a1644205823911c30b044ae440b834e089404b808d00a62382203c40b08e6101a2c8c1a7044a025c04680530b222386160894c8b4b0dc45674591834e0894116815112922384112822d02a20fac4a44469844a05421f5c01f002616420d3c46900a6013c0d388fb1301069e1f58469012e025402981a7073e2542158c05f005601c426c84d5099a13cc27b8045029603420d3c3eb044a0ac423480e511ce0d04170823f012a014c00d802d017223ec4df8a0f05d20bac2d28923034e03dc07c899b04f60d3407a41a780a2014c4ed802d019213b42678a43034e27e22d2c1010b4923ee1f58b3691d723ac4c580ff120523ae08080f911f5239e1248097012a0e7c47343eb85ee039411f8469056208940298051009e007c009801d07da0fac1048a2512ee274405c89b70a1e13c452a84d7099e290c4f788eb028d0fb6027804d0662037a1f5c3ed047e092c1248053141a283c5088309060e0fac23c48eb82e605fc2c3891c87db092c124805307e223ac5118309060e0fb423c4b41809e013406f48c1890212b230fc26b08690396234804d00a6236c30f82af0562025c04a885b111e039417b839e81cb0134029804f10de043c05c80511142025c04a84db031622bc460839d068606dc072887c8c3f01340298097012a019403088d510fa0d2c1ce4469845e08c4113863b093616642cb854d147a187c30a835d05ca11a425848d187ea109a30fc3710c3e08bc1138233044a2d0419888e1012e025402688d105e60b441cc4b41844a013446788e1840210a230fc63b046208bc24d85990a9a23ac30f804d046208cc1178b4111d1220e198839e8c3f0134118822f046623a411382af044a0d0430a82f706ba0b9444182c70c3d220e1188233009a219459d88eb1672043c1a180b901ca034c44184f10696137c47081d704bd2d0e04a801b149a03d241ec83d107e03fc43b483d820203e441e4b4186622cda2d2c0710b4a032259fc053009a2194118885a967b0e7c44a4b3b80a6013c0268875046221ba59cc053009a225c118888e966f025c04a839e966b043c27b4a2580a62894119823f128d2896029804d10b6089c42c43ef803e004c1f7820891d7014c02688eb144a092c46d48eb846608c447548e780a60134473823314412cce16282e4805f074c01748c7809a231a598ca71165f0724596c52d0b812cae1b480ef020d2ca604681a4964f0f2c2044151812e02341604021830e054200cc019003e00840138a3105e1150e2998542808f011c08a84e287270d9c131839281cb044c05d80f901c92c96058805c961b2c3422d4b239556126a590c1eb07bf0f141ef4b1f84d60a3258ac3cb16292c761ab837b06892c6e19d8ad68b5f01b403585ae963311ec195835f16152c5e2268208962b10841f94b11947a12ba00ac06d00d6169c0338021002a11245884b138a7e166424d4b11851a0a2c15d8208961f106c524432d86d60cb2586c56509c52c2e558853096130f141f04b07858e0b9a1fec3fd08f1271e2c1857907bd18e60a689c68b6f16dc25745fd8c7211042fe4b05883617ba581c62f087e18e2580c2c105152bfe1bd83468213019c034836f0211131626282e695b72b6c1724ab788f62ada482c0ff120911b6233846d06012bf6229853f0b762bda57dc063030a138a57cc0a1015620fa57bc489095d0886154822095eb0f145244af3948e125a578c1c1039506d602781b4958b0b5c5624aef86de0cb61968ace95db0f141f24aeb88f614d651c81c1154d085629a821488d72a8c1a341b580a60c420d8c1b108d606d2071c1130176038a574c449086d136e02384da95cf05d4572c12f02c92b8e020802881af045c05e80d6843f0a9410f4ae1870e115425644c7898e28e203dc37500f6043256fc2c506320b9a56eca3d153d29e61688a78843f078410f4adb8aa216a22dfc5bf09612b661ab83ac95af0d9416882ee955f10fc5574ad588a212ba569c2d105e516061b38481079a09ac1a6858108692b460ff82f48b0311441bb84ac8867160c2c08432959f0b3c1774acd84020bd2565c16d037d2b261e68434958f0d9c135834c958b03bc1a7454f8abe153c1734ac3864e2b062408499157f1204263c4c70b2d2af6240849887a30f441e7802895770b441a6434986b20d22555caab03952ae60b68436956f2a9c24a4ab582da06e2557c06500c62aba082c12702092ace552855f1563166c24c4aaf878a10ca1a4c2c706912a76547800b02a52a4e1b38352951713bc26a4a8787a6) (ReplayFast.packedGroup 6 0x25944ca810f04f6265c59480650522264c521818709e904c6098810f009e014c0888981009a08ba098c225012e023409882c0849f2ab452141a3820212e40da41318b16068c09841e9876e0a02098c133000602940168505099a011428184d7055a014c028804f009a010c10b85670b86037c18b833b066a17442e985d908fe0b14242841f092a167c2cb853d0aa6093c18281e9017206d425a81311215067e046819e8b170e8c09980a50256159e04a80f70036014c0018133034623ac07a8363020208942b3827d123a09141d889248acf013c02684ab0772037a0d1c36d009e013414080de8267014c0268003009e21bc05c813303462364447810f01a613cc282858b0ace235c1db85cd013e16aa2e6c3b707460134029804f10de043c09581010b570a04423456787460134029804f10de043c05c80d309e6141427c8567012a023400d8013015a04ac07b810101f2211c43e807d01ea0db4227834309560ed446d82950715162e0268053009e21bc0018133111e043c05c80d309e61414112815111ae02b41d4812b01ee04042c5884687530ea40d3458b809a014c046801300fa05cc2c5853b115d162e0268053009e21bc08780b901a613c428a80511142062c57241b5820206d229dc08d002614e60be807c877b018c09784b4863f00c40dac09f00e1068e026804f062e037a099cb41062e06d419d81a306da04ca0d1c04d00a606d40d188d7111e0ed446d8295036a0134029804f10de043c0d188d707460144450808d063e069445c431f815a061c02185cb098104ce001804d00a606d444781a3044a023400983bd09560ddc18f801f081e232409980f70202211c227807c8267000c01a804d00a6068c46b80ad009e21bc08781b5074602e402888a1106a010c095850509d613cc0648541058a07a40d681af060215542ac800f0b4204cc24d85cd096d108e08085aa863f014c02688dd0c76107c2f541a3809a014c02781b5111e037c001804d00a60ecc46d83b906da013c437810f00a2228405b88b901560a0425588470062068a0dac225012e0234160804d00a6235c44781b5075218920dac053009a0bdc04b8095073e236a05dc31f0646189a001c097036a023411282c1000602ec21143f980a601344468893044e223a1fbc22711490e86425822710890a6645b8227117906d605d8053009a06d442d428187720a0425541a3811a014c0268043003a113c224827502e223544578299031614e40ba81a3117106d60da80030176214c2c58225009a216411583b110c90a6e02680430536139457c809f10850a6e0c383f684330a6c04b804d0a7608641fa83f90742118c4764853876e108a428c04f009a21b41138870907708c4473458b800602ec0da84ab0772108e0268a2510bd0fde0c588aa8743113421142fb844a013c026886d044e08ac4388875076e0ee41f440bb836a0e8405d82fb07df0ee41db84aa85f7025c05d808d044a0b0205dc2fb047e02ec029894c86170c2c02243a185f6091405d822500a60ec44a942fb8176000c0298946817702ec11281b5000608b411982fb00a224f41d08335165221cc4a143a182a2252217dc04f12510636028804d114a02b444240038176220c0da83ef00060db442888fb031a08e417d895c831b045414d809700a20134021885f10aa24ac432827104fe0fdc42e883b10a6162c0eb809f0a6e0e8426f8a8f04c20634215846110cd21461b6804f05f624b2001c3ef1106089405d804f00060bfc0a8892c80070fbc05d888305360894028804f10a208e44708151125a24fc08a892311de09ec4aa8b29128a01940218002924708940a8892316522512491c09d0056014449f8043002600740c3853902e60fc40a348e1812e02344704851809a054442f43ef8176220c14d804d0466248c026892b07de013c42881150086130405688528983130415a492b80be019441d827b10b9248e1d488529107014c441894d00a6013442d824b12a623ee112889987e210a2441c1b508d20edc17dc27d14b10be62428498846f049c1d741b5809e0be40da8237125e02ec0da82ff06ee22620dac0bb06ee06d40298051009e0bec4ec888312dd0bee029804f125602ec5948377036a014c17d888313ed0bee17c815901760ddc0da82fb00a62824479c095038d000e0538159030e13dc26d84c900060112439c2ff02b2178a17dc2fb0bc50be605d837700a6013c02682f911b221cc17f8899836a186a17cc2f9017508d611a824111910be61bb81b500a6013c02682f910de220e17d861a85f30ddc0da82f90c35218e17f861a90c32184506824d1421218612182451445215e1168239046e285a311c237046608e451344bf957e2a5a114c8dd0452234a0c2c051009a061c0c2889888db0d64583401f803e004c58b440b936e08cc4dc43ed816e27ca1f4c4ab076311342144307860e09241258a22860f28741268a1e8177102c05d8053009a216c183894d049609241f48627047e289423683ed0402185c1d8862288db014c026885b0496254c512822507d50fa605d8053009a216c183894d0496254c124894f144a0f8e11282b08763121424a85990b2e15d42a9846d07c50c1e026805301762544027822f860e11a205dc225012e02341178233047208dc05d896112ba258c184c3b3058102ee1178233044a))) (q (q (ReplayFast.packedGroup 6 0x18409580f701f201f443d8173036e22b409781650a2e2bea030c10f01720134021815900c6018445681b710f505261fc80b7030e02ac08780b9044a013402188cd118a074c01a85cb02b213741de88b3030204ac1d181488303013407c81b71101052605c84db09ee0bdc273814882ff001402280b7009a2ca414c818707f202ac08780030172010c02f810102b204ac0b4817591e623120acc5050a0213cc27b80ff841a034a05bc051009a0fdc44f4073844a025c04682c1033e0edc1dc844f095501165a0800500060894116804502fe01cc13f80b7165226aa05bc05104fe267c05c8097011a290c26484ef01960c244dd407382fe001411c822d000602e4112805100e626944cf82cb11fd01ce02280b702fe01145a0800500060564039809d014e2402039c2250172025c04681751486132427780cb00e60c2448340739486132c26b802d01fe01ca0bac2390172089448082cb136103fe05c8a4309962a0426b8239005a0894038817501fe02cc4c789b5036e26a20acc17f000a08e41168003017226ac5218159099213bc0d685f082ff01145a08225012e02340bf83b7058105fe0228005047208b40018b41044a025c046804302fe0c2c160810f014a00b405c83a307660ee419d8181045e108c04681a507d62462117c10f017208bc27985050256040405b891283030e8c08780a5011a004c13f8181045f032c1f6417f821e02940228005047208b4001802d168202e4112805102a20ecc1dc833b02fe08bc065827f13a908be1d180a5011a004c0c0c4f30a0a04ac07b818100f905fe5a083b30746043c00180b9000a01440bf890913aa04042d980ca82ff2d041d98003000a089402883eb0172243c4f281b51516032a0a4c305019101160028239046608b4001802d168202e41128097012a014411782b5014a0bac0a489e313a605fc0228b29139a0a04059833109ce13bc065839f13c105fe119822d00a2274c05c8097012a1324277852f0196143c4f082f70416083413d839913be0d0c12f414980860c2c1198239029227fc0bf819e8617043c05280b9148605640c384c9099a13bc285850f041e083454e4149821e029411682330172010c0a48b2913e2290c0ac8187099213342e28a8f09de08342874149814a0894119802d0172010c05984e709da2ca427784cf04f6011452189fd00ca0522175c225045a08cc11c802d01720144175891f121a249c05984ed099e2ca4521891685d708e4119822d0172089402882eb13c60b2c4e942eb8202017c052802d0172010c175804509fa052608780a5005a02e42a0850f02960524105820d15110c16170834085d7040401680b909d10ad6112822d046608e405c805308160ad44e142cb813a00b4009801d07e202cc0a384eb02e613642c342b580a2268c01680b309da2ca42678a43135d0abe17583ea852b1534172422f86da0cec112822d046608e41178b2913fe0fac4f8422f867608e4119822d044a08bc140c05102b2278c1f589d2845f029c19d8239046608b401680b9044a011426484ef019608bc50a8a2904bb007c0ec422f814e00b402284cb1502132419a8233045a02e41128051008602cc2e285e313a626e41068187166907661da84aa835f040407c88fc835b032c25f419b8396062e29581338b362a5a098c4bf0c4d0346018805f0172043c0da809f09b2135427984b709ee053c06840cb822a0bfc06940b387d60b840654085810a08fc1228a1e810b282c1258a10800b014c0028085165226b2042c00300a6001402889a10266290c0c384c90a2626cc04280b3120623ac0db8ae7134d02ce0018133000a014c04280f700a2268452184c90a16061c0ac8225011a004c03e80b31382092c12289bd04fe26da059c05100a626840be89a711a22a32042c053009e25a405c80510a3a2682002c0030266014c028804f014a04c40028b2901660214087896f12fe25cc0b48a4309a602ee2a482b4816704cc00180a5005a08940298051009e062c4eb897f13ea02e4521815909920c2c27783a30a1e02ec0598a1c831704cc00180a5005a08940298051009e08fc12581690256141426684eb0336290c4b789d1031627720cdc053009e27bc4fd897303170fac05c82e1019105a61d183a88167043c05c80a5005a132426584cf09de2a04283850f019204ac17b82e107460d02002c1310266000c0468053002603dc08080f9000a24844cc807d02e602cc029805113ae27d40c58a430992281c28981b715ca27aa002c003020203dc09980a500a60234028804f0086004c11f822f000a25bc47b897700fa09ec0b98b2912fa25cc0c580650522290c0ac84c909a213dc25e812103350016099823f0496014c1128051000a274444c89dc800b043c00180b901ee04cc11f822f02020294016805300860a0441b8b29122a062c52180050992132c0d781ad123613bc0db850f1222018c0b483bd09ee0b2c12e83c903b10a06099800301660a0411f805304f623cc501428183160234009807d089e025400d80f506ce092402984ab060a0a0414a82af0522286c50c83b50c490c16031806513d206dc502418b80a6061c0c589ed036e279a140c08d002601f40b9810f017202940168053008613dc26e84bb099214540228a43029214ec0b289e6845f03e4052805300a2013c02188eb1322) (ReplayFast.packedGroup 6 0xf820f4c4930819076640683210ff1075e1c2834483a7122c1c28a9a836b0dfc3fb41af86e2080c17941ad89022ac20d3c32b06461ff2072c48501c9068e15e809a833f11dc201418d891a12ba0c3c493061d04ce09985bc830b0b6c0144181864e0ca43e6417f83f62c520bac1e707e505a62cc849682cb0b94180822707550566014807185b611e202bc07100ad054651e8a70829f10fc3d54149857a04c60fe828e825f2aac51c412d8a7e166454b411d887e1a3a08ac43f1039044e21f87ec820310fc1e2843281ff120458540e586422c2a071c48d098d034e224858080e70ab403940d1847220ea05dc85710c102de21f8b2081670d9c58f400d86d2003200ac36d002902be21f8aec81470d7456f409f86d22b1204bc447159100de01b8b24801b03bc1a84007891612b2000c0070002003410a4095835e24144c6408786d60bba039c233010901c6038858880af01c4472805711d101c63118306808b04dc0a3403187ae00a200fc44907b209a421a4011823a071a002c03f00f9000e5a0804f009a00440028031000621a41128097011a0b04119804f12d5000e018804f00220014001822500a201140168233003e05444b888f9165206d41278974803f089404b808d05820294119804f012e02540288043003e25c413d8b29130625d4032829703ae061c52184c90a5e13dc12f811106860e744c2406186ea0432022c04d0022013c018846910e205a43124031802200140018031008a08b401683b707660ee41d1804f095607a413e896712f623d40528111084501160188011000a0fbc13e82fa80630014008801f0062013c026887107c62cea018c225000a004400f804f046608e41588986803f013c428822d046625e200ec37105e5006e1ac82c705c9004e1ac82c7052900465a08003000a08940228013003600c40088061055e000c0028b41008a006c009803100220184051806f00be0ab4112804d1652007c00e888900e20454059401f803e0a2a038c003000a2d040228013003600c419d833101ca01c2030c23100a201340218b39010e22a2008c00500062d040228013003600c414982ad00a20134008818d110a228c420816900ca0184594889a80c301340288885021e02e403080d309b613cc0c28505113a04ac07c81b710f101861128283009a014404b809505ee0bfc45380af073d0046001800516820114009801b0062018419d8073044a004c5a080610676000c0028045003600c400f836d066a0e8c1188293062e02e4026809f05fe004405b806503b2237a05bc0ad021e0a4c02184c08023001400180b916820c5c0228013003600c4149823100c20cd419d809f041602b408783a30086020405b84f90a121504095814b029e004406285e0816f001405683a3052602ea04fc0ad021e0e8c2e3861d013e034a030c00500062d040228013003600c41188293062e02e403082f7066201cc08780ad02d2034c2e48627013f13cc26d8505030e04b409581c30986126a039c22507d62ce2030c00500062d040228013003600c4030807110c6069a038c045000a013404b80950c2e0bfc59e4061800600145a080450026006c01881690c2e0bfc002800316820114009801b006208c40b4813080630144026804300c200c44528087112500c60308073006202e4028804d00e2068c442407180de08940268043010e22244488af9030e075c0388115112a0ecc0a840718086021c018806f00be02e402680b709ae0ef44458071110e06dc41e40878062017c05c810f013e021c0da40618172025c04a8051009a010c030827f109220fc4208065052e075c0878073108602ac0c3812f016e0bdc17f84df109a097c1d98343073102be19d825c80372ca400d408789b2135c27980b701a6021c10580d08037004c13d8225168209c40228005009a006c02f884b107e08c40b4884f0562172200dc01304f609e41388045000a000c04a804d0036038c4498889107e2ce405780b3022a044c44a88770696043407a40b3806201340288885030e02e41128043016e2a0405940e3802609ec1388045000602e4002809500a20134021801b021e0074425884110860a4c0568169030e04bc0ac82ff0256213407b883d069603d200ec10f008a000c05c800500a2013402180310202027c18f842309ae05a405b88a5030e22f2009cb41002600741128275012e02341f782c0803b00145a08045002603fc5948003003a038c14b804d1116013445a8051009a227405c8097012a061c09782f705fe231c1d9839e81c70134461401d800a2d04022801301fe2ca400180b900a20134021801d1122228c46588bb021e074c01a80ab030e02dc27d83bd116206dc43f80f901c504be08780ab09b500760028b41008a004c5948003044a025c046812f058203fc02683b707660ee400e810f022a225200ec4ab03ae0a5c112804d003a2a142248171029208ac0b283b1112d0596028804d02ca0fa4454416583ae0a5c026804301a20a6c42682ff04310526028804d0086227c44680d1108903fe07f812f844a025c04681e9058103fe032805f044a025c046804d109209cc13a8a59058102de27880ff09b90186026817480270134022800500260a4c0ba4013809a0114594800505322d041fc817f074202dc0c380ab021e000c0468043002605241138169117e)) (q (ReplayFast.packedGroup 6 0xcc14b420b8e0a12d438b4033890e11ec58583270065069e14084d3038212d438240e584f600841da84cd01ca128418f83570f46069c3fb40e5899a09ec01083b514b6038413e80e508821c44164871681cb03943fb820b0eb50a8619087d6852f1d3c25a876085031e3c25a87a281cb11ec072427d89a605ec3cc81c10e2109ee01083b514b603bc1d0881501c21ca422087b503821dd4105c37b091a29c42dd8a9b0aba119452241a786420b020bcc37305e609ec0854031892611e41ea8030804300840bc848104fa082c39087ad06e612dc18b8acf05ea069c0fc87ca84fb0084105872108861f940bc847d0f5a070413e831d0ffa01943648297083604b213ec7210f5a07043f280ff099a0a5a105c3c5087e05e42408021149207ce20d86ca83b30e1455f4163890e058a0d6c1f305e5009e013814682f300844124163878a10fc58740af953e06b42de40a186420c9c37f406581de027c1ca8432804301940108163014101960328a5b01c205e40bd837b06ae0dcc53680af0d32106c25f40af890202bc35e879b0eba07042184197887e13d2057c443078a02bc0cb417980ca296c077847d14da05e438c87a50ec6076422181c1058214d20cbca4908361a9a0bdc321097905e65368179090a121c3ab4179878a10fc52482fb0836135c357406582f20dec03287bb0e5e1b540e0819516621dea032c35700ca296c07780e108fa0f140bd83e1041615cc2ad82a082f70f141bd835700ca0dcc23e8a6d032e05ec057841d0f3e1e1c55283c70abe079c2b883e4815f11f40e0827d0a6215842b88347015e0b0c183417994b603bc14088190e3a1ea403286c5032a29d42b88b09015e079c0bc42a1954a29b43cf81c10e290a063d481c10e39065e53683eb0d3e157c20e85710dfa0f940f383c682f71ab426c86c082f31b1420e83c70f8d058e19384cd096a05e438c87a508860704260841b02c505e61938481087e13d421f84cd096a106c34d816386ba0c9c26684b508f60a0435440a1899a13e4010848108f602843ef87910e0e0ecc1bd81c11535028626684f900420f14050810189022bd2050c48108361a9427e81c100660d5c35a4033890211ec1d4847b09f5008601083b5105900860198823078a1c94032850108fa1ebc0e080a107f2203c150853f0b760fa43b781c10a7e16ec2918629091a29c40c68a4b15c229440e9838908ae06a40d58195032e008426d81b0814300cc39287af0382019407781bf02c61b340ca84d5039100ce0198065888610fc39740338a021334019871d0dce019428140338a0213341ae847d00661cfc3bd876704fa1584205806581c2296a019c35d08fa13fc266835d08fa03dc28281bb037203840b1848d0f7a070429f84a30b06040454d85030b76146c2bc806507060e04310818d02f605e40578457014200cc54a450594b6039c0e3450386ba0dec2058aa314e114063f4870b0f2a070427c847d099a1f841ab837b0a7e16ec5388754898b131424d44ff8f76070452881950da913c6278849a89fb2c3c34b44fb8e021e2c0e08a51032a1ad227cc443087e1c1a27ac49509e3291c58444b18aea2c22235c1c10db50e2e044856307150b2624582c9070a11ac25844ef80f201821d8c3b1088210fc39344eb86f61c32274c4530e55139e1ae83570fb91366552856104f9135e0fc83c689ab14a428c817889a71e8c0e0871683470adc0d141e383c6088a268c47d041509f6220827c899b03bc52d44c794821262260c47f06ba2c4a25ec485156512ee51e8ad489732afc24d43b589660ed225bc1c115621b2429583f6896b0dec56144ad950214da244c171055d11a601f810a8867071c0dd4431832a2cc2211c49304361022206ca630931102e1638afe88071fcc2208708864b1dbc192874887f30d741ac880e87ef06540e442a1901e0b1c3f442638e9a0ca43a240938542098c142408b80ce01b404580931601087610e840687db11ec58541bd80d201ac0de43eb8e3a2a9438a40b1821a02c406f412b890e121439a40c981922a0c09543e988a62bda1f1c81708821c6a1ecc83308821cc21e4c4410dc90f1e1b9833d05e90ef659784ae800f0e1400343b788821c8a08fc11f037505fe226817e876b113452641d78592075a1d9c35d06ae1f7a1d8c82908861cb21d4c37b153506d61bd81b4874b0dec53843a1902a0d5c40f439d870a0dec400439982e206fa18fc76906ae1d8217dc41906560bec1f0430f8cd20d5c335430b870a1fea184c3230ff50c1e0f382f2860b079c14d42fb948e1252175c49308f10b2e21f84410c9d09d621f8274858328e40978597074a054215ec37b0b7a29da15ac19514a10ac6158835706b619f2158c7db06be19ea157c1c70371067e0cf830e853710fc57983de8533110c29f429586c20a5214bc35906ba203214ac35906ba1a12141c453091212b2127c2c7049d0a0624081c1161509f60e085a884f30c9c3b4427588821bca139c37f0959097e1ae865a84bb15ec2cb41658ade15642a8848b058a0dfc0b2424f88fe2b6a10cc329147102de20c80b6839b120c10c418f863a0c9c3fd4183878e114c2184105824e1632037c4ff0a5a049c0e181bf01c204140e6806f031e060a117c2df01e60d3a10cc411092d08562498402841b06e408c80f484170f1421f81fd94a6) (ReplayFast.packedGroup 6 0x25b44e5889b1276033c17e802d018e273c276833f099e18944ce812900b100be04681a5058a124407b80030c12010c31d831d168228e419f85990b2e16842d186250a9a154c2b7852d06ba134c1728035005e052c1488123014a04a405440a5814a0162091c123039d0a4601a849100a6013c02688b910d60b8c067840d018e12b414840a58992132c54080c700120b341be84f6805f014c028804f009a272c44d82fb133a02940178293081916ce5a083370c3516c60e184c283bf18ec301804f009a175c06f86090386077a2d5c5290391077e18b833f147218942d1812703bd16a619f8b408b4b000c30744b1887e12c22cac50b08ee2b1a138c271077508c616e822d82de06fa05fc2d1017d01ce03988e5045a287a039c073046223722c6c1fb0981162e1b982f481430284387831d0e050fae1f5858982f61f3c2c3c41f0d9d0fae3ea83eb0dad160e41281810fcd160618e8806871f065439842df88fa11fc3f740b5890a02d216ec2df05b906161c782d903090b7616e80288af70c9c35c4579863a0c9c35d457383861632072c7b301ca1ef22b8c7ff104a202418c87f48acf20741bf88048ac71e1433a81270f9905ae22583db02d610da2afc47b15511566079855185be03022a7ca39147e06322a4c16d078d001614580050509150613584fa8a7b0cf4281453b8906105c24b410586be041212ec48304b914de093834c897b12f41b0835d0cd5053e0a787ac8a6b1dcc21f87788a1f1ecc21f87b889ab0e442874165863605921c7c493071d09ce245827284670d6426a4231846208ca298c44f14d114be0be8a72835b0dc40d64155813a055228ec36515750c7e22385b085831284160414986ce0c7a049c367012501d603a8148855310d4154809a8a370db422682bb03f60a1228ac33d15a1144e1d58345055a096c273450f8472008227aca6105f103f655280fd07c105961ae81648973049c25c419f8926086c0cf412d88f604b225cca71165a0d32238c83108a620ca237c43f08861bd2233c1110971118e231843485d70f2c17543c1837206fc08c81c68723112452641b388de06ca09bc3c108ce2b5421b40b5864213d2059c3cd02e202cc09b803d02fa02d2188c1c503861bc201fc03f08e1042e01e810a853f0e441dd829f0621138616f82dd149d0e3e19b84e081d30e3c074450b8892187a00bc023002e051a284c21b164d141e15d8314823f0b3c08f450586622b3a281c1f908150bfe21482fe8a0302ac0ce44ff868e1ada253c1c1053110ee225816d087505c613585b4816b01f405a8a6502e1129625384a5050a0a3427ec0b500f913e605584f8851f0d9c14744fb88922a1a27cc189151d0a4614982270b29033606680de83ab0a440ea826083bb077457143ff811e118a1fec3ff07f90fa619386da84bb073412e83c307d103a61b480e889cf0dd414244d9837e04640dc44d5858e153c1a244cd8382070c32442338466089c469403b80760172263c4c7099a05fc26a44cd899a18fa26ac63f0bde105c31944d3858a0c7417340fb889a134a04ac09501f5134e1b8820104c51336309841f0bdd131e3178b050c7d131619885a480d701b403585b48473113c5264085881e08e404242578576095a10fc21f146a0a2a260c44d07e512f63c6835f0cc912de1af835d0cfd0c3e187835f06b61e82254c06b00da169a244c1c506be14fa23cc377158d11962438394841700dc06f41e9841607a410d842885db07040e4411f86e20804176400d84d60032087c11b023d03261bd88c0817302e408780c888632ccc1628a6688170dc417a440788fe0d8429f40fb91e224cc07d893687f310141fc86d6880b101436784110da1101620b841b104d0fe6416841310610fae20e882c854b106c3224223868603d20aac02b00b104ee09d815483c30a940f08222878f111c1e343e988220fea1f2c26b15250f861bc8ad8815f0c8405743df858a0c7426243d5867a0bc21a6c1c3039509b6136834c878f0f3421b430387a60ac2166c0b9059a0c0a1d7c25b086902a605483ae876b0b14180422d845a28521d9c54d16650ac62258ab8852b0a5415843a9887e0f7a059c44901650a2623d8aa0850f0a242548286853311f414c43a18676021a1cacaab092d0e0e093835f0759098e033806d051908ae05d88cf045623a20dec091038e06f2127c359049d012e131804a837700a407581ba87030354060434f80ba037a0fbc1f705a60bca038c49300e10bfe203820b07350876105821c84c7098c19582fe868f07041fb432588f62c4a18fc267050908ae11588d881d303a41a742ff8e821d14193874882bb053420b815c81ff11ec07f42fb93960bfc4b642e391720bfc43542c98902131a099c3770265012e19287548003012c00042af8d621f4420b87d4852f053452f413382662302140c47d05360b8c096427d85760efa13dc41b0d39082e2498404834f035c083417b8832106c358417994b6039c2448137055d039620d86aa80cb0b1c1ac80e1068e0ddc1dd4033857e0ae404d4021804200cc1da881c806700841da803300ca0394408882b14b603840bd8a6d100503961b982d101de05e41a94065876a0084019882b0fd6133425a8810806703940198a6d00420ed403284e6806700cc53680e48067039413d8021076a01941058441034e)))) (q (q (q (ReplayFast.packedGroup 6 0xfe4249821b00b613540a3813507ad01f60ad815106de034419f840f04ae135415d81fb0982146c226807b06fa11cc03e415b82a20bdc240818507f20614189841504aa15441b0847b070614fc2cc84a30a5a163c2908a3d0ae607240c684cb024a04840ad819308a6115414481b10c6206ac26d415181a20a8426b80d1033a0a7c2408215063a0aec24c83bf0b2e0ddc0a842a1833a03441fc853d0309067624080d105420dbc26a817f01a2131c20782bb03f6130428d844d00f60672150c47b062604a40c282a10aa2105424c8361154d0cbe31b8aaf0c590bce261869c84b31b2c20b8820825303440ff813f028a131c09482f307320cbc12c831706260fb2179c35505e50e660ff82f087071b4c20b882e862703440bf814307a10a7e35f841b10090616068817f0309095e2078a7b073106160c282a506c208563f6841b0d7106160c3838301a2086c19f840f030a0364189829f08c208520c2c0d1081e095a02dc0d1067e131c242805b01b204f40c24485881e034410d8256870712041c1848507d90e0e0688583057609bc2c08ac0830f03440bf812385fa1324243833707da061c091811c866f07cc256832708361fb20f9c1f31039061e414841b0da5048e26480d1081e0ec42c187ed103a161c1938a3904360cdc2d081230ade061c1bb83830a1d161e26485830ffe28e42d1852d0a1e20740e5c1270395160e20d843f0da516061bb83be854b0a94347457b8ed20d7c32e45798ca2158e37b85370e45154632284170d21094612886a289931dcc20d86a2890b132420d826e846f207411b868e85fb0bf4340835f0fcd0bf61ae83610d110a8626484170b021fc2137c7ed063a201212cc485090e1d7a128c4170eed06d60da82fc81e303c408783508377043c2194123827a048a0c7c18f0541067623981bb00fb01f412c825101b20674137407d866e037403e450186161404336438181c20e0228bc73b0ea2055c32f44098ed60c9c3a843d787ae102212fc25f0e9a0d7c32a45098386070432680af0c9511be23786e1087e1b8a237c44108861dc213ac46f04ea1ec225bc47b090216da1ccc4930a11059e25b81670fc5034606883b283c70d741f640d181a20e6420781e301490dce1b981f705de138e16a814a88331dcc315862d02e6070c2a784e315810b2e1ad881281a3103c06881e30731034620c8586810b021406888c9047a235a0f1c3cb03c50b06327868d0cda1a1c16582c115d514060e286f2895f120425743998b12050c1cc87bf0732107c35c43998b120f2c1cc8501004114161b7814b021a041c01b80bd01bd14061b784c7081e13840a584f781d6041a1ccc39909ea02a43c286fb0cea1ac420381950b550e662c4841f065228b409f86ab0d3a1a8c575836106b20e6432280ef0d8509fe13f821689eb1f4c22086fa89db0d841ae864284bf0d8412f44e388ae28e42d1852d0a9e0a7409781c902221402270c1f50981105635c84170fe10f461e884170829135601e810c84ab1aac20b87b683c70804260407d84aa07840f184e7050e023c03e44cf82520e82266c1fb0576146c18f826f04a1132e53e84ae89931ae418e86be8987105c3954491892212b62bd86ca8923105c41083270fe1117622e84170fe20d74410445d8d960d7435c4415945e1a721e8c82f08821caa1d9c3b30d62105c3e843b3883e105436842f98af20be21d2c32b0b050e7e37781c50cd10df6263840f07e6096402d81ba86630dfc1c1409381260e7a08fc331023d0c2e0e081c30c9d0bf6185880a817f296c01080be85f70ecc2dd42a185421f8a17cc6b306421ada154c37105de0a2e1b8812904060bd201dc03b01bd00fe142803f05150676076855082d702bc3cc4167896e0d8434341578386101a063c2d9006102963c283eb0e8e0be43e78a970a3e12fc2cc85a3053a14b433a81c3069a048409281c90ac602943df836b0a0a2c6c15440a58c1a18440c484e30aca145c2288361080e0a6405280c7087e06740b3830302d605b422d842902ae18e217ccb2b07d60be43a387c5152e165c51e8a71074a0e143e68aef0f850be61f587cf0e8e1e1454b8597147a16642ba81bd031a11443e287bf06b216443e980cf014a1bec0e0812c819f050456580eb019d0b8e25984d485bb12cc52642cd88a20ddc2ca42ab84ee0eea154c7c5070a1f0a052c0a50f9d09b613686708137117404d429388fa271a0d7c0c1035e00a2148c2f305aa0b4c0a0813d0051046608c810681eb005c07a426d8cee0c743394231890a157a001c003046108e600182dc830b000c0c241df80060aa20eec00309c100c60018030839f000c0ee41bb80060f420acc00302b1069600181ba8067000c01941a38006068a0a5c003149d026e001809a8053000c0144129800628c2091c0031475033e02882b0818f10fc3e940a9899a198c0e286e8814b110c37d408d889209ac0b8843907a60aaa02ccac708ee0d9c1358171036e0d42029c00305ba09b401440518006295a027c44914d1013656e859680870d94569400380061692017c32109e900b6243855e8007000c30a833d1681000e304800303be16a42f581950bf212cc11c400383be18242d980030be20c7401681c100f6176a016c60909860be2001c5b303be180c04681a501ee000c304805300a2013c026802f029a) (ReplayFast.packedGroup 6 0x2dc0c74043862e121c24b8597147a140c20583050085003e00c805b0252003c037806706c2121c24b85a30a5a025632883470c89019e0078067090e0064045c05b092e168c2968709068e1ae2037c095001e04a40378067090e006402d84970b3215341b6844d029203ec22084030bfa13d43898a5d03ce05142558a5b094a038406b825b01161564133814a81f7121c062c5770abd030e02d8196812b016c0338129001e0ec404a400f828604a4033805b001e127404ac487092e16640cb81e2801f04a40378067090e006402d84970b4614b42cb8a3d0b3215fc23d836d012a03ec24f843f023a2c0c19788050c5610642a78a7108aa115c09781c9070a119c1ef82c5033210b41bb8813018a030c00781a9028208bc544813d03a200a207dc487092e16640ab84b10d1d0256243811302a2157a048c44d06de01f41f781f509cd022e243805b092e16642ae808b06920f8c575871a8117121c02d8403146e157a037c05b0032019c1e8806f0286022c048835d06c2121c24b85a30a5a0cdc276409180de016c0a18487092e168c2968597147a166423d80fb012a0a9427f408b80b6006403383d100de050c243808b0abe11043288091076d03ee3818a9f0dfd022e284801880df01bc02d808b094212740b380fb02c613b207dc0fb065a058c35b40fb82c61902045c48700b6125c2cb8a3d01f60c2c045855e81f7121c05bc103092d01be243805b00de065c0b3406f889e121c02d84970b4215bc2cc854d0b46065c05b80fb0abe047408a8805046e049c0378b33055a0f840be81e7051e204a07dc487032e125c2cc80db893e078a05bc1130cfe070c01640958cfa2a7c33c407d834a046401440678032019c03e853d06d60cec17a820100b6121c0f3829b076200ec18580fd0abd00ee1b581a7007501f61b5833b05ea080c09e81bd099d019e033801d81f60072033c05b00320f441e78067090e125c2cb8a3d00fa022e2208711153e1c7a03ec05b00320f4403e83cf00ce016c24384970b4614b4160832d0e3e0fdc363406786e206b41e7808b08160bbc10182d5027a00a40348067012a1752045c07d079e022c08e81150123049c591408b889e14f40d68371005a022c148820305d2036c09e81af005203cc05b880b06b61a1a03ec1c3090e125c2cb8a3d01221a0c54f807c829f1f6419187be8293113419f817f03f6146c15d850703c22a4412941238a7a0294191868306b61fda07ecb1b05961a3a05bc32d0d1d010e02187fb06561f02021c323153e1f2200cc48702520064179804300b602da054c0a90cdd02de24b85990cde050c054c3070f2615dc203404386760dac566402f878a016c21f8a48803300643ac8129090e016c23d84950b3216840178043097a02dc169831304a209540b280a8816f050c0174043808603f40a1855d00b611ec16980b70435010e1878201008503f60a184410be6007610081ad09c6007205bc14304aa06f452d80e1154a0e7c1b280f303ee052a017c05b090e00643ac80fd092a16642ba802f0efe1e6405b8788805f04a407e84bd00b6121c00c8759092a165c2a985990a9a00bc10d843f029e1e0c3c78a5d06fe0ed4113840c805f121c3ac84bd029212542cc854d032e00ba081c4b10b3103f62438019025202fe3ac805b020602fc13a855f0122140205fc05b017e1d643cb877f0f32199c21f8091163102fe02d81030eb202fc07e4103861e010c0f3829b030903f602d8103043502fe24a85a10ade16642ae80910f56181c33680fd02821e8c09e8ad701b615640d680288123127c278401985e604a402d8019097a121c0a18313028615da00cc2f3067a07fc0a182f100320b540a58091017d040e21f816b029d00be3d5812302060dfc017425d829a09720a4c4970b3212c433640ed81da0a9c1f88148854f0a840a540b186de041c28d82bb077e0d2c08d82a680770dbc19d858b016200ea0a4c44d01da0fbc0a4814a869f0dbc08380e116560fbc142825b06921e9a103c36f06761454083858b01ae081c058834e85e7121c02d82f3092d0f4603d8020879f121c0cb43998402102a1c1c1c10c990df636983470e590dce22084f086af11040ab4337868e193208cc0eb023210ca196c35f06490a5614a84b30a610c4e2af830788821bda179c59909621eca16fc1c30382191a169c6ed0cce1e5c152c4410911033e0de80ce85430f3c270428988f60b7a0d6c2d3035909661ab851280df0d7c03742578e0a07043c741c58ca6071436c4255862219aa128c6eb038a199210dcab7005a1d0a0f9c76d06ba1d4a0f1c7b30fda055c347419d860e0f9a0c3c18706c20d6432c41878e960d6c32a41858cda0d7c3d5415b8e9e0d743b441358c8e0d7c36f40d18b9e0d7c2ff405b826a050c09a805b01a205fc12a81c105e5054634081c30f2504d602d80e503860a94094c07b02f1048e3cc84d30f1d01f634381c30f55016e02d84c900b603440bf825080b7048c03e805b01a204a403d83b08253121c26b81f3066e078c10a412380fa121c06884c7062604a40bf805b024504a619e83728247117424883ec80fb016c068807d025214f40914129880a01f602d8129030e11ec189855100b609641af853f0b32121c248849880b7016c264805b01a2094412b819c80b70544196815101a2103c0ad836f00fa)) (q (ReplayFast.packedGroup 6 0x6e2049c0c901d22c7203ac367089201d2046c26b08920b442d681f90a3a0f9408d809280b305b455a808d00b101d606d81710206142c0b7823900ea026a082ca970b320a6437241038a162b1c228813282030b4423c40fd82da0f0207dc25506220e0a076c2310e1d01a623d857314a2048409284b71532062414e8b0c80a701a402940dd84f61c9a012c0dd004901a6034806d06a103a622883ae80070dbc0778469000603a421940eb84d610ea070c49302b1036e135850b08c60ffc151800481ab0b0c06940c5818a1b5a068c0510892098a063c1c3020903161c787bc818706fc26c80f481630c94058855e80af108402b40a981520c3c2af40bf83fe0f52018c017006102ee207831f00b502de419843f105902d60a7831d06521f0a058c483090e1022045c08b024e0242054c6f708861eca050c39304d6118a006c0ef03760032017c02f0e6102561b885928123110c391408b88861942044c1f1089209a415d84e6810f043c1dd408588fa07f2017c443105900b6016802e80e716bc039402d805a0822032c041004d00be032802f049a090412388cc804308ac05d8235004101ce1e9806780e2031c0144065805e0194121823b11c901964698249142900be0178065047a08fc474406591c6091451340618736088404b4031808a00c202bc39b0802025a018c437087201b4028402f942e284c12588ce804f009c104402d83b6015a012c08500e5008605d8228803306041d287be801f003c3bc800f00b600840168087005e009424e8019030e29fc16b825b05d612040b4857f0306145a00cc031004200bc19a802d09de0184084803701be141406a8018806300b4010817f09020aec007805b077e0ddc24b8597147a0a0c3bb4025805a0254010802f066a00b4277810900621414012801985b200641504031805e0084016814300c200c41b78107001e0f2419a808700b60aec240855f092e02242cc855d00ca022c39e402f80ce021c007802f0121019e0488355005a00840078067020e0424050835901da1d92050c087001e1d4a048c091005a0256007805b028601bc1e4812c8123021c0168021001e016c1b78067020e042418b80e102860f24192849b0b32051407780eb0aba04fc0a5844d012207d412d8089069e0d24045c1c10db902262358732810f0074016404b94da081a017c75306c21982016c00f0ee600bc02d83c5093a00b2017c00f00b600bc29a812c805f003c01787390386070432e807b0dc100be24f805b020100b62408a4880430084016800f003a07ca010c02d001e016c0178087005a003c025802104bd021e02d800f005a00bc010857b06e604d2017c02f0096056c24080b68097131429e8742805f0d5424d802f0b3201ec2ba857b01a20ea40f38290805f1274278815a805b003c02d802d003a050c044802f009605fc20484830abe1104043402f801e016c016814301120f24192402d801e016c017808b012a11bc0168324812b022c017800f00b600b4017800f00b6126c19285a3087e14b439c876900f6072c32e408b805e003c02d84c50a7a1d0c24d83250b4210fc237856f0e721da43ad807b06621972017c00f00b60224017808b012a0c9c39b81c300f6196a04ac733038601ec32a408b8936166403d808b038612c432e408b89621ce2044c02100dd00be262849f00f600ba016c4d10059021e1f486de80df0b7c0e2402f801e016c01781c30cae196c05a865c805f04ac29e80be805b09e43a7400f805e003c243805b005a125c2d1852d06f900be0a1800f00f600b434988290386121c02d84970b4614b42cb8521147a18dc3698635031a29c41a681c9053a04940908193005d010e19d83a1027a0a2a017c08909ca2954292845b052e09740a681ab019606c2016c7b9001f003c021802d00de047c017808701160e8c243805b092e168c2968597147a16642ae854d05ee15dc04a836102ae11042fd85f70392066c0c68a7108ae02ac09084e908aa10bc0bf838b0df60b1c1a4832901f20b9a045c4870115021e017800f00de00b408f848700b6125c2d1852d010e11042bc406f890e016c24b8599005a0ec4050800f005e13142bb81e300de030a050c00f005a00bc26283b100b6121c24b859903c6058c35c408785fa0312017c179005b050c03d800f090e010c02d84970b4614b42cb8a3d0b3215fc2ae854d05ee0284170808707460cd401780db01520474197862b0d9e07240cd818d14e2115c0cc812108aa10bc1bb838b07760d2415d80f9005a0292054c2e103c5021e1708487092e168c296808701520a542af40a9822a072c08e408785c2121c24b85990aea127c04340a180f6003c243805b092e16642ba84c50226021e2c881e28087121c007805b092e16640438043098a02a2043c1790087050c1794031866a29fc1c682aa805b0ca423640198062109a007c48700b6006424b8599001e0c5c021836d005a0e640a180670292053c18e832904da0d5c37c4067842e041c06b80b1041500b600c800f00b600b4033406f887e0a02033c067087e09ba033c26f090e2bd2016c043062e121c02d85030816079c14d806700760c2c03783b1005901be18b8ad70245019e18b808705aa11d42058503014a04f40e783230c31010e18b848700b6125c2d1852d0086050c1cc80a1068e0be2021c4870086) (ReplayFast.packedGroup 6 0x14a4046863d0c16121c51c8497062e0634538845106ee002403680bb012e15242ee8af1074e09c403185e48013017c2cc863d1472148c046842b00160024041807f0102116c2c284f30a1a054c51981b080db18f402f8599039a179a031c63d0c16017c2cc8605011a14ec31883d30b7614a40c6834708a20ac42fd405f811e1464305805f00c601b42fd408f81fa0232036c1c100da05da046c00f0c7902160098481092e107c05d81fb000501b60ca8012809b0c84026402980da00a2028c3c3082600e2025c00306560c24001402580a20f82009c6d7000b004c35f8005015e1b2a009c6ab000a1b2c0098317095a0cac53582cf000600cc05f86ce802700143658abd1582168c1bb837b0a5a1b0c29b809f0c8900162f780250d56191435181c30dae121c019804b0d9e1b0c0a1813f028a1a7426786b900260724598852b070a166c35f8497066a103c266800480d31234047402b80560232029c3590b71012e012864516361ae435583630d46070c36b8033001e1b3c0a1869d00262cc41bb8052804b0dbc2f780690dae012c257845109aa13dc012404b8dae1aac2de85c10b3614b454b80fd0d3a012c1764069801e1b5a02dc1c307290016207805b076600141f5404b80261ae40b980c5002a022410080ba80271a8c2f78173018a003c042844301120f34034840f017616340f3800307660864194804b0b32004c043406982e603140078085088602241e6843d0d46121c2f784970b32165c2a68a3d027e05140c680e908a2021c0ec801f0d7e03840348093000502163518173018a070400780850bde05cc06281c1081e003c00a8089079a02ec2c681e700060ecc194804b049e021a042c487092e165c51e812d01d20d64043406982e60314034809508420262034c173018a1a8c24384970b2e28f4007809b079a111c53880690b5a1ae2034c377092e01a404380850d960ccc01f409b818a026600a8088812b031400783d314f6108a025c26b06ce15040ee83fd00960d4a049c2250652109c0ba801a8123123c10983b4809b013424d4085858e0212047c1c1032a0ef2046c155013a1672029c22f01660f340b8816f040a014a045c47f14a1012e07982a6808316bc04d401986860262001c7d50116029402d8003009602d420782af000b0c7c0208447027e01ca001c04b0f7e1f5404580a500b6001433a8019081e0c7c0f38747090e184c24c85990a9a006c00187c480971f5405280050cea012c00cc08b00321f54052805b088e001433a84b303c900663e6808b081e1f54052805b063e079c3df801906ba2af42cc85970a9a28f400d82e501aa1f12045c7850faa022c0e086fb02860292045c7d5152e022c2d1852d0d62050c1fb86fa811702943ea40058f0a00143e681270faa070c3a384b9025e0dec18b801915ae1f12002c7d5000a02943ea86b10f0a2a5c2d1852d02860d1c37d40058faa12043588785038603dc207805b07d60abc1e681430df606541de836d05420014228821d02760f1a044c0790f65021e38d81950d850116073810b008901be1b3844901d6036a01ec1fb079a05fc22684630b4e025c04782b700de0a1c01e8538810b16642cb855d147a024a03cc6cf032a1c9a002c449011e099415c800480eb0bec139405d807a13f2028c0f9154900ee224826903e2139a013c37500e900960288058802b00cc03d8014804329b401d4015802a02140168032802b02140078015004a0c5c224803306ea0f7401382bb057e029421484ef021a09fc083805d04ee008406f80bd022e01440ef403786ea01e40984025806601ec0428033004a00b653684d7007500960128085006606841d1837501ee0f7401382bb057e0294214817b1402271405584ef020e09fc02e808701be035c1868138804f00940428033001e11241ee84ef004e09a40448397014a10a401b802c804f00cc0078085004a00541dd84ef06ea041c08d81c7009d00960428033001e112401283b914990096042833f07ba10a4052800f06760cd40198449004a13bc01340878042285c06c81ed03d6262405c8960804b139c1cd8024810b003c22482dd006500a6134802880eb13bc27b805880df112413282a309cd01a622480a080b3007c574816f0051013e06481a48073110c042403387ba003c21580330822106c07285e90bda19140e180390d860d6c034844301fa037201fc2bb077500e60e183dd099205ec04680e9042a16ec1b0805905320372019c00f007203f41e983dd152e16642cb8a3d0066030c09d803f0966164c1aa806f009e063453884a708a207a427580fb012203b2027ca970b36120405480fb057a0e7a01fc3dd001e00e407e8033018604ec54b8597147a16642ba83d3021e0634538845106ee021c27d403387a611242d7836704d6040c02780f108ea0b442598075006600fa043c27d05fd00e600780fd0aee003c01c84b30b260d540378095009e12041ee80a90162022c232406f80de041201cc3dd021200e415d833f010e03d4219403982120db424084970b2e28f42cc857507ba10940078449014a030c2c9810f031a114400f80450a5e010401c821f062a0ee4010410f87ba030c007816f00de041424e8187037a0db419d828b033904261b6800f0892042406d408d94f20ce40464109897e11dc23c40e9831a0b3453840c982de))) (q (q (ReplayFast.packedGroup 6 0x127421e8379003205fc0fd804d091e008404883010422008c599854b0ab60d1412d803c80470de416280230ad615342ae80a3068a00d4130854300c9008e1d683ab015a018c2a385450a66137c03281d5006a08ca010c379058a15542ab854d0aba15b40518259004a00aa00cc029006e0de42b88015079a127421e83410042079c2608023084e019c2b483ab00a20062010c029006e0de4599854b00ce008200cc03f0032288201dc5610b7d005e07e8143007601ec027800108fa00c401581c30b1e28f40de800f078a005c5388377018e00a4021801504fa00041f580470525004600d80330509002e02c804d009e15dc02481a10082004c0068031001600041e68145098a005423f8031001a0684024804d14f6005c0a6806914a211444e4806b00aa06dc00882db01810106026800f0082011422f883915f9016602f83cb05d601c402c805b00c2111c0a2816f00e501860248577009e13140208015011600c202fc04f098a0a2401785770026003415a803080b7136411181be8043013424780610861007e0368005805a04fc0a28129037a0dd416e810d00fa001403b82a1003e041c0108426805b0b8c02f802d038200c2016c02d006201ec024800100b6017c221847d002a0d64528406d80f611240bc405f80f6003202dc05f00b6041a033c55b147a0f4c014803700ce096c21a845104e501ae01783c70081019e0148a2b006d019611281ee80c708941594003883a000a030c20f000500ce135803280bf03bc019405b86d200ca02cc2d70065015e18c835d00e901560358058809f015c02a8b1b009d015e019835b0055015600a83610055013e015835f00510006000882c809b0004418404b80020e3a017c001005d012600080c4808b0004238404180020f6201fc001073900ee00080b6806f0004404403180021ef2015c0010d2900a60008824802f00043be401580021fd2007c001106500360008730800b09f415d8a6f006d0006000800f002e0014254800d06de051409f805f00f90036007800109660e42002c0310342005400683f9152e167c28884250062005c112800101ee00140448161078214bc01589188013040401940018012050c00680010e56002400680010f6e00141a3852b0b360212000c009001a003c1e68481002e089400284170a76167c2cb85110afa1484014803b029a057c0538041032201bc01981d9157e0e1c01f8389000101060048143002e001401d814d082e14ec2cf851102be01542cb85210ca2010419f80cd03610106002853b0b4614b42b1403b8052001400481430dca065439e4029800a00240a1815d0dca00140ae853b0b4614b41a3873c801b00a401883c1001a00241ba804480130054004400d8052003c00a800d07a601ac0d181c7006e00260048772806f112401b803b009d00c607e800e805305fc00b40278636000a011c05700c1006e1b38032802f005c011801d0035008e001841f0025006e54b8597147a16642a68017037a003c00180270066008c3c983290036079c00b800f088e0f341f9813f028a06f40a1842700c61cf43ce838501c5008e0118012804f07740694023802e003c54b8597147a16642ae813f028a050c03f86e50e1229c40c680e908a200cc04b838504b600a4389834905b60e02010c0e70081005e00a800d804e003c1f58017037a0034004865d0092049c3b4833b00460aa2006c00f002e00345368021009606d4560402787d6005c39c8009004229b43d5804d0f31005e007800307d6016c00b879301fa0ca41648451001e003401984b50f560dbc22484d50061005e00183eb00ce005c0368487092e168c29680790391005e03681c10006003c1f5805b00ce121c24b8597147a095c2fa800d031a00cc00b806508a212d438f836f09de0344013406d80060fac03d805a80cf016c007874f0d422a5c19485a30a5a0b241a38451019e1b8202dc00f0856002432e86010e721d3c350836103862a5c19480ff0b4614b4024812502422b0416481c9068e0a740c4844500cd012600484810cba016c39c40339036003c02483cd10361e9c00981430e3607041a3852b0b3600cc54b8003081e1632024c81b0f4e004c40987650836121c24b85a30a5a0d1c07e871a808f07ac001403f83660fea019c0130f4e021c20f818b0391008e1ed802302de08b40b8820c801300cc3d9800f00660024023806d009212e45608089103a00fc5378ab4809301240078033001201b41fc8303011101260198009008e012429b837708a20b2440e803f87d60c5c01f4049890e149c25d804880db011c0e1848703922cc41de8451009314ac2cd8a3900660ddc18b840f07f20fac0cf829f0ace09bc1c28b1b1025011e019868e80130024019800f090e125c28f84bf0b2e168c22885210a5a011c0e4830b03860c0c34540478d1e062414e842b069a0444055845b0a4a15940368047009206c2004c08300660fd4007848707f2004c044862b0d1e125c28f84bf029a112c0e1859f0b2e11641ca857d147a14840b6811100120a5c0d8813709e60202041c03307ea121c1fc868f0b62125a040c1ab01960fea029c0530f021f6203fc18b068d002600484f8808f0024023406d80121392033c00909b9018e03383cb028d017e134803c80a3089c001400b83820142004c0630bbe018c02f85bb0b32) (ReplayFast.packedGroup 3 0x5c0174005800a001c00b800a800b10f40024007800e003c22081430019001e24e843d0286005401b82c500320db4008801b070a008422880070b7615741a2825b051a008c14240218286005401b8011070a122c1e6849d087a10d412d803b00a5006e0a18015006e004424e81e703f6009c599854b0ab6006c12d81d68037127401b81e7002a07ec0138b330a9628f40a18011012e11440034011893a10f401980210022025c01381e7091611445998b110a95006601b8015028610f401480190066025c228801103ce015a008c033003600441468023800a0172010c033007900662b88029002a00dc162842b07ba)) (q (ReplayFast.packedGroup 1 0xf140018012800f00bc000847d000a131401b848b03a6002454d4003800600e2002c017000a007c0278015005600c40e1847f0026012c5284005800a) (ReplayFast.packedGroup 0 0x1400e802d009e0004002853d002e15dc0068007001e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16312 : (runProg 6 (evenMask 217) (s16312,get4 s16312 0) p16312).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h31 h56 h63 h64 h74 h76 h80 h84 h87 h90 h93 h94 h102 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u92 := (R (R (R u90 (R (R Z1337 u74 74) u89 89) 90) u94 94) u122 122)
  have u82 := (R (R (R u90 (R (R Z1339 u74 74) u89 89) 90) u94 94) u122 122)
  have u91 := (R u92 (R u90 (R u76 Z1423 76) 90) 92)
  have u96 := (R u92 (R u90 (R u76 Z1432 76) 90) 92)
  have u124 := (R u92 (R u90 (R u76 Z1436 76) 90) 92)
  have u18 := (R u82 Z864 82)
  have good : Claims4 f s16312 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5800 u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u102 Z1755 102),Z7728,(R u102 Z1755 102),(R u102 Z1755 102)⟩,Z2645,(R Z4345 u91 91)⟩,⟨⟨(R u7 Z309 7),Z6774,(R u7 Z309 7),(R u7 Z309 7)⟩,(R u102 Z1966 102),(R u63 (R u57 Z3019 57) 63),(R (R Z5018 u56 56) u120 120)⟩,⟨⟨Z663,(R Z6935 u80 80),Z663,Z663⟩,Z2210,Z3469,Z5269⟩,⟨⟨(R u82 Z1121 82),Z7275,(R u82 Z1121 82),(R u82 Z1121 82)⟩,(R u63 Z2409 63),Z3806,(R Z5591 u96 96)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5844 u56 56) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1816,Z7827,Z1816,Z1816⟩,Z2695,(R Z4641 u124 124)⟩,⟨⟨(R u7 Z337 7),Z6811,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u71 Z2012 71),(R u62 Z3193 62),(R (R Z5096 u84 84) u91 91)⟩,⟨⟨Z761,Z7017,Z761,Z761⟩,Z2248,Z3572,Z5294⟩,⟨⟨(R (R (R (R Z1230 u84 84) u87 87) u96 96) u120 120),(R Z7416 u80 80),(R (R (R (R Z1230 u84 84) u87 87) u96 96) u120 120),(R (R (R (R Z1230 u84 84) u87 87) u96 96) u120 120)⟩,(R Z2453 u127 127),Z3863,(R Z5625 u96 96)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z6718,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,Z1832,(R u62 Z2781 62),(R Z4911 u84 84)⟩,⟨⟨(R (R Z436 u74 74) u89 89),(R Z6849 u31 31),(R (R Z436 u74 74) u89 89),(R (R Z436 u74 74) u89 89)⟩,(R Z2081 u120 120),Z3328,(R (R Z5163 u84 84) u124 124)⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R Z7104 u74 74),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,(R Z2289 u124 124),Z3663,(R Z5444 u91 91)⟩,⟨⟨(R u62 Z1515 62),(R Z7472 u80 80),(R u62 Z1515 62),(R u62 Z1515 62)⟩,Z2507,Z3886,Z5674⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z6744 u74 74),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R Z1894 u38 38),(R (R (R Z2875 u87 87) u120 120) u127 127),(R (R (R Z4963 u56 56) u91 91) u120 120)⟩,⟨⟨Z599,Z6872,Z599,Z599⟩,Z2136,Z3386,(R Z5216 u91 91)⟩,⟨⟨(R (R Z996 u18 18) u28 28),(R Z7168 u74 74),(R (R Z996 u18 18) u28 28),(R (R Z996 u18 18) u28 28)⟩,(R u62 Z2367 62),Z3739,(R Z5482 u91 91)⟩,⟨⟨(R u65 Z1698 65),Z7624,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2582 u18 18),(R Z4150 u84 84),(R Z5766 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5814 u56 56) u120 120) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1762,(R Z7778 u31 31),Z1762,Z1762⟩,Z2663,(R (R (R Z4458 u56 56) u96 96) u120 120)⟩,⟨⟨(R u7 Z317 7),(R Z6782 u80 80),(R u7 Z317 7),(R u7 Z317 7)⟩,(R u102 Z1973 102),(R u63 (R u57 Z3029 57) 63),(R (R Z5039 u56 56) u120 120)⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z6963,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,Z2221,Z3475,(R (R Z5274 u56 56) u120 120)⟩,⟨⟨(R u7 Z1139 7),Z7288,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u63 Z2417 63),Z3824,(R Z5608 u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5857 u56 56) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1820,Z7846,Z1820,Z1820⟩,(R (R (R Z2718 u84 84) u120 120) u124 124),(R Z4667 u124 124)⟩,⟨⟨(R u7 Z341 7),Z6816,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z2022 71),(R u126 Z3207 126),(R (R Z5119 u84 84) u96 96)⟩,⟨⟨Z778,(R Z7045 u74 74),Z778,Z778⟩,Z2256,Z3615,(R Z5301 u124 124)⟩,⟨⟨(R u57 Z1250 57),(R Z7432 u80 80),(R u57 Z1250 57),(R u57 Z1250 57)⟩,Z2463,Z3873,(R (R Z5630 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6725,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1836,(R u126 (R u102 Z2806 102) 126),Z4925⟩,⟨⟨(R Z462 u12 12),Z6856,(R Z462 u12 12),(R Z462 u12 12)⟩,(R u57 Z2095 57),Z3351,(R Z5174 u84 84)⟩,⟨⟨Z919,(R Z7147 u74 74),Z919,Z919⟩,(R Z2320 u61 61),Z3696,(R (R Z5452 u91 91) u124 124)⟩,⟨⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R Z7579 u31 31),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,(R u57 Z2524 57),Z3947,Z5687⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z6749 u80 80),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u102 Z1903 102),(R u57 Z2940 57),(R Z4983 u96 96)⟩,⟨⟨Z629,Z6879,Z629,Z629⟩,Z2164,Z3413,(R Z5235 u96 96)⟩,⟨⟨(R Z1049 u29 29),(R Z7195 u80 80),(R Z1049 u29 29),(R Z1049 u29 29)⟩,(R u126 Z2384 126),Z3758,(R Z5488 u91 91)⟩,⟨⟨Z1714,Z7667,Z1714,Z1714⟩,Z2589,(R (R (R Z4177 u56 56) u84 84) u120 120),(R Z5772 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5824,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1779,Z7801,Z1779,Z1779⟩,Z2668,(R (R Z4503 u56 56) u120 120)⟩,⟨⟨(R u71 Z324 71),(R Z6787 u80 80),(R u71 Z324 71),(R u71 Z324 71)⟩,(R u7 Z1981 7),(R u57 Z3034 57),(R (R Z5048 u56 56) u120 120)⟩,⟨⟨(R u7 Z714 7),Z6975,(R u7 Z714 7),(R u7 Z714 7)⟩,Z2237,Z3512,Z5279⟩,⟨⟨Z1183,Z7325,Z1183,Z1183⟩,Z2432,Z3835,(R Z5613 u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5866 u56 56) u120 120) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1824,(R Z2740 u61 61),(R (R Z4699 u56 56) u120 120)⟩,⟨⟨(R u71 Z361 71),Z6823,(R u71 Z361 71),(R u71 Z361 71)⟩,Z2048,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R (R Z5135 u56 56) u84 84) u120 120)⟩,⟨⟨(R u1 Z825 1),(R Z7050 u74 74),(R u1 Z825 1),(R u1 Z825 1)⟩,(R u76 Z2272 76),Z3627,(R (R (R Z5310 u56 56) u120 120) u124 124)⟩,⟨⟨(R (R Z1362 u28 28) u31 31),(R Z7442 u80 80),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,Z2481,Z3877,(R Z5639 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z6731 u74 74),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1865,Z2825,(R (R Z4934 u56 56) u120 120)⟩,⟨⟨(R Z514 u12 12),Z6860,(R Z514 u12 12),(R Z514 u12 12)⟩,(R u121 Z2115 121),Z3357,(R (R (R Z5184 u56 56) u84 84) u120 120)⟩,⟨⟨Z938,(R Z7155 u74 74),Z938,Z938⟩,(R Z2345 u125 125),Z3713,(R Z5468 u91 91)⟩,⟨⟨Z1659,Z7605,Z1659,Z1659⟩,(R u121 Z2542 121),Z4082,(R (R Z5699 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z269 u38 38),Z6759,(R Z269 u38 38),(R Z269 u38 38)⟩,(R u102 Z1951 102),(R (R u57 Z2948 57) u61 61),Z4992⟩,⟨⟨(R u93 Z641 93),(R Z6897 u74 74),(R u93 Z641 93),(R u93 Z641 93)⟩,(R (R Z2186 u74 74) u122 122),Z3424,(R Z5240 u96 96)⟩,⟨⟨(R Z1072 u87 87),Z7222,(R Z1072 u87 87),(R Z1072 u87 87)⟩,(R u126 (R u102 Z2391 102) 126),Z3763,(R Z5495 u91 91)⟩,⟨⟨(R u102 Z1739 102),Z7707,(R u102 Z1739 102),(R u102 Z1739 102)⟩,(R u82 Z2602 82),(R (R Z4182 u84 84) u124 124),(R (R Z5780 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5833 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1791,Z7819,Z1791,Z1791⟩,Z2680,Z4600⟩,⟨⟨(R u71 Z331 71),Z6806,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1992 7),(R (R Z3094 u28 28) u64 64),(R Z5064 u84 84)⟩,⟨⟨(R u71 Z745 71),Z6990,(R u71 Z745 71),(R u71 Z745 71)⟩,Z2243,Z3528,Z5288⟩,⟨⟨Z1199,Z7378,Z1199,Z1199⟩,Z2449,Z3859,(R Z5619 u96 96)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z6529,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,Z1828,(R Z2769 u125 125),(R (R Z4712 u56 56) u120 120)⟩,⟨⟨(R u1 Z389 1),Z6832,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u102 Z2058 102),Z3322,(R (R (R Z5154 u56 56) u84 84) u120 120)⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R (R Z7079 u74 74) u80 80),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,Z2279,Z3645,(R (R Z5437 u91 91) u96 96)⟩,⟨⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R Z7463 u80 80),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,Z2497,Z3881,(R (R (R Z5647 u56 56) u96 96) u120 120)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z6740 u74 74),(R Z163 u12 12),(R Z163 u12 12)⟩,Z1870,(R u63 Z2842 63),(R Z4958 u91 91)⟩,⟨⟨(R u92 (R u76 Z580 76) 92),Z6865,(R u92 (R u76 Z580 76) 92),(R u92 (R u76 Z580 76) 92)⟩,(R u121 Z2123 121),Z3375,(R (R Z5209 u91 91) u96 96)⟩,⟨⟨Z976,(R Z7163 u74 74),Z976,Z976⟩,(R u62 Z2354 62),Z3722,(R Z5474 u91 91)⟩,⟨⟨Z1680,Z7614,Z1680,Z1680⟩,(R u121 Z2550 121),(R Z4114 u124 124),(R (R Z5758 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u102 Z291 102),Z6766,(R u102 Z291 102),(R u102 Z291 102)⟩,(R u102 Z1955 102),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),Z5012⟩,⟨⟨Z653,Z6912,Z653,Z653⟩,Z2194,Z3430,Z5249⟩,⟨⟨(R Z1098 u18 18),Z7267,(R Z1098 u18 18),(R Z1098 u18 18)⟩,Z2402,Z3780,(R (R (R Z5503 u56 56) u91 91) u120 120)⟩,⟨⟨(R u102 Z1749 102),Z7715,(R u102 Z1749 102),(R u102 Z1749 102)⟩,Z2632,(R (R Z4242 u56 56) u120 120),Z5792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5803,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u102 Z1756 102),(R Z7769 u31 31),(R u102 Z1756 102),(R u102 Z1756 102)⟩,Z2660,(R (R (R Z4358 u56 56) u91 91) u120 120)⟩,⟨⟨(R u7 Z310 7),Z6777,(R u7 Z310 7),(R u7 Z310 7)⟩,(R u102 Z1968 102),(R u57 Z3020 57),Z5023⟩,⟨⟨Z664,(R Z6939 u80 80),Z664,Z664⟩,Z2212,Z3470,Z5270⟩,⟨⟨(R Z1126 u94 94),Z7278,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u63 Z2411 63),Z3811,(R Z5592 u96 96)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5848 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1817,Z7828,Z1817,Z1817⟩,(R (R Z2713 u120 120) u124 124),Z4650⟩,⟨⟨(R u7 Z338 7),Z6812,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u71 Z2013 71),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120)⟩,⟨⟨Z768,Z7019,Z768,Z768⟩,Z2250,Z3574,(R (R Z5295 u56 56) u120 120)⟩,⟨⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z7418 u80 80),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,Z2454,Z3864,(R Z5626 u96 96)⟩⟩,⟨⟨⟨Z88,Z6720,Z88,Z88⟩,Z1833,(R u62 Z2790 62),(R Z4914 u84 84)⟩,⟨⟨Z447,(R Z6850 u31 31),Z447,Z447⟩,Z2083,Z3333,(R (R (R Z5169 u56 56) u84 84) u120 120)⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R Z7120 u74 74),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,Z2295,Z3665,(R Z5445 u91 91)⟩,⟨⟨(R u62 Z1516 62),(R Z7481 u80 80),(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R u57 Z2509 57),Z3899,(R (R Z5677 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z6745 u74 74),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u102 Z1899 102),(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z4979 u96 96)⟩,⟨⟨(R Z620 u29 29),Z6874,(R Z620 u29 29),(R Z620 u29 29)⟩,Z2147,Z3388,(R Z5218 u91 91)⟩,⟨⟨Z1023,(R Z7170 u74 74),Z1023,Z1023⟩,(R u126 Z2377 126),Z3754,(R Z5484 u91 91)⟩,⟨⟨(R u65 Z1700 65),Z7625,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2584 u18 18),(R Z4154 u84 84),Z5768⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5817,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1767,Z7798,Z1767,Z1767⟩,Z2664,(R (R (R Z4459 u56 56) u96 96) u120 120)⟩,⟨⟨(R u71 Z318 71),(R (R Z6784 u31 31) u80 80),(R u71 Z318 71),(R u71 Z318 71)⟩,(R u102 Z1974 102),(R u63 (R u57 Z3030 57) 63),Z5042⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z6964,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,Z2230,Z3498,(R Z5275 u124 124)⟩,⟨⟨(R u7 Z1141 7),(R Z7300 u80 80),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2423,Z3825,(R Z5609 u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5858 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1821,Z2719,(R (R Z4681 u56 56) u120 120)⟩,⟨⟨(R u7 Z342 7),Z6818,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z2023 71),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R (R (R (R Z5124 u56 56) u84 84) u96 96) u120 120)⟩,⟨⟨(R Z780 u12 12),(R Z7046 u74 74),(R Z780 u12 12),(R Z780 u12 12)⟩,Z2259,Z3616,(R (R Z5304 u56 56) u120 120)⟩,⟨⟨(R u57 Z1251 57),(R Z7436 u80 80),(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R Z2475 u64 64),Z3874,(R Z5632 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6726,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1837,(R u126 Z2807 126),Z4928⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z6857,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,(R u57 Z2097 57),Z3352,(R (R (R Z5175 u56 56) u84 84) u120 120)⟩,⟨⟨Z922,(R Z7149 u74 74),Z922,Z922⟩,Z2336,Z3707,(R Z5465 u91 91)⟩,⟨⟨(R (R (R Z1629 u28 28) u31 31) u64 64),Z7581,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,(R u121 Z2535 121),(R (R Z3963 u56 56) u120 120),Z5689⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z6753,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u102 Z1905 102),(R u57 Z2941 57),(R Z4984 u96 96)⟩,⟨⟨(R u93 Z631 93),Z6881,(R u93 Z631 93),(R u93 Z631 93)⟩,Z2173,Z3415,(R Z5237 u96 96)⟩,⟨⟨Z1056,(R Z7197 u80 80),Z1056,Z1056⟩,(R u126 Z2386 126),Z3759,(R Z5489 u91 91)⟩,⟨⟨Z1726,Z7668,Z1726,Z1726⟩,(R u82 Z2590 82),(R (R (R Z4178 u56 56) u84 84) u120 120),Z5775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5825 u56 56) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1782,Z7808,Z1782,Z1782⟩,Z2670,(R (R Z4504 u56 56) u120 120)⟩,⟨⟨(R u71 Z326 71),(R Z6788 u80 80),(R u71 Z326 71),(R u71 Z326 71)⟩,(R u7 Z1984 7),(R u121 Z3058 121),(R (R Z5051 u56 56) u120 120)⟩,⟨⟨(R u7 Z716 7),Z6984,(R u7 Z716 7),(R u7 Z716 7)⟩,Z2239,Z3517,(R (R Z5282 u56 56) u120 120)⟩,⟨⟨Z1187,Z7346,Z1187,Z1187⟩,Z2438,Z3839,(R (R (R Z5614 u56 56) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5869 u56 56) u120 120) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1825,(R Z2744 u61 61),(R (R Z4700 u56 56) u120 120)⟩,⟨⟨(R u71 Z363 71),Z6824,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R Z2053 u38 38) u56 56),(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127),(R Z5148 u84 84)⟩,⟨⟨(R u1 Z827 1),(R Z7064 u74 74),(R u1 Z827 1),(R u1 Z827 1)⟩,Z2273,Z3635,(R (R Z5433 u91 91) u96 96)⟩,⟨⟨(R (R Z1363 u28 28) u31 31),(R (R Z7454 u31 31) u80 80),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,Z2485,Z3878,(R (R (R Z5640 u56 56) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z6733 u74 74) u80 80),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1866,(R u63 Z2836 63),(R (R Z4953 u91 91) u96 96)⟩,⟨⟨(R Z515 u12 12),Z6861,(R Z515 u12 12),(R Z515 u12 12)⟩,(R u121 Z2117 121),Z3359,(R (R (R Z5187 u56 56) u84 84) u120 120)⟩,⟨⟨Z940,(R Z7156 u74 74),Z940,Z940⟩,(R Z2346 u125 125),Z3716,(R (R (R Z5470 u56 56) u91 91) u120 120)⟩,⟨⟨(R u1 Z1663 1),Z7607,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2544 121),Z4086,(R (R Z5702 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z270 u38 38),Z6760,(R Z270 u38 38),(R Z270 u38 38)⟩,(R u102 Z1952 102),(R u121 Z2955 121),Z4993⟩,⟨⟨(R u93 Z644 93),(R Z6898 u74 74),(R u93 Z644 93),(R u93 Z644 93)⟩,(R (R Z2187 u74 74) u122 122),Z3425,(R Z5241 u96 96)⟩,⟨⟨Z1076,Z7241,Z1076,Z1076⟩,(R u126 Z2393 126),Z3775,(R (R (R Z5496 u56 56) u91 91) u120 120)⟩,⟨⟨(R u102 Z1743 102),Z7709,(R u102 Z1743 102),(R u102 Z1743 102)⟩,(R Z2607 u122 122),(R Z4204 u96 96),(R (R Z5783 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5835 u56 56) u120 120) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1799,Z7820,Z1799,Z1799⟩,Z2681,(R (R Z4610 u56 56) u120 120)⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z6807,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,(R u7 Z1995 7),(R (R Z3097 u28 28) u64 64),(R Z5065 u84 84)⟩,⟨⟨(R u71 Z746 71),(R Z7002 u31 31),(R u71 Z746 71),(R u71 Z746 71)⟩,Z2244,Z3534,(R (R Z5289 u56 56) u120 120)⟩,⟨⟨Z1203,Z7380,Z1203,Z1203⟩,(R Z2450 u127 127),Z3860,(R Z5621 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6713 u74 74),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1829,(R Z2770 u125 125),(R (R (R Z4722 u56 56) u120 120) u124 124)⟩,⟨⟨(R u1 Z398 1),Z6833,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u102 Z2067 102),Z3324,(R Z5158 u84 84)⟩,⟨⟨(R u65 Z849 65),(R Z7096 u74 74),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u76 Z2281 76),Z3651,(R (R Z5438 u91 91) u96 96)⟩,⟨⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R Z7465 u80 80),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,(R Z2502 u80 80),Z3882,(R (R Z5648 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z6741 u74 74),(R u76 Z182 76),(R u76 Z182 76)⟩,Z1871,(R Z2848 u56 56),(R Z4959 u91 91)⟩,⟨⟨(R u92 (R u76 Z582 76) 92),Z6866,(R u92 (R u76 Z582 76) 92),(R u92 (R u76 Z582 76) 92)⟩,(R u121 Z2125 121),Z3382,(R Z5212 u91 91)⟩,⟨⟨Z977,(R Z7164 u74 74),Z977,Z977⟩,(R u62 Z2358 62),Z3733,(R Z5475 u91 91)⟩,⟨⟨(R u65 Z1689 65),Z7615,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2551 121),(R Z4122 u84 84),Z5761⟩⟩,⟨⟨⟨(R u102 Z293 102),Z6771,(R u102 Z293 102),(R u102 Z293 102)⟩,(R u102 Z1957 102),(R u62 (R u57 Z2966 57) 62),Z5013⟩,⟨⟨Z654,Z6925,Z654,Z654⟩,Z2196,Z3443,(R (R Z5255 u56 56) u120 120)⟩,⟨⟨(R Z1101 u18 18),Z7269,(R Z1101 u18 18),(R Z1101 u18 18)⟩,(R u63 Z2404 63),Z3784,(R (R Z5504 u91 91) u124 124)⟩,⟨⟨(R u102 Z1750 102),Z7716,(R u102 Z1750 102),(R u102 Z1750 102)⟩,Z2637,(R (R Z4243 u56 56) u120 120),Z5796⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5804 u56 56) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u102 Z1757 102),(R Z7776 u31 31),(R u102 Z1757 102),(R u102 Z1757 102)⟩,Z2661,(R (R (R Z4359 u56 56) u91 91) u120 120)⟩,⟨⟨(R u7 Z315 7),(R Z6780 u80 80),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u102 Z1971 102),(R u57 Z3021 57),Z5029⟩,⟨⟨Z676,(R Z6942 u80 80),Z676,Z676⟩,Z2213,Z3471,Z5271⟩,⟨⟨(R u7 Z1132 7),Z7284,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u63 Z2413 63),Z3821,(R (R (R Z5595 u56 56) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5850 u56 56) u120 120) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1818,Z7830,Z1818,Z1818⟩,(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R Z4662 u56 56) u120 120)⟩,⟨⟨(R u7 Z339 7),Z6813,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z2016 71),(R u126 Z3201 126),(R (R Z5117 u84 84) u96 96)⟩,⟨⟨Z772,Z7020,Z772,Z772⟩,Z2253,Z3613,(R Z5296 u124 124)⟩,⟨⟨(R (R (R (R Z1233 u84 84) u87 87) u96 96) u120 120),(R Z7421 u80 80),(R (R (R (R Z1233 u84 84) u87 87) u96 96) u120 120),(R (R (R (R Z1233 u84 84) u87 87) u96 96) u120 120)⟩,Z2458,Z3866,(R Z5628 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6723,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1834,(R (R Z2795 u38 38) u56 56),(R (R (R Z4918 u56 56) u84 84) u120 120)⟩,⟨⟨Z458,(R Z6851 u31 31),Z458,Z458⟩,(R u57 Z2086 57),Z3337,(R (R Z5170 u84 84) u124 124)⟩,⟨⟨(R u90 (R u82 Z910 82) 90),(R Z7123 u74 74),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,(R Z2316 u61 61),Z3690,(R Z5447 u91 91)⟩,⟨⟨(R u62 Z1520 62),(R Z7484 u80 80),(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u57 Z2512 57),(R Z3903 u84 84),(R (R Z5684 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z6746 u74 74),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u102 Z1900 102),(R u57 Z2936 57),(R Z4981 u96 96)⟩,⟨⟨Z621,Z6876,Z621,Z621⟩,Z2157,Z3390,(R (R (R Z5219 u56 56) u91 91) u120 120)⟩,⟨⟨(R Z1044 u29 29),Z7181,(R Z1044 u29 29),(R Z1044 u29 29)⟩,(R u126 Z2380 126),Z3756,(R (R (R Z5485 u56 56) u91 91) u120 120)⟩,⟨⟨(R u65 Z1701 65),Z7630,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2585 u18 18),(R Z4163 u84 84),Z5770⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5819,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1770,Z7799,Z1770,Z1770⟩,Z2665,(R (R Z4501 u56 56) u120 120)⟩,⟨⟨(R u71 Z319 71),(R Z6785 u80 80),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u102 Z1975 102),(R u63 (R u57 Z3031 57) 63),Z5043⟩,⟨⟨(R (R (R Z704 u74 74) u80 80) u94 94),Z6966,(R (R (R Z704 u74 74) u80 80) u94 94),(R (R (R Z704 u74 74) u80 80) u94 94)⟩,Z2235,Z3501,Z5277⟩,⟨⟨(R u7 Z1148 7),(R Z7303 u80 80),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2428,Z3830,(R Z5610 u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5860 u56 56) u120 120) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1822,Z2720,(R (R Z4683 u56 56) u120 120)⟩,⟨⟨(R u7 Z343 7),Z6821,(R u7 Z343 7),(R u7 Z343 7)⟩,Z2030,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R (R Z5125 u84 84) u96 96) u124 124)⟩,⟨⟨(R Z783 u12 12),(R Z7048 u74 74),(R Z783 u12 12),(R Z783 u12 12)⟩,Z2269,Z3619,(R (R Z5307 u56 56) u120 120)⟩,⟨⟨Z1355,(R Z7437 u80 80),Z1355,Z1355⟩,(R Z2477 u64 64),Z3875,(R Z5634 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z6728,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1838,(R u126 (R u102 Z2815 102) 126),Z4930⟩,⟨⟨Z493,Z6858,Z493,Z493⟩,(R u57 Z2099 57),Z3353,(R (R Z5176 u84 84) u124 124)⟩,⟨⟨Z926,(R Z7153 u74 74),Z926,Z926⟩,(R Z2342 u125 125),Z3708,(R Z5466 u91 91)⟩,⟨⟨(R (R Z1630 u31 31) u64 64),Z7583,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,(R u121 Z2538 121),(R Z3967 u124 124),(R (R Z5690 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z6756,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1914,(R u57 Z2945 57),(R Z4985 u96 96)⟩,⟨⟨Z632,Z6883,Z632,Z632⟩,(R Z2183 u122 122),Z3417,(R Z5238 u96 96)⟩,⟨⟨(R u93 Z1058 93),Z7216,(R u93 Z1058 93),(R u93 Z1058 93)⟩,(R u126 (R u102 Z2388 102) 126),Z3760,(R (R (R Z5491 u56 56) u91 91) u120 120)⟩,⟨⟨Z1728,(R Z7698 u31 31),Z1728,Z1728⟩,(R u82 Z2596 82),(R (R (R Z4179 u56 56) u84 84) u120 120),(R (R Z5776 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5826 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1787,Z7810,Z1787,Z1787⟩,Z2674,(R (R Z4578 u56 56) u120 120)⟩,⟨⟨(R u71 Z327 71),(R Z6790 u80 80),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1986 7),(R Z3092 u64 64),(R (R (R Z5054 u56 56) u120 120) u124 124)⟩,⟨⟨(R u7 Z723 7),Z6985,(R u7 Z723 7),(R u7 Z723 7)⟩,Z2240,Z3519,(R Z5283 u124 124)⟩,⟨⟨Z1193,Z7370,Z1193,Z1193⟩,Z2440,Z3854,(R (R Z5615 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6001,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1826,(R Z2766 u125 125),(R (R Z4709 u56 56) u120 120)⟩,⟨⟨(R u71 Z364 71),(R Z6830 u31 31),(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R Z2054 u38 38) u56 56),Z3319,(R Z5149 u84 84)⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R Z7065 u74 74),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,(R u76 Z2275 76),Z3642,(R (R Z5434 u91 91) u96 96)⟩,⟨⟨(R (R Z1366 u28 28) u31 31),(R (R Z7459 u31 31) u80 80),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,Z2486,Z3879,(R (R Z5641 u96 96) u124 124)⟩⟩,⟨⟨⟨Z141,(R Z6735 u74 74),Z141,Z141⟩,Z1867,(R u63 Z2839 63),(R Z4956 u91 91)⟩,⟨⟨(R u76 Z523 76),Z6863,(R u76 Z523 76),(R u76 Z523 76)⟩,(R u121 Z2119 121),Z3372,(R (R Z5188 u84 84) u124 124)⟩,⟨⟨(R (R (R Z964 u84 84) u87 87) u91 91),(R Z7158 u74 74),(R (R (R Z964 u84 84) u87 87) u91 91),(R (R (R Z964 u84 84) u87 87) u91 91)⟩,Z2348,Z3718,(R (R Z5471 u91 91) u124 124)⟩,⟨⟨(R u1 Z1666 1),Z7609,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2547 121),Z4100,(R (R (R Z5705 u56 56) u120 120) u124 124)⟩⟩,⟨⟨⟨(R u102 Z286 102),Z6762,(R u102 Z286 102),(R u102 Z286 102)⟩,(R u102 Z1953 102),(R u121 Z2956 121),(R (R Z4999 u56 56) u120 120)⟩,⟨⟨Z647,Z6909,Z647,Z647⟩,(R (R Z2188 u74 74) u122 122),Z3427,(R Z5243 u96 96)⟩,⟨⟨Z1079,Z7243,Z1079,Z1079⟩,(R u126 (R u102 Z2394 102) 126),Z3776,(R (R Z5497 u91 91) u124 124)⟩,⟨⟨(R u102 Z1744 102),Z7713,(R u102 Z1744 102),(R u102 Z1744 102)⟩,Z2613,Z4232,(R (R (R Z5786 u56 56) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5840 u56 56) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1813,Z7823,Z1813,Z1813⟩,Z2682,(R Z4614 u124 124)⟩,⟨⟨(R u7 Z335 7),(R Z6809 u31 31),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u7 Z1997 7),(R u62 Z3191 62),(R (R (R Z5070 u56 56) u84 84) u120 120)⟩,⟨⟨(R u71 Z748 71),Z7009,(R u71 Z748 71),(R u71 Z748 71)⟩,Z2245,Z3545,(R Z5290 u124 124)⟩,⟨⟨(R Z1205 u56 56),(R Z7412 u80 80),(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R Z2451 u127 127),Z3861,(R (R (R Z5622 u56 56) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z6715,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,Z1830,Z2772,(R (R (R Z4723 u56 56) u120 120) u124 124)⟩,⟨⟨(R u65 Z424 65),Z6834,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u102 Z2069 102),Z3326,(R Z5161 u84 84)⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R Z7099 u74 74),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,(R u76 Z2283 76),Z3656,(R (R (R (R Z5440 u56 56) u91 91) u96 96) u120 120)⟩,⟨⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z7469 u80 80),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,(R Z2504 u80 80),Z3883,(R (R (R (R Z5650 u56 56) u96 96) u120 120) u124 124)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z6742 u74 74),(R Z190 u84 84),(R Z190 u84 84)⟩,Z1883,Z2863,(R Z4960 u91 91)⟩,⟨⟨(R u92 (R u76 Z592 76) 92),Z6867,(R u92 (R u76 Z592 76) 92),(R u92 (R u76 Z592 76) 92)⟩,(R u121 Z2126 121),Z3384,(R Z5214 u91 91)⟩,⟨⟨(R (R Z992 u18 18) u28 28),(R Z7165 u74 74),(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩,(R u62 Z2360 62),Z3735,(R Z5477 u91 91)⟩,⟨⟨(R u65 Z1694 65),Z7616,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2560,(R Z4123 u84 84),Z5762⟩⟩,⟨⟨⟨Z294,Z6772,Z294,Z294⟩,(R u102 Z1962 102),(R u62 (R u57 Z2970 57) 62),Z5014⟩,⟨⟨Z655,Z6928,Z655,Z655⟩,Z2198,Z3445,(R Z5256 u124 124)⟩,⟨⟨(R u82 Z1108 82),Z7272,(R u82 Z1108 82),(R u82 Z1108 82)⟩,Z2406,Z3789,(R (R (R (R Z5506 u56 56) u91 91) u120 120) u124 124)⟩,⟨⟨(R u102 Z1751 102),Z7718,(R u102 Z1751 102),(R u102 Z1751 102)⟩,Z2640,(R (R Z4244 u56 56) u120 120),Z5798⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5808 u56 56) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1758,(R Z7777 u31 31),Z1758,Z1758⟩,Z2662,(R Z4448 u96 96)⟩,⟨⟨(R u7 Z316 7),(R Z6781 u80 80),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u102 Z1972 102),(R u57 Z3022 57),Z5036⟩,⟨⟨(R (R (R Z701 u74 74) u80 80) u94 94),(R Z6943 u80 80),(R (R (R Z701 u74 74) u80 80) u94 94),(R (R (R Z701 u74 74) u80 80) u94 94)⟩,Z2216,Z3472,Z5273⟩,⟨⟨(R u7 Z1135 7),Z7285,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u63 Z2415 63),Z3823,(R (R Z5596 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5854 u56 56) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1819,Z7844,Z1819,Z1819⟩,(R (R (R Z2717 u84 84) u120 120) u124 124),(R Z4666 u124 124)⟩,⟨⟨(R u7 Z340 7),Z6815,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z2018 71),(R u126 Z3202 126),(R (R Z5118 u84 84) u96 96)⟩,⟨⟨Z774,Z7029,Z774,Z774⟩,Z2254,Z3614,(R (R Z5300 u56 56) u120 120)⟩,⟨⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R Z7427 u80 80),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,Z2461,Z3868,(R (R (R Z5629 u56 56) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6724,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1835,(R u126 Z2803 126),(R Z4922 u91 91)⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z6853 u31 31),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,(R u57 Z2089 57),Z3341,(R Z5172 u84 84)⟩,⟨⟨(R (R u82 Z913 82) u84 84),(R Z7145 u74 74),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,(R Z2318 u61 61),Z3691,(R (R (R Z5451 u56 56) u91 91) u120 120)⟩,⟨⟨(R (R (R (R Z1604 u87 87) u91 91) u96 96) u127 127),Z7576,(R (R (R (R Z1604 u87 87) u91 91) u96 96) u127 127),(R (R (R (R Z1604 u87 87) u91 91) u96 96) u127 127)⟩,(R u57 Z2518 57),Z3939,(R Z5685 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z6747 u74 74),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u102 Z1902 102),(R u57 Z2939 57),(R Z4982 u96 96)⟩,⟨⟨(R u93 Z628 93),Z6878,(R u93 Z628 93),(R u93 Z628 93)⟩,Z2159,Z3412,(R (R Z5220 u91 91) u124 124)⟩,⟨⟨(R Z1047 u29 29),(R Z7194 u80 80),(R Z1047 u29 29),(R Z1047 u29 29)⟩,(R u126 (R u102 Z2382 102) 126),Z3757,(R (R Z5486 u91 91) u124 124)⟩,⟨⟨Z1712,Z7636,Z1712,Z1712⟩,(R Z2586 u18 18),(R Z4167 u84 84),(R (R Z5771 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5821 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1773,Z7800,Z1773,Z1773⟩,Z2666,(R (R Z4502 u56 56) u120 120)⟩,⟨⟨(R u71 Z322 71),(R Z6786 u80 80),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u102 Z1976 102),(R u57 Z3032 57),(R (R Z5044 u56 56) u120 120)⟩,⟨⟨(R u7 Z710 7),Z6969,(R u7 Z710 7),(R u7 Z710 7)⟩,Z2236,Z3505,Z5278⟩,⟨⟨Z1182,(R Z7305 u80 80),Z1182,Z1182⟩,Z2431,Z3833,(R Z5611 u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5863 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1823,Z2722,(R (R Z4684 u56 56) u120 120)⟩,⟨⟨(R u7 Z344 7),Z6822,(R u7 Z344 7),(R u7 Z344 7)⟩,Z2035,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z5130 u84 84)⟩,⟨⟨(R u1 Z823 1),(R Z7049 u74 74),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2270,Z3620,(R Z5308 u124 124)⟩,⟨⟨Z1361,(R Z7439 u80 80),Z1361,Z1361⟩,(R Z2480 u64 64),Z3876,(R (R Z5636 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z6729,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1839,(R u126 (R u102 Z2818 102) 126),Z4931⟩,⟨⟨Z509,Z6859,Z509,Z509⟩,(R u121 Z2112 121),Z3355,(R (R (R Z5180 u56 56) u84 84) u120 120)⟩,⟨⟨Z928,(R Z7154 u74 74),Z928,Z928⟩,(R Z2344 u125 125),Z3710,(R Z5467 u91 91)⟩,⟨⟨(R (R (R Z1631 u28 28) u31 31) u64 64),Z7584,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,(R u121 Z2541 121),(R Z4064 u91 91),(R (R Z5695 u56 56) u120 120)⟩⟩,⟨⟨⟨Z247,Z6757,Z247,Z247⟩,Z1923,(R u57 Z2946 57),(R (R (R Z4988 u56 56) u96 96) u120 120)⟩,⟨⟨(R u93 Z635 93),(R Z6896 u74 74),(R u93 Z635 93),(R u93 Z635 93)⟩,(R (R Z2185 u74 74) u122 122),Z3422,(R Z5239 u96 96)⟩,⟨⟨(R u93 Z1067 93),Z7220,(R u93 Z1067 93),(R u93 Z1067 93)⟩,(R u126 Z2390 126),Z3762,(R (R Z5492 u91 91) u124 124)⟩,⟨⟨(R Z1735 u38 38),Z7705,(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2598,(R (R (R Z4180 u56 56) u84 84) u120 120),(R Z5777 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5832 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1788,Z7813,Z1788,Z1788⟩,Z2675,Z4594⟩,⟨⟨(R u71 Z329 71),(R Z6791 u80 80),(R u71 Z329 71),(R u71 Z329 71)⟩,(R u7 Z1990 7),(R (R Z3093 u28 28) u64 64),(R Z5063 u84 84)⟩,⟨⟨(R u71 Z742 71),Z6987,(R u71 Z742 71),(R u71 Z742 71)⟩,Z2242,Z3524,Z5286⟩,⟨⟨Z1196,Z7377,Z1196,Z1196⟩,(R Z2448 u127 127),Z3858,(R Z5618 u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6073,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1827,(R Z2767 u125 125),(R (R Z4711 u56 56) u120 120)⟩,⟨⟨(R u71 Z370 71),Z6831,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u102 Z2057 102),Z3321,(R Z5150 u84 84)⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R (R Z7078 u74 74) u80 80),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,(R u76 Z2277 76),Z3644,(R (R Z5436 u91 91) u96 96)⟩,⟨⟨(R u93 Z1487 93),(R Z7461 u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2491,Z3880,(R (R (R Z5644 u56 56) u96 96) u120 120)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z6737 u74 74),(R Z162 u12 12),(R Z162 u12 12)⟩,Z1869,(R u63 Z2840 63),(R Z4957 u91 91)⟩,⟨⟨(R Z545 u91 91),Z6864,(R Z545 u91 91),(R Z545 u91 91)⟩,(R u121 Z2121 121),Z3373,(R (R (R (R Z5190 u56 56) u84 84) u120 120) u124 124)⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R Z7160 u74 74),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,(R u62 Z2351 62),Z3719,(R Z5473 u91 91)⟩,⟨⟨(R u1 Z1672 1),Z7613,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2548 121),(R (R Z4110 u56 56) u120 120),Z5755⟩⟩,⟨⟨⟨(R u102 Z288 102),(R Z6764 u80 80),(R u102 Z288 102),(R u102 Z288 102)⟩,(R u102 Z1954 102),(R u121 Z2961 121),(R Z5000 u124 124)⟩,⟨⟨Z652,Z6910,Z652,Z652⟩,Z2189,Z3428,(R (R (R Z5244 u56 56) u96 96) u120 120)⟩,⟨⟨(R Z1097 u18 18),Z7265,(R Z1097 u18 18),(R Z1097 u18 18)⟩,Z2401,Z3778,(R (R (R Z5500 u56 56) u91 91) u120 120)⟩,⟨⟨Z1746,Z7714,Z1746,Z1746⟩,Z2623,(R (R Z4241 u56 56) u120 120),Z5790⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5841 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1814,Z7825,Z1814,Z1814⟩,Z2686,(R (R Z4638 u56 56) u120 120)⟩,⟨⟨(R u7 Z336 7),Z6810,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u71 Z2010 71),(R u62 Z3192 62),(R (R Z5071 u84 84) u124 124)⟩,⟨⟨(R u71 Z751 71),Z7011,(R u71 Z751 71),(R u71 Z751 71)⟩,Z2247,Z3550,Z5292⟩,⟨⟨(R (R (R Z1229 u84 84) u87 87) u96 96),(R Z7415 u80 80),(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,(R Z2452 u127 127),Z3862,(R (R Z5623 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6716 u80 80),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1831,(R u62 Z2777 62),(R (R (R Z4724 u56 56) u120 120) u124 124)⟩,⟨⟨(R u65 Z431 65),(R Z6848 u31 31),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u102 Z2071 102),Z3327,(R (R (R Z5162 u56 56) u84 84) u120 120)⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R Z7102 u74 74),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,(R u76 Z2286 76),Z3661,(R (R (R Z5441 u91 91) u96 96) u124 124)⟩,⟨⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R Z7471 u80 80),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,(R Z2505 u80 80),Z3885,(R (R Z5669 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z6743 u74 74),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R Z1893 u38 38),(R (R (R Z2873 u87 87) u120 120) u127 127),(R Z4961 u91 91)⟩,⟨⟨(R (R u76 (R Z594 u74 74) 76) u80 80),Z6871,(R (R u76 (R Z594 u74 74) 76) u80 80),(R (R u76 (R Z594 u74 74) 76) u80 80)⟩,(R u121 Z2128 121),Z3385,(R Z5215 u91 91)⟩,⟨⟨(R (R Z994 u18 18) u28 28),(R Z7167 u74 74),(R (R Z994 u18 18) u28 28),(R (R Z994 u18 18) u28 28)⟩,(R u62 Z2364 62),Z3737,(R (R (R Z5478 u56 56) u91 91) u120 120)⟩,⟨⟨(R u65 Z1695 65),Z7618,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2581,(R (R Z4131 u84 84) u91 91),Z5764⟩⟩,⟨⟨⟨(R u7 Z308 7),Z6773,(R u7 Z308 7),(R u7 Z308 7)⟩,(R u102 Z1963 102),(R u62 (R u57 Z2971 57) 62),Z5015⟩,⟨⟨Z657,(R Z6933 u80 80),Z657,Z657⟩,Z2207,Z3458,Z5268⟩,⟨⟨(R u82 Z1114 82),Z7273,(R u82 Z1114 82),(R u82 Z1114 82)⟩,(R u63 Z2407 63),Z3803,(R Z5589 u96 96)⟩,⟨⟨Z1752,Z7725,Z1752,Z1752⟩,Z2644,(R Z4344 u91 91),(R (R Z5799 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16312 ok16312)
