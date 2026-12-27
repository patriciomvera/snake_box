import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s37491 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 14228217880) (lf 8191075026037589147668) (lf 90117)) (node (lf 15235080355) (lf 1144046255204073483) (lf 855777394668585002) (lf 15235080355)) (node (lf 57729796874249) (lf 981884780365217846) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129856897103) (lf 111062083518506) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 95118293082253) (lf 112162266734668) (lf 936849887629803542) (lf 95118293082253)) (node (lf 164929965760524) (lf 14227783704) (lf 972888582535184458) (lf 164929965760524)) (node (lf 7449731147) (lf 8855473085556978401338) (lf 7449731147) (lf 7449731147)) (node (lf 17114783935) (lf 7305604282303086018568) (lf 17114783935) (lf 17114783935))) (node (node (lf 7748434236364146507923) (lf 1144016569262653498) (lf 8191210137324945391642) (lf 7748434236364146507923)) (node (lf 135802505322663) (lf 1117021360918183964) (lf 999907975907491910) (lf 135802505322663)) (node (lf 1777753) (lf 981901280690257996) (lf 1777753) (lf 1777753)) (node (lf 3162407) (lf 7969885227341442498568) (lf 3162407) (lf 3162407))) (node (node (lf 18143888236557) (lf 126450683002891) (lf 7969930276531855818784) (lf 18143888236557)) (node (lf 15235342531) (lf 1144024268595511368) (lf 15235342531) (lf 15235342531)) (node (lf 123710025179345) (lf 1117015867520712794) (lf 123710025179345) (lf 123710025179345)) (node (lf 3473755) (lf 8191120057635816423436) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1204363) (lf 139647305891864) (lf 7453340371076686266388) (lf 1204363)) (node (lf 10846928735012479320070) (lf 1008900880973791256) (lf 972878686393663536) (lf 10846928735012479320070)) (node (lf 972891882211819656) (lf 136353670414390) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 9372026984762366017742) (lf 118761215164496) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1302673) (lf 128654940913675) (lf 7674737329858134196246) (lf 1302673)) (node (lf 11879702699) (lf 1053965465221333016) (lf 7969876249829001691198) (lf 11879702699)) (node (lf 44535523156041) (lf 139646433148992) (lf 44535523156041) (lf 44535523156041)) (node (lf 3195139) (lf 6272640657369000624136) (lf 3195139) (lf 3195139))) (node (node (lf 47830433718291) (lf 126453166161984) (lf 8781650062872800903194) (lf 47830433718291)) (node (lf 172627486793754) (lf 9371783753541599313964) (lf 1071978764487688286) (lf 172627486793754)) (node (lf 52232909840411) (lf 1144050658485190732) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178801) (lf 8781650052977196253192) (lf 3178801) (lf 3178801))) (node (node (lf 1302559) (lf 1053962166686400523) (lf 8781442903887011250214) (lf 1302559)) (node (lf 125907840344261) (lf 119858847760470) (lf 125907840344261) (lf 125907840344261)) (node (lf 15504007363) (lf 1117024664016519264) (lf 15504007363) (lf 15504007363)) (node (lf 3228009) (lf 101164465848332) (lf 3228009) (lf 3228009)))) (node (node (node (lf 319495) (lf 1053928081825431563) (lf 1071938082557460500) (lf 319495)) (node (lf 12416508041) (lf 100059853537304) (lf 7674755358550294872112) (lf 12416508041)) (node (lf 129207314768067) (lf 136354744156214) (lf 129207314768067) (lf 129207314768067)) (node (lf 16175194289) (lf 5534689829625983565832) (lf 16175194289) (lf 16175194289))) (node (node (lf 3288473613) (lf 100064618528822) (lf 999881587628425238) (lf 3288473613)) (node (lf 16174686383) (lf 98966516006940) (lf 936853183077679166) (lf 16174686383)) (node (lf 114912724066449) (lf 1144046255204073536) (lf 114912724066449) (lf 114912724066449)) (node (lf 3260685) (lf 8191120055436793167880) (lf 3260685) (lf 3260685))) (node (node (lf 18143619768329) (lf 1053952273028038728) (lf 7674638256163890004000) (lf 18143619768329)) (node (lf 69823216705591) (lf 136354744074284) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690034775) (lf 131956697890928) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309887) (lf 7305586270103599759372) (lf 3309887) (lf 3309887))) (node (node (lf 12819095707) (lf 1080987065200279648) (lf 7674737338654227218470) (lf 12819095707)) (node (lf 98530627489893313900199942) (lf 1053965470187470944) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805726941351) (lf 1144050660230021222) (lf 135805726941351) (lf 135805726941351)) (node (lf 3252619) (lf 7674755338759085572108) (lf 3252619) (lf 3252619)))) (node (node (node (lf 221195) (lf 1008900883859898412) (lf 7010510428015306260502) (lf 221195)) (node (lf 102815948431523) (lf 128649974513688) (lf 999903583229689918) (lf 102815948431523)) (node (lf 114912724082885) (lf 136351924617274) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577781943) (lf 828744803935240200) (lf 16577781943) (lf 16577781943))) (node (node (lf 14027071633) (lf 918836583665713163) (lf 7674611231267590848538) (lf 14027071633)) (node (lf 101716973740181) (lf 1053928081825726492) (lf 8191291225207982391364) (lf 101716973740181)) (node (lf 981901281160872082) (lf 1144024264971305032) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3326231) (lf 7305766411889671651336) (lf 3326231) (lf 3326231))) (node (node (lf 102815008792731) (lf 14228185174) (lf 7674701306558673305632) (lf 102815008792731)) (node (lf 1144019320927797406) (lf 109963242963008) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1144037465621479630) (lf 125359358738518) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3195211) (lf 828750301761896460) (lf 3195211) (lf 3195211))) (node (node (lf 123705863954589) (lf 1053968763756265483) (lf 7010555475006696325162) (lf 123705863954589)) (node (lf 57729259987013) (lf 1144046258828066928) (lf 57729259987013) (lf 57729259987013)) (node (lf 199018987479082) (lf 118757322850326) (lf 199018987479082) (lf 199018987479082)) (node (lf 16644136967) (lf 8191029990041315360788) (lf 16644136967) (lf 16644136967))))) (node (node (node (node (lf 548871) (lf 123154362794008) (lf 7453250299084138692628) (lf 548871)) (node (lf 1482915) (lf 774704900767711256) (lf 7674737340853250474026) (lf 1482915)) (node (lf 110514274869385) (lf 1053942375476887606) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826438324327) (lf 13557497930) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 774704907479523466) (lf 12080701526) (lf 1071957876451164182) (lf 774704907479523466)) (node (lf 11879686285) (lf 131955623329816) (lf 999913478834339920) (lf 11879686285)) (node (lf 14027448523) (lf 918844280247222336) (lf 14027448523) (lf 14027448523)) (node (lf 140204310257855) (lf 8191047997842755108872) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1243006692703223812) (lf 14228185152) (lf 7674737332057157451802) (lf 1243006692703223812)) (node (lf 9076653869361651925142) (lf 116560313548844) (lf 8191291228506517274698) (lf 9076653869361651925142)) (node (lf 53332287234073) (lf 1008918473160179788) (lf 53332287234073) (lf 53332287234073)) (node (lf 3309863) (lf 7674755336560062316552) (lf 3309863) (lf 3309863))) (node (node (lf 1279039888305635340) (lf 16644137046) (lf 8191327234213792120864) (lf 1279039888305635340)) (node (lf 1613893) (lf 1053954475071193164) (lf 1613893) (lf 1613893)) (node (lf 123710025113761) (lf 1144039664308437082) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244383) (lf 7010555458514021908492) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1597587) (lf 837755296490422283) (lf 7969885233938512265236) (lf 1597587)) (node (lf 11745419427) (lf 109963242962968) (lf 7305766433879904206896) (lf 11745419427)) (node (lf 99739700883462732043010058) (lf 1144014369366655030) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9372026984762097385646) (lf 130856782774366) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1433739) (lf 16644472971) (lf 8781541974282720559126) (lf 1433739)) (node (lf 11745452199) (lf 126459138850840) (lf 7453376422963449479230) (lf 11745452199)) (node (lf 53331750395977) (lf 1035951066443415616) (lf 53331750395977) (lf 53331750395977)) (node (lf 3449251) (lf 7231871349203642138632) (lf 3449251) (lf 3449251))) (node (node (lf 84023517438318590189256710) (lf 131950724382784) (lf 8191102054232423186464) (lf 84023517438318590189256710)) (node (lf 105015911211163) (lf 1026932876769853484) (lf 105015911211163) (lf 105015911211163)) (node (lf 190221619118106) (lf 131955623329878) (lf 190221619118106) (lf 190221619118106)) (node (lf 3359031) (lf 6272559594774731063308) (lf 3359031) (lf 3359031))) (node (node (lf 6375612447) (lf 136354072682586) (lf 972878685722574886) (lf 6375612447)) (node (lf 1026932878649893058) (lf 131953475846230) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 8634112179769926238370) (lf 1080990369707851878) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3391851) (lf 7969849200743446724620) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1368199) (lf 1144000076588236828) (lf 8191048005539336503318) (lf 1368199)) (node (lf 101166882275464) (lf 981884780365135896) (lf 8781560002974881234992) (lf 101166882275464)) (node (lf 8634058123378647646346) (lf 1117021362663014454) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2023651) (lf 828743704423596040) (lf 2023651) (lf 2023651))) (node (node (lf 5435957257) (lf 125356540518454) (lf 6272613645666841002010) (lf 5435957257)) (node (lf 1080961229026328720) (lf 136351522717724) (lf 999903577860980798) (lf 1080961229026328720)) (node (lf 132505178546321) (lf 1117004871196311624) (lf 132505178546321) (lf 132505178546321)) (node (lf 3244303) (lf 7453277314084833198088) (lf 3244303) (lf 3244303))) (node (node (lf 48930482233365) (lf 112155958018059) (lf 8781442900588476366880) (lf 48930482233365)) (node (lf 96114251522628260181950494) (lf 116560447832118) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 69825498701903) (lf 136354878619750) (lf 69825498701903) (lf 69825498701903)) (node (lf 3473729) (lf 8781325796003048243212) (lf 3473729) (lf 3473729))) (node (node (lf 14966841503) (lf 1144037459110920203) (lf 8781541983078813581350) (lf 14966841503)) (node (lf 113812943986883) (lf 126459139489894) (lf 113812943986883) (lf 113812943986883)) (node (lf 1108016365720846502) (lf 111059801817096) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3416479) (lf 8781559983183671934988) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1269899) (lf 1053936880133685292) (lf 8191102048734865047574) (lf 1269899)) (node (lf 129205167055019) (lf 918844280247222296) (lf 909834889216999492) (lf 129205167055019)) (node (lf 114362968260804) (lf 8855355991966666555450) (lf 114362968260804) (lf 114362968260804)) (node (lf 136905775325369) (lf 7453160220494521352200) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1543675923) (lf 981886982677020730) (lf 8781415875692177211418) (lf 1543675923)) (node (lf 1499191) (lf 8265042150715703230492) (lf 7674755370644922777670) (lf 1499191)) (node (lf 119311307415701) (lf 9371954905720602493000) (lf 119311307415701) (lf 119311307415701)) (node (lf 3244315) (lf 8191210127429340741640) (lf 3244315) (lf 3244315))) (node (node (lf 120409073885339) (lf 126458065109003) (lf 7305793446681575456800) (lf 120409073885339)) (node (lf 175926223028256) (lf 123157382692928) (lf 175926223028256) (lf 175926223028256)) (node (lf 1144037465621381278) (lf 1144037459110920278) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3342667) (lf 8191075021639542636556) (lf 3342667) (lf 3342667))) (node (node (lf 123156108132508) (lf 136354877988966) (lf 891813892698193962) (lf 123156108132508)) (node (lf 44535120453641) (lf 7527109351664846848054) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407411962027) (lf 114359544709146) (lf 131407411962027) (lf 131407411962027)) (node (lf 94567328481304) (lf 6272586620770541846548) (lf 94567328481304) (lf 94567328481304))))) (node (node (node (node (lf 286739) (lf 15301959704) (lf 882806691967041556) (lf 286739)) (node (lf 15369412771) (lf 85767678558232) (lf 8191264189316566958122) (lf 15369412771)) (node (lf 119311039013061) (lf 1117002670965063734) (lf 119311039013061) (lf 119311039013061)) (node (lf 132507192090799) (lf 111063425695806) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 139275) (lf 119858848161882) (lf 8191210135125922136086) (lf 139275)) (node (lf 3288719399) (lf 16643702808) (lf 118759604682840) (lf 3288719399)) (node (lf 13893198023) (lf 1080976068271767616) (lf 13893198023) (lf 13893198023)) (node (lf 2089201) (lf 7010483398720960593928) (lf 2089201) (lf 2089201))) (node (node (lf 117110136348821) (lf 119852807749643) (lf 7969903251635556663322) (lf 117110136348821)) (node (lf 12416639157) (lf 6863008545114027376684) (lf 8781650089261079969866) (lf 12416639157)) (node (lf 136904298930377) (lf 8634085144969901506636) (lf 136904298930377) (lf 136904298930377)) (node (lf 3244331) (lf 8781559980984648679432) (lf 3244331) (lf 3244331))) (node (node (lf 88521223397517) (lf 1008926172358901850) (lf 8781650066171335786528) (lf 88521223397517)) (node (lf 1459205866317692932) (lf 119860995981402) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 15101272225) (lf 1144050659424714842) (lf 15101272225) (lf 15101272225)) (node (lf 3375457) (lf 792710507210866700) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1409359877) (lf 85767678558219) (lf 7969903248337021779988) (lf 1409359877)) (node (lf 15503581351) (lf 123157382692888) (lf 855780693203468336) (lf 15503581351)) (node (lf 113813212455107) (lf 1026943872557383734) (lf 113813212455107) (lf 113813212455107)) (node (lf 62129856913457) (lf 5682227753418909384712) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1695879) (lf 837769590141796363) (lf 909809595080851478) (lf 1695879)) (node (lf 16040452263) (lf 1080990361923141656) (lf 891817186803892286) (lf 16040452263)) (node (lf 101553901283135817486237712) (lf 1144037459110920256) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3211529) (lf 7969741112153366380552) (lf 3211529) (lf 3211529))) (node (node (lf 819742003734659206) (lf 139646432968715) (lf 828755800662294560) (lf 819742003734659206)) (node (lf 104466155389082) (lf 136353670332460) (lf 104466155389082) (lf 104466155389082)) (node (lf 122610245001371) (lf 1035947775290556506) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391803) (lf 7453151215494289850380) (lf 3391803) (lf 3391803))) (node (node (lf 4228112407) (lf 125359358738443) (lf 7305766428382346068006) (lf 4228112407)) (node (lf 43435608825923) (lf 125358956773466) (lf 43435608825923) (lf 43435608825923)) (node (lf 61029942616135) (lf 136355147186282) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244399) (lf 7305793435686459179020) (lf 3244399) (lf 3244399)))) (node (node (node (lf 79791760533807327459983364) (lf 94562295316491) (lf 7010483406417541988374) (lf 79791760533807327459983364)) (node (lf 58827831877675) (lf 102258876825624) (lf 972874283515314224) (lf 58827831877675)) (node (lf 44535388921869) (lf 1144050657008795702) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859763) (lf 7969660047360073564168) (lf 1859763) (lf 1859763))) (node (node (lf 9731940489) (lf 1080963973643681803) (lf 7453205266386399789082) (lf 9731940489)) (node (lf 12148170899) (lf 9371765730346996776988) (lf 7674737355146901635140) (lf 12148170899)) (node (lf 8855446076609906966672) (lf 125358554284104) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3195157) (lf 855785093397463048) (lf 3195157) (lf 3195157))) (node (node (lf 1269787) (lf 125358016913484) (lf 909828290536620064) (lf 1269787)) (node (lf 140200551866543) (lf 1080963978207559734) (lf 140200551866543) (lf 140200551866543)) (node (lf 105784551419033653416149022) (lf 1144042962440667242) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195205) (lf 828747003226963980) (lf 3195205) (lf 3195205))) (node (node (lf 53328528777241) (lf 128658162409578) (lf 8781559997477323096102) (lf 53328528777241)) (node (lf 927851487757353094) (lf 139653279023230) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 9076870067985174806694) (lf 96766418878476) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3441023) (lf 1071933684510949388) (lf 3441023) (lf 3441023)))) (node (node (node (lf 24740957921293) (lf 1144008872681259052) (lf 828759098526138390) (lf 24740957921293)) (node (lf 8633913991695816810634) (lf 125357747929112) (lf 107764488405060) (lf 8633913991695816810634)) (node (lf 114362968211596) (lf 1144030866067931194) (lf 114362968211596) (lf 114362968211596)) (node (lf 69826438225983) (lf 675614717875765256) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10403094675) (lf 1035930175722176523) (lf 792718203792261146) (lf 10403094675)) (node (lf 101717107957911) (lf 1026943870812553244) (lf 8781560015069509140550) (lf 101717107957911)) (node (lf 117112082825364) (lf 1117019164847685704) (lf 117112082825364) (lf 117112082825364)) (node (lf 3375389) (lf 7453367386077380771848) (lf 3375389) (lf 3375389))) (node (node (lf 120409073868947) (lf 119852807929867) (lf 7674737335355692335136) (lf 120409073868947)) (node (lf 5033730115) (lf 16644472896) (lf 5033730115) (lf 5033730115)) (node (lf 53332690018337) (lf 1144040757645852758) (lf 53332690018337) (lf 53332690018337)) (node (lf 3539277) (lf 8191102043237306908684) (lf 3539277) (lf 3539277))) (node (node (lf 1335331) (lf 1144040758518464614) (lf 999900283755282474) (lf 1335331)) (node (lf 48933703852101) (lf 8264979114614571089974) (lf 48933703852101) (lf 48933703852101)) (node (lf 130857656139946) (lf 104464342564896) (lf 130857656139946) (lf 130857656139946)) (node (lf 102258473893899) (lf 7453178241490100633620) (lf 102258473893899) (lf 102258473893899))))) (node (node (node (node (lf 1138823) (lf 16644104216) (lf 972878684514615316) (lf 1138823)) (node (lf 15369412781) (lf 1080949679992307736) (lf 855785096081817648) (lf 15369412781)) (node (lf 972891882211819716) (lf 9371864823832450269238) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 140203773485287) (lf 13154189380) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 647199) (lf 126455917895782) (lf 7453367393773962166294) (lf 647199)) (node (lf 4228243499) (lf 136354072313880) (lf 130854232637544) (lf 4228243499)) (node (lf 16040714439) (lf 16644735040) (lf 16040714439) (lf 16040714439)) (node (lf 1974497) (lf 7674566185375712411656) (lf 1974497) (lf 1974497))) (node (node (lf 954862087519248530) (lf 15301345291) (lf 7969930273233320935450) (lf 954862087519248530)) (node (lf 136351858475188) (lf 1116992774689177644) (lf 999913473465630800) (lf 136351858475188)) (node (lf 136354006204616) (lf 1144039663368912972) (lf 136354006204616) (lf 136354006204616)) (node (lf 3391789) (lf 8191327221019652587528) (lf 3391789) (lf 3391789))) (node (node (lf 87971467575444) (lf 125358956036107) (lf 8781415882289246978086) (lf 87971467575444)) (node (lf 117111747289283) (lf 128657089003626) (lf 117111747289283) (lf 117111747289283)) (node (lf 15772459235) (lf 1144039664711090272) (lf 15772459235) (lf 15772459235)) (node (lf 3514795) (lf 909828289194442764) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630683653) (lf 125354794778635) (lf 936830093333495828) (lf 4630683653)) (node (lf 1450151) (lf 131953475846168) (lf 7674737344151785357360) (lf 1450151)) (node (lf 129207314784459) (lf 9371954895824997842998) (lf 129207314784459) (lf 129207314784459)) (node (lf 1657386792662138928) (lf 7305541231908302716936) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 7600842271574581133446) (lf 100064886784054) (lf 936831192845123606) (lf 7600842271574581133446)) (node (lf 11215908654132681342992) (lf 139654620758040) (lf 8191264200311683235902) (lf 11215908654132681342992)) (node (lf 132505178595533) (lf 1080990361923141696) (lf 132505178595533) (lf 132505178595533)) (node (lf 3326217) (lf 828755799051681800) (lf 3326217) (lf 3326217))) (node (node (lf 819742003734659206) (lf 981894679258415176) (lf 828759099197227040) (lf 819742003734659206)) (node (lf 35738356244535) (lf 1117012565898772524) (lf 35738356244535) (lf 35738356244535)) (node (lf 122060489179290) (lf 136354475966560) (lf 122060489179290) (lf 122060489179290)) (node (lf 3522875) (lf 6272568601973985820684) (lf 3522875) (lf 3522875))) (node (node (lf 10805829783) (lf 1035951068926492768) (lf 855775195645329446) (lf 10805829783)) (node (lf 56630151028807) (lf 136354073051226) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407143526599) (lf 139654621593726) (lf 131407143526599) (lf 131407143526599)) (node (lf 3408241) (lf 7969885229540465754124) (lf 3408241) (lf 3408241)))) (node (node (node (lf 13490069641) (lf 94563771711499) (lf 8191075027137100775446) (lf 13490069641)) (node (lf 90068884478223274941366282) (lf 5771886616) (lf 891817192172601406) (lf 90068884478223274941366282)) (node (lf 12248998395249496195084) (lf 102260353269818) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16712130791) (lf 5682272789415183171592) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805715081) (lf 1144014369366392843) (lf 6494019610548032061466) (lf 10805715081)) (node (lf 12550824099) (lf 900805692213428252) (lf 8781541999571487998020) (lf 12550824099)) (node (lf 14295916739) (lf 1144030867007455304) (lf 14295916739) (lf 14295916739)) (node (lf 3211543) (lf 972878683709308936) (lf 3211543) (lf 3211543))) (node (node (lf 85232590831888008332066826) (lf 1080976068271767563) (lf 101165808025632) (lf 85232590831888008332066826)) (node (lf 860289795624386718) (lf 102266661683258) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 140202833862875) (lf 125358956036182) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227975) (lf 8191048000041778364428) (lf 3227975) (lf 3227975))) (node (node (lf 87045020344130017658339344) (lf 16644866187) (lf 8191327237512327004198) (lf 87045020344130017658339344)) (node (lf 1035941177349128326) (lf 1080992565509881962) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1621357445551800392) (lf 122055186694156) (lf 1621357445551800392) (lf 1621357445551800392)) (node (lf 9059893259) (lf 828744804740546580) (lf 9059893259) (lf 9059893259)))) (node (node (node (lf 80999653353768227677749252) (lf 12080701504) (lf 855785094336987158) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 1008918473160097816) (lf 999907981276201030) (lf 26941055131661)) (node (lf 6376005711) (lf 1117012566838296634) (lf 6376005711) (lf 6376005711)) (node (lf 1720444884026638398) (lf 6272586614173472079880) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 12013723795) (lf 1080966172666970123) (lf 936849887898239002) (lf 12013723795)) (node (lf 105015642841255) (lf 1117015863359963164) (lf 8781587036667273412678) (lf 105015642841255)) (node (lf 48934106488855) (lf 9371999941716876279880) (lf 48934106488855) (lf 48934106488855)) (node (lf 3522845) (lf 882780300735184904) (lf 3522845) (lf 3522845))) (node (node (lf 8043618171440365453450) (lf 123154631229526) (lf 8781541979780278698016) (lf 8043618171440365453450)) (node (lf 14161584323) (lf 981894682009878600) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401457315872) (lf 139654620758102) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3490135) (lf 7010528436916257636364) (lf 3490135) (lf 3490135))) (node (node (lf 1466531) (lf 136355146457194) (lf 7305766430581369323562) (lf 1466531)) (node (lf 48933166948361) (lf 900819985864589366) (lf 48933166948361) (lf 48933166948361)) (node (lf 1957999) (lf 122056528871456) (lf 1957999) (lf 1957999)) (node (lf 9328656408) (lf 7010483405318030360596) (lf 9328656408) (lf 9328656408)))))) (node (node (node (node (node (lf 155653) (lf 9060401176) (lf 720657311219318804) (lf 155653)) (node (lf 12013887651) (lf 1144046256076603504) (lf 8781505956480817807402) (lf 12013887651)) (node (lf 57730333745161) (lf 1008906378532094006) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129856897071) (lf 104465416306736) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 112710479126669) (lf 112162266251275) (lf 972878684648833046) (lf 112710479126669)) (node (lf 11879686315) (lf 119860995244056) (lf 999910180299456586) (lf 11879686315)) (node (lf 6375989319) (lf 9371981919621785370682) (lf 6375989319) (lf 6375989319)) (node (lf 17114718431) (lf 7453178234893030866952) (lf 17114718431) (lf 17114718431))) (node (node (lf 1220629) (lf 109960223064128) (lf 8781505947684724785178) (lf 1220629)) (node (lf 135802505322647) (lf 1117024659453116444) (lf 8781650087062056714310) (lf 135802505322647)) (node (lf 53332287348809) (lf 1008922878454530124) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211559) (lf 8191246156226359771144) (lf 3211559) (lf 3211559))) (node (node (lf 15944730714125) (lf 128649974693899) (lf 8191291205416773091360) (lf 15944730714125)) (node (lf 14161633475) (lf 116561924227148) (lf 14161633475) (lf 14161633475)) (node (lf 15101321433) (lf 1053967671760863322) (lf 15101321433) (lf 15101321433)) (node (lf 3490139) (lf 765688909446594572) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1335435) (lf 98966515712011) (lf 855765300040679444) (lf 1335435)) (node (lf 10847144907794593103878) (lf 125355868651544) (lf 999900284157935664) (lf 10847144907794593103878)) (node (lf 972891882211803272) (lf 1144030865799495734) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 9372026984762366017710) (lf 122059750096976) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1433745) (lf 131953475846155) (lf 7969885235038023893014) (lf 1433745)) (node (lf 11879702695) (lf 1080987063388209176) (lf 8191237178713918963774) (lf 11879702695)) (node (lf 53331750412361) (lf 125358956036160) (lf 53331750412361) (lf 53331750412361)) (node (lf 3227907) (lf 6494001586253917896712) (lf 3227907) (lf 3227907))) (node (node (lf 30238650343447) (lf 128649974513675) (lf 828753601639006240) (lf 30238650343447)) (node (lf 1414164371814563866) (lf 1008900880973955116) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 190221820584010) (lf 119860995244118) (lf 190221820584010) (lf 190221820584010)) (node (lf 3211569) (lf 1071931485487693832) (lf 3211569) (lf 3211569))) (node (node (lf 2214846491) (lf 1053962168901124186) (lf 855785095410728998) (lf 2214846491)) (node (lf 125908377215173) (lf 123157382692950) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504007331) (lf 9372026976508780085344) (lf 15504007331) (lf 15504007331)) (node (lf 3309929) (lf 1071957875780075532) (lf 3309929) (lf 3309929)))) (node (node (node (lf 581639) (lf 1080949679992307723) (lf 5903651740395191353366) (lf 581639)) (node (lf 1515697) (lf 900819985864507416) (lf 7969903263730184568880) (lf 1515697)) (node (lf 8043708269824413548682) (lf 1144039661892517942) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507191877809) (lf 5682263782215928414216) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5435957261) (lf 1008906381149601846) (lf 8781650060673777647638) (lf 5435957261)) (node (lf 11879686289) (lf 918833290499686428) (lf 8191327250706466537534) (lf 11879686289)) (node (lf 132506252353741) (lf 139654620758080) (lf 132506252353741) (lf 132506252353741)) (node (lf 3293453) (lf 7010555456314998652936) (lf 3293453) (lf 3293453))) (node (node (lf 48930482233367) (lf 1080973870792310856) (lf 7969786161343779700768) (lf 48930482233367)) (node (lf 96111964126363120197550110) (lf 1144039661221429292) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332690034767) (lf 16644866260) (lf 53332690034767) (lf 53332690034767)) (node (lf 3350935) (lf 7453160222693544607756) (lf 3350935) (lf 3350935))) (node (node (lf 14966579355) (lf 136354475335776) (lf 7969885243834116915238) (lf 14966579355)) (node (lf 98531217785703672605851654) (lf 1080987067951743072) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143297191) (lf 1117024664687607914) (lf 131407143297191) (lf 131407143297191)) (node (lf 3449251) (lf 7969903243938975268876) (lf 3449251) (lf 3449251)))) (node (node (node (lf 352267) (lf 125355869429804) (lf 7305658333195195957270) (lf 352267)) (node (lf 129204227498147) (lf 131948912050200) (lf 104465953521726) (lf 129204227498147)) (node (lf 114912724082829) (lf 7527172404258653405242) (lf 114912724082829) (lf 114912724082829)) (node (lf 1144050661371723958) (lf 7010438362724686807048) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 14027202705) (lf 102260353220619) (lf 7969759136447480545306) (lf 14027202705)) (node (lf 12148170901) (lf 1080949679992602652) (lf 936856481612562500) (lf 12148170901)) (node (lf 119311307530437) (lf 8265123239698251857992) (lf 119311307530437) (lf 119311307530437)) (node (lf 3424537) (lf 7453340364479616499720) (lf 3424537) (lf 3424537))) (node (node (lf 120407194837147) (lf 14228217942) (lf 7969849211738563002400) (lf 120407194837147)) (node (lf 9371806279240076607646) (lf 14228553792) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1008928926708908190) (lf 1035951066443415638) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244363) (lf 7010483400919983849484) (lf 3244363) (lf 3244363))) (node (node (lf 123705863938193) (lf 1053968765970890854) (lf 7305703380186586021930) (lf 123705863938193)) (node (lf 40136939708425) (lf 139654621200510) (lf 40136939708425) (lf 40136939708425)) (node (lf 1630363545428901930) (lf 93468823470106) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 85770966892568) (lf 675621314945531924) (lf 85770966892568) (lf 85770966892568))))) (node (node (node (node (lf 155659) (lf 123151744958475) (lf 765693307493105684) (lf 155659)) (node (lf 1876131) (lf 819740897712504856) (lf 8781541985277836836906) (lf 1876131)) (node (lf 119311039013063) (lf 136351656181814) (lf 119311039013063) (lf 119311039013063)) (node (lf 110620845065368920025317422) (lf 13960151120) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 918820095555379338) (lf 12080734294) (lf 7305766419586253045782) (lf 918820095555379338)) (node (lf 96768634470540) (lf 16644735000) (lf 114361558171728) (lf 96768634470540)) (node (lf 14027448519) (lf 136352864206912) (lf 14027448519) (lf 14027448519)) (node (lf 140203773386943) (lf 693629116385280008) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 99516339626131) (lf 9060401216) (lf 891797395594592282) (lf 99516339626131)) (node (lf 9076626847213796245654) (lf 1008905284121002028) (lf 936859780147445834) (lf 9076626847213796245654)) (node (lf 123709622493385) (lf 136353132757068) (lf 123709622493385) (lf 123709622493385)) (node (lf 3326247) (lf 7969903241739952013320) (lf 3326247) (lf 3326247))) (node (node (lf 1279038238836817932) (lf 139647037456470) (lf 972865487422292000) (lf 1279038238836817932)) (node (lf 42336097181763) (lf 1080976072835465292) (lf 42336097181763) (lf 42336097181763)) (node (lf 15101321377) (lf 9371981937213971415130) (lf 15101321377) (lf 15101321377)) (node (lf 3277151) (lf 7305703363693911605260) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1597603) (lf 85766202163211) (lf 8191246162823429537812) (lf 1597603)) (node (lf 12282290339) (lf 112162266251288) (lf 7453340386469849055280) (lf 12282290339)) (node (lf 99740291179273090748661770) (lf 8855419040162426601526) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9372022478413690945710) (lf 15972810856) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1695883) (lf 139650057429118) (lf 7674755344256643710998) (lf 1695883)) (node (lf 12819226795) (lf 131956697071640) (lf 7674737351848366751806) (lf 12819226795)) (node (lf 62127843418185) (lf 1053965465221333056) (lf 62127843418185) (lf 62127843418185)) (node (lf 3482023) (lf 7305658325498614562824) (lf 3482023) (lf 3482023))) (node (node (lf 84023517546408279848181766) (lf 16644104256) (lf 747685506053357600) (lf 84023517546408279848181766)) (node (lf 102816351084699) (lf 1117004869317263404) (lf 102816351084699) (lf 102816351084699)) (node (lf 1558297154224209946) (lf 16644735062) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3408183) (lf 828743704692031500) (lf 3408183) (lf 3408183))) (node (node (lf 2080595991) (lf 136354072715354) (lf 999900283486847014) (lf 2080595991)) (node (lf 1026937276696404162) (lf 16644472918) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15369789637) (lf 136354878750822) (lf 15369789637) (lf 15369789637)) (node (lf 3457387) (lf 8191210129628363997196) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1630343) (lf 98967589584907) (lf 6125039690877872898070) (lf 1630343)) (node (lf 1400875) (lf 1008906378532012056) (lf 7969930285327948841008) (lf 1400875)) (node (lf 8634058124478159274122) (lf 9371999931821271629878) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2023635) (lf 7305577260705321746440) (lf 2023635) (lf 2023635))) (node (node (lf 3288604689) (lf 1035927978913873974) (lf 828750302701420570) (lf 3288604689)) (node (lf 12282405043) (lf 6863008536317934354460) (lf 8781650082664010203198) (lf 12282405043)) (node (lf 8855446076609906966728) (lf 116561655021640) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3260687) (lf 7674638242969750470664) (lf 3260687) (lf 3260687))) (node (node (lf 48929945329673) (lf 981896874993221643) (lf 855785095008075808) (lf 48929945329673)) (node (lf 105015911309487) (lf 981884786405228598) (lf 105015911309487) (lf 105015911309487)) (node (lf 52232909938767) (lf 1144040763417411686) (lf 52232909938767) (lf 52232909938767)) (node (lf 3506497) (lf 6125012663782550487052) (lf 3506497) (lf 3506497))) (node (node (lf 8191210140627843104918) (lf 1144037459983581280) (lf 7674755353052736733222) (lf 8191210140627843104918)) (node (lf 127007083520195) (lf 128658162745450) (lf 127007083520195) (lf 127007083520195)) (node (lf 1071983720075411622) (lf 9127657480) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3359103) (lf 8191327223218675843084) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1400971) (lf 1080958477897957420) (lf 747680008495218710) (lf 1400971)) (node (lf 129205167022243) (lf 116561654906904) (lf 936856486981271620) (lf 129205167022243)) (node (lf 936861435992506508) (lf 1117004870256787514) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16711884985) (lf 7674521149379438624776) (lf 16711884985) (lf 16711884985))) (node (node (lf 1812111379) (lf 1008908580441292858) (lf 7010555466210603302938) (lf 1812111379)) (node (lf 34638307581975) (lf 1117002669220233244) (lf 7969903275824812474438) (lf 34638307581975)) (node (lf 118761551708356) (lf 136354744303688) (lf 118761551708356) (lf 118761551708356)) (node (lf 3277083) (lf 855758702970912776) (lf 3277083) (lf 3277083))) (node (node (lf 102815008776339) (lf 16644735111) (lf 7969876233336327274528) (lf 102815008776339)) (node (lf 175926222913568) (lf 15302295616) (lf 175926222913568) (lf 175926222913568)) (node (lf 1144036915530023070) (lf 131956697071702) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3375437) (lf 6272640659568023879692) (lf 3375437) (lf 3375437))) (node (node (lf 1008894837821505680) (lf 136354877718539) (lf 909828291207708714) (lf 1008894837821505680)) (node (lf 57730333745223) (lf 954865387798216758) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407411765419) (lf 130852219371546) (lf 131407411765419) (lf 131407411765419)) (node (lf 12080701464) (lf 828747003763834900) (lf 12080701464) (lf 12080701464))))) (node (node (node (node (lf 548883) (lf 126452897726488) (lf 891813891221798932) (lf 548883)) (node (lf 1482925) (lf 125354794778648) (lf 909820590197129258) (lf 1482925)) (node (lf 114912455598217) (lf 9371846809433940754486) (lf 114912455598217) (lf 114912455598217)) (node (lf 140203907735783) (lf 118760007204926) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 647185) (lf 123157383012448) (lf 855766399552307222) (lf 647185)) (node (lf 4228259887) (lf 139646433148952) (lf 1071975470918910040) (lf 4228259887)) (node (lf 14966972619) (lf 136353132675136) (lf 14966972619) (lf 14966972619)) (node (lf 2089185) (lf 7231844327605877866504) (lf 2089185) (lf 2089185))) (node (node (lf 98966516703378) (lf 119856096297024) (lf 8191264180520473935898) (lf 98966516703378)) (node (lf 136901614297269) (lf 819749694476828716) (lf 8191327260602071187536) (lf 136901614297269)) (node (lf 1117015867454554312) (lf 1117015866581188684) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3260715) (lf 7969930263337716285448) (lf 3260715) (lf 3260715))) (node (node (lf 86322065875085) (lf 1008926169741606923) (lf 1071944679627227168) (lf 86322065875085)) (node (lf 112713432342723) (lf 123159530864736) (lf 112713432342723) (lf 112713432342723)) (node (lf 15101206689) (lf 1053967672163516512) (lf 15101206689) (lf 15101206689)) (node (lf 3408225) (lf 855785093665898508) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630585349) (lf 85771235803164) (lf 909808495569223700) (lf 4630585349)) (node (lf 15503646887) (lf 15302295576) (lf 7305793455477668479024) (lf 15503646887)) (node (lf 120410416455883) (lf 8486511180285328752694) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856716849) (lf 5903588682303826657288) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1433759) (lf 837769595577647158) (lf 8781559988681230073878) (lf 1433759)) (node (lf 16040583343) (lf 136355146186776) (lf 8781541996272953114686) (lf 16040583343)) (node (lf 101553901350691461298487312) (lf 131956697071680) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3227913) (lf 8191102041038283653128) (lf 3227913) (lf 3227913))) (node (node (lf 86871553228934) (lf 139647305891904) (lf 7010528447911373914144) (lf 86871553228934)) (node (lf 102816283967642) (lf 136350985273388) (lf 102816283967642) (lf 102816283967642)) (node (lf 120410684874907) (lf 1053962173800071258) (lf 120410684874907) (lf 120410684874907)) (node (lf 3440955) (lf 7969660049559096819724) (lf 3440955) (lf 3440955))) (node (node (lf 6375596055) (lf 125359359090784) (lf 7453340380972290916390) (lf 6375596055)) (node (lf 47833655337027) (lf 1035947773143072858) (lf 47833655337027) (lf 47833655337027)) (node (lf 61029942616103) (lf 1144042963514409066) (lf 61029942616103) (lf 61029942616103)) (node (lf 3285391) (lf 882782499758440460) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9740205138888510980100) (lf 94567328645164) (lf 7305631311597431685142) (lf 9740205138888510980100)) (node (lf 58827831894059) (lf 136351924568088) (lf 999895881279586352) (lf 58827831894059)) (node (lf 42336231399437) (lf 900822184887844922) (lf 42336231399437) (lf 42336231399437)) (node (lf 1728691) (lf 8191020976244990836744) (lf 1728691) (lf 1728691))) (node (node (lf 10805715085) (lf 136351656763446) (lf 7305658335394219212826) (lf 10805715085)) (node (lf 12550856883) (lf 837755296893321244) (lf 7969885260326791331908) (lf 12550856883)) (node (lf 8855446076609906933904) (lf 1053958874459881544) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3227925) (lf 882806691161735176) (lf 3227925) (lf 3227925))) (node (node (lf 50031738724379) (lf 1035940071326973963) (lf 936849888300892192) (lf 50031738724379)) (node (lf 140200551866527) (lf 136351657132086) (lf 140200551866527) (lf 140200551866527)) (node (lf 105785658228184424395685918) (lf 136355549708400) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3342661) (lf 7010456379322219577356) (lf 3342661) (lf 3342661))) (node (node (lf 53330676293661) (lf 131956697260144) (lf 7969930279830390702118) (lf 53330676293661)) (node (lf 8486430125394151096454) (lf 1053968768722354278) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454243913) (lf 104463000387596) (lf 62129454243913) (lf 62129454243913)) (node (lf 3473791) (lf 5682272796012252938260) (lf 3473791) (lf 3473791)))) (node (node (node (lf 42333143965709) (lf 100067638829110) (lf 7010555464011580047382) (lf 42333143965709)) (node (lf 8633913990596238000266) (lf 1080973869248479256) (lf 1071964475802632260) (lf 8633913990596238000266)) (node (lf 1695823) (lf 1080966172667199546) (lf 1695823) (lf 1695823)) (node (lf 210015244632158) (lf 8781325793804024987656) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 12013707411) (lf 1035930178205564986) (lf 8781442897289941483546) (lf 12013707411)) (node (lf 105015777091735) (lf 8486511165991677591580) (lf 7969930297422576746566) (lf 105015777091735)) (node (lf 118761551593620) (lf 9371981927318366765128) (lf 118761551593620) (lf 118761551593620)) (node (lf 3391773) (lf 7674728314962298044424) (lf 3391773) (lf 3391773))) (node (node (lf 6862900449933387776138) (lf 119856096297046) (lf 7969885240535582031904) (lf 6862900449933387776138)) (node (lf 5033746499) (lf 918844287226576968) (lf 5033746499) (lf 5033746499)) (node (lf 53332689952801) (lf 136355146186838) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178833) (lf 747674510937079820) (lf 3178833) (lf 3178833))) (node (node (lf 2886000675) (lf 1080992560946429963) (lf 101166479114282) (lf 2886000675)) (node (lf 57729796874309) (lf 1026922981836144694) (lf 57729796874309) (lf 57729796874309)) (node (lf 130857655943338) (lf 108862389141536) (lf 130857655943338) (lf 130857655943338)) (node (lf 102263909990424) (lf 7969687075554907602964) (lf 102263909990424) (lf 102263909990424))))) (node (node (node (node (lf 1204359) (lf 16644136984) (lf 999900282278887444) (lf 1204359)) (node (lf 125356406571170) (lf 136349911056408) (lf 891813893100847152) (lf 125356406571170)) (node (lf 7969930299079227113608) (lf 116560447062070) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 131407411994831) (lf 13288407110) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 81605370723245044590002182) (lf 126455917625355) (lf 7674728322658879438870) (lf 81605370723245044590002182)) (node (lf 7449468971) (lf 1144034160575987736) (lf 7305793463174249873470) (lf 7449468971)) (node (lf 16040845519) (lf 139652204838976) (lf 16040845519) (lf 16040845519)) (node (lf 139654621692128) (lf 7969714090555602108424) (lf 139654621692128) (lf 139654621692128))) (node (node (lf 116560313417877) (lf 15301959744) (lf 8191291202118238208026) (lf 116560313417877)) (node (lf 1531963) (lf 9371765739143089799212) (lf 8781650092559614853200) (lf 1531963)) (node (lf 136354476007624) (lf 8855473095452583051340) (lf 136354476007624) (lf 136354476007624)) (node (lf 3457325) (lf 972852293282758664) (lf 3457325) (lf 3457325))) (node (node (lf 87971467575436) (lf 125358956437594) (lf 7305703377987562766374) (lf 87971467575436)) (node (lf 125907840311491) (lf 131955623886960) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369789635) (lf 8855473106447699329120) (lf 15369789635) (lf 15369789635)) (node (lf 3539297) (lf 936849886958714892) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1105927) (lf 125354795687964) (lf 8191327227616722354196) (lf 1105927)) (node (lf 1515687) (lf 16644472856) (lf 7969885249331675054128) (lf 1515687)) (node (lf 120410416439491) (lf 1035953270835429430) (lf 120410416439491) (lf 120410416439491)) (node (lf 1657386792661942320) (lf 7453115184498247565320) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1187857) (lf 900819990092513334) (lf 8191327228716233981974) (lf 1187857)) (node (lf 11216124826914795126800) (lf 774704902110019612) (lf 909831585313407038) (lf 11216124826914795126800)) (node (lf 132505178595529) (lf 1144040757645852736) (lf 132505178595529) (lf 132505178595529)) (node (lf 3178765) (lf 7010528434717234380808) (lf 3178765) (lf 3178765))) (node (node (lf 18143619768341) (lf 1008916276754251848) (lf 7010555469509138186272) (lf 18143619768341)) (node (lf 69823350956091) (lf 1026943871886295084) (lf 69823350956091) (lf 69823350956091)) (node (lf 120410617757850) (lf 1144037464882528352) (lf 120410617757850) (lf 120410617757850)) (node (lf 3211583) (lf 828744804203675660) (lf 3211583) (lf 3211583))) (node (node (lf 12819112095) (lf 1053965465221333003) (lf 8781505954281794551846) (lf 12819112095)) (node (lf 56630687899719) (lf 1144034164200161370) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143526567) (lf 1117021365884239974) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457393) (lf 8191246158425383026700) (lf 3457393) (lf 3457393)))) (node (node (node (lf 109960827576454) (lf 981879282806915083) (lf 720658410730946582) (lf 109960827576454)) (node (lf 90068884532267570048622602) (lf 123151745286168) (lf 909831590682116158) (lf 90068884532267570048622602)) (node (lf 1495239061920104460) (lf 1008908577555349562) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16712130743) (lf 5903633718300100444168) (lf 16712130743) (lf 16712130743))) (node (node (lf 11879456905) (lf 1144014370239397942) (lf 828755800259641370) (lf 11879456905)) (node (lf 12550824083) (lf 85767678853148) (lf 7674755369545411149892) (lf 12550824083)) (node (lf 14295916691) (lf 981894675970048072) (lf 14295916691) (lf 14295916691)) (node (lf 3227927) (lf 999900281473581064) (lf 3227927) (lf 3227927))) (node (node (lf 85232590957989897477251082) (lf 136353133158476) (lf 1071957877122252832) (lf 85232590957989897477251082)) (node (lf 1144019321196298414) (lf 1008908583192756282) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 123710025195679) (lf 1035947767908483158) (lf 123710025195679) (lf 123710025195679)) (node (lf 3260743) (lf 693631315408535564) (lf 3260743) (lf 3260743))) (node (node (lf 87046200935750735069642768) (lf 139653278654590) (lf 972868785957175334) (lf 87046200935750735069642768)) (node (lf 1646665) (lf 136355146793066) (lf 1646665) (lf 1646665)) (node (lf 1925227) (lf 111060607123476) (lf 1925227) (lf 1925227)) (node (lf 9060401163) (lf 7010438369321756573716) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 81000833945388945089052676) (lf 12080119819) (lf 882806692101259286) (lf 81000833945388945089052676)) (node (lf 164929965760554) (lf 125358016397336) (lf 108864000032838) (lf 164929965760554)) (node (lf 7449747535) (lf 9371954898024021098554) (lf 7449747535) (lf 7449747535)) (node (lf 1720444884026638398) (lf 6493947543058389352456) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 14161207443) (lf 1080966174479351866) (lf 972878684917268506) (lf 14161207443)) (node (lf 105015642841239) (lf 9371954881531346681884) (lf 8191327255104513048646) (lf 105015642841239)) (node (lf 52232641372183) (lf 1117024662405906504) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211553) (lf 8781532959386884407304) (lf 3211553) (lf 3211553))) (node (node (lf 8043618172539877081226) (lf 15301525515) (lf 7674755349754201849888) (lf 8043618172539877081226)) (node (lf 15235326147) (lf 1053952276047937608) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401457250336) (lf 1026943874973302874) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3359067) (lf 7305676342096147333132) (lf 3359067) (lf 3359067))) (node (node (lf 1859747) (lf 1144042956669141003) (lf 7453340383171314171946) (lf 1859747)) (node (lf 57729259970569) (lf 918834384642506806) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129856929895) (lf 12349390886) (lf 62129856929895) (lf 62129856929895)) (node (lf 109960223064088) (lf 7305631310497920057364) (lf 109960223064088) (lf 109960223064088)))))) (node (node (node (node (node (lf 286725) (lf 119855827861528) (lf 7453232284685629177876) (lf 286725)) (node (lf 15235113123) (lf 139654620831870) (lf 7453367404769078444074) (lf 15235113123)) (node (lf 114912455614661) (lf 125356539904054) (lf 114912455614661) (lf 114912455614661)) (node (lf 69826572574799) (lf 111062486171696) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 112711552868493) (lf 14228553863) (lf 999900282413105174) (lf 112711552868493)) (node (lf 97318390292621) (lf 123159530176536) (lf 111063023288394) (lf 97318390292621)) (node (lf 7449731143) (lf 9372026955618059157562) (lf 7449731143) (lf 7449731143)) (node (lf 17114718399) (lf 7674539163777948139528) (lf 17114718399) (lf 17114718399))) (node (node (lf 10182728842672787832836) (lf 112155286831115) (lf 7674728324857902694426) (lf 10182728842672787832836)) (node (lf 7010591510958326464662) (lf 1144050655263965212) (lf 1071965570348154950) (lf 7010591510958326464662)) (node (lf 53332287348761) (lf 136353670594636) (lf 53332287348761) (lf 53332287348761)) (node (lf 3227943) (lf 891787499989942280) (lf 3227943) (lf 3227943))) (node (node (lf 18143888187405) (lf 131948912230411) (lf 936836690403262496) (lf 18143888187405)) (node (lf 15235375299) (lf 112162266333260) (lf 15235375299) (lf 15235375299)) (node (lf 123710025179297) (lf 1080989269525135450) (lf 123710025179297) (lf 123710025179297)) (node (lf 3539291) (lf 8781415867995595816972) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1597579) (lf 98966516621340) (lf 7305793440084505690132) (lf 1597579)) (node (lf 10847144912193109417990) (lf 136350984929304) (lf 101166881767472) (lf 10847144912193109417990)) (node (lf 1663051) (lf 1008906378532274230) (lf 1663051) (lf 1663051)) (node (lf 8855513644349823500462) (lf 122060286967896) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1695889) (lf 16644472967) (lf 8191246163922941165590) (lf 1695889)) (node (lf 12819243183) (lf 136354475016216) (lf 882809987549134910) (lf 12819243183)) (node (lf 62127843434569) (lf 136354072313920) (lf 62127843434569) (lf 62127843434569)) (node (lf 3252619) (lf 828753600028393480) (lf 3252619) (lf 3252619))) (node (node (lf 47832447000599) (lf 128652189450304) (lf 7453232291282698944544) (lf 47832447000599)) (node (lf 172627285327898) (lf 136350985093164) (lf 172627285327898) (lf 172627285327898)) (node (lf 190221820583962) (lf 123159530176598) (lf 190221820583962) (lf 190221820583962)) (node (lf 3244337) (lf 5534689831825006821388) (lf 3244337) (lf 3244337))) (node (node (lf 2214846487) (lf 1080983764853276683) (lf 909828290939273254) (lf 2214846487)) (node (lf 125908377247941) (lf 126455917625430) (lf 125908377247941) (lf 125908377247941)) (node (lf 15772442819) (lf 1144050659827368032) (lf 15772442819) (lf 15772442819)) (node (lf 3342697) (lf 7305766414088694906892) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1122439) (lf 136349911965724) (lf 7010456384819777716246) (lf 1122439)) (node (lf 1450121) (lf 116560446799896) (lf 8191264192615101841456) (lf 1450121)) (node (lf 8634004080183119200394) (lf 8855473083357955145782) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16174948529) (lf 5903624711100845686792) (lf 16174948529) (lf 16174948529))) (node (node (lf 2214731785) (lf 1008906378532012043) (lf 1071939182069088278) (lf 2214731785)) (node (lf 16174686381) (lf 116560313417756) (lf 972881980096708670) (lf 16174686381)) (node (lf 132505178579089) (lf 954875284610973768) (lf 132505178579089) (lf 132505178579089)) (node (lf 3162383) (lf 7231916385199915925512) (lf 3162383) (lf 3162383))) (node (node (lf 48929945346057) (lf 136352864723016) (lf 8191147090228696973344) (lf 48929945346057)) (node (lf 96114251527134608856825886) (lf 1117024660526858284) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 69825498701915) (lf 1053968770869837926) (lf 69825498701915) (lf 69825498701915)) (node (lf 3375425) (lf 7674521151578461880332) (lf 3375425) (lf 3375425))) (node (node (lf 12819095703) (lf 136354475368544) (lf 8191246172719034187814) (lf 12819095703)) (node (lf 98531217821735768226848774) (lf 136354475704416) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805189808295) (lf 1144050660498456682) (lf 135805189808295) (lf 135805189808295)) (node (lf 3187075) (lf 8191264172823892541452) (lf 3187075) (lf 3187075)))) (node (node (node (lf 614411) (lf 1035922479140667403) (lf 7453232285785140805654) (lf 614411)) (node (lf 129205167038635) (lf 16643522584) (lf 1071961177267748926) (lf 129205167038635)) (node (lf 112713566560397) (lf 8855337977568157040698) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712130777) (lf 7231799291609604079624) (lf 16712130777) (lf 16712130777))) (node (node (lf 7674638256168252833928) (lf 102263910219834) (lf 8191120065332397817882) (lf 7674638256168252833928)) (node (lf 12416622741) (lf 136349911351324) (lf 972885278631592004) (lf 12416622741)) (node (lf 119311307530389) (lf 9371927884122838220872) (lf 119311307530389) (lf 119311307530389)) (node (lf 3162395) (lf 7674701293364533772296) (lf 3162395) (lf 3162395))) (node (node (lf 102814874558611) (lf 123159530496096) (lf 8191210140623480274976) (lf 102814874558611)) (node (lf 35738356162593) (lf 12080300096) (lf 35738356162593) (lf 35738356162593)) (node (lf 1144037465621479582) (lf 1080987063388209238) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3260747) (lf 7305631306099873546252) (lf 3260747) (lf 3260747))) (node (node (lf 88521290514576) (lf 1080990361923141643) (lf 7453277332776530870314) (lf 88521290514576)) (node (lf 48933703852103) (lf 837769590544482358) (lf 48933703852103) (lf 48933703852103)) (node (lf 199018785882154) (lf 104463939911706) (lf 199018785882154) (lf 199018785882154)) (node (lf 85771235328024) (lf 5903651739295679725588) (lf 85771235328024) (lf 85771235328024))))) (node (node (node (node (lf 286731) (lf 123154631229464) (lf 7453277320681902964756) (lf 286731)) (node (lf 12148121763) (lf 900805692213133336) (lf 7674755355251759988778) (lf 12148121763)) (node (lf 114912455614601) (lf 1144014369366474806) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507192090855) (lf 1507432) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 918828891648401546) (lf 119858848129114) (lf 7453340372176197894166) (lf 918828891648401546)) (node (lf 1433647) (lf 119852807929880) (lf 1071971072872398928) (lf 1433647)) (node (lf 14966989007) (lf 1144024264971190336) (lf 14966989007) (lf 14966989007)) (node (lf 1148553160883421374) (lf 6125039683181291503624) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 117108525670547) (lf 5771886603) (lf 8781541976481743814682) (lf 117108525670547)) (node (lf 9076653869361651826838) (lf 125356406571052) (lf 8191327257303536304202) (lf 9076653869361651826838)) (node (lf 136904298930389) (lf 8265123241897275113548) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162411) (lf 8191264170624869285896) (lf 3162411) (lf 3162411))) (node (node (lf 1279039888305586188) (lf 139646433148939) (lf 8781623044573571514400) (lf 1279039888305586188)) (node (lf 11953832472922519257092) (lf 136353133527116) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15101272273) (lf 1117021365078933594) (lf 15101272273) (lf 15101272273)) (node (lf 3318163) (lf 7453277316283856453644) (lf 3318163) (lf 3318163)))) (node (node (node (lf 873787397950750854) (lf 85771235622940) (lf 891794097059708948) (lf 873787397950750854)) (node (lf 15503515811) (lf 14228553752) (lf 7969849220534656024624) (lf 15503515811)) (node (lf 99740291233317385855918090) (lf 1117012566569861174) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1974385) (lf 5460866824533992112136) (lf 1974385) (lf 1974385))) (node (node (lf 1302663) (lf 139650057355275) (lf 7969903249436533407766) (lf 1302663)) (node (lf 16040452267) (lf 16644866072) (lf 7969885257028256448574) (lf 16040452267)) (node (lf 62128917192781) (lf 1080987063388209216) (lf 62128917192781) (lf 62128917192781)) (node (lf 3383707) (lf 7453232278088559411208) (lf 3383707) (lf 3383707))) (node (node (lf 84023517546408279781031942) (lf 16644137024) (lf 8781397864592202580000) (lf 84023517546408279781031942)) (node (lf 104466155454634) (lf 116559775973420) (lf 104466155454634) (lf 104466155454634)) (node (lf 122610245066955) (lf 139652204838998) (lf 122610245066955) (lf 122610245066955)) (node (lf 3424567) (lf 7010429357724455305228) (lf 3424567) (lf 3424567))) (node (node (lf 4228112411) (lf 1144034160575987723) (lf 101166210678822) (lf 4228112411)) (node (lf 1026937276964839618) (lf 139650057355350) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15369781444) (lf 1144040764491153510) (lf 15369781444) (lf 15369781444)) (node (lf 3506539) (lf 855760901994168332) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1122313) (lf 837764092583575563) (lf 6493974572352735019030) (lf 1122313)) (node (lf 32438747504683) (lf 125356539822104) (lf 8191291214212866113584) (lf 32438747504683)) (node (lf 1679437) (lf 1117024661197946934) (lf 1679437) (lf 1679437)) (node (lf 2023603) (lf 7453151213295266594824) (lf 2023603) (lf 2023603))) (node (node (lf 5436088337) (lf 1035927979182309430) (lf 7010483408616565243930) (lf 5436088337)) (node (lf 12550840499) (lf 819740898383806492) (lf 1071961172301643838) (lf 12550840499)) (node (lf 8265082710607389065360) (lf 981901280421822536) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3293455) (lf 7969786148149640167432) (lf 3293455) (lf 3293455))) (node (node (lf 48930482233353) (lf 1008918473160097803) (lf 882806692772347936) (lf 48930482233353)) (node (lf 105015911309471) (lf 1008906384169500726) (lf 105015911309471) (lf 105015911309471)) (node (lf 69825364451415) (lf 1080992567657365610) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522881) (lf 6272586616372495335436) (lf 3522881) (lf 3522881))) (node (node (lf 1318945) (lf 126459138850827) (lf 7969903258232626429990) (lf 1318945)) (node (lf 127007486189767) (lf 131956697628784) (lf 127007486189767) (lf 127007486189767)) (node (lf 1108012517094375590) (lf 84671790792716) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3383707) (lf 972854492306014220) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1663115) (lf 136350985707564) (lf 7010528442413815775254) (lf 1663115)) (node (lf 6862972516324592599178) (lf 109956934729752) (lf 972885284000301124) (lf 6862972516324592599178)) (node (lf 114362968260748) (lf 9371864826031473524794) (lf 114362968260748) (lf 114362968260748)) (node (lf 136905708208312) (lf 7969669054559328321544) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1812127763) (lf 125356808290315) (lf 7453277323980437848090) (lf 1812127763)) (node (lf 170428463505430) (lf 1117004868243521564) (lf 8191264204709729747014) (lf 170428463505430)) (node (lf 118761551708308) (lf 8634112164368642523208) (lf 118761551708308) (lf 118761551708308)) (node (lf 3293467) (lf 8781505937789120135176) (lf 3293467) (lf 3293467))) (node (node (lf 120407194820755) (lf 16644735115) (lf 882793494874718240) (lf 120407194820755)) (node (lf 1597507) (lf 126455917625408) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 16644866134) (lf 1843297) (lf 1843297)) (node (lf 3457357) (lf 7305658327697637818380) (lf 3457357) (lf 3457357))) (node (node (lf 123156108132496) (lf 136354878021734) (lf 936849888971980842) (lf 123156108132496)) (node (lf 48933166964745) (lf 837769592020877366) (lf 48933166964745) (lf 48933166964745)) (node (lf 129207851638955) (lf 93469226123296) (lf 129207851638955) (lf 129207851638955)) (node (lf 100064618266648) (lf 7010456383720266088468) (lf 100064618266648) (lf 100064618266648))))) (node (node (node (node (lf 548899) (lf 126450682494987) (lf 909828289731313684) (lf 548899)) (node (lf 1876141) (lf 1035913683047514136) (lf 8781559999676346351658) (lf 1876141)) (node (lf 119310502109321) (lf 1026932877440942134) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507192058063) (lf 122058542137406) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 385035) (lf 123157383045216) (lf 8781505945485701529622) (lf 385035)) (node (lf 7449485359) (lf 1008926169741606936) (lf 122058139566174) (lf 7449485359)) (node (lf 16040714443) (lf 1144026463994478656) (lf 16040714443) (lf 16040714443)) (node (lf 2040049) (lf 7305631303900850290696) (lf 2040049) (lf 2040049))) (node (node (lf 116558702747794) (lf 123151745286155) (lf 909811794104107034) (lf 116558702747794)) (node (lf 16711622839) (lf 954863188103839788) (lf 972891875701358672) (lf 16711622839)) (node (lf 123159866671304) (lf 9371954907919625748556) (lf 123159866671304) (lf 123159866671304)) (node (lf 3309867) (lf 8191291192222633558024) (lf 3309867) (lf 3309867))) (node (node (lf 88521223348365) (lf 1008926172627337306) (lf 7305676356389798494246) (lf 88521223348365)) (node (lf 117111478853827) (lf 15302557876) (lf 117111478853827) (lf 117111478853827)) (node (lf 1013431976446263456) (lf 1080989269927788640) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3440993) (lf 882806691430170636) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1409392645) (lf 1008892087498440732) (lf 8781559987581718446100) (lf 1409392645)) (node (lf 127005875298467) (lf 126455917625368) (lf 7453367408067613327408) (lf 127005875298467)) (node (lf 120410282221763) (lf 8855446061760190873654) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129454063665) (lf 6124949611188743929864) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1695903) (lf 100064618348598) (lf 7969930271034297679894) (lf 1695903)) (node (lf 1450033) (lf 136355548889112) (lf 7674755366246876266558) (lf 1450033)) (node (lf 114912858317001) (lf 16644866112) (lf 114912858317001) (lf 114912858317001)) (node (lf 3260681) (lf 747672311913824264) (lf 3260681) (lf 3260681))) (node (node (lf 100065692762246) (lf 116561655423048) (lf 7453250305681208459296) (lf 100065692762246)) (node (lf 855786745484361882) (lf 1144008871808516140) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122060489244874) (lf 136354073313370) (lf 122060489244874) (lf 122060489244874)) (node (lf 3473723) (lf 666609717644263436) (lf 3473723) (lf 3473723))) (node (node (lf 6375858207) (lf 1035951068658057312) (lf 7969849215037097885734) (lf 6375858207)) (node (lf 56629748359235) (lf 1053962171652587610) (lf 56629748359235) (lf 56629748359235)) (node (lf 57731273252903) (lf 136355549839472) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342703) (lf 7453376395475658784780) (lf 3342703) (lf 3342703)))) (node (node (node (lf 9740205143286557491204) (lf 900814492802809900) (lf 7453205264187376533526) (lf 9740205143286557491204)) (node (lf 58827831861283) (lf 1144016568389681176) (lf 8781650074967428808752) (lf 58827831861283)) (node (lf 44535388872717) (lf 918836583665762362) (lf 44535388872717) (lf 44535388872717)) (node (lf 135255098540210) (lf 666607518621007880) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 11879456909) (lf 136351656796214) (lf 7453232287984164061210) (lf 11879456909)) (node (lf 12282388643) (lf 1116994972638724124) (lf 8191246189211708604484) (lf 12282388643)) (node (lf 8855446076609772716176) (lf 1080980472224153672) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3326229) (lf 891813890416492552) (lf 3326229) (lf 3326229))) (node (node (lf 50031738740763) (lf 1035940073810214988) (lf 972878685319921696) (lf 50031738740763)) (node (lf 140200551833775) (lf 900822192135667770) (lf 140200551833775) (lf 140200551833775)) (node (lf 105785658223678075989245982) (lf 1144046260975550576) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3162439) (lf 7305604284502109274124) (lf 3162439) (lf 3162439))) (node (node (lf 53328528744465) (lf 131956697071627) (lf 8191291208715307974694) (lf 53328528744465)) (node (lf 1035937878814244998) (lf 1080990366486626406) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1621357445551800392) (lf 111060070252556) (lf 1621357445551800392) (lf 1621357445551800392)) (node (lf 3506559) (lf 5903633724897170210836) (lf 3506559) (lf 3506559)))) (node (node (node (lf 42333143932933) (lf 100067638165515) (lf 7453277321781414592534) (lf 42333143932933)) (node (lf 8633913991695749628042) (lf 136352864206872) (lf 936857586492899398) (lf 8633913991695749628042)) (node (lf 5436465227) (lf 136351924797498) (lf 5436465227) (lf 5436465227)) (node (lf 210015244632126) (lf 5903651732698609958920) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 14161191059) (lf 1053944574500093963) (lf 855785094605422618) (lf 14161191059)) (node (lf 135802505339063) (lf 8634085118581622439964) (lf 8191291226307494019142) (lf 135802505339063)) (node (lf 52232775721031) (lf 8855491107652069310536) (lf 52232775721031) (lf 52232775721031)) (node (lf 3473693) (lf 7969876220142187741192) (lf 3473693) (lf 3473693))) (node (node (lf 8043492070650799079562) (lf 123154362794070) (lf 8191246169420499304480) (lf 8043492070650799079562)) (node (lf 13356277955) (lf 116561655791688) (lf 13356277955) (lf 13356277955)) (node (lf 53332287299617) (lf 136355548889174) (lf 53332287299617) (lf 53332287299617)) (node (lf 3342673) (lf 8781397853597086302220) (lf 3342673) (lf 3342673))) (node (node (lf 1368227) (lf 1080992562758418538) (lf 1071957877793341482) (lf 1368227)) (node (lf 44535120437257) (lf 8486340043499488362550) (lf 44535120437257) (lf 44535120437257)) (node (lf 129207784521898) (lf 111061412429856) (lf 129207784521898) (lf 129207784521898)) (node (lf 9060220952) (lf 6272613642368306118676) (lf 9060220952) (lf 9060220952))))) (node (node (node (node (lf 1335431) (lf 139647037456408) (lf 101165002719252) (lf 1335431)) (node (lf 30239724199971) (lf 1144000075715018776) (lf 909828291610361904) (lf 30239724199971)) (node (lf 936859236700815496) (lf 981901279213862966) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 131407411994799) (lf 114362765934666) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1187979) (lf 128654940913671) (lf 882787997316579350) (lf 1187979)) (node (lf 4228243495) (lf 125359358738456) (lf 7453367415764194721854) (lf 4228243495)) (node (lf 8781650092566125297862) (lf 15301525568) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3162371) (lf 8191075019440519381000) (lf 3162371) (lf 3162371))) (node (node (lf 1237015) (lf 126452897726528) (lf 936833391868379162) (lf 1237015)) (node (lf 34638576050203) (lf 837764092986343468) (lf 999917871512141912) (lf 34638576050203)) (node (lf 1117015867454554312) (lf 1117024662674341964) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3506477) (lf 8781623031379431981064) (lf 3506477) (lf 3506477))) (node (node (lf 86321998758028) (lf 1035947767908483083) (lf 7453277330577507614758) (lf 86321998758028)) (node (lf 125908377182403) (lf 16644735156) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789603) (lf 9371981940512506298464) (lf 15369789603) (lf 15369789603)) (node (lf 3178857) (lf 972878683977744396) (lf 3178857) (lf 3178857)))) (node (node (node (lf 73735) (lf 1035913685262712860) (lf 972858890352525332) (lf 73735)) (node (lf 1368201) (lf 139650057355288) (lf 891809490222497840) (lf 1368201)) (node (lf 129206509461699) (lf 1053967669344944182) (lf 129206509461699) (lf 129206509461699)) (node (lf 1657386792259289136) (lf 7969624018563054534664) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 1140957193) (lf 918834384642424843) (lf 972859989864153110) (lf 1140957193)) (node (lf 11216124835161333678096) (lf 8264916049926136627228) (lf 7969930293024530235454) (lf 11216124835161333678096)) (node (lf 123709085556937) (lf 136355146186816) (lf 123709085556937) (lf 123709085556937)) (node (lf 3195149) (lf 7305676339897124077576) (lf 3195149) (lf 3195149))) (node (node (lf 13745439023113) (lf 1035937874518523976) (lf 7305703374689027883040) (lf 13745439023113)) (node (lf 69823350956087) (lf 1117015864433705004) (lf 69823350956087) (lf 69823350956087)) (node (lf 999919527894007962) (lf 126459139752038) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244351) (lf 7010438364923710062604) (lf 3244351) (lf 3244351))) (node (node (lf 14966595743) (lf 1053965467436007520) (lf 7305793449980110340134) (lf 14966595743)) (node (lf 56630151012419) (lf 125359359426656) (lf 56630151012419) (lf 56630151012419)) (node (lf 127008828350631) (lf 1117024664419172454) (lf 127008828350631) (lf 127008828350631)) (node (lf 3482023) (lf 891789699013197836) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1138699) (lf 981879286095626284) (lf 8781370837496880168982) (lf 1138699)) (node (lf 90068884532267569981440010) (lf 15301345304) (lf 936853188446388286) (lf 90068884532267569981440010)) (node (lf 1495237412451287052) (lf 125356808339514) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 17114783975) (lf 6124994647185017716744) (lf 17114783975) (lf 17114783975))) (node (node (lf 14026940553) (lf 102258876825611) (lf 7010528444612839030810) (lf 14026940553)) (node (lf 6863008549520194945170) (lf 125354795073564) (lf 909834883848290372) (lf 6863008549520194945170)) (node (lf 14698569923) (lf 1008916274136924232) (lf 14698569923) (lf 14698569923)) (node (lf 3277079) (lf 101164197412872) (lf 3277079) (lf 3277079))) (node (node (lf 85232590957989897410068490) (lf 136353133191244) (lf 7305766425083811184672) (lf 85232590957989897410068490)) (node (lf 1144019321196298398) (lf 125356809289786) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 140202699612367) (lf 1080983764853276758) (lf 140202699612367) (lf 140202699612367)) (node (lf 3293511) (lf 8781343810401557757964) (lf 3293511) (lf 3293511))) (node (node (lf 87046201075363972919820304) (lf 139653278580747) (lf 999890383721447462) (lf 87046201075363972919820304)) (node (lf 44535120453701) (lf 1144042960293183594) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030076604459) (lf 87970996813846) (lf 61030076604459) (lf 61030076604459)) (node (lf 123154362793995) (lf 7453160227091591118868) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 81000834017446539126980612) (lf 12080734272) (lf 891813891356016662) (lf 81000834017446539126980612)) (node (lf 1351106279510458380) (lf 1080976068271767576) (lf 1071965575314260038) (lf 1351106279510458380)) (node (lf 5302214727) (lf 136354744188986) (lf 5302214727) (lf 5302214727)) (node (lf 17114783983) (lf 7010456377123196321800) (lf 17114783983) (lf 17114783983))) (node (node (lf 12013756563) (lf 136351925231674) (lf 101165405372442) (lf 12013756563)) (node (lf 100617327796375) (lf 1080989265364385820) (lf 972886378143219782) (lf 100617327796375)) (node (lf 1540282755513507910) (lf 9372026963314640552008) (lf 1540282755513507910) (lf 1540282755513507910)) (node (lf 3244321) (lf 7453376393276635529224) (lf 3244321) (lf 3244321))) (node (node (lf 1286173) (lf 15301959766) (lf 7969903254934091546656) (lf 1286173)) (node (lf 13624729795) (lf 1080973873812209736) (lf 13624729795) (lf 13624729795)) (node (lf 12986944728738332016672) (lf 8486511200076538052698) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3391835) (lf 7453250294686092181516) (lf 3391835) (lf 3391835))) (node (node (lf 11476983971) (lf 1144042957541720170) (lf 7969849217236121141290) (lf 11476983971)) (node (lf 57730333810761) (lf 116560446881846) (lf 57730333810761) (lf 57730333810761)) (node (lf 69826572574827) (lf 111061815083046) (lf 69826572574827) (lf 69826572574827)) (node (lf 109960491499544) (lf 7453205263087864905748) (lf 109960491499544) (lf 109960491499544)))))) (node (node (node (node (node (lf 548869) (lf 119856096296984) (lf 747678908983590932) (lf 548869)) (node (lf 1417379) (lf 139654620864638) (lf 7453376411968333201450) (lf 1417379)) (node (lf 119310502125765) (lf 1035927976698970166) (lf 119310502125765) (lf 119310502125765)) (node (lf 69826572574767) (lf 12752191550) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 112711552966797) (lf 14228553867) (lf 101165136936982) (lf 112711552966797)) (node (lf 11611234445) (lf 15302557720) (lf 972891881070067792) (lf 11611234445)) (node (lf 7449862223) (lf 1144050657277231162) (lf 7449862223) (lf 7449862223)) (node (lf 17114587327) (lf 7969687068957837836296) (lf 17114587327) (lf 17114587327))) (node (node (lf 10182728842672787832836) (lf 112159514787904) (lf 882790196339834906) (lf 10182728842672787832836)) (node (lf 9076653869361651925158) (lf 918833291573428268) (lf 7969930299621600002122) (lf 9076653869361651925158)) (node (lf 48934106505241) (lf 1144030867275890764) (lf 48934106505241) (lf 48934106505241)) (node (lf 3260711) (lf 8781541966586139164680) (lf 3260711) (lf 3260711))) (node (node (lf 1279039888305635348) (lf 16644104278) (lf 8781587015776552484896) (lf 1279039888305635348)) (node (lf 8338874188302428700867) (lf 1008918478797406284) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101321425) (lf 136354744451162) (lf 15101321425) (lf 15101321425)) (node (lf 3211615) (lf 828759097855049740) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1335443) (lf 819740903416971292) (lf 7674737328758622568468) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 1144008871808172056) (lf 1071957878195994672) (lf 88859811120685952352403462)) (node (lf 58829979623499) (lf 1080963973643943990) (lf 58829979623499) (lf 58829979623499)) (node (lf 9372026984762365821102) (lf 14899019870) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1302667) (lf 16644472843) (lf 891795196571336726) (lf 1302667)) (node (lf 16040468655) (lf 1144037459110920216) (lf 8781532989073698357310) (lf 16040468655)) (node (lf 62128917192783) (lf 125359358738496) (lf 62128917192783) (lf 62128917192783)) (node (lf 3318163) (lf 7010510420318724866056) (lf 3318163) (lf 3318163))) (node (node (lf 84022336846697872777953286) (lf 131948912050187) (lf 7969741125347505913888) (lf 84022336846697872777953286)) (node (lf 105015911276699) (lf 1144008871808335916) (lf 105015911276699) (lf 105015911276699)) (node (lf 1558297154224209946) (lf 128657088397398) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3309873) (lf 5682263784414951669772) (lf 3309873) (lf 3309873))) (node (node (lf 4228128799) (lf 1080983766665396314) (lf 936849888703545382) (lf 4228128799)) (node (lf 954875284611965122) (lf 128654940913750) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 15772442787) (lf 1053968771943579750) (lf 15772442787) (lf 15772442787)) (node (lf 3359083) (lf 7453340366678639755276) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1237127) (lf 1144000075715018763) (lf 7453178242589612261398) (lf 1237127)) (node (lf 1515657) (lf 100061329932312) (lf 909823888732012592) (lf 1515657)) (node (lf 8634058124478226456714) (lf 9371981917422762115126) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 132507124760752) (lf 6124985639985762959368) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 3288473609) (lf 125356540485686) (lf 6125039693076896153626) (lf 3288473609)) (node (lf 16174686353) (lf 1053941279321047068) (lf 8781623061066245931070) (lf 16174686353)) (node (lf 132506252353737) (lf 8855355999663247949896) (lf 132506252353737) (lf 132506252353737)) (node (lf 3211535) (lf 7305703361494888349704) (lf 3211535) (lf 3211535))) (node (node (lf 18143619751945) (lf 1144024265575612488) (lf 792721502327144480) (lf 18143619751945)) (node (lf 96114251527134608588390430) (lf 900819993112412214) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 69825498701911) (lf 1080990368634110054) (lf 69825498701911) (lf 69825498701911)) (node (lf 3408193) (lf 675616916899020812) (lf 3408193) (lf 3408193))) (node (node (lf 14966579351) (lf 1144037459715145824) (lf 891803992664358950) (lf 14966579351)) (node (lf 98531217821735768159698950) (lf 1144037462735044704) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1108016365720846534) (lf 1144050660901109872) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3219847) (lf 909804097522712588) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1155211) (lf 1035922481624170540) (lf 7969741119849947774998) (lf 1155211)) (node (lf 102816082649251) (lf 139646432968728) (lf 891820490707484740) (lf 102816082649251)) (node (lf 114912724033677) (lf 9371846811632964010042) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712130745) (lf 7305586267904576503816) (lf 16712130745) (lf 16712130745))) (node (node (lf 1204243) (lf 981886979388424203) (lf 765696606027989018) (lf 1204243)) (node (lf 101167217918100) (lf 1144000075715313692) (lf 999906876395864132) (lf 101167217918100)) (node (lf 117112149942421) (lf 1117015866312753224) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195163) (lf 7969849198544423469064) (lf 3195163) (lf 3195163))) (node (node (lf 120407060603027) (lf 126458065379430) (lf 855771897110446112) (lf 120407060603027)) (node (lf 175926223028272) (lf 119858847760448) (lf 175926223028272) (lf 175926223028272)) (node (lf 9371954918371161129118) (lf 136354475016278) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3293515) (lf 7453205258689818394636) (lf 3293515) (lf 3293515))) (node (node (lf 1008894837821505680) (lf 1080990363735162982) (lf 8781442906086034505770) (lf 1008894837821505680)) (node (lf 57729796874311) (lf 7379535399074901999670) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407411962059) (lf 111061009776666) (lf 131407411962059) (lf 131407411962059)) (node (lf 94560952975371) (lf 6125012668180596998164) (lf 94560952975371) (lf 94560952975371))))) (node (node (node (node (lf 548875) (lf 15301926936) (lf 855785094202769428) (lf 548875)) (node (lf 15369347235) (lf 116558701756440) (lf 7969903260431649685546) (lf 15369347235)) (node (lf 119310502125705) (lf 8265042165009354391606) (lf 119310502125705) (lf 119310502125705)) (node (lf 132507192090831) (lf 15973417070) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 918828892453707914) (lf 119858847760395) (lf 7969849206241004863510) (lf 918828892453707914)) (node (lf 3288719403) (lf 123151745466392) (lf 999917876880851032) (lf 3288719403)) (node (lf 16040730831) (lf 125358016397376) (lf 16040730831) (lf 16040730831)) (node (lf 2089209) (lf 828750301493461000) (lf 2089209) (lf 2089209))) (node (node (lf 117110136283283) (lf 9328836672) (lf 7674755346455666966554) (lf 117110136283283)) (node (lf 9076653868811560468630) (lf 136351522848812) (lf 972888577166475338) (lf 9076653868811560468630)) (node (lf 136903762026697) (lf 1117012568046256204) (lf 136903762026697) (lf 136903762026697)) (node (lf 3195179) (lf 909801898499457032) (lf 3195179) (lf 3195179))) (node (node (lf 88521223397525) (lf 139647305891926) (lf 999887085186564128) (lf 88521223397525)) (node (lf 11953832472922519257092) (lf 14228553814) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 123709622460577) (lf 9372026973210245202010) (lf 123709622460577) (lf 123709622460577)) (node (lf 3342687) (lf 7674638245168773726220) (lf 3342687) (lf 3342687)))) (node (node (node (lf 872488965) (lf 918820090991050763) (lf 7674755343157132083220) (lf 872488965)) (node (lf 12282355879) (lf 12080300056) (lf 8191210149419573297200) (lf 12282355879)) (node (lf 99740291233317385788735498) (lf 9371927874227233570870) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856913489) (lf 5534653800828964536328) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1433735) (lf 139650057461886) (lf 8191264178321450680342) (lf 1433735)) (node (lf 12819226791) (lf 139653278580760) (lf 8191246185913173721150) (lf 12819226791)) (node (lf 62128917192777) (lf 136354475016256) (lf 62128917192777) (lf 62128917192777)) (node (lf 3178761) (lf 7674593206973476683784) (lf 3178761) (lf 3178761))) (node (node (lf 100615985488019) (lf 139647037456448) (lf 6494019613846566944800) (lf 100615985488019)) (node (lf 104466155454618) (lf 125358554054700) (lf 104466155454618) (lf 104466155454618)) (node (lf 122610245066907) (lf 1008926177526284378) (lf 122610245066907) (lf 122610245066907)) (node (lf 3359035) (lf 7305577262904345001996) (lf 3359035) (lf 3359035))) (node (node (lf 6375596059) (lf 1144034161448697946) (lf 1071957877524906022) (lf 6375596059)) (node (lf 1026937276964864197) (lf 1008926175378800730) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1892455) (lf 1080992568731107434) (lf 1892455) (lf 1892455)) (node (lf 3539307) (lf 8781505939988143390732) (lf 3539307) (lf 3539307)))) (node (node (node (lf 9739988966106397196292) (lf 837764098019508268) (lf 828750302432985110) (lf 9739988966106397196292)) (node (lf 32438613270563) (lf 1144014369366392856) (lf 936845486496284720) (lf 32438613270563)) (node (lf 44535388921925) (lf 9372026953419035902006) (lf 44535388921925) (lf 44535388921925)) (node (lf 1859795) (lf 7674512142180183867400) (lf 1859795) (lf 1859795))) (node (node (lf 5436219409) (lf 1053942375476805643) (lf 7305631313796454940698) (lf 5436219409)) (node (lf 12148170915) (lf 1116992773615435804) (lf 7453376426261984362564) (lf 12148170915)) (node (lf 8855378520966094717072) (lf 1008922878186094664) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3326223) (lf 792708308187611144) (lf 3326223) (lf 3326223))) (node (node (lf 10330573015638421438472) (lf 125358016397323) (lf 891813892027105312) (lf 10330573015638421438472)) (node (lf 140200551866551) (lf 125356540854326) (lf 140200551866551) (lf 140200551866551)) (node (lf 69825364451407) (lf 136355147055210) (lf 69825364451407) (lf 69825364451407)) (node (lf 3547567) (lf 6493947545257412608012) (lf 3547567) (lf 3547567))) (node (node (lf 35736342732825) (lf 126459139154022) (lf 8191264187117543702566) (lf 35736342732825)) (node (lf 127007486173379) (lf 16644866228) (lf 127007486173379) (lf 127007486173379)) (node (lf 1108016365720617126) (lf 87970325725196) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3408255) (lf 8781650055176219508748) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1155085) (lf 1144008871808172043) (lf 7453250300183650320406) (lf 1155085)) (node (lf 8633859947400709554314) (lf 1008916274136809496) (lf 999906881764573252) (lf 8633859947400709554314)) (node (lf 112713499443340) (lf 125358554169402) (lf 112713499443340) (lf 112713499443340)) (node (lf 2089087) (lf 8191029983444245594120) (lf 2089087) (lf 2089087))) (node (node (lf 10134659219) (lf 125356808953914) (lf 8191147086930162090010) (lf 10134659219)) (node (lf 105015777091763) (lf 136349911531548) (lf 909835983359918150) (lf 105015777091763)) (node (lf 972894631594852500) (lf 8855473093253559795784) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3326235) (lf 7305793433487435923464) (lf 3326235) (lf 3326235))) (node (node (lf 120409073901723) (lf 139652204838923) (lf 7453376406470775062560) (lf 120409073901723)) (node (lf 4765294659) (lf 128654940913728) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018385) (lf 139653278580822) (lf 53332690018385) (lf 53332690018385)) (node (lf 3490125) (lf 7453232280287582666764) (lf 3490125) (lf 3490125))) (node (node (lf 123156108116112) (lf 1144040757645852683) (lf 972878685991010346) (lf 123156108116112)) (node (lf 57729259986953) (lf 8043618185729653817398) (lf 57729259986953) (lf 57729259986953)) (node (lf 130857656139978) (lf 12349341728) (lf 130857656139978) (lf 130857656139978)) (node (lf 100064886702104) (lf 7305604288900155785236) (lf 100064886702104) (lf 100064886702104))))) (node (node (node (node (lf 77978150488493595035746308) (lf 131948911722507) (lf 936849887495585812) (lf 77978150488493595035746308)) (node (lf 1876149) (lf 1053928081825431576) (lf 8781587021274110623786) (lf 1876149)) (node (lf 119311039013001) (lf 1117004869988352054) (lf 119311039013001) (lf 119311039013001)) (node (lf 132507192058031) (lf 130854635290686) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 647179) (lf 15302295687) (lf 7305793441184017317910) (lf 647179)) (node (lf 3154468903) (lf 125358956036120) (lf 1071978769453793374) (lf 3154468903)) (node (lf 14966972615) (lf 119860995244096) (lf 14966972615) (lf 14966972615)) (node (lf 2040033) (lf 7453205256490795139080) (lf 2040033) (lf 2040033))) (node (node (lf 116560313360530) (lf 123154631229504) (lf 8781559990880253329434) (lf 116560313360530)) (node (lf 16711622837) (lf 8043600165833586163756) (lf 8781623070961850581072) (lf 16711622837)) (node (lf 136354476007636) (lf 136354744336460) (lf 136354476007636) (lf 136354476007636)) (node (lf 3375405) (lf 936823496263729160) (lf 3375405) (lf 3375405))) (node (node (lf 720662262378037388) (lf 125358956404826) (lf 7453250308979743342630) (lf 720662262378037388)) (node (lf 125907571876035) (lf 126458065748070) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504023779) (lf 136354744500320) (lf 15504023779) (lf 15504023779)) (node (lf 3490145) (lf 891813890684928012) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630618117) (lf 1008892084880637963) (lf 7969930269934786052116) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 128654940913688) (lf 7453376415266868084784) (lf 8486322024707295297670)) (node (lf 129206375243971) (lf 1117015865104793654) (lf 129206375243971) (lf 129206375243971)) (node (lf 1657386792662138960) (lf 7010393326728413020168) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1695919) (lf 100059853537291) (lf 8191291199919214952470) (lf 1695919)) (node (lf 62126769446957) (lf 1144046255204073496) (lf 7969903271426765963326) (lf 62126769446957)) (node (lf 123709085573325) (lf 139653278580800) (lf 123709085573325) (lf 123709085573325)) (node (lf 3293449) (lf 8781397851398063046664) (lf 3293449) (lf 3293449))) (node (node (lf 100066162565254) (lf 109960223178824) (lf 8191120068630932701216) (lf 100066162565254)) (node (lf 1564735) (lf 1026940573351362604) (lf 1564735) (lf 1564735)) (node (lf 122060489244826) (lf 1144034166347645018) (lf 122060489244826) (lf 122060489244826)) (node (lf 3506491) (lf 5682272791614206427148) (lf 3506491) (lf 3506491))) (node (node (lf 10805829787) (lf 1035951066443415563) (lf 8191210143922015158310) (lf 10805829787)) (node (lf 47834058006599) (lf 1080983769416859738) (lf 47834058006599) (lf 47834058006599)) (node (lf 61029808136231) (lf 1144046262049292400) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375473) (lf 7674737324360576057356) (lf 3375473) (lf 3375473)))) (node (node (node (lf 9740205143287027277830) (lf 918828887084204043) (lf 7969714098252183502870) (lf 9740205143287027277830)) (node (lf 90067113590792198824411146) (lf 109955995140120) (lf 882809992917844030) (lf 90067113590792198824411146)) (node (lf 1495239061920104516) (lf 116560715317306) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 17114800375) (lf 8781316786604770230280) (lf 17114800375) (lf 17114800375))) (node (node (lf 14026940557) (lf 1144014369970962486) (lf 8781397861293667696666) (lf 14026940557)) (node (lf 12282388627) (lf 9371783744745506291740) (lf 891820485338775620) (lf 12282388627)) (node (lf 14698586323) (lf 136353670561864) (lf 14698586323) (lf 14698586323)) (node (lf 3162391) (lf 936849886690279432) (lf 3162391) (lf 3162391))) (node (node (lf 85231410240267290920763402) (lf 1053954470104891403) (lf 999900283084193824) (lf 85231410240267290920763402)) (node (lf 140200551833759) (lf 116560716267578) (lf 140200551833759) (lf 140200551833759)) (node (lf 123710025195727) (lf 139654621462654) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211591) (lf 7453178237092054122508) (lf 3211591) (lf 3211591))) (node (node (lf 53330676293657) (lf 16644866183) (lf 8781587019075087368230) (lf 53330676293657)) (node (lf 1035941177416278150) (lf 136354878357606) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 197919140266056) (lf 114358605185036) (lf 197919140266056) (lf 197919140266056)) (node (lf 3539327) (lf 6272568606372032331796) (lf 3539327) (lf 3539327)))) (node (node (node (lf 42334217805837) (lf 100067638861878) (lf 792716004769005590) (lf 42334217805837)) (node (lf 1417261) (lf 1144024264971190296) (lf 972886383511928902) (lf 1417261)) (node (lf 5436465223) (lf 1144016568389910586) (lf 5436465223) (lf 5436465223)) (node (lf 210015244501054) (lf 6125012661583527231496) (lf 210015244501054) (lf 210015244501054))) (node (node (lf 10403111059) (lf 1053944576715079738) (lf 909828290133966874) (lf 10403111059)) (node (lf 135802102669463) (lf 8855446047466539712540) (lf 936857581124190278) (lf 135802102669463)) (node (lf 52232775720983) (lf 1117021363870974024) (lf 52232775720983) (lf 52232775720983)) (node (lf 3490077) (lf 8191237149027105013768) (lf 3490077) (lf 3490077))) (node (node (lf 8043618172539944263818) (lf 123151745466379) (lf 891800694129475616) (lf 8043618172539944263818)) (node (lf 13624713411) (lf 109963243077704) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401457315920) (lf 1144046255204073558) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3424599) (lf 828755799320117260) (lf 3424599) (lf 3424599))) (node (node (lf 1400995) (lf 136355146424426) (lf 7231979454286396899370) (lf 1400995)) (node (lf 57730333745221) (lf 1116994974383554614) (lf 57730333745221) (lf 57730333745221)) (node (lf 1071985919098699946) (lf 118757993938976) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 4295163915) (lf 828750302298767380) (lf 4295163915) (lf 4295163915))))) (node (node (node (node (lf 1597575) (lf 139646432641035) (lf 1071957876316946452) (lf 1597575)) (node (lf 56628540203047) (lf 94562295316504) (lf 936849889374634032) (lf 56628540203047)) (node (lf 972888033719779464) (lf 1080980471016194102) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 140203773485263) (lf 13556842570) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1187975) (lf 128654941151338) (lf 7453376400973216923670) (lf 1187975)) (node (lf 7449468967) (lf 1035951066443415576) (lf 7674728344649111994430) (lf 7449468967)) (node (lf 1712209) (lf 131948912230464) (lf 1712209) (lf 1712209)) (node (lf 3187075) (lf 720650714149552136) (lf 3187075) (lf 3187075))) (node (node (lf 30238247673875) (lf 126450682822667) (lf 972862188887408666) (lf 30238247673875)) (node (lf 172627486793770) (lf 1116994973712465964) (lf 1071975465952804952) (lf 172627486793770)) (node (lf 1794139) (lf 9372026965513663807564) (lf 1794139) (lf 1794139)) (node (lf 3522861) (lf 999873891047030792) (lf 3522861) (lf 3522861))) (node (node (lf 87971467526284) (lf 1035947770391609434) (lf 792724800862027814) (lf 87971467526284)) (node (lf 117111747322053) (lf 139652205281406) (lf 117111747322053) (lf 117111747322053)) (node (lf 15772475619) (lf 1117021365481586784) (lf 15772475619) (lf 15772475619)) (node (lf 3211625) (lf 999900281742016524) (lf 3211625) (lf 3211625)))) (node (node (node (lf 188423) (lf 1035913683047514123) (lf 999880488116797460) (lf 188423)) (node (lf 12416589991) (lf 837769590141796376) (lf 8781541988576371720240) (lf 12416589991)) (node (lf 129207314800843) (lf 1080989267109216310) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194321) (lf 8190984947447971807240) (lf 16175194321) (lf 16175194321))) (node (node (lf 2214731789) (lf 116560447463478) (lf 8781623039076013375510) (lf 2214731789)) (node (lf 11879702701) (lf 1116987276057215004) (lf 8191291221909447508030) (lf 11879702701)) (node (lf 132505178579145) (lf 136355548889152) (lf 132505178579145) (lf 132505178579145)) (node (lf 3244301) (lf 7453250292487068925960) (lf 3244301) (lf 3244301))) (node (node (lf 48929945346069) (lf 1035937872303685643) (lf 7453277327278972731424) (lf 48929945346069)) (node (lf 69823350956063) (lf 9371954890327439704108) (lf 69823350956063) (lf 69823350956063)) (node (lf 1826911) (lf 128658163007594) (lf 1826911) (lf 1826911)) (node (lf 3277119) (lf 7231799293808627335180) (lf 3277119) (lf 3277119))) (node (node (lf 10671579287) (lf 1080987063388209163) (lf 7453376409769309945894) (lf 10671579287)) (node (lf 56630687948871) (lf 1035951071677956192) (lf 56630687948871) (lf 56630687948871)) (node (lf 135805726941383) (lf 9372026979807314968678) (lf 135805726941383) (lf 135805726941383)) (node (lf 3539313) (lf 8781541968785162420236) (lf 3539313) (lf 3539313)))) (node (node (node (lf 106507) (lf 1008900880973791243) (lf 828753600967917590) (lf 106507)) (node (lf 102816082665643) (lf 126450682822680) (lf 972881985465417790) (lf 102816082665643)) (node (lf 1495239061920055308) (lf 1035930175722225722) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 17114783927) (lf 6272568599774962565128) (lf 17114783927) (lf 17114783927))) (node (node (lf 11879587985) (lf 102263910039610) (lf 7453250302382673575962) (lf 11879587985)) (node (lf 12416622771) (lf 1035913683047809052) (lf 7969930296323065118788) (lf 12416622771)) (node (lf 14698569875) (lf 136352864321608) (lf 14698569875) (lf 14698569875)) (node (lf 3293463) (lf 1071957875511640072) (lf 3293463) (lf 3293463))) (node (node (lf 87421711769747) (lf 1144026463994478603) (lf 7453340377673756033056) (lf 87421711769747)) (node (lf 1144019321196232862) (lf 136351925567546) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 140202699612319) (lf 136354072313942) (lf 140202699612319) (lf 140202699612319)) (node (lf 3162443) (lf 6272613637970259607564) (lf 3162443) (lf 3162443))) (node (node (lf 87046201075363972919787536) (lf 139653278687358) (lf 8781650069469870669862) (lf 87046201075363972919787536)) (node (lf 48933166964805) (lf 136355549446256) (lf 48933166964805) (lf 48933166964805)) (node (lf 199018987479114) (lf 111060741341206) (lf 199018987479114) (lf 199018987479114)) (node (lf 126452897726475) (lf 7969669061156398088212) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 81000834017453136398098442) (lf 109963243479112) (lf 909828289865531414) (lf 81000834017453136398098442)) (node (lf 164929764409356) (lf 136353132675096) (lf 936859785516154954) (lf 164929764409356)) (node (lf 6375989323) (lf 1144039662160953402) (lf 6375989323) (lf 6375989323)) (node (lf 17114783967) (lf 7231817306008113594376) (lf 17114783967) (lf 17114783967))) (node (node (lf 14161240211) (lf 1144016568389681163) (lf 7453340374375221149722) (lf 14161240211)) (node (lf 105015642742935) (lf 136354743943196) (lf 8781623065464292442182) (lf 105015642742935)) (node (lf 1540282755513507862) (lf 1144050658216755272) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 3277089) (lf 7674737322161552801800) (lf 3277089) (lf 3277089))) (node (node (lf 18143888236565) (lf 126452897726550) (lf 909815092638990368) (lf 18143888236565)) (node (lf 14161600707) (lf 136352865091656) (lf 14161600707) (lf 14161600707)) (node (lf 1585320401054597152) (lf 8855446081551400173658) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3440987) (lf 7969759128750899150860) (lf 3440987) (lf 3440987))) (node (node (lf 12013854883) (lf 136355549110384) (lf 8191210146121038413866) (lf 12013854883)) (node (lf 48933703852041) (lf 100061330014262) (lf 48933703852041) (lf 48933703852041)) (node (lf 69826572574823) (lf 104465013653546) (lf 69826572574823) (lf 69826572574823)) (node (lf 14228185112) (lf 7969714097152671875092) (lf 14228185112) (lf 14228185112)))))))
set_option maxRecDepth 524288 in
private def p37491 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x465c8328f6f05260c74076827902ba096ca12d4250dd552660d6806100820a7417590751cd241bc7a180c7063a07cc017827904ba1c4438787150f821f1c3c686b30d8e1c8c361804f00a6026c15d82b900f201f40e783db08e618b4252844d20aa42aca4bc0e1099d52563c68740a8830a7402081ad28ae52549d24709a74a0574a208708a92b1c143e0873c985f14e46008c2f06760cc45f7507fa34a0bac83f47698e861da2a49c393292312fc234548f8f8a1b92093c0e90276049aa46c0290759522e078802ca91306e405c4d11889e34429f7c3e727dd4cd60359334a90f0ab431554858082088aa41c0cf08f2026a365c6cb013552062288d16a8ff038c569c48d01712b2e565833d15a551f63aa86ae8f7f1efca3dc74f0e9a0daaa3cd3bd0ead51de0be81e4a8eb09dc15c545f86e6517aa39c005009d0896112809aa8e30a5c9d2546f8eae1d863e38760a8db01ac15080b8888f01b422353d381364f4c094444b80da112aa33c1ad00c2519aa35c2eb276551a624d856aa8cf03b41759400a8cb097400881568ee700bc03e46a5818e120c2da86a489631dcc25846cf8d9e026aa31c09b0d8a1f143578052a8c300f40a08128a8bf177421746a587de00f4352545d89f65002a2dc6c501354e9e9d38222a8a3514404d545988ce0dd427483a6a8af0c741a14057807a015aa2ac141018a0a449d95453807a4f1a9efc03d00660fec02842bd86ca0af29d9c03d279a1e343848221002200149d953cd807a1adc36f93de844b4f3411254518d961cfe3d9873ea76f005c04d93b70d41513e3c68714a89b03bca24544b816e134aa24c047038e04caa21c1ad00c2510aa23c1f705155116077940ca8870d0c0ab874128831e34376543f8d8e026a9dcc31d01364ee40ab543d872e4cdaa1dd40703b150e6a0286bea86f03b40934257863a095aa1ac5410a4950ce0e09431854a0d7aa17c06304ad50b60db819ea8570cec1b354298f9e1cc63e48730a84f4f5437e54258f661c4aa11c1c1055e0d7aa10c079283f1c543c686c2a83b019c06a828901111df63e7872f8f921df2356c6ad0e5d506e366809a8ef31de43cc87d4a7e707cc9f993a4a833151c33b541783820d8aa0ac34106414f2e06993caa827123c05c541181a21a9aa07c0a1014e0222a06c047038a0bcc098540b8f8a1c32a04c7c10e09501e37e94058f821aca9fcc04127f1500e2b681dca80300fc04d93d302594ffe3e6872ea7fb03842c781eca7f70ddc23853dd8e1e4f7415d53f98062013a35ec7c70d794e8e9d182baa7ef035c04453f580c601040f993e727e709649f8c70327a31f1c38753cda7a21c123acc04127cd1c060d18181013601ec36287c50d751a9e03380888d3f1c04384869f0d4e1abc3ae93cc8d931b2404d46a581361b14364869f0d4a1abc3ac93cda79a014a9f7c09b07861b249f6c7c10eb14fae0e293e9808e0bcc09b53e783e6088a9f2c19503c94f8e1b984fb078d4f8605c802102654f7e0278003024d4f763e38722a7b701b49ecc48901714f5e9e9809aa79f4f3c04d53d58f821b6a9e9c6db27a31f0436453cf8d964d7409347278d4e1c9a9e6c00707854f2e033819501114f263e286d6a78f013c3ddc09b0f761aba9e2c7b30dd54f0e20283a8a75f4ebc38053c18356049a9dfc7c50e014ef63e386e68eab1f143aa53bb81364ee637393b78f8e1b1a0bbc06902ed4ed607781308dbb1b743d98706a767049c02793b18dae4ebe3e286aea75b1bec368c7c70da14d5e0369356a7571a9c38453a98f9e1ea63e487a8a74f1c2404d86a70d9905ee034817aa74b07cc110417b81ee05ea9d1c09b0e421eee3e286c48c731f4c31c86ab8d561eea1aec06902f50d6e1ae80b306b54e861cf84ea840307fc1008654a15342a483185b3214d4e7e0418470a73b054c0c3539b81c207aa9ccc2cb05cd4e5e0e4835f272b02dc2b4539383f600b23a2c1d706d11ab6356874506d14e4617687298e8a1f34394538f8bfe0eec97c538d824a0bb23bdc77b0f9a1bc29c5c0ff01fa19529c4c7830f321cda9c3c7cd0ef51aa6354872d05d94e16197833105b209ba9c1c6552703009c01485a8a6ff020c0f1819aa6fb0814156826ea6f7141409284fea6f30aac1365377855209ba9bac3a508d1135621c84688997132c05284d4a6e700a41d3537183f207dc199536f865e0ccc03581f7055609ba9b6c2e301e6044a9a0c37d26814dae036849106fa112a9b4c0ef02254d9e9b38f1307ce3c029b3d3631e2e0fac77f5365814a02d40f3536387fa0f9478243d180960f429b0c04501b2016a9afc75b26bb1ecc36e535b815602c401641fb83f207ec32a5359809612441e853578926112a9aac2e502254d4e24d80b8a6a303d4270534f891a06f42b1534d8cb219b29a5c0d9008a105402d41ef81de04520f4c1ef014207a29a4c48d09a54d1e05981eaa68b037c1645343854e18a29a0c06d0922110a99fc48d09a602842b3533d837a079299cc06d06ee4ce22b2c48b009610141ba83d28ac3159405a8560a677011406e841300b54ce6230848908854cde108802ca66b0ab4138533383fa09b23e5c7cd0f954cc607f8174a65f136426d802ca65b0adc31e532b86720c7a8dbd2cb255e16dc8db532983fa0aa411b53278a82148a992c2b704f54c8e25584af1a25) (ReplayFast.packedGroup 6 0x2cc0448130a8a30a4c0238ead21aa449406381ad063a0d943739005288303bc09a46e7828e05fc37381d8a86f031c9fc542181a651dc6155403985e089a09bc047026d4fce06981e48113039c18e80630526019c12e8c2b0e1e05f43e380890e4651d2111c223048e48729f8c047037204c237dc06101ce03bc0ab81832019088e1138709274a0a4c03181f3185e088c37d8f5721a209e499ec2590e1e1f1c39182b88df707cc14982471f324544060827903021bea8bdc0e701de30ac8bd818102fe3cc28bdcf6703063ff237dc063063a097438a878d0d8630ac001807885730a4c15c4223a69e07cc0318041052606b418e825d0e1e1c543e3878d0d8e1bec37682231856056c07382470526011c8a880cb06ca0774098809b038e150c941422381a207cc0be86a704ee088a15cc0cb06ca0ae2111c70f0f8e1c8c38887c10e0a03440208293008e016c111933d019e032c8bd917f081a16d48b7533d85260ae415d836522fe16d431a916f081a45ea95ac2590e2a1e34361947700f130be02381b9026d30ae03181ad063a30ac0ab46e780c61bfc37d87b30f8e1c4c37394648daf508412d4227844e1b5c36dc24724b51b5e61790ed233a479483a8061035a0c740768041053a07cc175825d0dae1c4438787150f821f1c3c686db0e761bb495a812d28ae0d240ab81cf0a9a05f489f924501b24cf2617c709185e4e9612391ea985f30bc9a7c24721ed30be0f9806305260c7412e87110f821c140208293185e4e9295ac1ad00820baca1b4c2f848e41fa3a0c589269d1c2612391a4844f089c70846eb805600a410d937502311b5e0308c2e844f089c6fe454f80c6019c12d82770111128607681ad018e00f418e8063052612840ae815702fa153c8e786d70282449406986ea8daf06b4063803d063a0a4ca1b86d70f8a1abc01e8063279a1e3438a947304b91bae0a2838b2399153e3759401025a153c36f949506911bae2a6854b28a20d22250c03d00c61ba437587c10f661b6c389943704b6050409e8277224a4f2c8024227844e019c020829d094241fc175904720ea39a48378061035a031c18e81f304ba1c4438787150f821f1c3c686b30e0a1b1c37d87230e761bb4111809b0b5e11cc384851f0e8242bc95a905506ca0af41a282b90c5a18143378277216618a405180b30112159c0be9402a56b06b406981bd03ca01840be819502ae03ac7ee4741818e026ca4184832156427c2b290990066014c1fd90b08e1301840ae815b01ce03ac0be93551fb9128614e804109423a0c87690df208e031c03181f3036251549d293b321a21c1409e87c11fe21c449e5827704b1128614e804100c21c240d6829d23ca41bc75f9455018e44d49d98145027a483c80481950b2207a21c5c1bd0b0a079a113c38b0942089c3a0919d232e3ab486a90651ede0a4c031831d007a031c0d680ed005e09e412d87110e1e1c543e087c70f1a1acc36d86c70d8601e40be8181224a4ad48e781e90b0a16248e691cb028a0ffc02852b5818e00f4149809b2906152c8e58129028a07a42c791cc8e830baca4c9046844f0e2c9f8838b094201840d68227233a465c75690651ede0a4c18e803d018e03b4017827904b61c4438787150f821f1c3c686db0e761b0ca1b812d069201e40a081450a9a05f489291cd239e1b362c281e8844f06b40308041053a1b3476491e520ea3e3418e81f301da02f4017825d0e221c3c3e087c70d461c143638017044e026c1dec36d077a16bc239873da46e0f6602583d88d9b0a7402080610d9a1c2618e81f304ba1c443e0870527491b3614e81ad00c2147c8378ebf1efa51540639135276605149078709035a0a7406393b3028a483ca2a9135005e484439e859124221b3414e8041035a01840f4817d0e82519c239848308f2481c906869101c2102c26947418a96150404d86c50d221f1461a86bb056e01e239ec0c727e606b414e93b3028a483ca2a91350082018495a88d70b1e4834a4184790d8a519c11287c509f616bc357920700a60f6c1fa83d506ea4812384c1bd0b0a1c242b146cd81da0a7402081ad00c24fcc1a3873d0e821f043c686db0d9a04b42a5809aa7e70a742a7854d28cd4ad614e92b528ce153c2a18c38a56b15342a08c38871746cc91590ff23f63b8c8468fa700820a4403081f3018e06ac076802f04f209649fa87110e1e1c542d787c10f8e1e3435186b30d8e1c8c361801700a6026c15d807d07160ec4252929d2552159495a44a1a93a12849f8d0d521da3d5c86f8041053a017c13c93f28943527403081ad293606b4030829d0942479483a831d03e603b4617c15d1857509412e4c018ba6484a5f2c585162f06f42b44709808211cc24b849b044a481c2db92148dcb4d942b444a1853a06b40308b1709421b940639441180203b4a2a93b3226a05140de920f0b0a07a40f6817d014a05642b486e70cde1f1c39d83468dcb3afc18e833117c9128614e8041035a01841b28c0101da1c2475f8f7d226a031c9d9802f037a0514907858503d207b40be80e102b2483437486e70dca1f043e387c50d661b1c35d80530136128403d4709853a01040d68061063a1c22600c29d008201848378f43063a4e9413c93f104b52c5e617853918021a4461582b705162c5aa4ed49d21aa0bac823549d80c206b4a4c949ba33a)) (q (ReplayFast.packedGroup 6 0x153a112c291018e0bc40dc80d323f606b4030804105d204d4804803127e605f41c5814b241e12cc2a482248db70f6c28d44b38372034c06386db0d921b3ca02875300a630049d18277011a07b422685930ada12cc90646db837215260f683b18b0a163c908847924190e2e01880eb068f50dc17bc6b10da2041a178c0d323f606b403082e9060a41bc07693b3027a0514804920f032a0e2c9f99211016a4d5401482d7061e19841ec92070906517204dc1f1068602241d8809b1c210776077804705ee0bc4172811709ca19540fd83810059026e0f9806305220104174870d0e061c1c9d593d10dfe1cfc12e8259063a09dc74190d1018e026c1b287a5034e3fc41a39047283603bc2a7817d03ba1524a2491128a9f03bca078132876307cc031829100820ba4069854f1dc643fc063870d0e064eaca0493d10d6e096413b93cb204203ac0189437002e014c09e814b211a4adc0dc83b10d9206bc37392b887630f6c1b6847307620f44954454f85d2153c0dc80d303e6018c14880410e1a1c0c9d5940927a21adc12e8259063a09dc74193cb018e3fc4a1b814b22221b6c36481b522261b9e2c281ec8db7034c0f685930b0a443c23c91128a9f07cc148870d0e064eac9e8825d04b20c7413b8e83208e4f2c06381b1279a04f47f8434383e202241748343094348ac87691e505320c740f9834984ba0c36388940904410c16182864d06190d0e9d281f10522022417481f30e1a1c0c9e8825d0db60c749a741f181120ba486a91b3232e467418e8299035a07c47b782790182096c388871327a2513ca0293d5278a1cfc39186c306921c541b29125234a091c756802f0ee601e40be81e9068641940dc81e501c2472c15d84ab00a50d0e0768705025a05740a2854d239a16148e741f1a1aa46cc0d6919705320c748ce808905d2019c3848ead018e128483280470dd244941b283430dce1cec80293d101de097412d81f1002209dc016944302fa153c04780d70dd60b948d246e9a1aa128483281b927e61ba40ca90048dd34354250906503724fcc01890d501d6034c25090650372031c01e81ad05320c74030817d02ae1ba437693bd280a5254a1f81ed0266013c029834908e600a407d814b07b619bc1e8853b239a46fc2b5858f09060fa48ea46e783461b9a3dac041274d089602082248e0302fc38046a585221a9234fc0430d3d095e03182568f670194a2f47ab88fe4f8a093c1a5024d1e9e0d294608f4b0694a2a477380be1dca3d1c29727e91e861ff936280a700f4029404f807a013a02ac03d00a9014601e805082af01840ab42218082088203ec05f00f90966031825882b301840ac415d80c205721e1c043078501e602f80788857019421543c180860f021e3c043078d0f1602183c482b701840ad412d807e04b2094c03f025104ae01f812a88530194214442d80ca10b203dc05f00f501fe02f807e84bb018c12e442f80ca10ba12dc06304b51dde3e187768e5b1f0c39646e38f861b8a38cc7c90e311bce3e486f28f331f043d046d38f821b4a3afc7c528b51a763e2869c8e9f1f143af474d8e9e1d3239cc74f0e711c7e3a7871e8df31d3c37c47978f321e5a3c1c7990f051dbe3cc876e8def1e6437b478f8f7a1eaa3b6c7bd0ed91e363e687a68e871d0c3da478b8e861e923bac7430f1d1d4e3a187748ea31d0c3a947258f1a1e8a38dc7b30f151bfe3d986fe802f1f1c00b46a18f8e1d4200bc6a1002d1a7634e80168d8f031401e86c68e2b0c740d6829906851c3e01e81a3018e051c018817f0d8d1c3602094708e0b03b401f93c08c03068c30046fb80d64df236bc06b26ed1b160359378888701b4221408f80ce023a046c067011911160368444889301b42244237809208da13ac06b04e909b6035826c84df01ac137427180d609c2351c06b266509ce035827287a7012c1e94139808e04e202dc04500b5022e033808a8267011c09943d780d24cc20bac06902e905ce034817282f301a40bc43d580960f5215ec04b07ad089e1be9358844701249944135832a4fca044ce11044e088c044813521da46748f28f8d00c206b414e831d03e6097438a878d0dda1bec9f886a2826b0a4c617813521aa3d5c86f90d100be09e40f9933c826b06b43628135057a3afa363d43b009d04d6149804703e645ec09a46c580c20a4c8cb8ead224a3dbc18e80c7030200bc13c86d68d6706e4098c04727690226113808921da46748f28061035a0c7414e81f304ba1c543c686ed02621a8e89f8601076a4032300c06101d605fc0ab4131808e06e409880e72841022611182270112437c8cb8ebf035a30bc15ed13506ca0af41da9008894f169401643b581de0d160238134857b031c0a3817f28764fe20efc7bd0e35022611182272806011ca2880891d06434404d94411fe1026e1b281a7018e07cc02080630526019c0a393f90d5e1acc3e287c10d8a1c3437e8725013609640ef81d9057a09dc253817d27ee443a044c047068a510404443458526018c0f9831d04ba1c3c3e386c70e221f0438286b30d4606b402080eb185605fc74b80c70062026c9f3801700a611cc2d7836d076a0f6c1e9916e81130a4c03181f3063a097438787c70e761c8c36387110f821c140d68041008e39347fe80c706ca026c9f382bd068a11cc2d7862d0c0219bc81a86290146) (q (ReplayFast.packedGroup 6 0x3a0c0828ff1288a411c0a09015222904160f9828f028e00c4a1b86af0d624efca0586d10442096412e82770d4e0c840be8733020a1cb407482ec83bb04d46fe808903ba0bca384c28f00c60964390871127a25014a1f84a500ad07760d181f3051e3ff4a228709216203b43d282e905ca30040ee4709a88a068c06581f300820a3c0318067202a050485584010c6a1c8413b808d089a12c4239847708f611e484f90b30e1242ba80ad44501960b942a780570802100c85593070f4a0ba46e4454f83e60a3c35793bf2816088412e82e90636153a7fece1f039a1b747e0c14702824fac7ee46dd8dba1baa09acdfd048e022404d8e8321a206ec0f2813502fa3fc49f48031208e04f407483469e2315c427b81db284e04a23e1c4790f86072492247c388e611ec05c82b324911cee2d985b524921cec91b47c188f21f040e4921089631d7c25847c188e611ec05c82b324291c3615986288e0f042c381c20900591b7613b8fc085e7026c6fe80890dba1c1c05180a1014a034406b8f090196068c0f98041051e018c179941b2756513c80a42f3a88a39a407681a303e60a3c23c847b1e1a3c4434587c105d20bcc38681430e063c2c9de856b0a3e14ec0ac80f509ca0b940be81188f830d8c18d83330f9a0b3416d817d02251c1e0448dfd01361b74a2282471cd2032c0d181f300820a3c0318ffd02863c2c3e090211e12511473480ed051e0b940ee817d0b1a3724174870d0e061c1c9de935d02b204b428f854b1e1a1a1c2b041dd83e61a9c3e1827705d20772810c06703e6010414780630e261f06a0d93ab289e088412e82e90f813ff60448dfd01361b74a2282471cd203b40d181f3051e0bcc7fe817d0f821f327fec0891bfa026c36e824705e61f0a3e0c31b0f770b942a7471388e611e423b847b1e1a3bf478887098392012c38446ff83920d0a2a1c1a30e264f449e286ff287e05640ed84730a3e150c2b68f0d0392158a36ec1a303e60a3c3e080a101a239340bf80eb0f9a0c6c36e813b0f751b7605080a306b20bce17482f30dba39a23e0c7c1048e393409d93eb1cd11f060f9828f0f82096413b81cd1f8306643534f318bea16642d3821a8f83032c0d181f300820a3c03187110e264f44a0493c50dfe50fc110875905d2091c726817f01d618040ed81590636150c1ad8f0d0d163c442d98f0e8d9b0dd41ec409b9bea026c3e08dfd01123ff405180e1018e07cc14790350d9a49fc7cc8279005e09643908711289e5014361805309561dca366cf310376031c0f9828f288a40c435d86af0d9a09e401787730e42014c2558e1c8d9b06ec0f9804100c63f047a181ab01da05147e186cd06360d7c1ac82e90e1a4eaca0d847908f640847e246cd80c6097438993d1278a50fc0ab847902fa1b347e24f3183e60a3c7988f9904f240bca0582589e6306ec0f9828f206240bc798813d27d23d0a817c6af0d76031c13c802f0ee601e43908053030612ac81750358376031c14790310d5e013c02b802f1f8210047e3503183e64efca05901584420974174831b06b13ff604d87c11bfa02247fe81bb018e07cc1479005202a3e640dd81f30082018ca2281ed1e8615b40d581451f86163c2c28fc11f8a11e4a0d86cb2756513c38d822104ba0ba4092831b0aa619bc1ad501583e606ec80280c7051e3e640dd804100c651140f681e51e8605f40d580ed0dba0ba47e3901500ae1abc9e4948f277e1d7c094815902ae1d642a5831b0b663f141ad90218d163f2280ac40308023f0c2c78fc08dd7031c0f9828f0f46096439087110ba61baa7fec08901363ff2802c0c7051e018c13c802f25693ff60dd819d03c93e3628f817d02b1372633583189857071409b4c0182fa153c18d87cd82ae509412e47c385ca4db4199854e813737d43e08dfd011206ec069809b0f864f9406981bb202a052c940859103d91f260fd821a8f8f0ba402987c5a75e1c323e1c0d3037607b40f2819527d21f0c09e814b0b2242b23e1cfdd028a164481841f189320dd41e9409b81a606ec0f9828f03da026c35793bf2816088412e82e9063607c204dc0d303ca06540f680c7286e015c04d902f0b220ffc81847c19b92091c70447bd8d160d7a3ddd3e91cd11d4e24583d88e7f0714098473b8566126405c4723837604d2390c28f27ba096238ac68b0ad11c3e34582b306c11c1601380f905ce086a36ec70d0dba1c12384c2b301711baea0280568dd3501402746e781ae119c04646a58236044c353808f004e035c9ba821a8a9f0c64347835a8a9301e4a0f825889674ec402744a18e9a0da21c5c37b06f219521a4c04f27621c121a1c2b30d0a0d8217bc2f7009d07c6349835a8137164c0f64089811207c404d90ed23ca48ac0f98299063a0ba41a4430d8f2e15da04dc09b1c010bc607084cc85731eeca1b422581de04ca0ecc0ef26a9026e0f881f30522026c04482e903b23d5c13c81dd84b21c44a04870c83b307cc148830d04ba096418e82791f4d026e0f8808905d212841a181f10112026c86f91fb1d7e01840d68225226a0d94387900905d21e9483780ef00ce07640a6920f23d6512490881dd240e1a9490941d985d21e9483791fb06ca031c14881d904420014363804f02fa1adc2a7872704ee0ae20ecc2e90f4a41bc8fd8365018e1c1c9df86ff0e42076415c817d04ee) (ReplayFast.packedGroup 6 0x3cc07a83d90b7316e42df86548f7716a432a47a3854a0b223a1c38106fe19523a0c06305324ee239ed07f24b51cee24583d28e47103c02d40558e460152396c6af08f21d7a391c2431c111c8602381c501711c4e2c481ec8e2350e403d470b854e1c2632082c88dd716642d646dd8c860b22369c04729111b0e05981e48d7f113403d46a1816e133234ec59309991a162c481ea8c0306ec0f2454f86be0d8416983328a930a940e4947e876307241d845438c52189c243c59f0be911ce30780b8877f1d0c38543bd87160eaa044c49b01110c0e18182fb0ca90ee614885b30c62182a1d8c2b326a50e3e24b82bc86db16642fa43498da61afa09ac59f0b99015602a8e08820b501c0ed40e586ea026e24b83d081131a2c38640559c0a01540448dfd0522026c06580e521be3d5c0f9827904b21c44a0281051fe2511482382471d0600bc0a0804e820b032c0c28035020903960728e01052207cc6ea802f02690ae624582ec81cb03941238ebe83bb115403d40e5857207741a481dd03e6068c03080cb039a0a44020813b0286091c71d8e4d1e1609e40c0803704b23bc49e8944f05ca13a4a1f86c3022e01fc0108029089a0e9c20880e50e263c2215cc2b903ba0d261238e3b1cd200d4a228e4c857307cc1488041048e0ae2179cfb50b6a3f1a15cc0ed00c2032c71d82790302150c12c41dd83e60a4409a82471c7504d60658181020b09e42a4409b9bfa0a4402a80890136437c7ab90d103e609e406081bb04b21c44a2794050d86091c741802f00a61dcc39084ab200a0384887409b9bfa0a4402080550112026c7be9135018206ec1238ebf020a04d40dd80610356051490793fd1efa00bc90681dd0ebe1abc179805283bb06ec23983b108f611e490a8715242104161238ebf037603041488105026b4fa48374105805e013c35793c90376018402081ab01da0d24094875f05d2041490680e103da0ec42c4920f09ee4842082c47b08f24854387921080ab02241238105233a43b48f28ec900aa44fc0ee8135057249021a3c48b07a10ae60ee80c5034601841a3804f0d621b4415c9075288a4034075817f020d0ae603080ed05710d1e06b829703e60104019923508ce023413b82590f461c449e885af280a50fc2b28057077248da15cc29703e6010402786af277e1d7c34e83bd0eb107760a38141201a511483a4135818a068c03381dd20ea0714a22900d006203140d18061052e013c3578135014640c20eec0ed00c20774019923505721abc02b8401248d0ae614b8041277e1d7c3ac847308ee16bc366923683bb0a5c0f98041009e1abc9df875f0d3a1d64239847706da0d1a02ad0ed23ca07743919075201a04f4018806103560ae402a9246868f16bc39e405581a606ec14b8067068e015435793bf20621d64057873a868f034c1ed83fb08060fbc91a9243246e119c2c7848b09990ae606981bb00ce490409ac0c9052e010402786af20621d7c05787c2820b091c0448105232e437c75f80410522018406382b92012511483781ab01da1c8c89a81410f4a0ba409a920d24260b94a22906f018e0a4402083470d5e1ac435b93c90ebe1a84393812908e60efc00a8005071e121c90384f91b92483a1c7c0d7011a1134233920507f60e3a243c277057618b4318921505661a1438686270b7217d21dfc473277e0104a4285af077e481c1ec856506da4814019869c868f015c9ef83db08060fbc902920f28b2481a09ad44520de437c0d5806100ce0d1c239813508f611e405180a1242a484434583630666194c29d856a868f05043af86af00ae0bce20092128573437c0758031057244d40bf8147068d0ae615c920d01ae00c486f80eb018e0184148804100ce06ec0ee906f035604f41a4943705d21abca47875f05e6485424392110b121d047c681ea85e711cc15980b906c2012c34592070906484215cc0c721be0184148804100ce0ae489a81a3028e50dc357948f0ebe180409a847b08f20c6c05180a1242a1ef490842b9818e437c03082910082019c069813503ba41bc0d5813d05710886357943683bb06ec9f441358f8211dc0259206820b379c08280d7026a032c6fe808905e60774a228221029a050485690b1288a035c2a78277011a119c17290991b9200cc1fd87c68a9f07cc14782590f461c8438885af0b6a174ca02909f00a6159401990988443511406580d7044209dc04684670dba426485893df05ca153a36ed44504420a3c13b86a702fa068c0f980ed0f9a0c6c3d282e90f7508860d180cb03e60104147806304b21bac3d1871127a242c42d7940527aa50fc07687a700ae11cc1df83db057a4bba0eecfc1039a035c36e8e1e820b379c08280d3044237f404481dd05e50bb61ba83d083bb02ec396944503ba05340a090ab215a1c2413b8c01213200cc85880bb0142028c147840105da014a600c2e509d2045c01380f501e6086c2d5865505ea3722384c1f30e4218d485841dd8e5a1c240ee46a586ea0e9a0eed44503ba09dc0d181f3051e42ac17280ed0f4a1a941748c008e6700ac1d4472d81423874384814702824fa47ee47099c3e02ec05080a3051e100402b82eda0621aba110c09b21a107760d180cb03e60104147806304b21e8c384871127a216bca02943f00ae11cc1dc83db057a4ba2082cdfd048e022419b813503ba)))) (q (q (ReplayFast.packedGroup 6 0xb27a2c33d06d1121e036806b090d3cfe036806b0c1217cc47b498f80da01ac32485f492f301b4035836d13b125ce4b989790a8a263a4e5c06d00d214e24d7c9af1e8a113c79f49af88a2114c84d4995939626542a389ae939715042a689caa7cf049484253e580da01ac1b68067004a4f927f5c34113393cae7fb8feb03023caa9f2c46f08da12f41d54fe79e523d8c18e8fe6a7c7142c27553df80ce01a40ce4fe780ce01a47f38f629fd301b403384c308d93ca60358fe91e5206040c18ff49e533fa4033806b1e5205fc7af53dd884e148a87ac54121753f4e036806921e93c967e98f2503023f524b6c9ab00da01a429d84d712d94f5e0338069033543d626b853a9fcf3f9c1758fd32086061479b50c782a643d27f3c06700d2431c7f381851e954f4e3c787349fd3019c03580691e9a43240c28fe8a76b4ed446d833b11714ed619c90cd868224ca802c47d20093d8e03380691e5b43343e8cf2d1ff2060c7b146a98d521f42866d3b521994f36269846ca78317f488153b98042029c09c53b59fda06147a94f2d82fe060479653b18a8a23a29d7c203040a19529d3c2d90caa081419953a58a824df639787930af14de62b480a109a14dde23e8373078e51bc217536381c613429afc48106e616dc1e3535981da490a9a9c06508fe1d7a719c0c1019638ca9a7c0d5050a023299ec1c1065205ca999c1bb01714cc693683f5250d4ca6150828325db07dc1364f8d9f1a0f02974c77d0a494ae629084288d7f09e403c941f285d09762e1823682ab06ac0768156801312042ee829b0186114403d86bb28161d3c215842d00120054810815504b91a1605e802f0d0a1624266817d0d7d4ad601c8106a49301ac15580b8a48b03f41ae5243807e4f4a920c1f3285d48d62d092058cc2195286ac4850b620f0a6f5c1bf01ee04e23b8c4910ee137360d293d702551b1619486c488bf01dc22f9031031527be2f089eb866e092c19649e58f021e3c2fe85de939b0d7c193854e936f0354046499d84a217f49014969810e067a49fc49b2685226e3e5867290cb1e5c3ea427d81e205ca0f1c9eb04fa1a5c4db86f703c520fe1d085ac83c7078c41f806100be24fc0c446f38de61e4a22cc39f09e509f638e805f00c6273444d821904fe21920f1c1e3246a26da0f1c96900ca018486a89ef04fa267488987810eda116492181e292a713ac48fc64f0b59078e0f1806500be13cc1c4839f08ba254a22cc27d133a247c4f58459136e14344b4481586260c2222cd0d513de140403080650a8a444c3978793102a15e213ec9eb123e1a5c4db90d513de0184031827d08b120560eb881484fb27ac34b89b704fa2794030805f02d237324f0c4d727412606155836091e3135c275427d93d649044f590d513de0184031869704fa26dc48f819d02d21166478833b06461ce43eb9419130109f64f590d513de018403280630d2e26dc48f827d10ca021c4a990650ed64ffc3c685e313c249140b4920484fb27ac48f8697136e017c03182b704fa1c5c38e93870ede273422c896893cb43544f7806100ca018c0c9924513c249244f285e30bfa1eb43b7906512a64ad421986211bd54ad686f9117055a188a924c69513d549164f5869521aa01840328063248a10e429d853921be193c2f782ad248f126c314524593ca15b4030806512a612b46f48de709123f2e06b84d0927f074440a41e383c625a23b8c37d07a5078e49f89eb0d2e26dc34a89e5095e1dc486a89ef09d6135c0f1899d13021cbc2a2850322691dc63b88969074a27323b8c38900be01944a98fcb12d211743b886f90206018402f818b107e490e088889a9f9724fc7e58968a4831a544f2523781ae0232909c377074d3f2e908899d21aa27bc032805f09e613b40f189810e5e15343c99213246a26dc2b08577261a3f2c254846512a548d634b89eaa427141c40a521189ae13b2907c2cd066514ae2a6852aa41b135c278520591e2479619d8322a39f05a40ce445980ca017c0f184f107120e8c1d2893f12a612a422c51cd874a13c28bdd17b0bc5472e1d184f2a367193c2d68379074d469613283328bc717f42f1519d8b3217ba8cbc4390a6945ee3c6876aa26b1e4c2bb512582d214da88ac3a30b59444e2a2852683c7018403284d703c54446155835ea21f075c2bf50ed8b3a166c01650d58d1e27aa859c4d70a69078e294899c83c3078c0f080b8a15f0adc13e50ad83be1cd2846d3ff0de141fe13285f0a0eb1db43c0506f83ee09ba832c06500be4126256845aa08f018402f81d3031140d61558329282d40c63b686f4a05f01043ae93ed27561b240069484a0430194240875ea02b0dd420383d0a01b111c9fd844aa01340340d59008a01b403482281b3220140360d881ad036a4122342c0e10d0940260d781ad21213e3e06480bd018e3e3a802c37307de3ff61e1947d00a52b4e0de80e115a53f7601f84fb0f564d7c0964fc18b3e17ba7c6d47d00a13a0e7e485b71f69387e1538643091e189270ec52f07ad38262cf86269c0b03f416681729c0319540fd802d0b36086a363c365034e1b1a6fec0f1036e063c0b9417782e605dc07f85349b9302dc2674c01837607b23e6c1c5026504d631481350c4d129e2d384a68f8f147c2b147c3891a15a23e0c7c108f2120c97447c1a61211dc97647bd8052) (q (ReplayFast.packedGroup 6 0x4a428ecd1d907f60f8c93d51d9a4ce0fbc93850c1a4ea0f8c935505d8c8a09227b2d1e904f2486a1a4c185069125864b090cf03063d924b0c18502fe3d5236dc96108020ffc36d83db0bb2012c28d92fca09710e42f74dcd85d60a746e649618bb225847fec503130d258602586db008a3c041ed896092cf021c23849618bb2146a36dc5d90db524de274851c8db701141f383e907ca1b6c78d49098cba51da3fdd46f08511fd60d59358869301ec1a481068e1f012c0228ed507ce3b7234fc04b008a39541f38e4a8bb31fd43fd90c10bb21a7c092870f0a1e22ec481c315117f1a3ca50470f8bb21fd434f8125015a027c0f6801b23b222fa34fd0c10ff624dc28789608bb3176486080ad013e07b43fd80570d3e240c28789088d3f032405880ad00960124023905920b6414c825856908ee16d434f88b50e1e521245ac015000a3ff2387c29f053a417434590508bb302b40588047008a1764a598e6e8bb34304056809f0fea07b43fd804b0092011445a82e9024a24dc48589752912143ca5c8e9f1d1a3a542ec85b505d6259c3878e90916b02b404f81ed0162011445a94b31d3922d686080ad013e1fd40f687fb0036240c45a850f23b325fc08b8315024543060568057016252cc86051c58096011c0228e7107ce399a3fad1c50d1e528405680af06c202c43fa8569103a1fb419e9260a38b19ac3fd4123808e0114a52411f8246047c9db50c18096011485b930108023c0a85bc3e907ce3c7a834c3e924f11fee85b80570ff652d402580451e320fa497d47fb80ae127c83490b7015a027c02387fb29320c540f689031176415c0928936a16f015c24f86b720d3012c022842092ff196c18994709197012c0228f1d0b6e3c0202bd4b500ad1c3e38785ce8e4b012402380451d62419c0a091268d6f1adc39289750a1224da392c5050a0e24ea35bc8090ff6140c40145d9816202b4a5840579196012402b91d9008e42eca5b94bb12fe02bc056809f03da46240a083150fda0baca5e92c280af232ca5b8047238a42dca5d8047009642941f680ad013e07b482c80c5029a240c3ff80470096429402490690162027c0228057083e430435b839f0b6a1c94268862d0bb14716a5b84f9119652ec0a2897f062a012c0568049238a02bc3f682eb255e52f63478360a977012c02380451e3239bc27c8f02a96f25d4a5b890b100652e6056809f008a075c0f68e9c9c13173470485cea96f25d448594b7100602b404f804703ae07b482c54b79196242c4ba80ad013e07b440181d7028a46224bfc8cb296a011c0258049251e49e484291ab09f219b432c897f0b6a4a52a5ac0b1015a52ce3478568a93302b404f8047293252cc0a2814d03da413aa59d499015a027c0239083028207b48aa54b18cae15a2a4cc0ad013e07b4a4c8047008a52ae76c81431cc1232e05880ad0d1e15a446554a5a3aa52947248047008a52a609d8e60a94b011c8ea9499808a3a3a8ead1d50282051c7ec51d59fee04f48275129827a4202465c66b119602c404f928920031a542694fe18282455a465d4990d1e02c4056809f0a1e15a44658fe103da47527f0c0ad016215a400d8fe1022e0c4c8944fe1808e01147f08e6f0276394a7f0c0472002051c7f05129815a02c42b49129015e011c00d8361116a52948008147295a3f82a52c047008a39bc1758ee8a3ab011c0228e9d20024162465d4ab293202b434780b10ad244a40258049008a5284a5288cb23aa52a43218248a95f3b6c842813d2035232e05680b10ad2011c46554aba93202b434780b10ad2011ca55866b29425294465c8cb27ce25fa800c0ad013e006c09e814103da4004a56c317022d44a6056809f0092011c0228eb320d205040f69128a95702c4057804b009216bc31491dda95247748e285b123bd52a6a5493010b664c0aa54c5b50b6e4c828eac04b00924c6497a85b523a9529e44d8790a94b02c4057804b009219642e685cf0d2a3822a4cc68f293252843f688090d1e207428087f5067a528e33b830d861a1f52a50c0af015a012402383050cb60c2c169835ea93f0cf433b949d86ce526e3a687d6a9330c5c3f5549582d2066245ac8c303ae22d2481c93b0ff6075c481548992ea075c4855483824a412c82d85b520a551de02580490c26173aa33d467075524263ff896503ae2422a3ac04b008e011483e8ed50282453aa39c8130ff60eec40154718092011c165830aa8cf012c02494658b2e173235ac6b50eb60fa41e0800700a151862f585ed0b8d517e148902ea8bb0a443da545b8d3e5212394c72906d15166169832ea8af06fc0995455853e5212a28c0d100b551169ad83d2a88712641e94f3f80da01ac2fc85dd1e7e23dc47994418b3e17da376c0b5014a07b2360c61b0b3e171a35fc377088503ae075818302b114be297835c82af0c7413c86c102ae000c00886be8d831bb49e2944f0d82095c0028078a87714840ae46bf851e1afa096c1ab01da04b2a13c3850ca9509604f809d28430ddc016541f87520eb42748420a83703ec09c5417892a179c1c28444a80f1e3c3c0540582660c3a9f0c04727c11dee3bd81888ea7107c3a98422a807143c9d053fb837649229fcd3a90ce54fc64f293f0a7ef10e423753f58b2e16b2909d2130b594fce238858d09d54fc62a28522a7d3021c145509b872e) (ReplayFast.packedGroup 6 0x392e4c5804507d20f9c72a49c780be019471684651c99262e02580451316271c8138ffd1c95271e78585cf07b6265e274866b0a31264619e86749317173c2c683db0b9e053c29f80b1013e134c26684610a2a138c29a898b12ea26442a68691138d262e2e783db029e14fc058809f099a118428a84d309c614d41d289970a8a1504348898a9e170f6c2e780b1013e01240228f0b0b1a3f3682e84d29e1701147858fcd29323b5a7e6cf0b07d21c3a785c04500963b549ac92748fb715cc40445cf8b9e011c785903d07de0fb485e814f29623c2ca2f8fcd207a0fbc1f691db24a21f6c2c981412315476e02491daa07b3c2c0258049207a470c20191c6a07b3c2c0258047207a428e8518403214d40f6a588f0b009640f491dd23b080648f281ec14f29623c2ca2f8fcd009640f40a281410b2645ca81ec2911e16031c0a781b32962517c7e693b328d60ba481e946f89ee200a81ec04b255a40a605780ad0d260d823edc483007606cc27d87db018e0a443af92430d5e000c0274fcda8de0f6c058809f099a113402480470076006c81483ef297640f492891db217a118423380c7052206cc98794bf1f9940a6a3783db0162027c266844d00960124023803b003640a491d90a3238640ac06381b30522118423392eb1f7252fe9a9802f0d7601ec0be9354a8df0f6c35b545fa8de3c2ea58814f07b652fc35b83db0162027c266804b0092011c022803b1d9a3c047368eb1090606cc78d83e10b6a3bd423084671e1638f43d580c128bd52fe0258045297e3c042c98697298152fe0a794c30b2652faa61c04b008e011473384f70d2e261aa59c3eb07ee3bbaa58c3db0162027c0258047008a090ca59946f1daa398476c864509a6164ca5854b3809652cca6183ed07d24a1aa61d27707fe49d2a5ac04b008a3734a5a54c1829e011c02294bf1cda13ec4c354bf808e01141f58e9f1df639c2815d02b25a6100c96b502b87f240aaa5dc3e307de0fb497245cf809601142e787a1297e52ec77f54bf87d60fb478b45cfa97e173ca5d54bf809601149b38f1aa97307cc3da4dcd87da173e1f783e92629053e0a785cf297237323acc2970eb152e602594b92976161c97d8403260152ee0258f22a9730fa41f783ed263a161c98a54b7836251aa6e6c5cf009601146e693671e0a012c02294b5a6ce3c6c025804526ce0f9478b54b38096011476a8ed907ca3b5aa58cefb1d1d37360a785cf0b0e3732a50cf0507be3be28c1cf0120833bd41f08f1a9b9b012c0228f191e060fac78f45cf829e16342e7814f008a37348208f1f0b06053a860c16928b1410602283e70b063c526e6c5cf029e012c02285831e05173e0a785cf0096011c82083f507f60f8c860850d23064bd485085851b9a45c28c1c04b230543061f183fb07ea0e2402590c12307160498050c18096006c8c190c0a9330fbc9455359880249ea820c14f0b9e160c820531f88024b5a820c04b0036410496a927909d2460e1728116a0830fa41f7858d263140fe8c183e922e93c7676e83e11da5053e0a78f1ca0570fec97e4f239e460ffc20092fc9e474bcc20192f68b9f012c02285cf1c963c8c8138ffd880240b2791c5cf029e01140258e4b205640b420190290b023c762ec89c28b9f053c1ed80b1013e01242e783e907de0fb481e9039200e40fc2c084d3293226d42db86e38c7e41022e7c0451ca60f6c2e785d90d6e146c72845cf808a011c72086e31c8a3bec2e78e509df7050c484c4f910051b8e2c285891ca20f9472745cf8b021a7c727414f87b602c404f80450ada1b6c2e785d9029e393c72984d3008a0124723804b1c963954a4c857d8b6a27a20a7c57d0ada17642e783db009601140a7851b1e0115f62b69358829f17647fe85cf0db617640a78909126e15f437149378bf2012c02485b10b96247640981d7123915f62db857c92130f6c2ec80b1013e011449b84d312123c4a49bc3db0bb2146c49b4e1b87c23bca70ccf2307c23bea49bc0451e2618fc78e46e38092011475a457d8bf2176402580490b9627a20a7c57d0f2a1b8c0a78818921324dc77983e11e2d1c0603087008e2b408435745cf8b9e1b6c1ed85d90e2a4c7c70c8e1b1ffa242270dc3db0162027c1f69315263a52642694e19a63e0f6c2ec89371c360f8c70c4e1b8096386a98fc3db0bb2100c1f7851b121302c4056809f00964bec979890909a51c562e783db015a027c0258715263e100c1fd94a1296207b48b954b18bb2012c49b94a5a91245a2a50c3fb07b617640258047294224dc6e69096a943100c2ec804b008e3734851531f8096011c85385d9291245dc6e6c14110311c561ed85d907c60fbc1f687150a364b9238ac3ed07de173c1ed85d9015a027c49b871503da462a38ac3ed0bb20f6c2e7893707de02c404f86db262a13342338fcd017a1184987847d00ca01248ed931d008e0f8ca5080ad007605044f483bb0b6e373498f87152589528685e89372139173e36d83db0bb202c404f80490b9e0fbc81c9007207e134ca4c863f208216dc4f45499816202b448445cf8db60f6c2ec80b1013e012c813902d099a100c1fd90290b9e4092484c9090ad1173e1ed89d7074a14722e5c5cf0c92172aa44c0ad28ef027c0f6546f809647a29acc5d91ff947a68f4840307da49ea83dd07b028245328f4d27707de))) (q (ReplayFast.packedGroup 6 0x10041a4818500963ef401c814f283a069400d80ad02e610040a380c50096129423c8551094611d49774479894a027c04580ad003605d40d283f5028e031402584650a6248cc96a87a50ae611e4a3582e909464a6c81487dc8aa3018c0329207065251ac95444a58096006c148829d052e48a499e91e2894706940a380c5006200ec9e3434982fe012c8854221834a04120f9c2bb1069033606681a5008e012c0d490a50072053c2c380470096051c062803107b602c404f84cd089a429c1fd9097009e119c3588f410d7a1f7a066c039029e0f6c058809f019a1334269834903e611340a380c50062012c01d86450c7e08841fd804f0d5e1ac435e87df1f163efc7d8829108c240847da4221828e00c47de923d0fbe50e4a1b41f38162027c1ed84d3099a119c2318147018a00c4025803b0c8a18fc0f9829f04420fec9678715009d088614f8147018a012c01d92ef247a408411043498162027c1ed84cd0072012c0a7804906923db423391bd07f6471a1a4c0470096012483180e90162027c266844d028e0314018834883e74b641fd9304819b00e40a78147018a00c406686e90df903362b68039029e051c06281db029e00e40668185028e011c0258f410b0e3eec2c6946f1f7103360be8147013e022c23381030b1a13cc3ff4039809601140a785530d3e3c043ed8e950072386c2b680450096011c73381a501d204ec09493d50dfa1b843ba80ad003603340ed817d02fe3a040ba851f0b063c0c23c85508073011402580471cce053c2a987db1d2a0694074813b02524f5437e86df0e4e1b641ed80391dfe033415d81db02fa06140f98e38857715cc36d41f3819a011402580471cce0694074813b02521b7c393935d00923aac04f803b0d4e09dc0f98ebd05760a1425784a51d8e1f7414886ca83e70334022804b008e399c0d280e9027604a49ea86fd0db24f440248eab015a006c031829703e6490ca1784a30636076c0b9817f1d0100e6022804b1d2a02c404f84cd09a618b43688813006a00e471c84671ddd204e22686bd008a012c0238e6701d20124755803b0fbe38e42338eef08c60aec77e8ebd06e2247215dc09f0d4e09dc024804b008a3aac1428ec70522032c15d47df830a1f7a368c44d0da21af4022804b008e399c74a813b01d205f44098e3908ce4ad4777491d80c607cc00b4813806a1f7e05f807a8fb75224022804b0d3e1644780469f808a012c0238e67027e200a2a9c04500961a7c77f85530f423c022a9c0450096154c0a780471cce1f6c09d85911d291f6e2a987db0a1a20623edc3db0d6f1a5c28c469f8aa6011402580471cce053c34f8e9502761adc40c850d0ffd1ade022804b008e399c78084f70b0e3c0a34fc0450096011c73385890b1e3c0c27b8f008b9f247c2784553829e011402580471cce0f6c056809f0d6e3c0428d85d90aa63bfc2e781ed1d29173e09d87da8aa7012c02286b71e02146c2ec853f0a2a011c73381030162027c26694891d2a04ec4048541100a135c29a846109e1053e1ed80b1013e053c2a9869f0b9e265c26987df008a012ca448e951e0a0124755863f1e0e16cc02580490b9624744da47df87b602c404f84d300960124023804509061f7c7548e651df252240d984fb0b6a3a4c4098ec50c86172c70c89371369204e2da8291019640bc1e3800f002a51723efc3db090602c404f84d30092011c022836f07c239c427d948903663a7c75a863f0096012402285cb1c3200ec14f85b7136a204c3ef83c727da075436449978aa61a7c02580451c5a265c7774e2d938e3be41ee8f16932f3bfc1f98f048b9f1a7c2a9804b008a173c78e8ed48b9f1a7c2a985cf009601144cb8eef1e0a012c02283f31c37163477f4997829e173c2a9869f0b1a386c27d89969c37011c0228e6507ba39aa4e3c3e71c35265e2e7866b130d1dce73283e11ce11a7e2e7869f0b1a0f6c2a985cf00964764335851a8d3f1dcc1fd83f50d3e012c97b41058282041402747738d3e154c025877313174c7c96847738096154c34f92670b9e011c84b877313160504a52498b8cd620623b9c04b0aa61a7c93385cf204a011c84b801b0b1e45a40a088190a1a52b234fc3ef07d20f8c2a992e30b9e262c2c7877307de0f8c2a9869f028245b24c5c77307de0f8c2a980471316050484e498ba91245b23b9c14f0aa60f8c1f7869f0dc713ec401469f808e42722a9c5cf029e0f6c058809f008e007c4c58553074e13a434f83e907de3f8c81c84fb099a163c401814120051a7e02283db003e0e9c27480b1013e1a7c727858d0999154e78585cf07b6265c0a7898b0b9e392c37187730aa60fbc2c690388aa713ec0d9856d089a120c05880af0092011401d8e4f1c8e271c72a846108ce130c2c785b51c9a38b472287ab06e602fc3ab875b27da1d8438d86c90856154c14f85db0cde189c72b4773808a011c3b946e3808a262c0a780470dc613ec3b9ce4107de3f8a371ce4b029e262c1ed8e4307de390c22684830162027c02480472072401c7f1846108ce134c0d990331e6a0dcc3b9935f0dc51dce05e80650092401c057803b003a1d5c9f687610d7a1b242158773052e176c13b826f2015390e022844d090602b402480470076006c7278e411c8e11842338e4d06e639542da87ab0eae1d84214851f0a42390c0ba9489033d) (q (ReplayFast.packedGroup 6 0x169421b85ee829f07141b0412783ea08da091c621016e188a066c06101da06ac9db403b8a0a34e201cc5b728a9005e0238039002e00ec06683ed07de42f2066c047008a39b41f58e708077011c0228017007200ec0668e5b0946049a066c3ef008e0334251905a8077048c02380170072053c08183db039a07cc1f483ef0076067c85c80470162027c025804909a618fc7a3906b218a172c0c285b7107900ee1ed83e307de011c066803b213907ce0a78017008e011417b8e2f030a0734091803902060f6c058809f033e07cc73584d3008a011c0248e5d009618fc73885cb0b6a20f217bc045002e011c01c8127008a011c1ed803b0ee5048e2c68047008a005c0918127a38a39aa091c039002e033602383e907de42e200bc03905ee0f8c1f483ef002e4b8c06684a3029e0bdc09e8039019a0f6c1a4814f05ee04f401c83ef07c600c400b80cd01d20f6c2b6858122da0314093812285ef005c066814f00720bdc09d80451c5a127c25184b307c23a4a17bc0cd00720f6c17b8349876e146a17bc017019a00e40228e2d1006160427d8ef707c23c7a00bc2f7019a005c01c814f009201141a483b3027a12cc335854b0aa215f4746455180920114251857d1d5d152e09e83db009601242e580b1013e01142a594891d3218fc269454b8b1a164474c44b3808a3c5c2518e9e8767033401c8819076614341db43b3802e033440c866907b600e400f83b2869303341ed83490ada146c1a4856d029e04ec01c83b78dc617621a4c14f0276033400b803907b6007c40483490cd214341d9d46728e50d260a7813b10310bde01c804507d20f9c6e542bb8c1a172a091c1a501d2048c9ea86fd03b606147d94127818a00ec259812384424b9a082c1a5018a00c408240cd807252d401c8123029e033409e86e30b0e00e41f783ed2639048e0a780cd027a00e437180cd029e04f42ec8818819b053c0668039027e2422066c0cd008a053c08181231d360124758801700720f6c09382e905d63b9c15d8f1b07c23bd401d8e3d030a067c3f142bb808a3a6c78982bb20522022093c7ed062a2062091c039296a011401c80ad013e033409181eb07b602c426681271c7a05f422684d3093e073417b8f190d2215a217bc14f006a03a401c84fb044225d448586d90d7a01ec060836b0afe08763cb874a824f01141ed803b2081048e02285890dc63c62066c039029e011409d8e9b296a164ca444017829e011400b80cd024604f409f8ed88247033401c8047008a39841f69082819b053c08180170246011401c8047019a39841f484a3225103360228017029e04f408181230946049a00bc045002e0334093c70f1dad0336022804907b602c404f8fcd019a005c01c80450b1e162476c8edb09ea200a066c045008e005c73080391d1e3bec4018ed909f6160476d403b8162027c23384cd0d32133a00bc03907b602c404f804b07d20fbc00b80bd018a47648f4928b1f424564233858f0999005e0a78031009e00e41f783e9029e00c41ed80b1015e027c0258049008e00ec00e86af0d621d3c35e91d923d246b4843928b002e163c07484cd089a118423392851f4211f41b9842b00fa24742ed827704de47ca02bd297250617748f840178d5e4f24358814f006200e41f6810307b60124023803b0fb2033402b9155210646a43688127034a03a4940847d06e6005a066c14f008e1f6435793c90d6200e41f48031009200ec8a99081234e049c0d280e902520ecc1db8017819a005a02bc14f008e0f6c35886bd00720fa401880b1013e1634266844d08ce0bdc10e853f00ae206217bd04f0fbe3cea10ec14f0fb21abc9e4803901d208748ab8221836613ec094421d829e03a435793c90d6200c401c804900761e9c09381a5076613ec1db80172356033610e875e8073033401c804b05ee088491d82210aa203340a780390a96012c1ed80b1013e0d2434e8f228a97152c09e80c702060f6c05880ad013e012c024803b1e461a7c36886db0806471c9778291286e1abc35886bd0d0a154c98046db827a031c05880ad013e012c024803b23864bac14894370d5e1ac435e86850aa64bea368c01f08c24ce490883a68d3f3ef42018fb88aa706cc9a9454b8096011c8514221829e00e406684a305ee02bc056809f0096012401d8221027a03a43ec8553291207942c2817d0d3e10048e0923925ea0a44063943703661abc9d993c9291e1d7c17481290a960d640ac880502d2442234fc13d0096012401d91c725ee48f49808291019250dc0d9872c8aa7088402580490aa6471c97b923d25620a4406494b68aa7012c0248401238248e49558291018e52da110c04b008e08822a8c0cd0072012c81584a308f1129615b836a8947163ca44447993160fd41fd92f685ef012c1ed82f71e4602c404f85930c8a134a1a4cf2308ce40aa17bc59129110336066804b1be508868508401214d033606682bb007210041a4814f018a00c411082f6857715b415d42f78096011c85340cd8692033401c814f008e012c85080e9028e031401882f68693033401c814f028e031404f804b008e05f40c2817f069242847db9109034a1a9c13b941d003602b40b9831b008e012c8508049238248e4252943728d61abc955940b267a490490443498072012c0238401214e00e4200804b0092471c0a7817d0072) (ReplayFast.packedGroup 6 0x14da894c2d3246943161be84910889128625087d6a173307419e8d36a14f0cb481fc1c102e924ee00b893a9f9b0b141454f1d88c6191414540ff870603fc9ad844a9df7198c32a4e478912134a2e8c6590ba12a76052844a8d1b074c0e78a9c850b08543468285206e09840438b010c42259c244844b070a01b499793f31c8e2f3ca01866509a61954070832b0335391e34a84bf0a352c06036932f09d613b41bb8897821a00b2310c06d06ee13a4016816503390a16346828504c201b481b932f074a1884014844b09120a1c238428596022f3c130806d0d1a40dc9978285112e10943478fcd17792c0634b8bce912f2f6c7238b01112e0984036868d206e4cbc12f936b0d1e19947ee862100520b6c225832f0caa02d49c0903f06c1391e44b826100da1a3481b932f09d60ddc225802d016a2f3c16d832f04be1a3c1b08e438cb60c543364b0184c201b43469037265e1a645804ac788961224238462180da2b1c01642858d1a1a5414284eb08c20ddc22584950c41367e7218adc96031a3434a869116021a54142c2850a352c060f48b009b1b02d41b04285873e12fc2388285218a00a422584950c8d2c069d08e471601285e0e98a1696032c0465e8d8d1b8a367c0e985452311391e67b8d9f0a0635ca44bc2610d1a40dc036932f1c8e225a716c06d09d613b41bb948a912f225c5e74d598a8e356270cc175016a112a563c3772171225e346936b084a1a3c34a94030d2e225c22580a50912373470c805b074a2ef47e68ac6912f0ddc70c468d80da135c21a8537112e44a43464b5d80b60922346cf1d09ae14dc44b868d086a2d747164e47874a3862716c06d03ee3bec07884f1074a2f3a5aec4d70a6e1a5c70c846516b938662788df381e2044a5aec4d70a6e429c21989c71c32054421a824b084a134c23883a5177a38b41e886591be617943d78e4716b938b64e38e1d09ae14dc03693af1c5a3bec07884ed22bb40542e550a7873e431407884f09e3b135c29b88970866386478e90a7004e05b4078827528da13c415684610c8d429e26b8537112e01b421a90a6a26b1a545e7468d89ae14dc44b843500da1a34894c167214f07dc77d4cf38afa2dfa346c4d70a6e225c219843500da3864679868f0d263734894802701e209d427882ad073e429c34651298d261a3c0368efb218a4ebc853c3d10cbe19745af8ac916e22dfc5e28bd717562d4c0e983bb0672457244bc43500da05a40b890a709ae225a884c017128943161cf90b8912f225c1d290b9822613c2853c17104c200b2851d38906494286013802904ea427605b844aa04b02cc05a9024a12f0aac835c1c106bd087610e836aa0bb1cbc89a5041898202e281bc01f206d3ee65ef8fb917893f367e68bcca07f08cc2e5503d8052045a81dc161033540de058844aa0670e14225503183da066a815c495055a4092814c5e5280e14a2813c44b1ffb0e147fe502584ea00ac225502187424fd2805c309037e03dc0ba500781c2134a7fec3770b593f7624a86269f9b2ec49f88bd09f732ee49f88be29a9b2e646a68b9e9f6f165c7d84fb58bfe19ca6a6cb9117364fc45c94d459a8a35327d9c28304913ec632c85c69a8b17fc6a24f8ba43e44e42b9922299df17f43048cee9e8f17f43048d9a9a8f17f43048d469a4715142a38d229ac74d4432a4621858a191a2bec57d0c412dbe2a68d62958f2ed45638b6f17822f745bd854503a640fc74e4f418a8a46da79dc7cb10253cd69988ed89e474e1c3c84f1d803a02bc13a4f11816607b26a5c5fb1a9531ce19d8c729e170cec63e44fd8eee13f234ec69d19e93bee13a8ec7815e00b2762c4bd08e1399e2f185fd1caf1e3c3e986749c9f1a545ce4e4d8bfe19d2725c1b70171391e39c832490ff005c43f4e4383a2297271cc3050cc524d600b8934830f074c0c34e33938e172a716d3af04ea16a4057865501fa00b270ec1fd055209d270dc40b0b95386605180a104ea009c0b94cbf83a632fa6f9cbdd17b22dec5e98ba7095e4e3a6e6c1b703d5372ea14867499e70aac99e81c1003602e2676cfff206e15cc81d49c7855a189a0abc29302ad06a60d48f108e8306b43a0470581de1c1235ac0c90d6926862469378932f06cc7ee47bd89321ef24c5c651065d1b4624f86d0926f0fbc4e3491da97640aa484c1af2875077606181dc84af0a6412b47b388fa1eca3d5c0430f550d260e18348916b06e4099483d81ee515a41ac0c71c650976158825c90270cf433b4805859a0cb2297c1c30a5d1ffe0e18e1c8df717a437d46a385521a8a3ecc7d901191f8e223844509ae0ddc27847df8b6e1b7a3eec1690a711f6e0b485370ca60cca3ecc0a3014a09bc01584448f43126c15680b88f2f125c80a4775895a15da3b9d0652062411a396c06513064c9c4d0472782d2154a38ac2d3060d1c3e32885cc8dfb031c36f46e98ca60c2a363c14700621b1a371c2cd065d1b8624a82ad0bd6189236fc8b528b51b6e15f821a8db319841ea46d78ba636aa368c3e908f11a7e34e8cf30bf633e234ec5ff0bfa33b2342c5970b8d15f62be93668c470ccc141936e8c4315f478b87a11e3515f66e68f228a5f03fc297455389ae14da2a8c1c304f9152e32a838b0967168c01644a386660d8a1dbc1fd0dad0ece07f853306b90d2624985310acd0bde07b940c83e7))))) (q (q (q (ReplayFast.packedGroup 6 0x2f145da8e1909fa532428d9385261a223444f842711012ed61a883a3074a2f145da815126dd2ed627e8e19171a2dfc2548bb517422e9c2138526976b15245dc44fd96fe140c5d5435189fa1a3c1a8455d97522e2c5db8bd916fa109c25494988a9350d42a0905c86a3085c27e8bb509ae3f4c39381690aba157c27584f10a764cf4086851b1d8e1114862802b003e166c84e864d063240c41a8868b0172171c09380590492152420e4bb59e3a13f43488cf5176a2f1267acbc51756141451d4bb597b62ee45ef8b8d28de2eaa293c5771e46149a27ed4b709f92e26249856896f3174c5eb45cf8b9a171c118862689fb3ee42e784fd022213c49ef84d909b64cdc04f9489299d13f6a2e84fc92a7254c514850516ed254e2848503145d13f67dc84fd0f2b143c4a944fd976a3ee434a85cf170e38642b084cb17aa13f45bc84af1c4513f670c8b8916f62e9c67a92e10aee0f8427e879497ab38645ea93090cb24daca13530997162edc5ec8b7d084e4c225dacfb90d2a173c5c38e190ac22ed4287931c976b3ee434a85cf170e38642b084cb26ea2ed498c84af16f1386670c8bbb0a822eb25eacba917162edc5ec8be117aa1504a394bb597122ed45d38cf50a824c629bacba917162edc5f08b7d0a9a12a498c4e198a8e15145d04b7996e62ddca378b788b9f1a5470c85cf26ea11bca6880832806134c05894670b592e1e5d78ba3170e2f045e38bc313cb109c4f24fb98b9e0444a2f8f1d1f715366057826ea9af134420e54d5a9760cbca69c1bb03313ee65ed8bb9171a109c7dc54d18ca613649b78193158d517e2b093f528be16b432786510b3a166c278936f089204340888069005a4d6c057888d1156220444f8893113218ac988c5450c12109c98854cf811a067aa2fd45f030e0b34108811126de03fc27854cd865e0cc40359384a99701a40358330a993027405381ed27ad531e9c2802d298b059484e54c3a7be067c0cc808d02ca027c0165165a9864afc2ba9164a98715c42b79160a98315cc92554bfa2c64af42b992c2a70b0b6416d802ca0634e1419880a30fb240c2a33c59b28ce019c56354bb8332067406981eca8df12b42139498958f2b1c23753ad81ae134a9d3c2a104dd3b1e0b484350cfe1a1c9d38ec72709076e1c3802c820f041c9d681da9e3b247c2788f1d28de11baa5bc4d71fa61c9c0b4853b092651542b454b5874a52c61bb8444a95b0b642ce8654a94b109c9f854998a8241749934cf5895a12a467a49ef8c1227bc33a530989524c22a45c6610466165c2e45473884e4b62a37c193247151aea4e8674a8cf193c2ce859b112f225c278545f88de48e40c985cea47348e42d6545d8a02254aa2dc5cd0b92515e24c83d0a8ab02cc0e49384a877264419e949ca84f165ca135439866e50124f2c54d13ca148aa1bc23d0b95509e7db85cd092a0ac431354058cb60b4c196832f076e05840b29404a83b0e949fa540da64a077c3a48366a67b0b4c1a7832ea60b0b4c1a7832ca07f193c2e450278efe1ddc9bd4fcd86ee112270cc3a51c323c762d683a509e240dc328859d070a427422580f1016a122498281749c330e9448f4dcd83a615e20c3c695030e2f6a6acc48923792c0628d84ea8de70e942d646218c56191a0c3c695030d0a162a28d58831b0cf4a0c41878d321a440c3818d08920ddc2128bb9178a2f8c2a292d917ae4fd45e7418d8d22061c5dc8bc51c9e40dc9b5842517c6151458082851e3a063404393e912ce190431081f525b2172c5eb418d9e3a2ee45f1854516e22b2470c8fcd03a613ac27884710a02040c03785790de60632580cbc5030e2ee45f185451c9e109496c8bd71b9a2c0426c844b09724cf45e74b0196022f3a6e6ce4f1b9a2f3a580d027207e0b6458054078cc2168c32a4b01874a2c04278847103260cca9eac54d0a8a359a9d9c3b706594c16036802d06ee11c40c984f0a13b0ccc19782ab04dd40fe81b8ffd160240fc22582d3260940fe7fe8b0108960ccc0b2935a9c33194c26d8e19207e0cca580cffd213a41ba310c6211601386632984d909b6386419a53a987fa0fdc1f592d09f9b11947e651db8ca20cb28dbc471282210726e6c3a5204e3ff4238844b014a1a9a3f1c4d709d6177e1bb83a8830f393c26b853702a2469c3938425179e061c34c8b7115922f142ef91b70d221f8c5eb8be323b61bd22efcac916e22f140e98b8d1ffa2c3c2228077014a022c6e68dce830f2f3c72784d70a6e05443938425074a13c49fa810316e22b245eb8699178a061c37a878f0bbe4de63488be2a36f083c8db47e3830e040c27887e306ee083c9ad5367844e172a9afc66104660c3a72bc6091cae177a9acc2d30cb619529a9c64d0b99409e2449026a67b4dac2cb91d90b5a12541cd844aa6630d84196531f85a60cd2982c06d016e02d4218802d06c20b6c19652d98bbe4ea496c52eb848a191a96cc6090ce54b562a68d60a59f15046b752b596362cd40928a26a55309bc19652838c9a19442e352438a8e19ca920d49d132148f60b485372477194c9b752398ca24dba91ac2d32467198418552098d2a2f12903c597238b19848e251e98d2a2f6a8f1c383284d476e3c785dea3b3172c11c86468bbf18242ef51c78c9614da8e2c2330b9946f67fe8444a36f165c2d6837726b611128d3c4df02e2) (ReplayFast.packedGroup 6 0x19ca983d32f005a04342764bef93220cec5f8854517dd4ba6043846c9b970cec6e5832297db0cec19e8bec9a5f497c910836522a9295619c8a54952b34942a68d2e951b2a3454a854d151d2a6e54d92418a822a4a62bcc5706822ff25fbc33d06762fda91ec1630a7548e619d831f285219e268fccfd0952347a63acc7518f142e632d90b881e703cc07a8654a1730b5c183505d83760d7a63acd0518e941060f68196a06f0cec726502789be14da5c5cb8b09522df2806c49708413d1e236900d08624d5a6c9c9e11b2538966958a8b0a0e335a6c9c39f097a4e8427984d908e211a40ca93570b2936168ac922506ca498a6c1c1690a75357613782ad0542191a6abc0a301420d826a7c37507a9353626384209a73109c6854d35854a0d82699c16120b934c634c83509a4f0cf425089909a0f1a5c1a84d058a9a4ba43394d03814a15aa64bc35302c20cba59dc69306a119ee19e8b8486a30d4433d8b3b179d2e0e2a292e910252cee33d8351059a2cec0888b8313ae276464b49eb93d60d9a680c63527453366046819a99ab193c26c945a896716842594cd3873e5242666c5a328b9332e0b4832e998b4cbc3bcc39909e113fe09288130ef213fa651c1d7193b04948274c9784121c0c99784f109da30f61ca851a9863198411985a107961732604c361179b0acc15785ca976b1c643a34b3b8cf60d446a147bf8e9e1aea3bbc2c70992191a22bd07508ad19ee3bb8351194e1a546ca87bf1af62ed4618877706a2364ca3d8d990bfa2cec15b8d61280a153419b949d0cf52a5e1898a96976b1ddc1a88ca716761a546ca82b71b261a3c6cc8b87867a17f4920471585a64ecc38a4b858a9a4ba433b4b83804e53125bac54d0a561df44094b439e8e51cc6d14b378a0a4df49934a9782220b9a541c3170cd91dde54181510d2a1a3c3df835116860a143bb8cb31b0a35aca1a87830faa204c33b9439187d1dde1a887bf0d1e2a0c0a8869516860a143bb8a970a4a1e0c3ea88130ce619dc2fe8337280a30f254bc285166e2a5c6c182b703ae17f4a3b86728eef0a1464e877719452d0e65b8db7168635bc6c494350f0a1d3425281d7155d2c36a5385788eff15142a38d5c8eef50d43bf87830eee1f54a0c8673066e17f4a028c0926f62982541c3510d1e1efc9b782d30d2a0b345414a8d8a8a151c5464b098bfa0adc92a4a8396d62c345e88bcd169e386415b949e8f7f1a3c3df865315051efe0b491250a7641745c4463d8f7e18f2541c16926dd2a06088819e94d7124c2b144b5896a41024f7c541204e50d24bfc74307b1220608b81988f6f2a04665850514d50d463db888106a21a3c0b4923d20ba4c1c4c08653126b2e2429d489f895a2e123dbc35102d20b349b74791816a13321a8c351042e1a3c440457fa6c6038c05b82c88a9303ec1a2452781c207b427ec0b509a10d4627e8351042e2e4a27ec4fd0a920e842bf88810d3612fc23490370a4d15fe91c85ad00d205940b0859b261a15fc70c85d88a9313f41a88549110225ac293454986a2085c34a85488a4f0b3444f930d28be149c2d6463b8926111a293c165287913f627e888106a2149c49a82cd26de059444f930d0b5a0e6c99b452789fa0d4469c835109fa2204166936f02a2355c69a8d4f19ae34142a28427095200ec293454997062e445cc84271a9913f61a885490d2a3ee427e839b0f222e4c2a486951f7213f41cd879106a22c245cc8b7517362e7c5c88b63095e17f415b85450f6e18ea3c8cbb5059a201419981c102ca15fe1088791266d15262a483511a060d442a48d071a0233142a28a810ac21454712454986a2158428a85491a4a34ec6978a85199e15342838e248a930d44a5682cd26de05442bf89ef09522a045418549084e349a3c8c97f0f212a0e54085270a92348c6964a818a06142454049ef99a6336421393f10d2a33523c8c2cd113e00b45c380af06c220122bfc351295a0b342268c971a66333469b8a8303ae12a4284857f0f261e443cd87a90f961d344f78d31291242e41b454b58d2a2f0aa56cb911732109c34a8d4ca613009c08b530782d222041a8930905a64c1c9ac5499a13616b29bac5fd132113f627e9374a913165c9ac8351236526061998981065d4c1e26f9306a8f70d3ca025477a8f61f5aa39c5fb1b3934262a68d0891370a8419647b791361edaa37c0a50ad1519e2498444a8bf4dbc91c82d905b6426aa2ec22d0b9951560fb93a6a84f075c1b553cd83320674069808ca40b165c90253758b5a4c362ce859b298d4c26328859d21394c1e08b94d4a0bb029ca2a5031886611a27dcc06700da027405593cc9e3b112c2364ec780d20064a664cf5a62a462c2b9931c97ab4e14196403b951600ec6954bb583ee2e1ea6c94c696e70f442e5489f80d2008c84e488186a22e7227ec09f09f91576099830489fb02c481b84d308d10d461a883a5073a13f4166811127be08449b794c3298e0584a3b44fd89fa1a3c1a883a5074613f434a84cb113e0e742b08b8717aa386444685d912a64c4c27184e927be531ca568669251113f61a883a3073a13f408893df04224424a6344fd86a20e941d1889f11021a44265839d08922f1428d84fd0aba22349838bdb171a109c5dc489f89ae1c9c0b4853b092652d2446c4ad095e2dca440c351073a0e9422483a30ac2)) (q (ReplayFast.packedGroup 6 0x41fa4e1c13d028e4162455c6a928312226455888912c926d60a0918891131c242a3888892eb526ca7349658bb2229249dd0851fc23b6a439c04710f2328c43948d78bd6111240ec3e325c5200e40e85471005230e0258049008e425483085b721152306460854711ad224e09e813b1d3d2026328864906151c264e1804b0092011c2ec8709127625d4404906309ea419c28789649013240c40488c28e131c2448188c28e131c24404c975024a2022384c893062e084c0248045049202bc04f804b008e421c83e85b5136a1c24a9346b589f61ad2a9ec6612a621944187552f84ca2012a93c04b0092172aa8dd07f04ca476aa89c3a327e91f0629f87c0a79f021c237502b8bd640aa7c6c0ef1169047e01f811e8f4f00fc9e746b582821ad41f4935d0f4e004c0018f8caa134dcc08a54fd8b5a082c84d547ba77a0552a16d0191db204f484154058a8a19da9b1c0a3014a189a8dec0b3016a189a02bc21700ae082c5ce83a50c4216b432784f1021a460c43f802ca307019c036846ea08301a4036853a9fbf24748c14ec7a63a4bec1f78f189c030c2411d830e97df0bd432a4b7380d2019c04e80a72081153e034806b014e02a42a78ec680af085402b473d8cc208cca2d46df81a20232310c59b073a16b230ad361033d055e060815680af1a643108b9d27ea0e741058057299221fc9834057973a18849fa839d2a5e544c02b820b09c61b7c30a91bd0e7a5014a6c473daa5e1884a8986df0bf24fd45ce84e909c60e7410594c9279a0544a8d80fd240a2f8c5878bef16e11b7e31093f5173a13a402b86470f2248dc9fe819e8c431a641058b9d2992229499786210b5a13c43288649021a3802310cb9d299222941ce930700ae2e74a9794c90dbe13a43104675867619d2310d509033e1884051953e8dbf16642d6839d04163f7c43f9307005a13a4a3d40578dbe090c11c820b27ea2e741ce85972a5e54f4a7e86990c82549c2e48b7326ce125c330935b216604349e680f706b61cf45fb805724c11b7ea9782c10dbe4d8c34c942ca6c716b411c824326c550b65ce839d299250b408688a5041600b2aa0c239060954de3288649061150b6163953e8dbf1a641058b9d10fe1b7c2d6864f0b3613c408694c900591b7e43f824304720914105952f2a7a53f416082c7173a0e7436f850129924c1a36fc87f011a50b408684e9288a508436f542d90fe0234a9b86ed03da029ca16553f811a4f340cf81b703d954f616082c7173a54bc2cc85ad073a02341058fdf29ca10fc43f8fd3260e508405c84e9204e059c0de8196aa13023491b9508aa6f065c6f59536aa77029c2b455398b821952a9bd4a9147528fe19d8a3eaa6b07241af46dfa52249dc8f78f9d1db24a048d4847d07de16d405e82970dbd54ce376819ea85b02e4a16819caa6319842e6552f8d320d442cc85ad04162e741ce94c9114a31d69c28c74985b0374124405780ae30b2a96c4d709b60d72a95d111037607040cd4c7598ea00b2a94c0f503394d8e328864926c5549e322864123b154960518f10aa4706dc1ae5521833e066c07881168c431bb4178862099870b5c1ae4c5198a2330aa8fc1bb032d547601681652999546e1ae80ad005954660dd8980aa2b067c0cd810b2a2909ee128827aa953475474794a91c91395e2138e56aa2f0e9423854f5873a136427854f38c1a17c27efd4e529ea53cc0fb8fdeaa2b01a401655138b321834a7285f12a231a8c9b3550f80d201ac199550da3de488413c8f9caa17495c937867124e55426a2e8646aa0f0d740cd542180da5082a82c5670692540e0e4832e96230cf419d8b10aa031f0c29c54ff8c96516a813c167204d53f61508270a9f715a429c54f985420a9c2f854f7854209b233ac4a10ce91e460508790a98353048a141dd806e07726b9c1f704e5357e16682e69a7307041ae4c799abe34e46b94c2d98f20d046164fdf816e09b2728d4f11ffe39440a08fdea9eb16642f885f50c1e53ce7fe8442a9e353bc736814720ad53be09d813d1d351f0623f87c0a9db0aac13a54a7a94e2c3a6c0c38308851f3618587cd060d2fde9ea8d5f0a8e360202bcbf727aa015c65e54eb8c9e14ea681c0a11a0553a6159862a990f057c0cc81b902011fd627d87f498a3321c19c8c50a9cf0cec1b454e58b3246742fa81f728ed538e21a8468a9c31ceca218646a9bf497c94786712525537626f816729b2536ea33853aa9b314d429b844502ce4d6a993c1630a6d31d60868c4982ca53523d2d0831db248848d487a522a91b1e363915a97df31d45f793270f9e09443988c48a99f4cdca2f94cea9a31984a1e8654a7472fdc9d1473d98a237146908d91084e1cf2a67c10b05cd2f9e19d8be69893505462454c78f1a1782625c33904a2312aa62c27328ee4672a61c30b296f03ec32a54ad814602841af54a796be09445ed5491a60242dc98c548987ce100476a547b82ce4f32a3bc5f50c2209b2a39c10b0059517e16782d1005950f616a943ca8bb028c052862aa80b158426b9404a87b0b5c0165439891a1332a02c5610a76058c2b4849b091a191a9d9d1ab1db6488c84287a522ad4e8e63083411815348e92e857522952a566918a94a6c70c1c9b1830aa6fb059c29d537b867619dca148322a6c707141af53279b9631d2986d28d0ce249725f7c67517de) (q (ReplayFast.packedGroup 6 0x1b4033805d00d601a43ac875d2772265c0949009006a39647178e5f1cde39a4290848306e600443d9842f1ce6176cac440118532148418e87670eca1da4a2793c50d9e24240ad80710022095a039c04301864fba01ac75d121e4ee44cb85af00ce0084035806900e638fc7448ec1063a0a6401a8757277a05540be818326aa394a01ac06d1e1a0dcc23e80691d12019c71f8043014e027401283c7078613e41ed83e11d8e3bdc1d483ab089a1a5c2748e53006a07b43808e9c80e706c432c85af00da0094035848309f601cc75f8299025a0f1c1e2836f07b63bc41d58fd30d2e25ca096c06d00ce38ec241804300ba4fb436480c104863b22039c5af00ce01a43d58757277a04b40398e31063a03b4484412d8f561d6c38d935d09f6120c0d8806b00d239e40768521025a563c1a0855480e716bc3d593ed090606c402180ab01520174034829900e61b2406080c31cf63a1411f85cb0c8604d24cbc5af00da019c02e806b00d238dc7718e7d1d7604a473180731dd104a634b811f815654ea039c1ab01da0dcc23e84fb0a42265c3d593770eae1d6c9de876126ba24240ac84290252094c12a807300ea047a487c0ab004a02a4053801900da019c03580690d2e1a5424385430ad253342e5853904720a2c4878ebb1dda3b0c318958c921f3ae448789011266312c438490f80da01a448789951e1a3a24790831d1e7d243e5f6890e9d7301ac75c475d8cb20c54aca4759815602a4053809d0eb21984ac94759ab32564450385af1dfa2354496833d00da3b8c1b9847d00d63aec46a93b91036398c09283c70eba4eac3ac823b1d4d5666ac88a072b32566e3309594ab3323544969597867a3b42acac2330b9a194418355938466173432893e1061d483e0358069241d564634789d8ab1f01ac0348e791cbe3b04a3cc7ab28f22422ac6c86b13ea094447d555d8cba167caae558b8156029c2b55039863a3b8277ecefd13b1131e01284c71fd21084a79841c9dfb01a4740806b1d7a01b477e80ab0152029c34786970d2a150c2b485391e0e17cc81c85dd13453aae78385b31d55562605580a92b0f1a3cac2c6950c4d560e2878458ab031dc439d846caaff00ac01482dcaafb00a426e943f8a7650fc29a557ba8060e7c26c8ac6aaf355dc1308bd4aaef00b40b894ccaaeb1664014826505b641fc1b68333092a05c4221539180d601b41b64367824a0cf49c88366a8fb12543865057a8fa415aab9ca5908d155c6233808aaadf00941ec556d81aa067a54dc0d701a21082546ca8d15362a9aab5c661061d55a62cf85f0a35b46b484382eb24c50d5e1ab8132aacf03cc01655638c32167cab15565860e0c2c0e294c30265558e32e85c8aac314ec2a88534aabf0984199555d8c32171aa81c02d021a023a8e0c3a509d51f7621c87dca337070ca814005a38247248cd80051ed953ce1d6850b07510a6e0179060851f0a6c14b828f2341061606480c5228100760158023003a2f52083c1850d2e286a074c0e9034a041a18fc341063d474624d9556a197167ca79417fa3a2432c0bf555b81e203d429b44c3898611a2aacc60d1f8147460c2817ea37f49642da91a2a1cf10d41c347b5852216d43da4c5f80c601848734c079976317c1a08c068fbf12143ef4fff817a014a7fdc2ad04e93d1624582bc993f526c7a24c73993e31cc6bb4ff39fe646fc2d891d09fe716d42d992f09e5f3fec7974f339e663fcc0c08ffe9ff73fec0c08fee82ff3d840bf8f50a197060c86555578566189aa55d4ab029a05048415555804e044aa3fc59928fd554e0798112aaa303b40ac547fa9f251faaa7d3af04d9553624985310d7d552e0e0832902ed40e678185211df940b681c83e920593f8e0a08fe2aa93147c0ba554786f60ea2aa2c6270b91550e1d4953f8052044aa93c0e3099d539e20282b880a300bc02854bf814202d426754b1891252c2a31c077144950fe0e18172a85f071c09b540b80c601847a64af380520ea256fc02b00520b741c54a1595e628540eb8adea7b303640dc81eca2cb4594a5f53d1a97606e40cc502f81b207b257dc13715b7028402d4a5989220df41ec47b5a05e0f0c00780150f6928462a38a5903ae074c5084a5994b2074456d4a1d943a32c453381d115cd287650e8afb039e2a9a50ec1d703a6287289ec4390a752ca62ac8536960f2c1c10b8b28a12b0b3432a4fcb8c9e14dc29d838528cd2a5e24984428e9f044490846fd85962a5a354d32f09d512062208534885b118c7e5442b808e533407b802c852b16dc2d9927a84b70a4437e42598d5219da03fc26904be0d4203ec1b700d203849ec400986e611f4021806503561b3ca1f876927a21af4214942f02a601fa002c5dd052a1204228800904f2001c002842b04b2513c3b3400988a209e42ee8295019e1204004807d0d76502c3a7825b02a610b2833c19302e9418601e9462a0031a5c800505980d60aa405c505788fa0dcc1e0420584e209b410285eea09b17ac4e34965a28a44f427d904c91131864a9348798b3217c23f5c7eb130e1a3c44447eda3520bac92f47eb91121a3c3f687ea90e7031c02947ed8fda0ba438480ad013e07b418c88728fdb25943f6887910fe2294442c50f110921e63848505015a027c43c8fe183da075c025804720ae13ec8b947ed8fda240c40c4ca38b3e) (ReplayFast.packedGroup 6 0xd4a748a071fe6182407585b51e0d060e054809d03050956054809d0d2a060e10a82c880eb00249038010801300440048183048a085412a823900e90956054809d05921a4412182ff11aa24b4acb8a0684a73af42da8ea083070274054825300120b2412282550d2a060a12ac0a90012029c1b08243001209140548023046e1a3c4f68ea50b6a3b52129c2150021002600482f9241e02a405383610d1e22a20adc5b51eca3e5a05fc9611e5d01d605480a700d601a4a3282970cba128a004c011272201b4033805d00d601a405f815b0fc223544fc892d29964ee447e8257067239f475d8e371dc63b0c731825304a20954060847d06e606ac07680090d964edc21393c500ea05620c1c92d11aa02a4035802300d227b411b818304ae0ce42da8ea682b7004405f833506b22484347815a86b31a3c17f43358d1e004405f939105fe056c34a833482b702a40089391015618ac011823702b63aaa19ac0a9015618ac4f389f1119a278c2fe833d1dd90bfe9c880ab015256147db425780d601a475e90391d01056e2da815a817f095ca65833506b24e4405580a9014e01b4033806b004601a434b868f0d2a0a2c2b486270a723edc11b80bf11b6280c43889fd06720adc17f40bf867602fc1e2886110ce3d0442e40bf80d656344f380bf13e90f1619d806b056e267491789bd0a8a268a1acc33529964e4405580a9014e01b4033806b00d223dc34b868f0d2a0a2c2b488eb1202189c47d884f0a724ec45844335a996237c45c821510a64e4449280ab015201b4035868f0d2a24cc49485431fd5095e11e825685ff09448f04257842a21b4496939113f2235403582ff13da165c12b85cb0b9a4ee447e85f90cba0ce41288a07131247e483684fb2471060e19888fc825b46842da923e80230044096818313b10bfe49682ff0672532c47e42ff848e46fa17cc0a9014e0d6214bc64d0e1d095e0358069066a262c9a941a380ce01a40cb88c910763f9c47741838d2a1a3c03680690346192c0c1853b2b15060e0d1806d0c9601a429e898f0cb2019c34b818308da460c2098fb88307048c0c141a3815602a4053806d00d601a40d186970a8617cc2b481550a72060c11e8072834702a405383610156006404e806d00ce0094010806b004601a4336831704821a5c02d8073026a15a4a6685f30a720b742d4865509c255ec0c1412d802256444ec86950cb602ac05480a700da01ac03483150d2e19b42a185690be614e40968155030705744a8806d0306280c4e089f52622269a0c1c9df13662744a52899a82bb279c4dc89e313e2267ca52895482ab01b4033846d082e3ee2096c23300e502fe304920280e301541af403580d601a41a7931e8023564400880ab0152029c036806b006a02fc4f689f111e60d7c490833b1dc61a54314807102a902fe01a80111dfa16c405580a9014e27644ef88ef06be246c19d8eed0d2a18a201ac03500ab0b4ca87403580223bf405480a7025a056c2da8055017e278c01a8361299500d605480a706c600d205fc06d00d617ca02ac9f1119a02a401182370156029c036806700ba01ac03485f90c56176c09480550ca211f42518335124223cc19e86751c6e39f475d81a3017e0a5ca5c415b8152008c11b80ab014e01ac0348ea11cee056c31581290ca2128c7538335063a237c459833d1201056e0548023046e01b4756806b01d63adc2d881558be6278a096c0a9004608dc09681551d6e16c44e741558b6a273a096c12d0b6a1a3c4f6412d8042029c0548023046e04b409c8e5c825b02a4011823700da3ab41b9847d00ce38d40348e7700d63a8433780430156029c02e80ed035604b4759868b1d4e0a6418e897d09f23ac40aa85630a3e057437793c50ed21b2c21780c10186176c7518e1f1d5d05562c085851d5e3a3406181810e8104b60348e77035601b4756837308fa009427d85210aaa1e243c393ed0ec20f0421483db07c211341d48ea8825301b403585f4806b4ee40548023046e02ac03585db0c5600d403880eb0b6a23344f8834111e503ae75085dd1d6d01c675d85dd1dd900d60548023046e01b47718e691d5a3fcc17588cc802302a4053806b00d2564400880350c9a198425140358022564405480a700d601a401a807301d6171c328807081d7564401a80ab015201b4035854280e702ac0548e08806b04a4075803500220cdcac88efd025a1a542cf85af00da019c02e806b00d2281c4d589f9131213e427d8f0d1c7e3a24760847d06e6177421381ab1e4225742dd8fe91d66271414b8073294504b60089591014e173409682f9181104b603585cd0022564405480a700d201c2094d591002202a4053806d00d601a429d864b0c9e194c2e680718466128a01ac0112b2216bc77e80ab014e01b4033802500d200d40388e2f1cd203ac28f8fd30ad214ec325864f0b8e04a473283ab075a131c9f291d082530dcc23e83e108a61fec1e140ebab22562a038c0112b2202ac053806d004201a409c856b05fe53aca984035806a029c0108132806b16bc77e806d00ce00940348e591c5e39bc7348521090606bc1b9803508521d8c3b293ed278a0f1c1e180eb09ea0f6c1f08e411cda399427483aa806b39bc0368e6900d2396429080671c5e11447358035139626aa01ac0ab013a113434b869509a10046ac88efd0086)))) (q (q (ReplayFast.packedGroup 6 0x79e2688422835f0c449cc4183905a2494489890711be0576128806d00ce01ac03480771efa3d34213815311ed05561d2918280e7142c8e540718a1613b2004cc9f10250016002800912d900667e9801900ce00940108023022a545408b4009800a01c44228009299101c6002807300e227e2039c005103600244e281d1014e02740be81e700d601a403990c91152483c47e8251042621b2039c15300e623f2038c00512f1010605580a700da01a4a7d4005800a02ac01283d9000a02ac012804107a1015610982c880830014004805500e20574205806d00ce02ac80a846b014e0084099809d03da143c00c8025004601a4a8a8115062e1a3c2b486950a72121c9cc8183042601040aa87e510664f9c41341558152029c1af806700d23ca47968155035d060e4ca896282bb196454140718cb2002401088870a1e19b403894c9022613b48e5864f0b9208fc033806b00460a2c10d415582ba055446f4071815602a4036806b0d1e1a542a140558152029c00c802500d20154a5e94cc80131a5c0044011804a153a004c699001202a405380110d2601c2008c0110012121c496806b00d24c7c47e869313f227fc05580a9140e189c2fe833b1c2d00264bc8008825b4e242944073a41e22a2004c9f913fe02ac0548693140e189c2fe800880230014055956e8013281c46a80a9014e24b41b0833d1c2d0016008800503060b2c18880ab0152029c04e865b00e64f84184400580120044002804d025a060e008821713b104b60548023046e027418b82490426033634a82c8801300449078005015602a4053806d00d216bc066821700121a3c11983610d2e1a5424385690c4e14e41098239025a23dc4fe892510d20f144fa412d825a237c472890111d623ec4278547161104b605480a706c20574096825110c505760ae90cd117105760aa833911b504b6033806b02b903362d78011241e0014026806700d623f409688d5019a084c43682f9125a0ce40c189f904a205760ae8f78830701b4035944082bb00bc05e806d00d647ec80291f8819b00140268011025a483c10993b911aa23f401e80a9013a01b4033806b00d221b417c892d067205744ff82c9056e43ac8f092291f1248ac839824f049a11f41b980bd005e03320aec5f900d6432c30989f9140e094418f9429132104b690788fd062208cc10985cb2a62092443685f90b3e0ad44fc827b04a2531c38b4011800a004445440eba296050483c4075827a403a008c011025a21f407580a7015202740f294bd0042044c053813900d201d4347815d030604f40a390428307208419e87ee82bb01a48228f63027a1f9203ac06d00ce017403480751e4e3fc47f68fef1fca02f40178299034e0fbc23e906082ab0cec19e88b2825b004405580a9014e01b403580690cb60c5434a8073025a565434b868f0a8615a42f9853902aa060c0ae88f313e2278c19d93c0830701a44d388fb140627042a2833b220105762e988af00da019c02e806b00d217fc8749103221a3d7488b8299067e11f405e829a82ab01a449989291242245c48985ff0a8a4482096c06b00d201cc98f4011802203ae9eb80bf814e027434b81ec806b0fbc23c4011814e02740f28021022602ac05480a7013a02fc44393e11fa6019c03480eb0a1e004409687e5006a1ff2096c06d027a051c4e1905520a6148409640eb809a05540a594f0817f008408980a9014e02fc347815502ba21244168e430272209c1b0833d01d505760538067004201a47998145029a3c947fb83150271055634780a9014e019c03487e51042390c3f783610ff20cf479640bf8042044c0338069104a02fc1f781550ffa143c4004155814e019c01080690266222c8ea8f25062a049443b412d87de24e203ac06b1e523fd403a8fd681d7019c3e88ff91fb601d60a087e480e702a4053868f00e100d61f780be802302ac0538fd30a1a158a004c68f0cb21a540394005806a01d40048011272202ac053806d00d2060c32d83150d2a1a5c347866d0ad214e402a812d02ba4e4410a812d0156027426880a9014e0d7c002862500d603ac12a81550b6208f475e415580da019c02e806b00d2479c8748f852416485490b8293035a0304021847d07ce18d422884b081d701a40368539272256342e98155035e17fc07541af920209444fe412d825a3ee20aad39110aa0104096c3a1230503ae0338069025a03ac7ae827921e504b64748251134503ae05480a706be03ac46f88f7120223ac2a28b0881d70c7470b404190d221ac438886110ba5294583400580d201b429c80ab0152189404e806700ba01ac124815509a205747f980eb051e00140968041008616d423e90d71eea477c8eb80c104f206bc680404180ce017403491c9221a3efc98192f90082030413c81af08fe3402002c06b01d601b47f9806700d216cc2d8800521a503ae07585b30b6246520c1c011042a01d49c880ab015227e44f6886d04ae0bfc47e82510306094c348862a85ff0154004425780220854436939113f2002402a88fd04a208f411d8eb884ab01ac11e8eba84a723f449680a9014e01ac3488a0706be182419d9202830701d44f68011272227e405580a900d618944ff85fb01d7482c2da9198806b0044004825500ea060c162886d13da4e444fc80ab00da01ac0348239048a094c12888fd263e) (q (ReplayFast.packedGroup 6 0x12242164bdb892a41325ecc04920b124e60ca893897a7105c18e4951831e25420dfc05f281505ee0df817a9797035cab84bc1892654123fac4830fe92e9e16b94c2973319642e44b8989ba53fa5bdc0c720092cde09f94ee963b0b54a0340ff8a6603fa01cc37500712c4666d8ce50a8e338a15cc227057211b2586c127049122ce29888b2961300a41a2446586ee11941d447ab89121eaa570c53126ad1c0615685eb20dd06a60a181a88dd3192c374422184421c041f683e507be3bca110c22115c20fe41f88efe95c34b441ff8eee844308849694a618c9219444944a3f821a12ca50bc375278521c643881d103ae2b82438ca1714c104865ed8ba70d1e2f7434a8bd910e22f042a3812117962c249fa8a3f16f612bc5cc83a50996388a584cbdd10e22f042a3812117b22f4c09185ff1c51225e1d286210b5a193c2ce8896950b151c542418d8a8e06344328dcc946f049458648a183ee3fea44ec5452945181e319915a86d718cc1b5460588461b3421041d58a1e2782090c12123d22f62090cb09174e2f6c5bd8871178212bc2b08bdd0242145426b81d5163a15a20eacb7b10e22f04257862d0ac22f7405081c3237a4d2429d8227162104865bd8871178212bc3168a370a0a158428f8bdd113a228459b8569014206840de81c7038646f49a49181216a446498b81d503a204840ac86050c0e4eea59bcb7b10e22f042578b1d8936125c2468b11a71e2f4c7db8bca961321c42b08b09173223c41d18bca8dcb06f43724b0d868222aa584cb990a1e2f6a542c1d3001129ae19d942b14ab526c33b4a51a83604c42764a418cbe4cf4169834f201528fea898b98940f126c31348718d2e2f6a1e3c2b10491088643892f2843f0abc111832c825704ac6de86091b8504ae2fe85ff1b7503ae6e08dc70bf63712027c0eb1da100f68ad908902823b7a009c0bd005e013c35793c90eaa017c01e81b30906088427d93c7002604ac10f83c6940718647e043578cbe0c1c1ab830a93fb167c2d1827485bb03e416e49f58bea17bc4f8c2ad0c511ede3db8ccf150a141c692499b89d2266a4f6cd2324bd037e06f81ec93cf55fc3a149e3a246417c0a08ea4855f0abc11b49d983820d824e8c153039e0ce49ce908d0641273e0928ddc8c7317fc31c49c5904a17224e1c5fd27f1270619d9418937b129c2fa49b9846617043b4820105b918e631c867883b713a40ed49b38ca20b5c16a9498934f4e0408949a38d2e0c624cfc7cf0e620c820b9c17302f2070c29a499d935e42624cdd03d0755265e3a183d0932b009c08a46c381461b0a4c5c10b0965262624184fb078d25e619c8341191925ce244844292db11fc95c4963a90e53a419649618b5a1bac2cd8ac692ab03c40ba495181e206dc0ba493981a6022a499c2d106890c4e189939892531d0c1ea492589be137499b4921943a07a48aa491ba8be195248bcbed17fd244e2a28b0c8a473c8c29146d799d61b5c6da463d895618f2487c02b04da09cc15681f292130e14224490789b21cf247bd0ed29f911ce308847291e7150459b48efa102405c09e8ed691d323a498c8631249923a6317863324a523962a08d76919b23345fb8d9091b7356c2a38d7c919b2fdc464cd790a82369245ccd7f0efe363a459c1c314d522be2be8a7491170b4c661487da85a21f47ec814b1cc121f60a2813f1c9121de41e851b0cb60c22438c70107ea3c0222bc42708ae4f72435d19d2a8e17ba3d9c0490f6521a607193488a7b52ac29e486785a62182431c4ed082213c2430d1251b06466c5c4485d839215a242ac10b27991a0613285f485eb0bd4340836090a74fdc1cc884f805a169c1358849887217d241dc1cf056e44fc8a485dd225d20ce662802c905b11a4237882781ae1a9a412c6510c920c1a400c2b326651ff608d94a88a9f03c4833437386e6153c19e834114a11fee0e0951e8dbb0a9c36e47f988c648da3f0c1230c5212542fa46b5818a1ad23e8c46501191ece0fa87408f571184267403986fe13c200ad3bf0eaa00e400a90d48ecf038c3b345e78bce1e2629b844a8f0f16f42e286548ed316eca9c4767854e504a2ebc3db0bad1d969d782748ec7167c2f585c88ec3102c7a2475d89320f623adc0df0da51d6607c94b6834f069c149875e8e830e2c01646e18d2a146a315c2ad092a17ac31586910dc11c6e2db848527da50241e1801500711c5e23094b0877f0efca42470f85121b9a380c7011dea0fa496f470187ba0f8c78946ef8ae644c2367c115273105fe0bf8f2a8d973c2c65a46c9980e320c19c8c468c27310c65b833918fd17462e88c05068231722e8c33d06762fca2bccc07067a0cec5fa45638ac62c4c58e8341164d158e5888b1b06722c822a7c54f06e515560a481431fb1153e52a8a6686e70dcc527453da2aa3a3c0a2904e898f4e8c62844b198060d0462d44a3828a052c0a68fd488f341ec769442f83820402214c16f0dc50f1619981c106590dce51f8a4086b3167c2e8433f86760cf45f843358ace010405c431f81fa05ca18ec0dd00b50bfe19e8be685f3308c638833919350ad663b8c290672328214dc1cf1a4d08760eb821d0af10a3e1f483dd1df109ee1f992f284af484c1d742559e2a0fbc97a4253880a16b2127c11127bd015602a8248849b08cc12441838306214a11fc2450841) (ReplayFast.packedGroup 6 0x11c17340498a8e4a3a023c65309d9011608884f0803f147c2214017815e007c00b85d900aa02b404f804b0092011c12d80451032061428588a50e1207b44c3831103ae520c4694045815e005c02285d884b701144f44185815e005c0c287090a2225aa0c2c0170bb215b43f583170a2d02be05785d8816302340cb401f8bb2007c057d109062e21fa00fc0170bb2007c022c3171109007e2ec804900960a5c4eb893d240a085c18c40178096011c024825b003e02bc32e85cd0c9e222434785cb052e176400b809f008a251440c898713ee107c21083890e2e02c41ac84570e260614728956b05ca0c6222bc68f103202b404f8047008a42ec3498f1903da26d21acc68f10320154056809f0d263f8438440b1893e012c02385050e1212f44ad80b10a6a26a422b842709ea13dc84f40b18a7e156422b89a8815f012402585cb002e015405880af015a027c0238045026a242c3308361128a206450288d3130e108419e8125211e398c65b814d21221c4c828425b86b227a41ac85d9062e226200fc695003e1a24884401fa2120d64058804b0092011400f8421097e27a44a085cb088a190c40c80ad013e07b43848359002e01540eb825b0a0a261a12dc04b008a1c9474d917322fa450c23e825a86b322ec34a88bb0d1e0d642d78055016202bc0568629101e276c4e98903118e0d8419e84a11186050c0a088ca9177275c1acc04b008a0d6420f83a312d60d6445d8045013e012c210841f074202c434b84d091770d640258045083e0e8c34a896a86b3005c02a80af015a44243478903128e22ec1b0833d1256251c2d780b1015e012c024862d06b218a44f1d2cd237616d495948cb809201144658eb09287371c84849418096012415d493d8c9e192c02580490b991a2602580451a99176634485d9103124be2c29494914b142c3f546898d12176445247ed8fda420a460c2cd19951a262ec896b118202b404f8047008a1a240f681e50a16044443e46899182176402a80b1015a012402380450a7a51d4285870903ae413c4c3812509f6234c49d830528e21a242b448c18bb2442245fc11109e2200e32982e68bb322fc2ec4359809601242fc85ff0bfa24f41ac89408bb3015405780ad013e012402380450d1e0d8434b87090bb2230440181ed03ae278c02782eb209d24ae34a8942921702c4057804b0092196470440559256242c73580af013e0124022805492573984495490b92161a444974e6f87461baa735c92b062e398634b87ea9cbf412c32791969217398472f890a9cd313ec85f4e659b8e423a730c6971255397e38485470bb224aa72ec653135e3966135833298d309948d283310ca20b4c0e4834320fd319626b83d6903b1954195954e851f0a3c78b881d25ed1b462f785f5055a553a147c6d1051e3c12631cc6918c612b46324c69895212bc63443358972131419a4e4b844e46723cac3a30f29386696692bb0bba4802383c0f309ce4e4a00dc02900361c1c0d746b58f823c3c98592ef22fe1ad48584baf80d2392a0abc18102ad2e8e70c8ba3175d394e7298f9b019e3e1a729c0c10186487a720d18f0aea4c6271fc19706a20d7271bc4091a9d09ee1f0827a9c6b4b9497e83dd262938c68ac8635227138be97d931307ce4c726c0c05f00ca3d5a296c52d09263602711c1531709387e053920f06bd385e8a38f91030243c26eec50b09e5373699784f08feb01843fa4dc79b8e13ec27b92ac9b8f4abc27c92c29b8b19544d7c4df09ba00b2303c607227126764d7899d1e861154855447588ee11ec23a92f09b87464c8bb85b7225537062cc8c5113e936f6340849520fd36ee28d87e29b2713a408d47b588ee1ed233fc583014a028433f85689b231a4c28d4d8f8b4e098c2f8407580ea3b426bfc2650515235e24a88d69afb05c46bcc4df02011e8603587a0863f0704193831e981f02f43ef4ad7981e30cc1dd8c24959b028405a84d295972b2c5668ad697472f1c2a68ba29ab74b546cc4ce18a8a15046704d27830e42ca691cd23230a15bc67a4d25808a559a691c57119e934366af939906b517de2d284410bed340626b84df0229339629b864f0be1338e1ad938513012fbea1e8bee99b7193c2f74ccf8a2e1062662c0e309a504ae673850514e903ae09580ea9987018c02f8f7a997f136426d87028943128472645519522337c2848d668a5f14bc2a884ec996f13d427b908a9957193432885c899431a9c2364c9f810e2b1a64dc0a5016a0792646c4db02251ab60a986ac980f4e2488946ad86721ab46034c8387421baa633c2ff18cd31fe24784d298ef12542214c718286390262ec2b306bd316e010811298a318747e04acb959a2b2a573c6d725212b46103802c959b2b4457383411599312e1ed8052980f0ce41904ad186760ce45684bffa006224c82d4bf797ee4504318918697ef18d4317914897eb497490c863324c92bd60e98674954317b432a487190e232ac57a81cf154128665518a6303a62862574cda1197e2c0a56cca0d15b2075c5744613844608dc158887885df0bbc1ad45d18ba2184a5f9c341283119de1a0867697e312bc2558d0c851f0f9c1474be7886a55f2389c1bd0e252e2601394dc8dbb193c5c441ad8a16364a0abc1ad02ad1a2e07186dc830b1a2c8e840c7818e0612028c0bd00a12f760178ffe885b))) (q (ReplayFast.packedGroup 6 0x16841e5839309ba439a85dc65d197d42ae28588aa936f0a244db50a389663caa84fc345076a136c27645598ab242ca6d6c5fd1b592abe325864f0b9d2976002864b199a231a526caaf149a0cf452e509ba0f205147685099891e189a848c1c10685423e1cf8470a11b044c01683951995422e1428d7aa0ff1b8c402816100fe02e283dc40d286d3f6e29e8fdaa0e703b4a3c4c1d9a0a3072836c16f20ce14e4329919aa0cf05bc29d5045897e4112364d19b130115e62bc86c896df102c1c348db91b615145b7505fa8ba1dda7b2c4bf073e3d946694d7d85b635f282cc27d05cd415608888bf05ce32561ca894698db325419c8c6ca0a70824829503f8b96431481f5053830a41364a382e6a07f14d4325903ea08b0e4c1e5841c93b30b3482189d926dd410e166906f06593bfe0b289b5033a0ccc0cc80810b221bb44854eef8d22015a49bc0d7051500d601a89371dde0fcc77f5039a9123b5c1f79274a0334b3c6c4500b838615a2804c80526de07046045005935e05b429d5003814608c45ae4fd58b563f527ffc0a505913fe607981149fef02142364ff58b2e51941ba945a9fd30e747f44ff3a7c6136426d8fee9fe326bc29a4fef841600b27f6c5170c093fae05180b709a13fa62cb8f2898ff4d8c63f4fe796b60cec5b44fe593b616b27f0c60f0d7d3f6e546928e9fb3102411e94649faf28540e781d3153d3f56271865498bb070462e4f97a8ce061a7cac79127353e4676c9019028e455248fc3a5123e47027c4c39b0b593e1e2a08d9c898b131425c80b89e5f3cbca2d4a7ba70203ca511ca1314f601dc5114f6594b246da650cf3319413d8e1ca895a9af7356c6bd4f578aa6124c7a049a7934e554a102c2050be53d0626b95609e7f231c32a4f33814251ba797c2351e513cae26b86549e53231c4fb4f278976132405c4f25a83e1072791c34b069a02e2790c37528ad3c362b481c30a753c2e3278a3f09d93c1e84081411dad230e16988c3065d3c1619b8a5506d13bf6087802c9dc70c44764c3071d920c2a4e2c66113893b260e2813301de4e624e2c2a5054e2712761c34f21813b0611a95309af3059c6bc47158cbe0d3c38a8a409d7f03bc1854ebd928a195275dd36f1abe3ae607881149d6f10dc41640e9827603a2759c169059a230422b81c91301267e1a0940502a6267a66ec4410bdd314e58885450a9a3372609c24f181d22ae088824f18251cae043819a84b304941a0825927190c8609288aa84b31cac12c87310a7e314c1904c67824a153412c4c5382a2154a609cc0f09d925e630d861d01710bfe17f8bf905fe25e462946c18c361b042488fc085ff319c19c82ff18253abe8478ee70282458a751c2511d453ab69d78272902b0d3c40a8eab907a1b8a754c1d31d4f01dc6e74ea595e6332a751c42702a6428c2944ea1884e23ca3bdc77b0a513a3646384ec9d13556c08947158d121c52740c1cf094939f63478cea993b073c64e4e7b815a0c12080c101005937260518dc89cf30afc16180b89cef028c9a34e73a42213b426d838c889f39cc73b8451089e3e5273bd26908aa3e62739cf9b24fe114c935438d871a0672106c20d118d39ae0888d5e95bf2b7c1d447298672075c394938c9cc325141854e5d80720a5a716c7e32165382606d805a9b9b20f49e84dc79bd64f426e2c111035d3536abf8996878f0a9c1e349078c9e241a671c1c129a51c1e353846a802f005c3834ccb802e37323d0c0170f412ebe00b8bae997f005c6e249af802e26ba63ac0172725303e00b8cbe95a3005c5684bef802e2fba5eac01719c528fe00b8a3e912f005c44b41db802e076a4d9c0171365249600b89248967005c259498b802e262a48dc017123511ce00b847295a7005c9ed4741802e1d023b3c0170ecd200600b88009067005c4194a05802e55e24fbc01729a127a600b957693b7005c87649d7802e51fa4e9c0172a051aa600b86a8937b005c5ea407d802e01f247bc01711ed26d600b951c9353005c63a4987802e50824b5c017299d256e00b9306928f005ca2f4945802e50f225ac0170969250600b9384927b005ca66492f802e38b22a5c0170a9524ae00b909a9217005c9fd4903802e51b2469c0172491078600b81e09197005c56943b1802e0ec205cc017017100b600b802c918f005c9974815859a195c1a78814918720f418448bb894e41fa0bbc1770a71229697392dd0a42441a44cc3990e49130e34c885c866b005c89e816f232e10e426184d5098a0cd423982690be5222600b913d02e210e419489bc910b09948ed868090ff17b41994853802e214a427d4f901ab0354164481990320ca489e4819887221242f9859f01111d668cb87dd0c9e1d62407c49b0ad11d3e3a78111125d1fae00b81691cba44923acc4391092552c29c4481802e26bc240802c8e4b005c1d4913d02e2213a38bc4a70ca91c260e98a6e894f005c2534703802e1c0a344c01704121c0c2d28dc48c870adc10e4551844e3f02095c12b0aa11766a178deb0aa5144613080870a220de41c1846e8a23005ca8e802d065254a222bc0170fb6449413089ae871b548c0cf4359836e063c0f24119802e019c08c802d265e096e1cc84ea830b005ca3940af802e35fc13286810be619441e28766815b1d64099409f8a2e108202ac29f181d012e1b7838c808f) (q (ReplayFast.packedGroup 6 0x48e6931922fa4b20f9c92e522994f21a541048a7d1d6e169401488c7042e48a416686550a36198caac860d0fc60df48ec8791142548a653c8695041229f401488c703d2485c1a292149d6f0e6475b51e7a8ee17ba53cc20914fa169401488c723ce0b3432a8a7900b602847998481142529e601485a5118e29e42209067090215a424d85ee94f300a40f48a1301662b349038a790cb22c3253cc029068a04ac28d853d14ea096c53c51e780520d142d28217041207a41ad91e700b6091411e80a3181648a432c85cd044e1b42914c5a51e2d302e095851b1a5e1fb460551e7a42e00a41a281e923ce076ca54808f02f1485e01491d6a3cf0d6c014834503d2479c2b091e906e62a3470a521586b604ac28d920b8a7a480e1b99202a40f02cc05082c8942705d44c0473f9bd61cfc197417986e60d6c0f481791e5a284a52fcfd714bd480e2b08a8d258545862658ceb0a3a00ec40192bca27744ec31a9160a3d31584142893aa3cf11047a051e18ca244644a343b7a74e0edc12451db97ce010401651d7888250fa2fbc22f0ab902262fb80890901474e2d291d126b618a28ddc2171a8546de1ca84eaa23310dc2fa4dad8bf636b284ac4150491413602c8248926b24d429b50198ac223349474d8b8492171420f4b058a8224ea55ccb0515723a9c6904d7ba8222f4c20a84709ae33b748ac8141210d0a166bd82852031236e46d8d8b0a8235c27f1c8db1b392a263bf893b15113f7e20f8f1b87960e0477d4f1784da1f82789ca5906ee10f426884189de73bcc1fb407580ea41e2664c035199215f2779d1bb07553326274950897ff148478746a597fe051c7f143f98afa1a941fbc3f91992100c1fb83fd1de524767ef891d296646da77cc6bf13e90fe66648ef907f20fc478b4ef99df20ffc971424f849e465445f4ef5849e04448264ce791560eba664cef519920fcc1fa8f1a99933c4c1fd931494e733ec66484ad19cd224e4498e7094d329cc53484ad14dd3ad673882eb1d69420e97685f4a0e7198c3a04f8fa652474a780c83d060929e62b08803151a4c4a148d28f210649dc9499281052243ea401c803154612ac53c4eb19b0e15346b64e87827a41f2736c663212936960958ae69a1315f4675469d8a7a29d2095ca91025505562758155118d0a3e147869c94fb251c6d24803895212bc53e44ef900613ba5f8c77f17e212bc6844e3d8c960e1a527c3af07560ddc0f980290b4a17d4156826d022a357a524d28b24e211547d04a47948e293c2a68a488feb089c88042918b6e41ca060d1d71d623e3c88c8e871e0238f47668e6d1e32030414887f4a2330fa493b4f8fa4963c4c85a92f322324c4c1488f8f0fe91f863f085f09d574fac75551d78d3e4a3a8eac2ad04d9474e8e893430fc216949ad51d18be217cc03684a6a397462c78d814121793bd697292df08023bd28e4c0bd018a3d82758ceb123860fa48e95085a4c2421417591aaa3770dd42be4cef80520452670d20f059a32fa629c28328a92c461e882208d3f314c5888ce119d10a3e34f8cee806b00d414751b7923a52828d0c2e509e200e4325864f07aa466611d945aa26344c48cc840107e63b4a8cccedd07ea49c281ccd6d1b0e15346dc4cf9a07233e28cac4e9209b0e648264a91a32a14242818a90a32b2a942838d66a30f0e94265518189f649f267ccedd25160fa493d48b9a41e0b346af914119f11dfe3bf88b8a2ff19441c351418ca216842d18da59dfa0b9a67ec125188130866958125184131be8a0926c9553174c5544b2f98de09445974ab9957236940e88b0499df33bc67e517d9522359c0e88aee986f049461b4da38dae4a62472c4a91a3922e66b28da30a9a22e23bfc77f11ca22e2834d069251107be0f782e6a29349f48d785b52531450676c83e324ed44fe9b29006a20340e48805131a5163b5c1fd926a99f3139432a469d8d3a33e2838d089210218cc8384ff387463fca681cd030b2941661698be7128938167029058a177165c85d4fe7936a3f9c016512f85b2098419983c512a944ae26b94db0aa544961cd94e2964707445915117937e411c421510d839e2b72884d357030d441e1a294a893b704344ed4fe782ca338c5ea4d9f92ce261c9744ca794f6045257bcfe7178d02c609b8deb076a02840dc80b0808b304c0224ae3868a04dc07c8c8695bb2b8c0eb8af68d1b2b743468d9f194d440e1ea837f09d541560ea957a938b0a8c4e244579396115a3f5c9cb0fd51d3e3a787268bcf193c2f34f89849e4152389c0e10e252e260148b889b03166c7c4477980c236020edc4d90ef1069e27281da83474ee40d140cb8196069a429cfd310a5179e1c285e693d3532c4f449d380ce274a3efc29f0fbd10aea65842a912f055444b4a05a99628124ebd39113ad26f6a6589bc9b8f0ed46e34af1a97e04da56ecadd1426075c5785101a4e249ec1ee928aa1e70e1c32585cca1e30f149984f579e82111405a827d1ead3fee7fd85caa1db0e2c1d650eb83c2066279fc65d1e7d303e607877920a5430686093e2a1cf0e7c28d4f3f89663cfa86bc20905ca3a3270fc0a91c3d0ef616683bc9dc719847714ec984663b2286ac48f083910c621885cea1a7136438150cd821e1c0a235c50b097a0e7c4f0841908464daca08846aa1830e5477e88c700e13b8e1198ee2a17f) (ReplayFast.packedGroup 6 0x96c10b84cf0b01117e255845e8b0322bca5f8a130b0e38b2267c019241e082446382711abe3bf412d8217059a13ac1ba873f0a7a326ca4b8d0884e309c428c42a58166481c586427181821a6400c8271099e29d2138c0c10d3217146ab860100320b346af873f04e2322c66f8aeb193a3042138c5c50032357c27480c1059a09c42c0919b22020d841c782a52005171600c82cd1abe1cfc104821301820cbc361804f0b8a1f8a361cd5f021e483c361858512a212044ec47e39916304419e8cfe8b8b0064267cd5f09d203041388581226109c66af84e90fc6357c087920f04123bf4166821306fa1d0c85986630b8a284c90382488033030434b87ef014e02740f2835b04e200649dc8069099e14f41b987f30fca431c40344cf842e1fbc01280ab00420d6c053809d03ca09c408a83d109d201b40338ceb101a440423784ce907721b4422883b13fd1fbe0608697133e0b9c47587ef06b624cc43e8a42933f085c3f78cef01820eac34b8ceb0fde33bc4758a0d133d294e95b91fd0bba4b1a521c3731c4a497a506c3471239267e67588eb07ed1ade35b80c091d723ac34b80c09243288c6e94901898e03ac93248eb8a321fbe10987ee917322e457647ef8fde011c3f780c1021e434c2758821042e0ea40bc873306f60ddc47586c304da17d434b835b19d62ab4263925f0a0e31e492d48eb81821fbc10b909f0a7a1a5c55648718dae3bac95883ed258920861cc87028fdf030428687ef05ce085c168834506b6131c03a8aac901b1a6406047ef842e0304274850d19d6163489847e38b1a4402060c1e9018202749078e1f00b609c400c86e1a77202ac05381e90ace1b84027893b276a23ac9d889008dc31fbc40688210fe61f944cf880684e34ee4033806929520dcc79687e48183084c06041798fc63d02060c0c102f209c41e9c2cd1d7509c60bc80c104e20f4c173864d0cda21c21e9c6e100b6028408a8e05042e03d41e946e18dc21a54438c03b06b6497c9d189208dc30d6c0f483b50a7a0dcc370934d02461edc8b192c7143a21c42fe8a188dc300ec709427182f214520c6c35b03d21a346a085d12276459a0bcc0c103d205e413882cd1abe276410b873f0146016c0c686950a7a2ab20c6c2cd13b2028c02d82c10412063410f824884e305e40f4835b0dc21a5413882e7042e194c168894704b62ab4047834502562c4a138c1790dc21a541ad80c103d2043c50694110d4e503c051813904e214f41b98a251436294c5528a65156609440e99132941b043c0bc86e10d2a07a4506831d0412085c38188c704b62ab43c881390a79283608781790dc21a541ad80c103d2082410b82e30e06231c675825b155a0d14506853d24ba016c122864724c651741fe83e70b724ab2370c6e102f122e66358c171a1e27446494179818205e41668d5f13b2082410b810f1dfa02cc05b88c7142622e412d85691c5922e645c91e30cca1a6a45cc5692165063653788b882f305e402d80a11c0a0824463821703190f4e050818d9e6624d41ad85d1050a49820bcc20914fa00a410b81e9031a0f4c0ed9211011e441c0bc43d380520824463821706b607a4584853d06e60f4a0c6c20914fa00a4463821703d2290c0c681db2952023c0bc920d130e50fa0c6c2170412290c0c68a6f0cca29b2537c6590a35063627482e3042e0824521818d14fa0d6c0f485d1009e1d0c8f191011e822b343e18a8d1dd24a8c1f192ae94db07a455686d71ae1290e5848a7c87a729c4275898707323d0426588030ac20f4a506c1e90ac64e8c55c47098e12295a1e9ca8d257d0636280835b03d20bfc0278a6d14ae290c5378a77031a2832102c0b71ffd030610980c10d2a29e4060851515b23434173811501ea03c489e81ef042e082452781e90076158410289810142016c7ed42058076145408a802903d23bcc67540c195b234341738a79022a03d4078913d005207bc10481e90a2a2c449a682051302087c05080b523362b34903940f00b60f4c3db853d018108169a6811501e200a40f4835b040a1edc717831d24152c46104821714f2293c56c8d0d05ce07bc28a811501e200a40f48c0b1302028405a8acd00b614f45888a74981729e456c8d0d05ce07bc08a80f501e244f40f48c0b242934361668947121e478256ccad90d2a2b6453c82170412293c2659203269a39b43db8d0d128e00b41ea82e701e238bc4c080a100b608846684e2f8f6e085c1048a4f06b638bc8e3c2ff24bd38be10b822100b63ccc717866d238e0a12686c08f03d200a408a82e71abe34343298b1323ae05e2901ca790a2908161e994430ee202dc1024ad9811e085c1048a79149e07a428e803b245239b49018947005a0b9c07892491f3a455487d818115b1492601d851d03d23bcc4c080a1016a1e4402d8b109de70d6c91f83d51de60c74637523fa19655643069510a40707a401485a5022a357c68691e7162611049014ef39de6091411e8c04a45329e466b81e9042e29e42658e6d0a3a3bcc605c05b048a08f46ab8c0aa2c300ec28e8d5f1a1a2c4c1b9916096270b9c32686531abe52a402d8245047a028c69787ed2a9e54345894e6d8e0a0d1253cc2170412231c53e85a514f21a54914805b048a03746ab86470c1a39b491f4bf98fda34bc5fc4c058fda34bc602523f8b4a479c675837d0ba2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x85c1d748db891e23c21e3c3c70c523ffc586480d8032146c7c48516900f08f467c40b184260064036905306ee22fc24a835b101a085c8f180b1100e350c34a934d0c524d0c05180b31fd60ac40f684190f6e236c5fc48078cca145a15ac8070569203600c806d20a60ddc24a880d11be23ac31f88f189a2016420f48eb803201b482983770831237e00c806d20a620341bb88bf092a1edc42988db84f6133406e891c915f17ac139485386b6471a406c01900da414c1bb88bf092a203491b85170d2a134417180e1033d203600c806d20a60ddc45f8029092a145428b8695083a016436f880d0c52048c0598441107707b4a83480d803201b4829837703061072403c91706822fb462c47f3a33615a23f7cd551a963542345c8db1fc5095612a8401216e3c0a1fcc5cb0d1609221efc3f92a4e092213dc27b27520f7c97183e525ad09ee13d8e348c2f183430b89d884f709ec96f83e725a50f7e1f883df25ed1fa607182c88fcb11041c346e19dd64b041f492b08b8b0df41e489f489df0f2c4fa44318a2600ec2b088cd25850be617c8c5706760cf45f543d39bfe2cbc69f42a58b424dac21842918bea47542f7418da64629ca023d2170e05006600c8697008d036e5778125159d011e10b80471a85030684d925e8033011c00c8217150d0066109804700320f4c06d4019831a030400c82170426082402380db059a357c2e2821f1d72466c19786951abe02d408a81e9240e1c341528a830c9227d48d384250d1a1b84148918f228a46443188db6899f0a1494742a5816a1c3415292071abe33bc1ec81e9082e1a3469e8dc317ee3502148d08b1bf1036e10b835b03d2174406d418d8182006410981e9008e19649a686950522133c1718eb926de0632267c2e705a20d14a54823d081e0a5a0c6c35b042e07a41da85d1009e091420b818c8523167c2438ff905ce0b444a38345079652a40c1c23d052d030602380c1059a357c2e281152336060c28b803b251e469c546418381820b340238d5f1d721a6c109936f066617148cd80b50e7e483c18d8019041207a40c1821f0a2e00ec0f4853d1d7233bc33183d91a4a17a42f682912351060e30685170a7a091483d86468183060c02384cf06e60d6c06044cf84260d6c10b81e9008e060c736853d0076091411e8d2f0fda2ff21b3c1d1039e32ba0d1c17f1595060e0238516818300ec92f4047803208240608271241e006410480c104e23f4c05580a9014e01b4035850b008e085c10986970346016412281e50d3215ac2ca84bd0a8617cc6d8818310762ab2138c8c72181068e34b835b05c6142c0d1806b00ce027405380a9000a4ee40f28d710d320dcc3f482c90fc905e63278129118d0306104801902f213bc1738367003203040bc82090d2a13bc1738271000a0d6c26747e5a40248c413c8fac89df194c17184ec83473bf446383951fbd05e600c80c10426082428781a3241e0b346af88c7021e05e420b82450c8e13bc4ec8d5d05660cb2277c4a70c1a3bea0bcc1a31abe08249078efd0032030410981790346357c2748209241e231c77e82cd0e7e006428780c1042e084c0478f1b083a1914124821f228208c41c389d908822f0427746e18d1a422c6b78d8911e63662277c4ef151a1ade0f4868d14463da2277c1e9119a24ea0f3d08b1ade362462189ef1b31068e00c850f042e0d6c263813882f341147b240c183d2085c1048019018205e411e81a305ce079c1b3d20f04e33bf446391b683cf0304104835b03ce192c4638a8306cd079e1ad80190426085c0f480c102f208f40d182e7048a504410481e700d200149318acb0ac64ed470b88fb056e237a0f3d1b71df9068e16682e306b613bc0d18c9482f3030410b82130412006435b82e7021e05e49078efd118e096c1ca88f11426028405a81e682f3043c0f4835b02f23bf4463825b011e0d1429e82708d6f0b341718179192a13ba060c0c10031160655281d314c90d9e00284ce82f30d6c7e986e0827307a406dc68d1be10306287869a8033030400c805b28a24d840508d5701ba0d9c2ca80db0b8a0824109821702720ebc52783ab17ce3d1a09cc5c50d2e33ac2e8858081b7030400c936100b603741b380a51aae028404e80db0412085c11e8a7d118e096c27684eb05c60e2410981030d321a5c2ca813902f226040a88ceb180a2ab42838b331aea342c22f8aee82f305e42b5436786ce1ada361c3dd254918061f383e1253d17161668d5f1d72260209cc7050271160692e926307e6495a1b3c01900b603746ab94510142028c04e80db26c203042868afb0b020b346af8981065a084c10482171dfa043c27284e902ea09bc42985a50d321a242208663070e16e455685c506ce26742ee8bf7196a073c57f45dd989a04946ba45c594920d9e68e8d0b182e2cac6908c93056e0d9a2c0c2130032016c06080dd014602742c082e70412085c9768efd09ca13a4052850d1aae33ac2e8923924ba498c1be8381057a16e41f985f523ee4a9c94e85dd1b61160606086990032016c6ab809d128e030428682e3007253d411e82970dae133e263926284e30dcc490401981821a5c00c82cd1abe1cfc10b8271099e045467783ab01e2260419780b5037614f41e88e2518de29d2267c0c10d3200646af810f241e082416680c104e2231c2758efd06ea) (ReplayFast.packedGroup 6 0x9e62b08a8d210a2912127c24f1f61079e05b8d8c818309e434a801900860b346af873f042e082473580c1043e0774460832f02a215840ee85f906f6079c8428c2283cf079c546437b8ac22a548428c1d1835030606082790032010c9079053059a084c1a885a51abe1cfc10b82091cd6186c32c83cb19c20e2c8f185cd047a10741bd846f032a0f4c2b08a871a5a34ec5828d3687a7158454a83c792762a1a1bdc4d1246e03840cd81510ac22a1c0f3893a84f303040218019059a084c1a8920f20a61a6c30b861104f211cc0b083330e02524c021821300320d44907869b0182185c308827908e60584307907f058f06ec66c427980b20b1c58640c18032010c1098e6b01821a5413c880d00b60f1a0eec70d05663632060c043059a006410983510412483c829869b0c2e087c06084370c7e1904236808316b903060218019059a084c1a88e6b241e085c6af873f0a3a1a6c3078617075e03046ab880100b613341fb869c8183010c10482cd043e0064735803b0a3a357c39f920f065e1fb483f818f058e34bc5fe40438032010c4294067800a01b4035835b13f2131c70c40438426085c00c835b00ce030402181dd005609cc1bd8f8907a50dee0218695098d07763bb8029005607cc2d285ef23a21104109808d04da02cc41d40c184260064021869500ae33ac03381dd098e0094015835b04e60f7c1bb837506f20dec0608d43022213b48ca85bb08aa4b3495983ef1dd916ee36f8614818300a42e585c714de08f454883450182294c55943df917e0f7a0eec21303b911566dc8dab0c1236c20eec029005607cc47991d1088209b405180b3011a20ea021c06706b6006402181f30426243c6c084551dea077222ac067008607cc00c82131b02243c1ad88bf07a6010c6c085d0875b1bb45f240b18fde351c6a2404380860dd410b8019117e00ac05885d104260d6c13983d28163010c1c080190162019c2f7424f87960eb2021c019049e084c0218f89042e00ac139835b03b910c62d985b12361093e10b801900ce093c218837b08aa0de401483af19ce044410993cd0b76067c277c6df011a26dc0518b0c88ab3ec434d4431849e006445f82171a861454336864b0c920e1a1c2c65322fd093e109835b042e00ac021827300320ddc45f81dd8ba20f4a061c377117e0e142e585c70a2e08f411c8d8a8087019c2d285ef0b4a019c1278fb109de10c402c8f130032019c2d2824f1f6213bc218844106ee085c45f8029068a105c109856106b605f436f82f900860a1495792bf25464b2c7d585b10c5e115468d40438ac24b3495892c1254a3eb496490930086121402f80c303ba1a2c3bf81b30d76180c3af443186ee1074109843089df00641bb88bf0996085c1ad85d119a213bc300929b07e64aaa277d2b10d864b02127c377042e10f400c824f09de23c420c451381ba1342277c01906ee22fc28b44318b4a00ac7f58f16849f22fc2658ceb0a2609ea033c01900ce02c412794c920a60dd431284310c7e11a2218c37502460f2c63f8468849f0064429801900ce0dd445f824f07bf1a548dd424f80ce006424c824f07be048c31383cb054e400a1efc381016212642778499057a0eb61ba88bf04f314549a6424f8032019c1ba88bf06fe02c41ad824f0246131c1e583ad0861093e10b821300ce0e04127825d87961712127c01900ce0dd445f802b04ba0dfc24c8ceb0a3a00ec1ef86df16124d84573916105c616e2058c06d06fa414a033c019016209e412786950c7e11b423480671dea414c1c98d8119d6514428e857c849f00644298019016209e434d891702461964499934d049e0e4c28a49338246460c2349053091e16842e749178c4a214c015837b04260a42312d183279e114682985a5054b243c88c4279816209e434a8019016201b48298377117e131c13c82a5097e333a152c35b0a3a00ec02b8ceb25424ab41ee83e10c7e4b0213cc01900da414c21b843502461a6c32c82a4816309e434a80b0875b14d429d849b201502c613c8217016200642288f890c4a0eb4a46802b004a0de41bd8213131e084c32c85cd0a960ac435186d105c6150c9b191bd140e1bb404685351c7d23ee63d8cb1067230e2312c8fb05ce082408589170c4a192c10989330b9a263e09189f5016e3c5a499c6a3056208f42fa90990839245e1fc94c90965189610483870caa414c9ad86590152263c31248fb8ca619441c38853a992414a228c279042e02c400c8451075e339c1d48af30222304c1bd821305ce4f3432685bb033e0234368936288a35324829802b005211449a6866d07f238f2406c0a3014a18a22ddc6ed2a462f9429a4451917e14521fcc123094e17a405491d284f3084c00c880d115602c41fc85bb10a61b7c47d84130412085c12283ad11e609cc263803b06b611449168fa904f247f247dc8530032203405888ab047a00ec10b88fb20a6001494848fb86b6237c26392ad258a46d42da8daa91e716948f348df8b4243ca429c019101a0fe42dd863f084116ee455803b00ae214c1d7891d063a09ea1fcc019101a22ac05888df07f21b7c2dd8413042e00ec1ad85d111d74adc95e94811f51236e15382c888a30d6c2b192b7257a3ea42288b068b77236c20c43f9816210841e38feb07f2426497685bb0be9237e00c880d115600ec265885304f6)) (q (ReplayFast.packedGroup 6 0x185c0da8019062e030c170861704aa0d1c263808f24220d6c0f88920868f030c30b8019062e483c104829384e21a6a12ac019062e0e7c6ee869a84a3038c26841f19b72361c6208c671ad906d6285869a818f0e5477e40c38032091c2e280c700320c5c06182e119d64f7c0da820904260b7c0f88fe70cc60e2a0f8c35b0dae131c6a786e110e21b9c2c7819e836b031c0228019062e030c67586391e8a146448e40c780320c5c06186d7018e048c0758e2a818f006412380c6820f1dc40f885ee818f006418b80c305c233ac06386d70b8a353c0da8bcb04a20d6c26388711dd6163c083425180320b7c10480c30b8a0c5c907825115e641ca128d20f096e11842c689f521ae19241de41b59a9e33ac36b81b506b6131c37041b59a9e33ac36b857d0b223aac30a8aac818f030c00c8317018e006418b80c30b8a06d47a2858d123906d601a91a10c71033e05b8236818f29d43f18cfb191633fc6788aeb039e1282061c019048e084c12a85c5036a006418b80cf0c2e304c45580c3018e0d6c67584c7068e082411d82df04a22bcca79898706ea160c85983d284a335cc9ef8833190e04dc6bc825107a651a42e542518f2e09446d840c78186185c067829304a9030e00c81b50c2e171460980cf27be0954061823b05be1a742e5861d0c3607840cf84650939030e00c8317036a185c2e28c13019e4f7c12a82cd0e9e3aac104824304763f9c34e85cb03b60ddc30e861b279a07840b0819f018615ac91b80c719d5033e00c8317019e06d21a3c6e70b26067a14dc0e30f46226c164425580320c5c0da80451a8506d612a81b50c2e171414d82e10c790a6e325864f09b20d1c557848f0b8d094663e8b41207209448ff4255842606d430b8019062e0a6c1708255052700641668293041208ec34590150d491a2e05b81e725510a6e00c8317036a0a6c30b91a100690a6e53a8cfb15d6322c67f8c1119ee17f414d463d8b1a13b20dac1b50b8a185c00c82e50b1a0a4a170c2e5003106d61098019062e33ac0da825584862d04263835b1b6a32d415b8e02836b00642e28617059a483c75581b5062e0b8414982430476138c34e85cb0c3618f41968bdb0b22160c85980c787a6095406343d3a0720f4a31ecd5718121bfc40081c10aa62ab430a8255a0720952170c4e909ce1a742be41b58b8a185c00c831719d606d4170863d0b1a1a2a352ce332011185e00c83171a85041e81191671f5a051c08342938476185a0dac59f09e2192c26c9198818f1854a488a470d6a06d43e08eb500ca40b401880c728a60a74149919e8d3b089c2dc8fc08d172474275848b0c96265a31ec59f07ee00d427282270b7217ba31cc51907ed189613e85528bbb177455a45818b02286a30bc4ed0c96335230ac6a511263952301cd971b0e32d46208b831b71180690787028b8b006418b869a8b7706e452844ef82da14da178c5a705e11346a7c82c8899f478c016449d8b3e314484144559a2e2bfc6da8b41196a2ab40e782b70c7910f621e8341067a315221ecbe906762fea1fccc7d04a22d021efc7c319410f4e95f92af07ce4b221c6ce4708dd0bc625383f900d64742021c2b70c710066021869900310b3e3a1935b12fd093e4e589af0a6d019e127838c80330064033821700861a5c13cce6b1a85030694891590286421a033c0430d2e019c060812306b62402060c0430d2e006406080430d2e0064328812920a609e422082cf05a2120410b82e3068a0d6c2e8900f05e22ab409f907885e3019c32881290032084c68682e3042e010c277819f0b0a1624475427985c6084c168838d1a1a4f34127c08d01420d72033c0190086019c73581058d2e46ea061cd571812023481d406780861a5c00c806701830b9c08891ba80cf010c34b80190182414c24380ab0152189c03340c180861a5c12780c1079600e406140c1849e084c32980430d2e00649418297056208f411c8105237a281c7ee85350181041614b823d25060ac401282d1068a0d6c2d7856d02fa186c68681e121d6067ca54808d06e602841ae8441020a3b4480792592432496c0188b7a820b3bac8b39093020a408a061ce250a32030a127c2170032010c34b80cf8222350a061c35b098e497a060c019098e084c1688345004a0d6c1ae93cd181e01d454540438032010c90782cd1cd6357c829821302160d4439f85a5018207cc06791d10bde01fc21e91e30186069634a866281870ddc1be8fb123b2172c28b803b01861e44178823d047224741b0853d1a5e295a067c0190086483c82982cd04260d4406081f3042e08246af8e6b019e093c10f82791aae1e8c5ae8f13034909e61bd856103e6169439f832f04f2063c29e84cf0f6e016478985ee86f705a426e84410a75093e067934d0d35033e0218019059a084c1a8920f20a603042d28d5f0e7e085c1048e6b0a2e14541ed824f043e0dec6ab81e70f46217412487eb081e033c0dd902e819f07cc0f3885d1aae13443d180cf050a4a546aa88e924aa18d498d41a58b4a17ba067d08b1a8223a406790c3034a4642067d08b24aa4c8498191df2636033c3da437b808608241668019241e414c10983510b4a03047358517049e087c28a8d5f0e7e085c460832f031e09e41bd840f23d10dee46085611cd614541098351241e414c10b91e900b2105c83f843d0939) (q (ReplayFast.packedGroup 6 0x1b2e094804500e200640bc863d9c860fe634b851482f346ec094c04500e2006410982cb0bb2043c09484a702f2196c04783f9041209c4466856103d20e1c3cb81011bf11766022807105cd0fe60388213011e0fe434a86990b2723342b081e9070e146c0958797020246220bcd5650caa08ac0bc45598d9636e21fcc07107f2011400c810f0252129c109820908aa3c5c05194f916b91156115822f1e2d0fe602282e7a7320062168c3f91b610576364802c80e31a3c0ae807105ce1a4c165865f05a20ebc28b803b0426023c40d8386875f3d5c8f18f4085a30b44173438783d2214a171c69306cd057634783af05c6197c03882cb02ba265467793510caa085c2d4415d80e20b8c109815d075e197c02282cb0d26043c1ab822b059e3bf446391e307160e1c2cd8aad196a04043f1415d93f2211447e886d12ba05744d543af808a4e6417142e78d261a3c1b342e38d2601c43478045042607a441383af042e2ab441a8101106601dc0478f6085a301149cc40718eee1a3c17382e305ce0b4416583450ca6084c34882170f6e01c422a42e78d1e0b9c2ac82170bb21a440228213196a354c6808eb903de2ca40f4803b0a2e2a2c0808b310a7a0adc12291428ab3176402282131fa60b9c047810f0b2618f432b869303d21e5c1d787ef106a156441947b5a2fa13441dd8fd68bb317643bbc2170d1e350a2ecc2e7008a043c10b85d92b2218f22ecc68f042e0b9c10982090d22040c3da8777011e115413885d888ab1b5c22a8e7c8bb307a43cb883b0fdd0b9e02282e686cf085c1b340458bb20c5c301821710e201146a1487186220c5c10b860306cd177636b851b025621c42ee90bc90e339f4265851b02564c8c98a45d984261762435c69306cd214e3f78a64875f2c641d78b3c907722e40f488350ab304047534175859a4dbc10484b71d56483c18b83110ab205d441d87b68ab33aac907831101860c5c90692110fca0e541bb85590a3520ee46390c11d4920d65678aef15aa1ca457c48339a2631ac60b87291a15209e5928ae5192631846528ea3197917662ec8317011e2a2c18b86030076145c40dc1e90f2e04046fb480383d237da3f7ca2514fe286c7548aa48f2f07a43cb47eb95d23a9a356ccfd1ad9176618880c30d26085c18b83110d5a17643db47e59afa1c0a356c31706221ab475587b68d5b32d434686ac8fc7345c6c38d6d1b623a846cb47c1956a28945328a7f14360adc03b8dd08d5b361c57f8c7d0d5a31023cbc79716491ede0f48d6d0d1a2ab44e78c408f6b211440d88fd11aa24b44e889aa8f2f2b9464984d11d4d1dde5928b1f144a2c6455f89d116711dc62f885f30b4a110a3afc80314d10f2656388270d4e11a4052903286970f7c29a40c786960824907905f018e3c9c791843b079242cc20e83b125d51d3e34c803a8e2b16a46b14709821e4e62152c12905491c06780832e8dff1a94240844120ce183c2b446e19e460cba364c9af0fc910a61a684288d8708bc35a42a5894e0a9401646b5a0d654d429b46a5a3a201ac2538cdd0059022619480888253029c70f8129026654da34ec10f005a0e2c3544047841226bc023468b85660aac2f845f78596082425b85f7208512860eb84a08c7b197c31cc4a70caa559411588c68b273f4c2c9461b893627d230bd20f05961c52228d4c908a1180e18886018d26030a2b5c691018514762d2865d0c321d0c2e340458412483c4558045187a26a2258d20f1d6e3bf2250c1cf15790ef611d95628187085c061410183ae073c57c40c381861a64080433f91f60cfc258410180320c5c08083679b2e0d9c65a43af963e28943948b3286cf2ab46208c7d0e5235b2170c39f008909a61b384d103ae2be2080c213020109566d88d171b5636e472b8d868203085c06181011a62040400c82cd01860c5c1de86990c2e0444a6a81510c0505ae485819a820312840808255042e05aa12ac2cd12c602dc12a416b8186185c08082cd0c2243c42f4826b09420064907831705c1040610b81010032483c061831705ca082412186471a86231c4314101842e040434c80c28203006418b810101860b341a382e50412090c9b782550d16191c0a880a3099a350c0ed86011afa180a080c0190186091c34c80c3094200641668347241e0c5c1728209048608ec32388270ad60ebc66588c7267217bc2f9886b0b4a129c134810102d613121d7c1e9068e00ec28e8e51075d15ae9078d7d0e06129c66e43af8a3a00ec32381e91436186c3c883af142600a4a70856a8c3707ccac083ab0ad72474384856a8c2b1dc41c790b28b8b427425b89548b27129c795456b9d36450c8c6912722e645ac41a83e30fbd1346532836715c9128610984d10186128469844d18186085c34c8019062e134228cc4bf211d13463468d97188236e465a8d6d0a8e002225bc0b304de0f12250c0c30032432caac860d04d21284166920f048608ec32385cb097e3c9c1e589732336469c38144a18032030c306955904764d9a061c21701851196a4e8e4c87a714fc2fc8e5e877b0b340b486c90fd50d1e6f58981038a0cba170c8c71df50b7e70e8ffa84ab41bc87841f183e205340a18e6283e33a440a290508187084c17081f127be030c00c831705be185c85580451b8e0e541cf93cd0e0605446bc860283e3084c0618019062e) (ReplayFast.packedGroup 6 0x82434b94c908a2414c3478123054a02c4063c561050a4a5a044c34b008a0b8402380c704e2010c32d82cb062e085c21482730111011e021865b0596084c18b8019021e1f34115866d09d2011a1e3c217041226bc2d4891a8697010c18b82170032011410982cb018e09c41a5842f04e6390c2b081e903de35ec14283c6885f0d2c1388045008610a628a8e4286970114021834b069f143c721434b803209c402180450cb61a5416583171f720b84087863885c3010c189804484e31a5c02140c78d1e010a022c0430d1e030a021c043008a0c449cc8213059a483c00c80c70d3209c4829835103e610dc307863f08da064c04186e084e3011418880430426031c34880190d3208249cc82cd241e0d3c2e2936f096e26bc0788703086a0d2a063c045042e031c00c8043008a0824188939904260b341a785c5241e26bc9b780f10e0610d429a84b705c203ac091821719de208413883af9e661f0c383427184e2368a1a7c043008a085c109820906224e6400c84b11a850b861888213059a197c1a7933d0c2e03dc18440458ad6084c02182cd008a030c64b8137042e32d46da8b41155a1ab415b8d430086006473582e104861b5c83b4045a376085c3008043059a0064061804507121cfc3db4389a41e076c27884db0e050e1e6f08c211515010e02191ba854b26bc21a853b0a6a48f40c987c308d9010e00c80431b8a030c0888c1305c236442764043808646ea149c3bb14e9010e1498043003208241c3810f054a1a648ed42a58086084c14980191eca1a6406183110256146c80c4293a376082400c8043054a0e7c8c18292854b085c02182a501d6048c06183111b450a9602183872376006406183110426043c10482a4870f010c0d780c284f304bc2178e0080871a44021408999de265438a40438426085c6a18019042e0824171865f0596010c34980452732043c023c82d2306133a022c39f1a9e1b5c0f48e7d0a3604ac02287b525f9011628d812b2315010e10b831110d500660228043008e483c1668d5f1cd6414c10982170216022413c80190cb643b4167c74323c6196c34a86970f9a0d4411e85a50cda14544fa90d50bdd09e634780898086011c022821704f1011e02180450112006410982cb042e06bc6e2810b0412011c32d86970f9a08bc11e866d0a2a43b4167841d246e04e4184883d1f1a066a09cd06b20ba066a023c043008a0224023801882534034302410585661ad2081c09d00b502263478088818f37146a1408980860b8c023cdc52375010e0238045059a084c044936f1abe3ae40228047241e010c166821301124dbc0b88703042e04e400c84291abe023c11285f7020607a40828695018e0e1c6dd851b0a7a42cc799805a820b011c0228043241e0b34109936f02e21c0c09c8019011e08246af81230d36196c34e838b06161d0c8f1850f047a08e42658cc9051e113c9138b0719120adc6634103811201140238139241e085c10482710d32048c34b80eb1b45022602281390032011c9078209008626bc16681030112196c9ac86890b4a05c44f4834d1269022604491ba82070414044c139008a011c9078209008626bc6af810f14fa022434c86fe8113010c0228047241e08244d78a7d088214ec6af810f09025124166919b042604a409c8019011e02244028701047a08e408181e9070e3ccc3e18797075e04046b887a117ed040e0238043008a08246af810f241e26bc53e84410a7604a40a88213042e129c08182710c2a1b241c48db51a2e2bfc5a0845f19d504e6347813923750ebe5818d1d0fd62d1209cc68f0d2601140238d5f0426043c30b82cd1abe1cfc10b87b6808704e402280470086357c10482cd0426171409480190d2e158432d808f042e07bc0bc81e9047a0a1449d86b682731a3c0214129859a483c08788c7094e19549ac86570185010e10b8d43008601140238213042e0824047920f04e207a41c381290ac223343cb810122ad04a65208e6d0f6d01c611e83048087085c6a18213011e01c42c98071008a00640238213042e1a6436b8043059a084c0478d5f0dc61c0441e8951047a08e46b887c080871a6436b8337168236d465a8dab1b723ac40214071808e01141098d5f021e085c30b86911cda1a4c2ee4047808a01c40948047027209ce00c82cb0cb6390c28781ef0d9e4e64185830901ea1b0a09cc5d900e204a40228019059609cc09c83af042e329a09cc2730bb204a4325868b19de011c2ec81290c9609cc34582170056410403882710c4a156409c468baac21114a3380b504fa14da312c6b5272e02cc3124273842e04a42ec82731a850b9e324864b0d161ad2168c537038e24d2023c04500e20064023865b042e04a416582d105ce0ebc65342d1808a01c400c80470252176431e827389ae3f4c90b90cc808f011c8dd42559a5635241dd8cd6808f04a410986150bb2023c0878217008e3d5c01582731a2e2bfc5a08d6d1b560b44675807707763dea023cfd3008d05e600c82cb03de0c2a094c04500e2006409485d902f2085c32d8ca700e204a4022801902f21a54091865b0bb20b2c08787cd045608f434b8e430ac2143c16784cb19921a7c1478e2882f304a403882170ab20952094c04500e20064165821702521b2c0bc86950d2e196c87681ef06160c24117823d295a0d7c05a897f29ad)))) (q (q (ReplayFast.packedGroup 6 0xc24422428583d20a12184c83b0cb60c2426b882100590a162b082850d3e3b6c80d814714e121562b08ba320d23b6a422c5611089214e0cf819d036e40ba422c68d050b0a148ab483b8a36369241ac22b043520ce2b084cb0ebe2a349444827891e18a2410c2d727050636835887680870634021481b9db6455c8d5929724f203143ef469d8c961a7240ccd4f226120562b08123051e1a7c94b480fa22250c4145480597ee46148c98633228d1fd624985668fdf1dfc2558bf08fd70b3491e880e854b021c9e782a50336222c8f14271874609c42d647e5841e00b23f1c1b701bd1c2609c87088f930e8c9f1437f871e29641ea837f0a691f0652c8f451a9e11a23ddc6eb07462e723dbd1a711ed17a699a85e9115e53123dac5990de51ea62cc904a8aef151c2bb479794c2353c2d645778aee21947da4777955229c23b3c65b27ea165c1199465174e0dd47f746c38c9e071ca9b86c310111d6632d862504350e6e1cd89448e87196c271839d1d791cfe2ff8db28e7b53e47c740458cc20112392c4410bce1782390d3a528690e361c684ca8e2b04340cf4039aa7e00e2384c65b04660c1485c88250b9246f409947078b4a05945684703974e00b2380d53f03b51bfe8f184488dfb1984312851b04b6231c01686d709d91b960c8828a85c71b9417146e98ac22334265818d0256146c989455da172157230ec83d12690b46119861d107a0b44365c65b0d3b193c3299564838f20f40e386c88c3b08cc91a9233060a1ba40828caa899f483408682a500590576906810d094e0572184c4d70d96465c89e86511e6620f49a48309099e4e5a09cc65b0d2a08cc9a6859f2a6255945d382d3027230c4207824d15a2481c34e41398466167c2e4861d2aca0b4c32995310932405400c85150e7a089c278953f0da2150c7d9828700b604e40508e7a8df752b439086e90d691a762cf82330cc202b418294ad0d391b8612d895a8daf0b5c07786ac8573089c15c846e8d9f203446d418d831a36844728cfa8d97465c8258849227a3ccc0e187a08d93135c49a46b7a32e10e42f346ad846648ca34ec661046625e42e44045808a48ca345d1d10bea1254400468985924d14ab646458c8a11b231ec261003918e65688e5d0e81189601382d504561f3230dcf630d51185e9d08c8d08b10e4e21b839308d118560088941041243c2301c7f508d1180610d81f71e61020e23685ef0bea020c3d045f782ca0cca2f3c61b0bdd147621b802c807700ec2ac864f0a3900ee0b4803a8bc3409c1c345dd89824e7a2ecc8c70e2d17168de87671fba4ba22d4d45108dd168606e939e8b2702e425a90308ad707cc2f8826b0059156621c8d828a3b10e482587dd20da203a26ac4d51369144e7b985b71f79144695885b72371117e132845f084e0b6c56843d393220f4c40944fd8e4a0cd226ac26b1379133e26b889909a912de0208480896313147fb448188721a04442864f1111117e1328ca30c3a43c2228c51f268110be276954309d505561d28154885312542f344278b4a446212dc4d904b5069e08681a687af00644dc43c7a41e3aca1dec0190f910ebe0539004871301ac2884387939612021b3c8190eb10d5e05b8dc0869714fc69143179d86219a188ce8924210b8e0db855285c31ea42f042cf9fa6135c4fb42cd930e3fc2165c5990bea3f8443c427389ae48346fe893484e3193c4ed84f0838f071c2a94217872e26d2109c94112b600b42748efe841309ac4d441af895e33a42558d1482f3126c8ce41778872412c34089f5093602d40bb4175814213f2061c38b0185043e22c8fb9118d042e05a8444818f2a642138a7e818707ec3dd408982ce2152033c6830d49010e2659286807710e489e85390c9e1a0c825401b8832107c24485128033006400d82cd1dc6030c34780190186197400d82cd241e019c01d898b0086082465f404380360064061865d059a019c907803b13161954085811109c2010c0448b3b0035022600d82cd0a3a006201dc019018619740338089018e1a4c28b83b50075031e00d82cd241e006408790a28113019c00c80c30cba006c166808919de4d4432a85971a85022600c801b241e0b340618067021e082479f40678032030c32e801b059a483c6af8eab0412084c1de823b26de022403381650e061d043a191e311bd022600d8209241e006467085a10fc9019e10b8d430036084c16680c31abe00641de936f041212dc1eb860100ce0e2487384ec80cf006c10b821302ea357a023c0672799006e00c801b062e196434780c305963b22022c0ef0f99010e10a8d428037010c00c801b01860b2c3308ec88037010c00c804505c60b2c119923306ae008400d81ee808b00640218045059608cc3848356808b0d9c30080190cc20b2c0218ec8807700ec1c340438c060c441b3401980860c5c044920f059a357c10980450cb6205400c8e6b20a6042c1c582ce8033010c0448045102a196c18b8209059a084c6af920f003209c4023936f096e171407883c7135e10d43a083af0a69011e0238043008a1a54044881504e2196c18b8d5f059a084c9078217003205e431e86cf03de3fe475c81e9045e08e411e80f506120ccc89e834d0df6158425a8a89050a23a40634047808a010c18b8089008e357a044c043062e085c00c8089008a084c37e8695035e) (q (ReplayFast.packedGroup 6 0x24bc1088310870b356437583770912166435f825709ae0c7c2a9837f07a20aec26680e301ba010c34883850cc510ee8e184f720c50e161058b0d0cd224ba1bfc65503f603f44c3431f863e1a4434c87c2863f122437586bf0a6218fc05986eb06ee16642f8893d063308549764317942a3f5c0e88ca885fb2b740e882fc86173f649fa42fda21a32b2023d21109da136c02342c7947e13c2161c1f705fa022425f82c3107e16646ae408981120b0a0b5c0190631022634c82fd03ee01ac16886eb12560b1c91b84c90976022410b816502d50bd60a181451d3d0226163923705fa01ac0fb82d10dd624ac13894e52672178404487132a410b1e17e82d10dd607dc03582c7042e4ca42f48646858f0b4417e806b03ee0aac362830b0dd624ac2cc93cd0c8203cc17a80a1058d0bd61a1847305ea0c04826430b8c8e26dc0cd81bb01bd01568d18ed124b23e4c02a926485fb1a5477782fc86130fdc39d891c85fb006489a42d186a235ca09cc13907c20fec74a42c383ee006410d42c1a34a194434042bf8fae2702159c01916a5020e21c85590fba41b4327858701050a961b6835725d90a666a683d08527142c22c428f8c9619b200ac6eb0bb6456c8ce828f002a453a147c6eb233a0ddc43c81f70b324564002828f128a0a4a147d19d09221bac1bb887922b616648ac829907a21bac8ac915b074610142039153269a18bc14786471aa50a662ed8223020e159489183db22a60a7c2d9862f08f6182c2ea87990f610a3e375919d051e453c24882390d9a4674375915922b616649b38b9907461014203915322aa18bc3a78d52852712441138a592042198465f86be851f46748ad86eb0bb600562429159002a3a3c11e9123048a44e41dc87b10e360f6c1f3915301ba122423087ab0d32133200ac5b107de00542ea86310c5e44e48a982390e1e448c8e487de802b16c4242879d0f161d5435c83c3000e0054891823d04723a3c439913885130c9c92242859a32305419e8c8e84f31bb44068f110c5109d672884a304ea2cdc0a48e5a84eb128c6388e4484ab2a9c525833d14b507c60f88eae831b32dc4a1415d8ae22a3a09cd16907de3a4a064c5070569030e0cf87e3033901e6a8c832e80a7478c22140458dda401a021c0a30d4100f615e80a500b500ce01c83d48027004c32f862500661a44347851b0256010c01e86fd008a1b5c08b40459cfa030c0228c6f1e6a2ab424590071f2101160218045010e086a022c21b075625a41bb86ed200e11b201ec1e90d1a4552019c0130d1e1a4441d40138066004c01e8661269a189409590190d3a014c36b804505a6350c03c8b0080a74d3409580c8807b004c019803d027204ac41d805320321a741bf831724ee095417481c7060a1ad4a5680b30582016c0f687a48273004c7214079838e0b349cb8304807b390c095901900f20dfc93b40138066146c28a865b0d2a004c09c870905a200f40228651052e32aca2d83cf2aad00f632d86250d9613c43ac863900520b5c579923304f220f401e824916ba514499d80a51e3900f63119430802700cc28d865b0a2a004c01e80c3021a016c3e680a301420b4c14240c3a8a2214a01ec0130a36196c019803d26d254fc730403d807a514428d86cb0cb61454278824500b602842ae880f05a635fc061403d8eb2146a009c0330a361b2c149865b0c4a1a5428a82e9031a09d44cd8759021a00b43e6865105a60e1414481c7099e057421d83050996048c37d885d295a440405982bf0aa60a3c0f693b3032646bc76f927d211200f40098fa28513092416182890e7a0e343bf42758cb6189436584f11b9a0c14404830b19c64d645d394bb272e222c4c390b2831b00cc28d86cb0cb6145413a818d2a7e1d64568936d1d7d09d632d81c7060a2024185831f26b24e5c29b418d84ea07a4019851b0d960a4c32d86250d2a14542b082a50e0200b44a290b910420c2c41e81c5234a52b41af80b70566134c0c6429394c20af49ac80b7016a0a161af855c84eb146c32d80330d960ef20c6c8550d3e206a080c12b0a3607a402991551f221602029c12b0a36014ca9f83d524ed032680c9211173900ce89a803280f3484412a40538256146c0f4915509a245f408082931fad00ce119883b106a1a3c11e82331076390c28a865b031a132c13b822f04560a140be830913361394086913100a6071c1bf815d062e048c13a828f0d6a3b7c8fa927d21124a34932927300660324031829908ee06c483040538996158441988150d3e1c5c76d926f25120bf401980c900a624ec35889390d7a01e47cf430982fa08cc41d8e430a2a132c117822b1b9a06bc26b837f241a0c5c67c8af30d861ad41848ad1130e0b3439287eb247a3ccc14781ed1dbe489c93286c7203d0c2628a8dcd035e135c26588190dda037c5f29326850b20ec72185150cb60a14a9f884515a20c24aad484583d22112142c1e909960a140e38819a9521fbe3af8e0a850b132c142881905491dfe8808814835f132c2b0883311de52bc34f877f0fde06ba184c4d701e203cc4108c690d850a960f484cb0ac220cc42a869f1db6406c0a39156831b08cc41d822f0456390c43285151076196c0c6810d133600b46cf8acd27fa0a920c6c0870a2a067c0ce81db061206dc44589a903192196119883b1c86145438081e90456) (ReplayFast.packedGroup 6 0x4f8c285847109ae1a9c9e58d028d7b163c02246b180322d6a09ec13d1db919a6347833e8a27144c7e843e3a2ee45b41f18e9e8c8b30dc6b345778082442227ec01909a328ec347830c898b135c29b8df324190c362688a3b098a28d41868a32898b28f42688a29098a28e427e8a31095e28bc4a9857689fb1a5c51d44d1947628b43ca8a32898b1a5451d430d8d2e1af451484c5145628c42548953145e1ac418685f90bfa060409044c58b2e1bcc5164073874601cc28580f480a34aec8498eeb1f5a4ac402892c48987135c8d944b9820a0c3a063c0c715650f7e00c8b7e866b04843048be284af0ba49458edd25223e848f98dfb07fe19a20c3ca7f28c6286a0abd26321fa45648f9922502ae3e82020c25700321a4434c804107be135c19a84b90a66061c41643df89721a64348804104ae0e6426b83a5073e13f44a085330032349c0c3919b07bd061e34c8691030e010421c8433086a2b8442e8941065d12e626186910d32010426284d10972021c32287ff0c1512e616284d1093612e432346458a76194caaf89ae8987130c21a806d15a1130e26884350866009c4f48691098513464e586fd234e272c29a84dd15a11316836846d0c8a134426246fd890200640c346fb876a152427846dd876a152457146d780322d4236ac97919451b2e3c887c28d8f104c586420f8b321a041079575088200b2362cac70d4e2a7441646c3893e449235fc0f10326044a35ec69514711ac63478a3c8d43193c2d584f08d3f00ac10d467980322e4a2f3cdeb285e179a334c7c517b90d2e1a58e4119e90a566fd8295229119068df92628c7f131c8a54639865253b2318c589287118563a886d48c173c342b045e98bd64cd22f3c5490a6d175628f933880a30fb427c905700a103d608d811301ea13aa23bc0ef08ed17163a885c48b8f006408d45c58d722f722aec0f91169119619e84648aa3021c9fb85512096363c32886490e8114c60b482650a6115664d7937d005915460b384df227914ce01d8350840f081c2f0439b87360a9c2e2439b91424fa20fac65b27ea40842cb839b0caa32fc0fa86dc85fb0bf450c4317862e297a298cc690fb5134612f828a896b12d46cf44cf896a4ba2266c2711ddd132600c8bd68977141439044a388c21eac3998af32849121e94b9181211111ee2438978831b0634732430d8a8e0c349214453803204821b8c37108a625b43df807a88ef13a408b422980322e520ffc22903fe43c222cc69117bd11165b48bc3056e2c2a1c2c51f0ac10da6a6f8b9e8597179c29a42bb8392234a11ac31504690a0e2a381ae846b196c46142118b2e19648cc420992ea27020f2c01916f906be00c8b76834b167c2a88fb08303392c7db410189ea13ec85e40bf817e136426d84d70ca6193c32586970dda07a4080868f09e61a54739819d02c207b40518181034a110c10485f4834b192c347869709b2193cac186e128b608d430a41818c4e1ecc5cc41018c961a5c37684d909b6135c329864f09c6143ca2d89970b8e0ac4ac386ed132e171c45a81e90c32183480384710cd6214c0d7409f89b2192c327879528b6136c32987b309e50226053809d03d9015634881a50d323ff404f934108922a5c22186eb016a1254165864703ee4ca41418245269e022411c893d08564d9412189552a8252a467c801500aa206c50e82550ae64c3204fcffd0d3206940f28647092a505c34a84450b5a18340c0823d14b2040404f83a6820306940f28647282e06047fe8495088a183411e823b0b5a1a5434c83a31dde00640804181834a079432394171ffa1254222860d0d2a1a4403682bb08b2135c1c281a503ca1a5432394170b5a11641d18eef1ffa235c10882bb137a17e434882150aa614fc2638be30cf21f5c3a6808f16e20da46f28dd303022b2222cc1a503ca191ca0b8691092a3ff4222860d0d2a0aec0368b9d0d2a24941c2c66312350c7e910925f23de3e748aa815721f50aee34a82bb05bb00645ce42bb8d22069434c81e50c8e1254a0b8ffd0d2a16b4222860d042229642a983a3038e3ccc28d830500b648442be82e516fd08467fe81a503ca191c46b82bb092a1114a0b85ad0d321a441a4869505ba0e8c777821085bb16b44de83a70032191c34a85f905ba0c7c4298b9f16ae2dc45e28af515910c7eaad811685bb191c30686951fd90aee0d281e50c8e3ff424a84450c1a505c52c86990d220d2434a82bb05ba445428b8a9a85bb1a547778215011d07960f282578032393a0f2c2570d321a441a48ffd00da07948d38fee83cb082c7fe932904ae190443c8445016a029486286950a661a643488349034a01b401694d903ca556c07b920d0746091412194a919f229d212bc6411ffa01b412b84930a6e137c7f74257888a16642f8893d2651069634c8d590dd6122435f8257034a0b7400c865b0f750b76375806d06ee166488a8695173a249448d41f983f20b7215dc08d0116083c2f041a59ab21bac18f84890d7e06942cc806d041626bc1bf8536834b095c2648d590dd6122435f831f0d22192c1c28405057606921c2c1f50c26261c86584ef17b1095e6ac86eb09121afc18f859900da095c26b855306fe0e140fa892f08b229bc30944598e86146a1c2cd590b321bac24486bf04ae135c18f855306fe1a441c2865b00ae08462a984d70a36))) (q (ReplayFast.packedGroup 6 0x363c35240e982c6135c032805f00c603a47be90b31c3a3ccc3d0860b092e3dbc74180b703c619643b2412d8336154c0de86c881d316043ef40818d1e1a54074808700c2019403181e5040e0a1c04082c1122a264c358812d23c90b06030806500be018c294876b20921f8c482428793921cb44af408181d207941038081010e0a1c16043258a9a25da160c21513610a1e02e806100c60a1c8d282c104ca194416d842d23a24384198868b076243242b990e4850f019436a894b27e2255a103c06100ca26fc4938a01134a1fac88985450f061f5440988d128b20cdca0241e581d2021c103852d064a256422b81e509520a1a22bc0e9040e021c29683251402249c03080630a2603a410380870a5a0c94500805d00ca14c422b8b891f9627cc29f874f25b213740f1853b0cb20f2c24985ce850f021c296806100c60a1a192c08700c2018c19283c70cee0a1e14390e08cef018403184ad12be23848f287390fae27044a4452d885a05d4a8043c7803221ea192c05d0a62115c5c48fcb0a7e1d3c26e9359078e0c9448289230f7624c2192c8ad00ca018c1928957117a0cf47334325a0ca1eec3b58f3b119d081e074808700ca018c48a89bf1392081c192853108ae3f2c4dd852d0bfa178c9ac878f118a1f4c4c843259392081c48a805d00c2019403186b123ca1cd439c878f0fae178c81b89bb03c611042cf8325049e26bc29f89f70cee2312192c06100c6098c6f1420780c201946f340e980c20194031868f0d2a081c074816902c6059c3408325122a26ec4df89c90d62178c9e991e4864b058c0b3868102d2021c3ee878d124e0c9447c468181020bc42f785f504c61e842f04325810e018403186811402257c832876b27fe0c92340c06100c6479439a87390eda1f5c4e0868120ca2612340c087129103a610386950d1e06440c9808702fa0184032805f00c61a040bd80e90a521dac3f59049120a257c3f1c8e10fc6252a3f5c06100ca018c4938a0111f226943f1cc0723c914a6030806327fe14a448889ad23ca239a294d38700c2019429440e9812200040328df51bbe03a46ed4681840e1a5434781650fc60bc434047e38d2a1a3c03087e3137626fc4e489930bfa34144bb47e3810e1f74030806500c61cb436a89f320522692396c06100ca017c50089ad131a412483a9434840f1a54347808700c2019403182070fbe1f742c08909088e112405a802907060d749ac867b135a40a44fd467b8daa19ec49346d580ca017c82487bb0ed64e1c396467b80c22694468867b130916063ee806100c605a43c689271402144e47c91e50676144a103c68f0692081c34782150d2a16044ee8061123223b44cc897b06762e122c0c0870b02064c040805d02c2059436a88bb130e51f4665952f17291f7e030806500c624544dd89bf1392178c3d7878f0e721f4c8f293750d6223140b4865b05a61bfa3c6c06100ca017c03190490ed64ffc3c688f5124647944fd478d80ca017c824876b0f1a018c2f247dd80c20194031890512b2257c4ab85e327e21ebc4a5873902d2479447047db89e2483426c84488f9b3dc47e785b71f751f1681290a106b91efe8578bb5094918ae9e985e28a271ce43eb941913090bce0f1805f00c60bcc3df8f6b1eda18ac2d88f7485e7078c179805f00c63e0c31585128f7f017c2d985b51f7e17ac66142f380ca017c1798f6e8f77019402f806322f641223d9c019114d17ce1328885058242442f947b189b6135c26c858100590dee26b837b1282218228ec51d08d11eae82388228f4b0dd41d44759894e1d643a7438d810e0e344b340d1a6c2016c068819a8f33038c1c6477fa696016c068819e8ecf043435f944707ed1d661bb86808c7f0d6c31f4751804600841fb45818056169c3a8406b80d616023a8c2630b011d3e01689412abd01c612380708a3b01b428e45818be231dc2fa43f7805a5324089426984d2160217ad1cb05ea0fda3a1d21b24b20d948a747418c7a0d4239ec0a328951ceea96819a87ef39c40a6905a87ab15f46a783f6819f0f5415e802b019d0bfe00c8ba4807300e41e840c986e6032417f473380322f7a392c01903010456078818f022912862508a09143e074c51044a189422c8c55d472180322f3a38bc01916c11c3e00c9520884f059421384a7137a42442f847038d2e1ac237ec31500320d3c00946f381ea13ca1f1c4390c16465a09cc13907c519a624d860a8c63075c104420fa722083a2d2c6970cd115de2bb8f9686cf01041b345a381c218c20d5c5a31d81020e0d595508077020c01d43af804e0eba144c1c10511043e08784ec859b272c166425d8b4a0972178c59f05e11196907907e888b082c18a865b0b324e4410a86eb0ece115415283770e0508d66198d9d067a32a20c0c6f324122f0c0c08bbf178a2da422286fd178e17fc232946b169a0cdc11a8af683031bf45de870f0dd606041d1867883032f14a5a870f178a2da45e3859f1616225415b87210ece2d3438b81808e43196411d83150b922d3438bc5f928751c3e5de8bc5112a1c3c38b8b4d0e370c543b347178dfa2f1c0909209178611145c38b688e1f2efc5e2920917861c5c18a8b4d16d21114232870e8e2f2efc9048bc3024217ec5e2868f0246383a387c68f178d1c261cb93f48dfb1a3c5e246f3842a2ef2353c39f097a) (q (ReplayFast.packedGroup 6 0x4ec06640e98cd619943b181e301a7296414a40cd8fce1fdc15b8816801b014c06985e900a6034c00682d0812f1a54500400d81a61a3c029806100be018c2f6800d1eb2448404a911b0d2a213c87786331402249c9bd88f8801b034c02986a301d2003415080e3019900362ed800d012b1a54216400d801a025c04a806100be3d2c7ae8f5b1e9e0ee42d983be81d301846f480d30bda014c347869501be03a407fca010a8e2612074c573095a03fc0748931120a1514825891081ff215c437904b0a8a216a074c05f00c61efa06fc06100be018c09640d38d1e014c030805f00c606fc87280d301d203fc870869501be438c2b7812d922a2724358885f137e479485690ae81ff118c2448ce50ee103a6031806121d21a3c07489c9137617f434a89be81d3018403181bf00a61fe4870856f21c6037e03080630cd6436a069c06100c643940df868f00a612542148695085a438406995570c4e437415382f121b218d462f40d38d2a06fc02e806100c602dc427857321b24324069880118be437431a82f0816f018402f8063122a2724358885f23ca1cd40ef8695215e26fa057c06300c2024618a90da81030c547bb405380ca014c02f80811ba9014e057809101d2020402f8053016e02d4347849509220d7c06f816502f61f1492283b30bda195432d8659025a078c11181630f99014e057809101d2020402980df0d1e06fc02f806300ba31747bc81850d2a4fa41cd8e7902be03fa0c2c06300be06fc0bd8f391f024d0466184fb058103fe21b8ad081bf02040df80910d1e037ca19828a81bf017c04080631f0a02bc3478f81012203a406f8f7880a702bc04880e90102017c815868f00a6196c32c835b03c6296411181650f9a05ec07f4053812203a4815868f00a644440b2924507662a843e24165815e1a3c04880e90102018402f8f591eba037c7a94053815e0244074902b0d1e020402e806100be40946c7805303e654ac0b28f591eba06747a98671030a22b20b2c1f31b1e01740af802c81ff058c0964053815e1a3c04880e90102017c9a0844300a600a407f817b1a7204b46ec81638582017c06f8fbf09f63d22096c05f1f563e9479e84fb12ee26342a2897081ff02bc347809101d20204030805f1eb23d7406f8f5305de3d4206fc671058227242a089ac815f03a43478560812303a4040812d0d1e1a5405780df0fea024206fc68f0d2a02bc030805f00c6028405a81611e9a1cac0ce82651216112c371903d06ee41541c64091810203a4096868f0d2a02bc030805f00c602447a68f590e560674132825f17b64dac7ae8f550712037c1b086b31ea63cdc33884fb1319037e9ac86ed20650246096808102fa0244005805f00c603fc19493e91f023ddc06f82f70cd63d7c79c81a91efd03fe31e812d042a03fc05180b700fe119436d93e881ff059404080e9025a367c02e8165096a1a3c34a80af08c2122456985a10f324fa46bf832b193e40cc07f91e326b219643338b0c815f085402e806500be018c2368f7d0ef202bc130825f02c218e484c84cf1f4e3f2499f8fc50ce22772096c68f034e04b4074808102c61fec14381bf05120e0422380531afe196c69a4381810254ca143c32904ca065c376844682c7020407481a7050e4d0402f812d02c624247e68449088e1f6c1c184950dda25bc9ac819707020cac37f865903c6088c54a87cc8703017c0318f851f0219c47bc416380ba35fc132951b037e12540b1428780c2017c031863b069209947a641a7810204b434795330102017c032877900c63df41948fa702c209940748695050d04b6074808100ca017c031812d1efa1de4194826502c23e9c34a81a70d1e0a1e02f806500c63df44e385671f923f143388286834f02043bc869500ca017c07480631efa0ca40b2816104c2099402e80a50d1e26d402f806500c63df402e81a709660e040f181231d063dbc1118263862a3e620d3c06500be1de44a88f6702fa0244005805d026615847a18fc5151a06a40a08fc31c761c8c0d3870e825b03a4040812d04c61a3c1d8890908920e0c9ac819b01d21a543ef87dd0cf61cb21d8c05d04ca36f438381be84c701742238d7f04ca06fc0b1c1611cf104b6030805f00c625443768f4d04ca111a074c08101d205a429881630d1e04b20b1c05d02d21de4030806300be3d3413082630032473c0b48779207a519c0b1426382d2066c8e7868f086610d40c2812d162e058e8e79027022d03a600c869501d21a3c10a80810762058c131845713b9098e347805d00ca017c03184390aa211b47be82ad091e098c05c8f330bc1115e074868f01021a5410a83b102c6203c02e806500be0e6c09085131f4e115c7e445138d2a03a410a868f0242060404083b106921a3c02e8695073608541d88163101e017c2898faf0bfa2752289c68f00ba1a541cd805f05e217f47e7854705810ec6030805f00c61de47a6843917b654ac7ae8f5313ba19c41d884578bfa0bc617889268763018403188f526f6248a178ca01067623e2160c90d131a0cec47140e981d2081e00c81e5842a2e52074c6950102017426b868f025a058c0b380e903ca14d4220843f058207b454082068583079409681670146135c29a84410d2a0e1c17882630fc2196463a420783da02e40cf876705e253e20f2c12d02ce135c459860b0936) (ReplayFast.packedGroup 6 0x249a007c00b001e1cdc37b8053043224644ea90470d3226c2029c00d10f6228c3d586990301003e00688390432208a005c001001a0194031800b001e2104315803a801f01840328063001e411c37a86f10f1e4ffc2f191e511e9003e48c821910f5002e000800f001500ee006806100c620a48f2882a801f003c02987b2801f019403185e30f5e1ce43d9806123ca1c0a005c00b0f6500063d9800d007601fc04880810002002e34b89ba80031ecc006806500c6178c3d787ad0df21dbc04b80010d2e20da000c00f00160004030806500be117422d818b031212ac0e783910c2a042204bc7b30d2e2532040c0970f760204417409790821dcc4ab409180fe1ecc048869513e5024604887b30d2a1a5c4df40918f66003434a88430103019403190470dea1e3c2f2407f80761ecc491890500fe1a54493407f8f661eec029c697122900ee1e387b3001a1a5c34a805309be1374040803b1376260c2a3807e80a719bc02980910f661a5c16d8171233624d2048c0530a7e1ecc34b8695001a01fc42189bf222e02040e986f90f362754361857a80ff019403180911386178a029c7b3001a1a5c34a91a70a6a10d4040807f00a6024642089bb03a6411c37886f90dee1f2c3cd874b0ce60dac2bd407f8f661a548d38535086a01fc040c05d0fca275203fc5350f661a5c02989bb0a8e260a029c435007701940318e67066e2812006c7b30d2e1a3c006801900760f1c447807f078e00ec00c800d111e21d4456833d00a501fe0308065139223145ba897680a7018403291130efa5012006c03b00a600341a8865b05a6020405780b700fe478c06a407f80ca017c1318081001a025c194809100fe0f1c029806503221a54344831524b645441b2921c812f01840328097016e0034169865b23c602bc01d805306a2020406ac5ed09c24d6205bc091001a0b4c62440af80a600341a8808104d60b4c32d805d135200a42ec4091801a00ec048831500c2019402f90f71f3205842a7409180a600341a8808104d60b4c32d803b00ba478c2f6935901e6231c2704081801a014c01d831505a60ccc982806500be018c8f58f77178206448f8806300ca47ac02f8f770ff204b44e48325132500ee00c868f001a014c1a8803b078e01741bd86791096019402f80630d2a228c857871d0ede4124441400d81020c540488081001a0184032805f1f3243dc0c9831310f50246040800d0d1e024418a806100ca017c0318f9921ee47ac84b925b067603fa048c0810cb60034347805300ca017c03186b101220cdc05783151f3247ac0c886a322a20c1c1b2820329ee4872057c06100ca025e18a90f6812301840328063012e437c87f911103760244868409780ca018c04b9097062a47aa04bc06500be3e9c0c8915f0123075c27e4081801a1a3c029806500be018c1ad80810122213447f88b1067a47ec7d3869511f20adc91582a101a90246029868f0102018402f8063012e024443740978d1e0034040835b00ca0cec708408180c223744988915116e505439c87d717e62432006c68f001a14fc029801910f6037c3478053016e020404b87470f9e1a5405788f9056e509c3f840af867627040af409780c2017c03187190e6242bc8f280958d2a23e2040c05301021a3c02f8063126221bc47f8095012e1d1c38c90af05860bc204bc9c90d2a280415b9427103d0256030805f00c6025a048c8d90672025a040c68f001a0d240308063010224c447f80af06b6236419c90dc81031a3c006834900c2018c040809111ba0184031835b116e0d0486e40818d1e00341a4806100c60204057835b11620cf486e40818a7e03a2006c68f00a602dc03180950102003402f8f81032244dc347816502c624c20b2c063012a0204006805f1f02064489b816511ba075c3f841658d1e0204031809500c24dec0b2831523e10596031835b116e0d048ff40e980c601849bd40df80c2018c428884d26f621ba040c0950d1e014c06f81e3010203a40b2885f0a8e21620b2c0530d1e025406f81e3010203a40b286b10a8e238a0b2c08100c2017c03183230e6a077c13f415f80c2018c191873503be017c857898481d30184032805f00c624c443788ff06461cd40ef878f215e280486585e513f5020604a800d0d1e014c160816501fe03a4040815e81ff064c07f41658a8e02da096c6ef23d9020602f8063010103a647f893100be018c7c28c5d1ef20ce404088d881bf16bc04a800d0d1e014c02f806314b2037c05b812d131a05940748cc282cb23fc437893100c2017c031819301fe025e191873503be42bc04b416383ae207a096c06100c6151c4718dcb121903fe49888ff067204b446c40df8b5e296404a800d0d1e058c0c980df01fe19c40af812d862622b207fc06323f216c490040df812a003434785af14b2058c0c985f900a652b41ad81c10fa20c4c1d984f10d2a037c07f812d10f22e520b1c05f00c6330c2db8f6b02c6508c7bc416380be018c16080e989f620f479c4095812a03a20afc671126223fc19c88d8825b17fc2fd89fa81d3014c168409580a617a435185ed012a2e640f180cd94b2477204ac053012a17b42f486a317321a8c52c82f2812b17b402985e9001a1a3c0c98191012a1a5406f884f019a064440280fe819b17b42f48695109e1a8c2b98571107a03a4a608ced216a))))) (q (q (q (ReplayFast.packedGroup 6 0x23dc040955d135e18340c1876903f21a6c3068203209a11ec2ad84ee8407094411f41f98b32006441f86eb082a42544db81f90b2254842f387fd09f907e60ad8516830718349c886eb02b639bc1cb80910416085447b80812aba03f40c1824f0b3220fc0fa84210b06145a0fac587134102064d78019080e10240fa85b90f7a25040fc808083eb26bcab481f50f0e250435141f5aad2558c1248cab265207ce8d3817103c727a48cd8bd4835349ec080929482b713f49c88599041626bc10a868f0d2a1a5c37581e3190623dc1cb81f5088a179c0ad82a50cb20c2c1bf80f303e5056e2cc86970d1e082c9c889af03c623dc375839703ea1a54222835b0bce06a410a82cb02b6296417f8f170af253e4a92861324b241e484a84f91a5d07d64f491a726b201ca0f1d3910b32082c4d782150d1e1a54375800903ea1adc16581070996261c67c805b01463ccc8d38f168353006434b81a903c62db40fad391041626bc34786950cb24d3436080090dd60f8c7fa90150996201a0f9d4a9279a07a20f1c795016d06a634a868f0b324e4410589af0b5e0b2c2d78a5902b610fc2209391041626bc10a868f0d2a078ca3e862913d20ac422283730c81056e21f84410d1e166434a9391041626bc2d786b7042a1a5c37581a914b2078c406827928fa4d0c31489f1011a27a405982b1088a04dc6fd8641212a158c0ad80c083c716bc2cc80d30be2184c9ac86a2835316bc34786950b321bac0048107099633e402d823d101a034a090d1010011017e00c8b67003206a40f18121169613440d4868f00bd078e34b8180824306a434a801902422ec45db88910bb606a418a871b0d1e2ecc09185fb2532078c0ec412180322ec409085990b5a00640f9812117620b4c16b82d50ca616640d4865b130e085436841f3803204845d885990b5a00645d881a91722196c7ea8e4283c706a41a78b9080bf017c19e8321174107662e980088383142400441bf895600220d7c50b0c2d06a600c8bb8834f1a9c149418b8b4e009c13582d902be2124853418980322daa0c3c01917a106162d882fe82f70fc400441778b6a1322057c0c5015d058e0b186090bf636da0b2cda71b5a36a20b1c73f1b5d00261ef8697035e1c94004801916c20f7c32d868f1702151c27e81d704122d540b1866b1e0a230a0b1c0091c860f7a004c717003200240b18b8080131c940b284fd03ae0a0c004416580322d1a0b1c68f07bd02560d984fb01290586113868482bf0b6472c41538032195c5ce40d381a646720a7d30f263a148488f412d89ea39a2095c18d05fe031e06389e282271bb436941099e0642940a0917481ff06ec69a40fb84d218fa07ac14f085503a68d382cc81bf2f8c0c08ac916e22d7c19a8af481ab39dc9b28baf03d601e41a6832e819707440a984ba818f10c428840b780322d8a000c001019502be0009452812f00043d3409580025002048c5970b5a165c8e286611fb20e5c04a8005128a48142cb840701223fba04ac597238a522c2cb86610796170c5d3809527223fba04ad48b0b86408404a93f5080e102412689b718a6095a04ac59704a5024607d80f3010321f427e407f911a2e2a03bc91f283a1a6410a88971eca146a039c1e710b901961a58ad680c71a4c0c040618e8226d202fc0191775017694a85b524f1014e0e88dee80774fd499c91d880672e345648077161d0036172800d01e9003e73b88ca801b0b9408d83a3048e16acaaa83a509d2003408980f118b654fc079800f099608ec019865d007615f42df8227013617bc81f86e880770e8c5bf403387460e9426583d516fd003e1d185ab074a091c348812b118e05ac5f786d900aa14ec5bf88cd0ac23b1a006c033001a0b9408d80730d3213245bf85d317bd0036007800d00670b9408d955518b6231c9b68032801f0b9408d955518b6231c9b6800f006748144d1400f85ca044c08d807301ea16ac079891f048e1a640ec803302d6197c10a808f001e00ec0298c9b06223be2029c58919e500ee17a84fc801f046c078953f225611242648b7f17be174c00780c705ea326ca4b83d4801f4c3c7e390b11e1e05140c3400d85ca364c08d8c5b1fe600cc1238b7f0b1a00d2005c3a50b5a1bac44b8d81098a0f22000c3c70002002c00c884a8017002c00c800d0f65002e007800b00be018c857871d03be1bdc3a490471d02202a006c6951145002e006803a80031ecc347800b001a211c4988001135a0184032805f0ef6073c40f400b801600040308065001e264c02986f1270e14ac4bb40538016003c029891500c2017c0c481cf1015014e006800b001e20da005c00d00760004030806500be002c4d6893103a61dea005c01900020184032887b208e1bc49c39113111d0006000800a801f1a5c3d9400b8f661a3c00c88ac80030f1c00580010f660184031800f208e1bc49ff91e500a6017434a88f9041e275202ec05300c2018c005800f208e1bc49ff91e50ada000433787b3096e0252029c06100c6002c00790470de24ffc8f287cb0dea1db4337856d00021ecc006805d00ca017c316904900a612dc1e988ed116216640fa817680a72384107894e801f0004006805d001e1204107883880770064411400f801a002c414803b10621ce415f400b8f661a5c39240018002002c3d9800f0d2a018403188f923ca) (ReplayFast.packedGroup 6 0x12e44b87208083002c020804b020a044407d4105873e17748c1808509e2076c32784db19960414043835109aa057c848856a820b460c0cf8ac709aa09ac34540fb873e010402591830016043406d86e1118e00b407d808706a210dc1c984a716dd03ee1cf800b12c22f3a06dc39f2306021401580db158e09ac213815e81b7021c0c9815f06a1012e020839f035a0a4c25e90ab1d8a043428e86bf02bd0106005839f009601042858293034e4f8c12d8ec5225e136c06d811881bf05ac13481e922ad036e8c18efd031644bc36240538c6a488a025c693008302140b58269001f07a46f7400b8016003c32e90bf073e483426b8fd30082043463a4041810a278427e850b0bce05ac13481e9209e191402980da801f2784285839f010a012c007804101f60b8c139404b93c2142c02580870a321a6a025c9e10a1613f41cf920d0222002c81080850a6631f45f182b304b2359c51b8baa801f06d44f0400b8e42085444b800b2822037a005c721112e08547e98019001627842859517001e2784285808502d609a402540fb82d603ea06fc39f241a135c4f08fd31fca037c078841d08c614ea07bd46105bd03ae24b860a810b0d3c00c80851cde2f3a06fc39f081655ca025c39f229a11341ed908f1ec2105c20580371d1e453c2e2804a810b00640a98085035e0d3c06f88cd0ac209a40f48df881bf00640a98085035e0d3c07b80eb0cc2037c26440eb8032054c04281af073e460c0f4834f04d2483407b81c713c21c040828215020e055c847840b02b603ac9cb955b15a1056e1198a7b15a103aea9e84c9024603ac6e1917902ee44b20abc019038e1afc2a99059134e4e5c9af4107873e085400c9183035e071c26b920d097e0b143239059134e1da425c41058032054c0d781e9069e09a426b80f7020d02160a980f7069e1a4c32f826903d2041426b8085020f3ab41a780f70032529c6f6408580320e7c2628085211e13041cf920d0cbe460c2af944d0b2608bc1aa936d061d02161cf8215241a197c8c180190d7e02142a99059134e157ca2682332ad60d542c9410580321a4c1a7805f0d22041c0824153873e460c1a7801904e22f3a07bc34f003203dc083c215179d03de07b81ad08d503de1a780f700be00641a88701020a15dc669410589fa2eac587818117be2dc42a085050c8503de1a78019073e460c27e89e1008214042858b0f03022f7c5b882b7043a14fc3db8bce81d30e7c02c84c10845034e112813309b613c2064c48b0071020615c848b275900ee10582152ab2183491f8ffd130e089c0f1803a80cf017c04080c900ce10fc30f919c80cf019c9c888f702b61bac03383a3019213240a985992722009c26f8cbf136603f430985370d9a1a0c14a40c98dd6019c1d1839702b6166406485f103ee03a44f4932901ee0aa4069824908120a545cb40f78b320c642f840e98b3203242f882ab06321bac03383970b3203242f881f70bde10fc9c882ab01ee056c4a081f701d232fc155919b017219fc34d858700b204a207bd391135e1bac34c86b501d225043f940c98b321bac9c880c9041626bc07b86990c1e2174074810481ef51f416540c98dd6019c1cb80c901ee0154308836d03ee27a410a826c81ef1bac03383a3072e03240ad859927222034105821511ee26bc4f482a523aa023478b80b329f20ac4124840901ee198c1bf8537126a162c6a4864101e64f340d140f782b6019c1248dfb0dd610249c8820b135e0e8c182861d107a14dc2c581571a9232642da874281a716649c8892512d6251c48d81ef1c71019e10580c90986034c03385990dd6261c1c382cb02f21a64305406781ee019c1c340f783ee07ec33e887881a7032426185990dd6041c0ad802701a614d429b837f01ee19f432f8613030503de06484c30b32034c29a86eb0a6e0dfc0ad86630192009c26180d30a6a1bac2cc80e90a6e0dfc0b680f705ce0c120b6c5990c260c0410a805508a9034e2cc86eb020e002406480d302da08f467c85870d9505b606986eb01924dcc26181c302da24fc0f9c80d16b905b60bc8029004e032434c885d00aa27a40b641c38dd61664083815b03070a5426440d3842a00a42cc802702b61a0c34385f113d21a8c06984c882f310fc0bc416d8052009c9c88599233a0db429d85590d0627c407e852f02da11cc33f8f2a819316649c88d8108721ea442482ad03ee26bc016913d232e0ebc0b8849b0d061e8414884b113e9020602f8081042a16640e181830c420b3c9c8820b1fde078c24e82272aba16640e181830c420b3c10593911fde078c24e8227019205b40f98bcd06c507ce0e1818309864e443108fef01921bac2cc82cf0416078c24e837f125e089c004815b14de16342639238819316640e181830c420b3c10593911fde078c24e8227247e130c0ad824f019203cc27685830d35032612781f505ce1a6c12780090b06162c908857d00b638244e980a325da055c18f80c9245d078e9c88941234e05c485d81e283874e446c08439093a082c4f489af06cd060e0ad85990dd64e442619213074e280caac8357233a0db429a853b093a44a40e1881d206a25e42e0867f1bd6006471287ed1691020602f86eb27220e5c048820b042a23dc040955d0306172c9419569046207cc97641838b324e44375815b1cde0e5c048820b042a)) (q (ReplayFast.packedGroup 6 0x3cc4a080f90d1e0d6c108823d29521d7c1b9925c802f08540028017013f139c271809e802f165c32c86550b2e19641d2839d000a3fbc00b80fd2799031e01d8697018e1a5415240c78076015c063800d0cb21a5c00294e701be029405a848f1f6212cc51f886301f607b44b483bc81bf00ec02b80c7001a1a5c00280df096628fc43180fb08ce1a54803819e81bf00ec02b80c7001a196434b80050b9a080434a810f01be1952087c3950732132a06fc02d12b603f4079850f0d7a03ec2338196818f003401d8659000a231ca738ccc80af003402b840514ba015c208803b001a218c20286590d2a002c1ca800501be167c06340df9236554a063c6970d1e4d347f590990476172a02bc057091a00ec34b868f0d2a2b342b44057a9ce00ec34b81e900ae00ec34b868c80af015c99d81070baa037c063826322de148486740c79cea148474b4057a9ce00ec34b8057099644fc56680c72a92009c078810f26761a34335914f04c63a3a06fce9d04c645d2063c03b0d2e015c5668c650946046434787c280af1a5401d40558d2a132a01dc721074600342cb839d000a00ec3308f2e80771c841d1803b02d6015a021c33d031900ee1568699001a539c52e81ab00761c8434882a900861e440bb83630f86015408c86910556131c9ea8e1480771a440d582a90f221f0c006817700321c8401d818b02ee031c06f4177801a0aa4483817703570e9439041778466198400294e71fea0a5c579854a818f00140bb405783560a3a006c0c7001a015c156c2a50e41015e00c8057018e4de2155c69100322f8a02bc057001a1c9202bc0c700ae00645b84057818e015c154c3a30e41015e06380190e420e9400682a51dde1e44002866f0086015c5e5821505432b2401981d31b9d0a4619e8320818f1a540068291159a0a9415082e9018e159465982a90d1e0a9c15587c314a206346b542ab8542031c00682a5052236dc2518acd093e140427187c31ad604642a6889d09fe2a8a154c0c7001a0a9465982a1067a1a3c6db42a79aae079c2694291801a0a9415082e9018e104c005841102ea3fac3478361026e149c14842a58746461a150c0c705421a5436b42a1801a0014721850f0d2a132c1d286fc818f0a8406382a50746390c00c8b4e854b0a84063862d001a076426583a51c8630ea150c0c70c5a0034002850f03b2132c1d286fd1875031e316800d018e132c1d281d9031300645e440c7801a15941d180c6830f05b427640c78d1e18b4174800b02ea3fac1b0862d104e0ba40c480191792049c063833d030d003600683a30d2e1c82006c69700190a4e6608d77190a313c19c818c85232aac6db8cb3187e0cf40f8400d8b1a1c84147839d000a082c4ad800d1d1906ae34b80050b1e13a499d84fd29520a4426494e703561c8434c83a51fd22bc2148c69703b21a6439941ab804e06ac1a2428fa67638341478ed904c6539c93b428fa6763834118825929ce3b52144c27125150a1e0de87c685074f54464427f87b60f0a13dc3db078100261ee800884ef0f9c004427387ca0022138c3e9001109b61f6800884d30fd4004426588020022131c3ef0011097e1fe800884b30fac004425787e60022129c3e1001109461fd8008849f12bc004423f87fe0022118c403001108be283800884570eec00442218a06002210ec51f0891086628f835c80bf14dc02f42138a72017a107c53b00bd0836219805e841310e402f4203887e017a0b7c16f00bd07fe220805e83fb10d402f41fb8aae017a0b8c17100bd05a60b4805e83f3137402f41f589be017a089d52502250256241809483ab07f40ea40778d2a01da074c37901d107be34a84cc83c7180c00441d5845607fa0e7c03706e10736280910f09f9071e2a68baa8387070c5e787b51739070e0e38bdf08a617ec26485f917be2dc413b94a716be073499581c316a5073639a81cb83be4c920e3c277294e114c5ef8181173a1c840058009095e071ca0e8b78838f18dc17087b88387522c5e741b5a83a1322096c0331bad04060968101036a42a2080c5b1020104b609690a909ee4bfa0dac43b09ee16cc97e4139827200220d7c41904f600220d6c3d50011069e254800883470b6c2fb40578d320384793805703d5064e10a8720831714fc69388cc82cf059c02f41838e4e017a0bcc1cf09f905de266872082cb409c02f416382c605920b6c4d700bd056e184800880d7135c26c864f00d61ec20abc2c70ca9054e1cc8212823314d402f41078aa6017a082c2e9087a31b207dc0271d49011e08884ed041a011a074c4e70755032e73f85211de10216110841b001100d601a800880970e2c1d4404180322d92005c0190016012c347804080971a5c005404180825324005850f2806192c042839f0082032c074804b06b61bec0ea85610c9e560c3ca86e101f608b46668b99079a0414206811908de06540834119893e017c2128107039a06045d185230af5041e1ad84d10ba207c2082c085073e002c37d940309b2560c0ea908f08d206540c9844b039625e207dc00b0a1e500c1cf84d9048e1d4a06dc35b02560ad419f85790a824772065c00b0a1e0a3ca01404b8016560ca0184d903aa036c00889a88083002cac194030c96193caa9400b8032002c02f8041009603ec27e818115922d7c0658baa81f7142c02580190c2d) (q (ReplayFast.packedGroup 6 0x92e11781c11ad1074e06c81ac801f02dc125800f04a219e40e98a8500322d22128c6970021003e0088697001d074e00880190d1e2e7a007c0110cf202dc0e98315001d092e00c8b8e84130c5400841ef8d2a00420b9c0bd189505863478010819705cc0ef80cb03de09440b08e8483df4b6c29091048197099412b80ca83bf077c13282571ded077e78a825125c105ce07e88a504d205ca0e8d349071e04820b4c169041d07360fb810f1da9070e0e1810f83ee043c93d41c39dba3b5406381f6836b0a4460f40178022005c9fa419380221a3c6df8cb905fe151c31882911902311432d88c3066e29543a2418b802219647fa93f482f3422494b84f7252505ae9498571252d059e0319241154d018e2a6806282bf0bfc6198547188d05460088659061504b63948c84821f099493a410b84a6094476a4109831e07a2066c7250022043c08580cd03ae390c50581091422527a087c72503a60332085c0191006128415b8181019b033400c81d109a104263478a1c819b006456040778a0a19e2037c12304ba1d72031c545151d0156008879500a9013e110927680774bd4989826d1e2900ce115854d021100460c9801916e21c8416e803b02da01bc02786990f92043c037801100662c3c027869900c60adc399406380de1c84027869905ba00ec0b687c90022023c6eb8dd11b921fa2027c03b00de0044027808f171a060401981a705423e546eb404f85ba05b40368721222a39bc2ce859b0d420734085401185ba1c8431082dd0e4200ec0b6806d03de01bc0318077030e1a8400880cd004e059c0b2820f0386124c5f281970dbe023405180a1295a3c5c0a884fd02d6131c02740cd85ba1c8401d816d00da3fba03bc2dd007605b403b806d80d201b203bc2dd021a3fbc390406f80761c8416e83a502da47348e0820927e6160c35f810680771c8416e806f00ee001401d81ef00c61a6414183850066023c6ec403b80ee01bc031815f0e420b745d58b8d17c62f7c4f28453019a023c375803300760e8c0c5407780de2c3c031815f0e420b745d58b8d17c6153403b8bdf056e27942298e6f019a043c019808f1ba23764096920713ad01de5d58be30a9a1a641c28e2680df01dc0378b0e80ef1c8403b82dc80df057c0bc8bdf00de0b7400581b50e4105e60bc8bde836b07640da41798e9203340bc8ac880df0adc39082dd03be1aac140932d00de127ca8b415f8496057c5f1424b961e2d7c5d5833b1c462b2439082dd175622a42a681ef14d60adc5ef423b844e0802104c2dd0016146a0afc0630d2200640af4203870a4a22100c16d0231073601681710385042e0b6810a839702cc9ca417982f21292085c10b0385018e031801905ba080410481cd03961e4c3978721175615049ee8e6f08a5072e0e680630406080400c8bab0a82072c3ba41cd85ba08240318201040600640e6879b0e9a1c845b884fd03ae129410a8b0e839b12b40b68bcf16e20e8c0e684ea8413018c00c856d040608045d582210d22132c256851b1c41080e00c845880c70064031420180322e320ffc4e5031e027c08c41fd84e23a1c80941fb844e11a4040c081099507e617f854d1f0d07de0fb826304ee3b5a0fbc2891db907d60fa8ed304e2499a0fac00904d23b520e3c6510c9a172424c82968387083ca33805e809f452c768804f028e04c48074173a23a4c64290930a821703c40b9810b04f906fe8409287028a050c76b936122a5066e01382d926e207dc1e2954882c33c242908f1482bf2c3c34981c282a305b458e86610b3e1b440ff8f28819b0b74008c019019a2f8c5b88721019a00440a886211281054606680110e4207bc5ef815f033605840a881bf0f0a071c29241bf856e1d3438f81be833f009c01585a7033d072e28284fc80db01b410741bf93d64c920cfc02d04d647442fa8495003d066e0c98019161d06660b4832e82c30adc199832f04960cdca06415f82d2033400880cd0396067c0af8161033207d40164199837e05840af819300be083c2c1858b0412066c0cc86df011a26d40168d5701de2fbc29e84fc837f193c328887f041d067e0c9819f2476083a0cfc1cb033e03340c981f900be34cc2c5819b03f60ccc0df8941014607f404641fb8fb24dfc0fe88d3127907e60c9923a833f064c0fd805f033e194c101936e839703340c983510396080c0cf820f0936336a0e5c19306a205840af89b5128200b419981651e660aea0b0c1f903fe083a066c2dd03261a4c1a88019019a19745018619179e39bc0b040cd8032072c5a986930302064c2648351175608040af823b06a61a1c1a182af0306150439080cd233908ee34980190302072c5a98bab04021c8434994c903260d440af89b5073a1baa100c15102d227bc27e41cb83261a4c3488019267a4c140a8816904962c3c5ef818117562dc4a1a81cb0f0107260b2805f03f21d3a0dfc333066207244e6409f813e49fa0d5c169033e059402f806d07061f920cfc1690425062e0878dd682ef40740bb90111a9e404c13182771c920c7480b417784ae094c80b8f452025043e5ef81bf171903f678f8bff1d1503ee07d9171230a098c74c40fb81f609c413b8e9e81f73a54132917681bf420409d9152813f4a2429090f8802f001438d8017000a027c2cb8659074a0e741d180c703d23fd4116802d0caa) (ReplayFast.packedGroup 6 0xe5c495801503d21bb44da81a31aae242a00ac0c502c201c4326810500ca07bc04f82510c9208542d6883f02820d1c000820b043e37ec0688019002a01bc367880d024602340339521070a2e6c08d8e31019a0c5c50e855500c6017200ac0c500ca07bc04f825100e2192410a85ad107e050400080d104161934082821f02c2006400a8d5703ce1e8c04686cd2a420a545cd83170c0d0056062816100e21934082806503de027c1288649042a16b441f8141068e082ca87892b01ce087c6fd839701a2006410b832d065e023c5cd8171070a0da404b8a59043a0a5418b8014812f00048ce83b704de314c71b828d17ea394c838860708ea050c0d8809680cb082c04f80c500e21934082821f04a207bc0a4832f1bd605340a58acd233606dc032414d818a01c43268105013e082c10f821503de058436781f28297052404f80710c9a0414a8786490b5a0854105825103de052c0a6913f03a607aa0a6c351136a0ddc2f7414b818a01c432681050416027c10f821503de052c052820516b9052e06280710c9a04140a4832f1bd6082c04f821f042a09440f781610ad2019414d8c2d09a501963cb8251000206b4122814b04e609dc3f68064829709440b087430082052c97f87ed25fa4bec8e185b302bd052e110825f235a300a0a4c09f04a207bc0b080c5054e06b46ab805a82833fac2bf86c6820b03140b0835b00e219242d6820b04a2027c0f7814901a2055412e82a50002050407781a702090526062816105f205841ad8e06828b064c5584141a4b209cc92f410186b6040201fc141007e08fc1398ee082833b94955826d257900fe77382712559008e0158023007d025e17580968257088433c4101825615e415a810123b904ce12884ca820b041421e8c18807700ec0998f0304e63c62099c23f04e24bea094c5410e4904760418ccc822f021427584970ca6265a08ac3d90d9a136427540119a0e0042089cb99002103be2d28010817f02fc00840ed8422004206fc71b002103463ca8010818b390c00840bda002004205dcfb10021027e9a680108133199c00840958cca0042049c65b0021020e32c801080f7143c00840718cda0042030c66b002101366b785451ac100fe26a874080731354030403784a20602017c0b7067a2d22007c00f1589001e0d280108003006400084d0800b00449a6866d084204a43258a590231000e1fc80108003000476b8003000a089c0874005802200148a98003000e000447781bf005e14342c28115013e084a017c00522a6000c003800111de06fc28a81e90dda13940ff818f050e083a003c011000a454c0dc80011dae000c7c68133202e00a40a59287000e143437683d1021d001e008800307f10016001801900023b5c0a681471e0e4a1c80b847701de0484a248227107a089404f80b5020e40f41e840038022000476b86970d1e4a2c0028003006e07a43768b1702fa001c9448039210223bc0a281b3031e065494390f91f36101c076802f24d605cc0e786af24fe523c0ac847108a100e600895250dda30bc3ad865b049a15744bf4037802200640008ed722a6051c783804d202e20f41a780ef1102046a001c01900023b5c20e84210006454c0a38f0708ee405a001c01124ea4a2c00185b1251a16bc34b868f0d2a09e2003c0011dae02ec05e80c51f36454c089819511dd000e008869700021084287803924ea10749458ed7006e0e842eb879d0f161d5435c800304fe001c0b98c4b1f3602ec10a808c800700449458697000210842878039006e175c3c586b90f3e4ef420e83a102fa49d43478ed70132024c241847d18964a2493f8003070a55340ac90f8807300640008ed703d2046c8a98147202d00de00880010842107400c928b000a1a3c34b8ed7006e420423b9017028e454c376952517ca30bc45a875b2512059412681f8806f00440be80010842143c00c8ed7023a05044779153032a40f47928f9b089a02f4017871102e50006008801900e202540a4908101be405c0008697082a143c207868f2516171c935811724ea05f41b780f121f208f46fd85b50bae1e7c3ce93bd0eaa020c4c482028003004400c80710292037c80b80950002143408b811b01e20342000c011003251447cd809500e2052406f90170a2a13a4935803709ca382490f805b017602940508103210200fc8a9868f251615a4129928924ea0f4415e8039044e00a432c815702fa0804227927f013e086403d847f064e1aec000925c8293004400c807122a6052434b818103ae02da0a4c011107a006404a813f00e2454c286850f0206514457d86fd032e1a5438d82fd062e0764945413f802203bc08b850f15b6089204ac01100e2454c94381430292420480b8e43076901c604a8251205e4f640dd8070812b004434b801101b21a3c0f486ed2a4a40bc9ec817d175e06f40dd908121f24a2492e8095032a514480b813f250e4d2c207926b24ea0dbc27d848304f60ad43ab831b28f5025604a823d1bf50256008902f037649740de928927b2420434782eb012a1a54943934d09ee09e49868c28812b4f64840902f03764974175829d0dda0364a928baf21f203b40de9289048a016c729840f012a49d2026c04d028e3c1c1da901684c7093c68f426192820984196423b81ca08ea096c12d1aed09766a791028497092c5498221154d)))) (q (q (ReplayFast.packedGroup 6 0x26002807b04ee0024843915924e204ec274817680ff001483e9267229e13a409d901280f30064002807b2952266c23c80790002095c6b840798032001403d94a9133611e40248761021635c203bc7250996098c0004071803205845e840498092016600280578032013e03d8b948093013c12881ef00b2020c0f78251000a3ee402b800300e2021c15c811d0092259c974815309d203dc06193e88093020c001805704a201c404382b9000a07bc7dc81610e7a011402489690e2a4264247813509ca117c1eb407183de00640388081023a086a038c00503de01dc02d807103c60814164870b0546457203bc00503de028c9cf84e90efe1a24038c019049208b410d4057809e07bc1288071003209440f7800f000244fc00c80c90d1a45648a7805704a64532038c24f03d20bf48ac827704ca453c74794510571017602e8cb280df331449b84d28007000c002405d95fa30fc6b58a851b6d01260f78fb9000a00640228969009228fc4cd81fb0175016600c84cb00fe0002027c2510e49012604395208087001403d84cb0fdd0056004825724f50016038864b000a000400a809f0032010c9488049171e00342754043808601c432580c504a20014000805d013e07bc0b08019009e2e3c005886309d600340ba89a10262104c8ac929529560572027c015003201265ca804300e2192c0628251000a000400a81ef02c2002c43184eb02ea268450b8131018e06a2021c0c500860014000809f03de05840208251159a1f0c0278ca919760884024404f808601041158251000a00040218041013e3d140278724808705840218d57000a00040f380bc80870014000809f1e8a017402187431a5e09646c24043800a00040f78133000a00040718043017a122499d85a88087001400080e30086017400a809f03de058403882510c962b344348079026e14f43bb81672529010e002800103de058412882a700b201bc0218077025634a203bc1ef02c2005492f833d1b6d01be0f78015187d010e002800103de09445668161054e016404f825d14a2010c6228c2700ee30d2021c161000a00040f78acd0f8601bc04f8043067a1c946bb8077844208ac93b406f80ba07bc92f914b031a49842b88d6480870bfc0218dbe80b30014000809f03de32e47a28041045649dc1178a62800b0064128818102c207bc062849f000a0164037805d013e0d2c8b281e70e1a01dc6fd85b302d6456a03bc35b03aa0aba037c0c5093e50bc0b081ef013e094406a8073000a017492f914b13da498c83c9265028618bc5514059800a07bc0b08251018a017404f806d00de016403980d524c618bc932406f8dba30ac18b914a80b307bc04f80cd04a203140b0806d05fe001402c817900de07740c6405984a2017404f81ef00b218bc060406d828a366a02cc49f15622a7c317834a800b0314128805d013e0584002838500b208d40fc928f0aea455a02cc161018a00542e880cd00ee0cdc038864d018a027c0f7832d0446016420486cd04923ecc1024059818a027c111801503de058400c80ef052a048c2f98600800b01dc19b80cd00e2193432580c5093e094404f81ef02c2001420480e70232017c6f5806d01d60164077832d18e60dcc1498505009103be1118bdb052903ae19b80ef01d60cb42f5812280b301c4325805f0232127c0028059066e1934062805d002a05841a584ad0c6a0a142e8820d065a05bc4818f8a80db031424f80cd00e2192c03b80050812039c02f8deb02320ddc02c806d066e19340f7816104a2017404f82ff046a15e41a58145065a06640b88635062e261c4b2826704c20b22073c0710c9a07bc0b08251018a027c06a80eb01ce49dc94892930b6218bc0a240e7818a50bc0b081ef013e094406a80710c9a017407380eb0aea453c8ad904f09f20612075c33701de08d419682230529039e0b09159018215d412a407780e2192c128849f013e05840d78a5900ee03ac08c407783de0334062849f013e06bc52c846900e219240b0806f0bde192c275833704a2017400a838501ce01dc07f927125324a141a58b431a2101de00c8be1155601dc020833d184d03fe1c2862f22b64a5c2ba8d5a81cf00640b094df25224a4c3178be081ab072c92340cd813e03346a780d504be09cc93d40d5813e03346a7927704ee4a42066c49f00ba027c066926d22aa002493b838f251e16542b98724819b127c02e809f02f609cc93382bd071e16541399267092e49bc2b78724812f016c76a407da4f249f4338925880cb00fc01d81290569018e6ab8c00803b008c00e826703c1017604f81ef02c200640388251018a192c02e806504f230bc0f495250dda2c5c03e806301c2401c2938baf0016021c0ce9309207a08dc1ec80da80c7027c031808da6c206b2031c09f04a201c40b086ed162e031461781ef04f20194326805d00c6192400a8605011a27d40b1816124ca05e415a408d818a296411e810080fb1bb4a92811900be06dc03e902f0c0a06b203ccacd0f86134c244811880cb058412880c500e2193402e8063013e0cbc19681b7044640bc7d9406386b6355c0f3890b01fe01e437280d480bb0944376809f2a4a03140f793450032058400a8279185e2c5c038864d161a03646008baf065e1a7c09383d9020100560b080c500e209443268649041616b4082950f00ca) (q (ReplayFast.packedGroup 6 0x7a4a648003000a06bc1e589e706fa4d8406581c8800f09440f494c902c2000c03186ed2a4a00140f780450a4e03840058087175e067400c903d0002020c1218ad127d200e44fe80f2800b0004104801104a207a4002811102c21bb458b8007001100160b082510022018c3768b17001207a404484f309da00140ed80bf00160f4401c94510dce0192004c1870212041a003c013010600440f7825103d205843768b1700c601149b0801706a2001c011800901121aa4790803b0a8a060200bc29900c9004e0f7801102c2020c12880630dda549404481e91e16002c30d802b003a08b400f85c925da150a004c16104a207bc00880630b761bb458b9525268a07a404480170012002c30d801d008e004a00bcb27167e4ad458d8b35144e1ca428280171641004e0f7801104a254949a28013001316ec12881610dda2c5c0f48725049601149b08009004201045338c0d1982049412790b480430adc55b8c4f025a35dc0928017a1ea060a009c161002203445e8401184a207bc0b080032a4a018c9a28011003213445cf80b7002e004c58a82911659005e05b81b51a51004e05b82b7005e380a008c2510cf100260048011249e08c47654011847e097c76740099d9a492c1329250800b13b49e68191017d000e104800182c20944002800103de000c119824d138a002418286ad246a0b5c6558297038e52b41af932911b6150c053837d15a10026001800104660024002824d00260044a18830305f6167c41e8622802707bc0018019014e0714097920701be566c56883cb002500460018093060a209405640098d3a000a002c00100060014004809100ad002600080030032040c06f80128003001400b81ef00221c9401085150012093c00087610d7a132c566873d104e0a9406987c3090e009444b8a1d0bfe0c5a012d14f22ae13ec8274009800a008428a87250022005c0f78027004a33046df807703ae08ac3e083a5229e4d840044025804200440f78025045601b2012c0110e4a151c01380050042145400b81ef0006024c01280550002069c648863103ae318c169892924f20eb48a7402583de0092013c005004214543928011002e07bc5588ab7008608ac2a380258f820e9493c8f3300b60742010c1ef000a006403d8b9b004a00840f7800500f600f2012c019000a01ec5cf40218006005c0088093000a4e442cc86eb00ce26cc20883850a9a559400092950472014a008c0170e4a00645d6801909a201040eb82ff008207bc002850100322ea42ff89130cea019c5ac812322b607a41d681ab0021005e02c80171022000c00c8012802f000c00c801713be004a00bc1890006024c00c8625002e009c0098021004a027405380a90156040c4be944527c207b40194027800a14540018019020e01a400940178006006408f8012800707bc001400fa5de4c04290910a8007000c1a28029026e02d407c80a1016600140b0942f0a9237ac04a86dd0caa00c42cf86270f12013c045800f0b960f4480a8e1b08d1003e00183450052009c09b80b3000a058407a80f9016a152404a8655006227f42cb804904a2028400b85bd001e01bc038400f8006001436e801900f6003a027c003068a00a40138137016600140b080f501f202d42a480950caa00c44fe85970b3e189c0248019051608e42e5804f07a1012638280028063000c1a28029004e04dc059800502c203d404a8c2b016a03e40d08c2f076a005c11b862912fe37ec14a857924ca3b4480792592296121414f8031028e02ba00bc00300921b74a0880168093000c0028afb003201ec0f24017800a000c2a4942f1bd6017c57d8417068a00a409b80b5082a30bc00c813f08e2007c227817f1585005602e8d94801304840228138800700540f78161000a000c03d8251042a002400b86eb007b048c0588e0e802f000c002807b0032003c00a8005000601ec2d58397002e0e8401e809501e500f610a8005012a4e2c9e640178032005a004c00500f60064041859702a240843848009002f221c7f74009803203cc9c593cd03d2023c3fe817f141d000e00a81ef04a2001400485970b5a000c15285148007005400485970b5a020c00181ef04a2001401e80e5044e40541e780ab1fde4e2c10981290a2a005c94a403d802a00240c5823d0399002600a821503de0944004803d00ea01c439e804880eb005410a81ef019e0af4102824880e307dc0878096807b002400282510a2a005410a81ef0146029458682bd0fd200040e181f4801300141288515002a05840f79361007a016ca2880dd101a355c7999517000201dc021800900f9000e001804080931fa45864003802a01242cb85ad010607bc128800500e2000ca0e801709d23fd40219087203a08f409e4003800601c600a80490b2e16b412881ef000a0064810841100022ea444f818080930bfc0b08019175a07bc00c8ba9009201c40b081ef04a217fc0ec824f00021cf44138e2a80e305840f782511aca30942ff81d9067a498c0ee929880930064002807b171d0056114801909a2001403d80710cde0124128801900f21bb403182bd00fe00544cd936102410056000800500f61bb415e866f075a07f40f7827900ea4d2c00a950a80eb52bc03a86711dbd01fe002825100f607bc0224079800a01e45e98049000a01ec03c803d0002002493d825700fd) (ReplayFast.packedGroup 5 0x7bc0ba8feb0a4e122c05c836101ae008c39d400584a2058400784eb02da0e1426c84db0c9e13cc001909f00320004005801f03de107c0d7801b00421bcc0ba8feb0b9a0fdc4138361020217bc3a04001802e000c007909f000a00640b08251003e003400080090022009407d8035004e09d456f85df01d2012c34692830cd20584128800f0076060c009804c804f009401a825103de1d7c01485df004d00a601280350032000c0b08251001e01cc1c2803f02da0dcc21785df02d10096001800f213e094400f81ef044e00943af802701ca045a013c16104a2003c100816726324c4c1188f14804b00140b08251003e003c17a87a509d6045c0b681df02520132008c0090006003c84f800500320584128825b00220094176823b01360ae40f38027005209d40f886bf127a0cfc15a81c10a823c64132931280530064186402785ea0d2c0b382552591009600481ef04a23ee4007800d0002001400f80fb199a1b84346401184a207bc00781fb010900260068001001e0014128801f03de132c0408fb9199a1b84004868d027100260f7825109963ee4007825b02c22b343e18081018e11840168e8d040203c4004400d8006003c84f800502c209440f7825d035a0a9c265891f04b6056c006846108ce0bd45268050800b09440f7800f000a0114046400181a218840004007800e07bc1ca800500220944012816104f100960c386ed03d22dcc00581ef0a4e00940dd81b900720a1c0b080050006181401080da804b07bc0058527205e1082008c395000a0042003c395000a001c008c3d904a21bb2003c3951f1a139c00280070042058406c800300320d640128011021a009c12883f71802008c06d81ef04f1009e1288384804b041c107849304a22c5a000c0ed000100861208000803f0264000401d8486000200bc2470001003e0308000800f001c005839501a2507c0f782510a4d001e00c8017000e0e949b08005003a06b42d185d5001d007600281070e2606b200bc18f1be5001e0029361000e06b2009c251025200ea008c25103d1001e003936109ce038423080c70e260d64004820e800f4d8400c84e70bbe10bc0c7820f000e168c007c0c70013053c07e826d001d001e9b081ad000b0004030808304a207a4a6486ed2a4a00140f7816100123c2c00384ed017e1364043895b00d608b4aa24007801209440f494c9000a043456880110012020c12881e9021a04240b086ed162e001410a80192992000c015825b000e186c3ac8ade8023020c12881e9001204240b086ed162e53247858019000a07bc2e7801106ea001a008c08301e62b42004c2070009001e003808304a2))) (q (ReplayFast.packedGroup 3 0x5c0048001000a0e54007800700060064068816104a2007c0f78421001a079c08a800b09da1d444a0854b0b72043400e80150d1a2012005c00f001200042108161000600340f38115000a0e5400581ef0c9e194c26d816d2a1e00b40cf81d52aae044a006c001000a0e5400c8251001e532c01c893d1be6061c0cd8e8c801300040028395001e001c001909f0032002c0b08251003e07bc0ba89a11fd6101499d80c706c20bd40048373299600e449e89bd18ca4ebc27680f1211900260c692c922ce05749624005801e000400280170845001600784f309d6136400c84db04a20fdc3a886f3000a0004005800302c2) (q (ReplayFast.packedGroup 1 0x2d240008b8f000a0a4401b400582c22e7c000c00302c200241ad8001001e0014003909f0032002c186801703e1002e0b080030002002406885d08013) (ReplayFast.packedGroup 0 0x10006006451640038032000405b80010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37491 : (runProg 6 (evenMask 217) (s37491,get4 s37491 0) p37491).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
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
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 54] [57] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 20] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [57] 0 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6665 := (m.poolC false [36, 51] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h66 h76 h82 h84 h96 h107 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u58 (R u57 Z2933 57) 58)
  have u49 := (R u58 (R u57 Z2935 57) 58)
  have u41 := (R u58 (R u57 Z2936 57) 58)
  have u25 := (R u58 (R u57 Z2937 57) 58)
  have u122 := (R u58 Z2965 58)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have good : Claims4 f s37491 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4012 u42 42) u76 76),Z7079,(R u1 Z4 1)⟩,⟨(R u65 Z853 65),Z4727,(R Z7658 u116 116),(R u65 Z853 65)⟩,⟨Z1837,(R Z5435 u96 96),Z1837,Z1837⟩,⟨Z2831,(R u58 Z6469 58),Z2831,Z2831⟩⟩,⟨⟨Z287,(R Z4270 u26 26),(R Z7252 u28 28),Z287⟩,⟨(R (R (R Z1102 u18 18) u30 30) u54 54),(R (R (R Z4859 u42 42) u76 76) u107 107),(R Z7755 u28 28),(R (R (R Z1102 u18 18) u30 30) u54 54)⟩,⟨(R u7 Z1993 7),Z5578,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u128 Z3244 128),Z6772,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z436,Z4420,Z7367,Z436⟩,⟨Z1385,(R Z5052 u60 60),(R Z7830 u116 116),Z1385⟩,⟨Z2242,(R Z5709 u42 42),Z2242,Z2242⟩,⟨Z3498,Z6865,Z3498,Z3498⟩⟩,⟨⟨Z654,(R Z4603 u107 107),Z7479,Z654⟩,⟨(R u65 Z1701 65),(R Z5362 u26 26),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2485,(R Z5821 u60 60),Z2485,Z2485⟩,⟨Z3738,Z6979,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4048 u76 76),Z7139,(R u65 Z28 65)⟩,⟨(R Z938 u20 20),(R Z4777 u76 76),(R Z7693 u28 28),(R Z938 u20 20)⟩,⟨(R Z1869 u116 116),(R (R Z5471 u42 42) u60 60),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2872,(R u58 Z6673 58),Z2872,Z2872⟩⟩,⟨⟨(R u71 Z320 71),(R Z4299 u26 26),Z7273,(R u71 Z320 71)⟩,⟨(R u71 Z1158 71),(R Z4885 u76 76),Z7772,(R u71 Z1158 71)⟩,⟨Z2031,(R (R Z5624 u96 96) u107 107),Z2031,Z2031⟩,⟨Z3319,Z6806,Z3319,Z3319⟩⟩,⟨⟨Z497,(R Z4452 u96 96),Z7396,Z497⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),Z5234,(R Z7852 u116 116),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,⟨Z2310,(R Z5752 u60 60),Z2310,Z2310⟩,⟨Z3545,Z6882,Z3545,Z3545⟩⟩,⟨⟨Z705,Z4635,Z7587,Z705⟩,⟨Z1750,(R (R Z5382 u26 26) u107 107),Z1750,Z1750⟩,⟨(R u121 Z2547 121),(R Z5850 u60 60),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3795,(R (R Z6999 u28 28) u116 116),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4107,(R Z7172 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1004 84),(R (R Z4800 u76 76) u96 96),Z7718,(R u84 Z1004 84)⟩,⟨Z1914,(R (R Z5497 u50 50) u60 60),Z1914,Z1914⟩,⟨(R u128 Z2913 128),Z6731,(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4334 u107 107),(R Z7290 u116 116),(R u7 Z337 7)⟩,⟨(R u84 Z1215 84),(R (R Z4939 u26 26) u96 96),(R Z7789 u116 116),(R u84 Z1215 84)⟩,⟨Z2069,(R Z5651 u96 96),Z2069,Z2069⟩,⟨Z3376,Z6826,Z3376,Z3376⟩⟩,⟨⟨Z551,Z4498,Z7439,Z551⟩,⟨Z1566,(R (R Z5301 u50 50) u60 60),Z1566,Z1566⟩,⟨Z2402,(R (R Z5776 u42 42) u50 50),Z2402,Z2402⟩,⟨Z3611,Z6910,Z3611,Z3611⟩⟩,⟨⟨(R u71 Z745 71),Z4664,Z7613,(R u71 Z745 71)⟩,⟨Z1787,(R Z5399 u26 26),Z1787,Z1787⟩,⟨Z2657,(R Z5868 u60 60),Z2657,Z2657⟩,⟨Z3854,Z7022,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4228,Z7218,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1054,(R (R Z4834 u76 76) u96 96),(R Z7738 u28 28),Z1054⟩,⟨Z1951,(R (R Z5519 u60 60) u96 96),Z1951,Z1951⟩,⟨(R u121 Z3059 121),(R Z6754 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4379,Z7338,(R u71 Z369 71)⟩,⟨Z1317,(R Z4987 u96 96),Z7809,Z1317⟩,⟨(R Z2131 u107 107),(R Z5679 u107 107),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3430,Z6849,Z3430,Z3430⟩⟩,⟨⟨Z628,(R (R Z4554 u42 42) u107 107),Z7456,Z628⟩,⟨(R Z1604 u96 96),(R (R Z5340 u26 26) u96 96),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R Z2448 u107 107),(R (R Z5796 u50 50) u107 107),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3663,(R Z6936 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z788,Z4695,Z7634,Z788⟩,⟨Z1821,(R Z5416 u26 26),Z1821,Z1821⟩,⟨(R (R (R Z2741 u49 49) u54 54) u61 61),(R u58 Z6217 58),(R (R (R Z2741 u49 49) u54 54) u61 61),(R (R (R Z2741 u49 49) u54 54) u61 61)⟩,⟨(R Z3966 u60 60),Z7050,(R Z3966 u60 60),(R Z3966 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4022 u76 76),Z7112,(R u1 Z11 1)⟩,⟨(R u84 (R u82 Z892 82) 84),(R Z4734 u76 76),Z7668,(R u84 (R u82 Z892 82) 84)⟩,⟨Z1848,(R Z5439 u96 96),Z1848,Z1848⟩,⟨Z2836,(R u58 (R Z6545 u28 28) 58),Z2836,Z2836⟩⟩,⟨⟨(R Z294 u66 66),(R (R Z4278 u26 26) u107 107),(R Z7256 u28 28),(R Z294 u66 66)⟩,⟨(R u82 Z1114 82),(R (R Z4865 u42 42) u76 76),(R Z7760 u28 28),(R u82 Z1114 82)⟩,⟨(R u71 Z2007 71),(R Z5587 u96 96),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3256,Z6776,Z3256,Z3256⟩⟩,⟨⟨(R (R Z464 u26 26) u42 42),(R (R Z4430 u42 42) u96 96),Z7378,(R (R Z464 u26 26) u42 42)⟩,⟨Z1390,(R (R Z5198 u26 26) u42 42),Z7834,Z1390⟩,⟨Z2260,(R Z5718 u107 107),Z2260,Z2260⟩,⟨Z3505,Z6869,Z3505,Z3505⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4616 u60 60) u107 107),Z7483,(R (R Z676 u30 30) u46 46)⟩,⟨Z1712,(R Z5369 u26 26),Z1712,Z1712⟩,⟨Z2489,(R Z5827 u50 50),Z2489,Z2489⟩,⟨Z3753,Z6983,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4067,Z7154,(R u65 Z32 65)⟩,⟨(R u84 Z944 84),(R (R Z4787 u26 26) u76 76),Z7698,(R u84 Z944 84)⟩,⟨Z1893,(R Z5480 u107 107),Z1893,Z1893⟩,⟨Z2876,(R u58 Z6705 58),Z2876,Z2876⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4308 u26 26) u60 60),Z7277,(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),(R (R Z4889 u50 50) u76 76),Z7776,(R u71 Z1167 71)⟩,⟨Z2041,(R Z5633 u96 96),Z2041,Z2041⟩,⟨Z3333,Z6810,Z3333,Z3333⟩⟩,⟨⟨Z515,(R Z4460 u96 96),Z7420,Z515⟩,⟨Z1487,(R Z5262 u50 50),Z1487,Z1487⟩,⟨(R (R (R Z2320 u41 41) u46 46) u61 61),(R (R Z5758 u42 42) u107 107),(R (R (R Z2320 u41 41) u46 46) u61 61),(R (R (R Z2320 u41 41) u46 46) u61 61)⟩,⟨Z3572,Z6889,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z714 7),(R Z4642 u60 60),(R Z7593 u28 28),(R u7 Z714 7)⟩,⟨(R Z1761 u66 66),(R (R Z5387 u26 26) u107 107),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2556,(R Z5854 u50 50),Z2556,Z2556⟩,⟨Z3803,Z7005,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4120,Z7185,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z4805 u76 76),Z7722,(R (R u84 Z1021 84) u116 116)⟩,⟨Z1922,(R Z5504 u60 60),Z1922,Z1922⟩,⟨(R u121 Z2955 121),(R Z6738 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4348 u50 50),Z7295,(R u7 Z341 7)⟩,⟨(R Z1232 u96 96),(R (R Z4950 u26 26) u60 60),(R Z7794 u116 116),(R Z1232 u96 96)⟩,⟨Z2075,(R Z5661 u60 60),Z2075,Z2075⟩,⟨Z3385,Z6833,Z3385,Z3385⟩⟩,⟨⟨Z559,(R Z4519 u107 107),Z7443,Z559⟩,⟨Z1579,(R (R Z5317 u26 26) u42 42),Z1579,Z1579⟩,⟨Z2409,(R (R Z5781 u42 42) u60 60),Z2409,Z2409⟩,⟨Z3617,Z6916,Z3617,Z3617⟩⟩,⟨⟨(R u71 Z751 71),Z4671,Z7617,(R u71 Z751 71)⟩,⟨Z1792,(R (R Z5403 u26 26) u50 50),Z1792,Z1792⟩,⟨(R Z2661 u116 116),(R u58 Z6005 58),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3875,Z7026,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4240,Z7224,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1064,(R Z4838 u76 76),(R Z7742 u28 28),Z1064⟩,⟨(R (R Z1971 u110 110) u118 118),Z5539,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z3107,Z6758,Z3107,Z3107⟩⟩,⟨⟨(R u1 Z389 1),Z4392,Z7342,(R u1 Z389 1)⟩,⟨Z1341,Z4995,Z7818,Z1341⟩,⟨Z2177,Z5692,Z2177,Z2177⟩,⟨Z3445,Z6853,Z3445,Z3445⟩⟩,⟨⟨Z635,(R Z4571 u42 42),Z7461,Z635⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5345 u26 26) u96 96),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2452 u107 107),(R Z5801 u107 107),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3670,Z6943,Z3670,Z3670⟩⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R Z4702 u60 60),(R Z7645 u28 28),(R (R Z807 u76 76) u96 96)⟩,⟨Z1825,Z5420,Z1825,Z1825⟩,⟨Z2758,(R u58 Z6273 58),Z2758,Z2758⟩,⟨(R Z3984 u76 76),Z7056,(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4028 u50 50) u76 76),(R Z7129 u28 28),(R u1 Z15 1)⟩,⟨(R u82 Z899 82),(R (R Z4742 u76 76) u107 107),Z7675,(R u82 Z899 82)⟩,⟨Z1855,(R Z5452 u60 60),Z1855,Z1855⟩,⟨Z2855,(R u58 Z6577 58),Z2855,Z2855⟩⟩,⟨⟨(R u7 Z302 7),(R Z4284 u26 26),Z7262,(R u7 Z302 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z4874 u60 60) u76 76) u107 107),(R (R Z7764 u28 28) u116 116),(R u7 Z1135 7)⟩,⟨(R u71 Z2016 71),(R Z5605 u96 96),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u128 (R u126 Z3292 126) 128),Z6784,(R u128 (R u126 Z3292 126) 128),(R u128 (R u126 Z3292 126) 128)⟩⟩,⟨⟨Z485,(R Z4439 u96 96),Z7384,Z485⟩,⟨(R u84 Z1422 84),Z5208,Z7841,(R u84 Z1422 84)⟩,⟨Z2285,Z5734,Z2285,Z2285⟩,⟨Z3521,Z6873,Z3521,Z3521⟩⟩,⟨⟨Z680,Z4622,Z7487,Z680⟩,⟨(R (R Z1736 u42 42) u50 50),(R (R Z5374 u26 26) u42 42),(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,⟨(R u128 Z2499 128),(R Z5837 u60 60),(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3758,(R Z6990 u116 116),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4087 u107 107),Z7159,(R u1 Z37 1)⟩,⟨(R u84 Z950 84),(R (R Z4792 u26 26) u76 76),(R Z7703 u116 116),(R u84 Z950 84)⟩,⟨Z1898,(R Z5488 u50 50),Z1898,Z1898⟩,⟨Z2885,Z6715,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z329 71),Z4315,(R Z7281 u116 116),(R u71 Z329 71)⟩,⟨(R u71 Z1174 71),(R Z4895 u76 76),(R Z7780 u116 116),(R u71 Z1174 71)⟩,⟨Z2053,(R Z5637 u96 96),Z2053,Z2053⟩,⟨Z3352,Z6814,Z3352,Z3352⟩⟩,⟨⟨(R Z540 u76 76),(R Z4467 u96 96),(R Z7424 u28 28),(R Z540 u76 76)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5275 u42 42) u60 60),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2336,(R Z5763 u42 42),Z2336,Z2336⟩,⟨Z3591,Z6895,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z722 7),(R Z4651 u50 50),Z7598,(R u7 Z722 7)⟩,⟨Z1766,(R (R Z5391 u26 26) u50 50),Z1766,Z1766⟩,⟨Z2619,(R (R Z5858 u50 50) u60 60),Z2619,Z2619⟩,⟨Z3821,Z7009,Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z163,(R Z4203 u96 96),Z7193,Z163⟩,⟨Z1032,(R (R Z4813 u76 76) u96 96),(R Z7728 u116 116),Z1032⟩,⟨Z1928,(R Z5508 u60 60),Z1928,Z1928⟩,⟨(R u121 Z2962 121),Z6744,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4359,Z7301,(R u71 Z361 71)⟩,⟨(R u121 Z1271 121),Z4965,Z7798,(R u121 Z1271 121)⟩,⟨Z2080,(R (R Z5666 u42 42) u50 50),Z2080,Z2080⟩,⟨Z3413,(R Z6839 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z599,(R Z4532 u50 50),(R Z7447 u28 28),Z599⟩,⟨Z1594,(R Z5324 u26 26),Z1594,Z1594⟩,⟨Z2423,(R Z5785 u42 42),Z2423,Z2423⟩,⟨Z3633,(R Z6922 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z771,(R Z4680 u50 50),Z7622,Z771⟩,⟨(R Z1813 u107 107),(R (R Z5407 u26 26) u50 50),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2665,(R u58 Z6057 58),Z2665,Z2665⟩,⟨Z3883,(R Z7036 u116 116),Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z261,Z4252,(R Z7238 u28 28),Z261⟩,⟨Z1073,(R (R Z4843 u50 50) u76 76),(R (R Z7746 u28 28) u116 116),Z1073⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5550 u42 42),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z3231,(R Z6762 u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z418 65),Z4403,(R Z7351 u116 116),(R u65 Z418 65)⟩,⟨Z1370,(R Z5036 u50 50),Z7822,Z1370⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5700 u60 60),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3451,Z6857,Z3451,Z3451⟩⟩,⟨⟨Z644,(R Z4591 u107 107),Z7469,Z644⟩,⟨(R u1 Z1666 1),(R (R (R Z5350 u26 26) u60 60) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2461,(R Z5810 u107 107),Z2461,Z2461⟩,⟨Z3679,Z6968,Z3679,Z3679⟩⟩,⟨⟨Z811,Z4708,(R Z7649 u28 28),Z811⟩,⟨Z1829,Z5424,Z1829,Z1829⟩,⟨(R (R Z2767 u118 118) u125 125),(R u58 Z6313 58),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨(R Z3995 u76 76),Z7062,(R Z3995 u76 76),(R Z3995 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4042 u60 60) u76 76),(R Z7133 u28 28),(R u65 Z24 65)⟩,⟨(R u82 Z908 82),(R Z4748 u76 76),(R Z7688 u28 28),(R u82 Z908 82)⟩,⟨(R Z1865 u116 116),Z5463,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2862,(R (R u58 Z6621 58) u116 116),Z2862,Z2862⟩⟩,⟨⟨(R u7 Z315 7),(R Z4294 u26 26),Z7266,(R u7 Z315 7)⟩,⟨(R u7 Z1143 7),(R (R Z4881 u60 60) u76 76),(R (R Z7768 u28 28) u116 116),(R u7 Z1143 7)⟩,⟨(R u71 Z2022 71),(R (R (R Z5615 u42 42) u60 60) u96 96),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u128 (R u126 Z3304 126) 128),Z6788,(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨(R Z491 u66 66),(R (R Z4447 u50 50) u96 96),Z7388,(R Z491 u66 66)⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z5220 u60 60),(R Z7846 u116 116),(R (R Z1443 u76 76) u96 96)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z5742 u50 50),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3528,Z6878,Z3528,Z3528⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4627 u50 50),Z7577,(R (R Z701 u94 94) u110 110)⟩,⟨Z1743,(R (R Z5378 u26 26) u42 42),Z1743,Z1743⟩,⟨(R u121 Z2538 121),(R Z5842 u50 50),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3763,(R Z6995 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4099 u50 50),(R Z7165 u116 116),(R u1 Z44 1)⟩,⟨(R u84 (R u82 Z997 82) 84),(R (R Z4796 u26 26) u76 76),Z7713,(R u84 (R u82 Z997 82) 84)⟩,⟨Z1905,Z5493,Z1905,Z1905⟩,⟨(R (R Z2900 u54 54) u64 64),Z6724,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4320 u96 96),(R Z7285 u116 116),(R u71 Z333 71)⟩,⟨(R Z1203 u20 20),(R (R Z4903 u60 60) u76 76),Z7784,(R Z1203 u20 20)⟩,⟨Z2059,(R Z5644 u96 96),Z2059,Z2059⟩,⟨Z3359,(R Z6819 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R Z545 u107 107),Z4484,(R Z7434 u28 28),(R Z545 u107 107)⟩,⟨Z1554,(R Z5290 u60 60),Z1554,Z1554⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z5772 u42 42) u60 60),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3596,Z6905,Z3596,Z3596⟩⟩,⟨⟨(R u71 Z736 71),Z4656,(R Z7603 u116 116),(R u71 Z736 71)⟩,⟨Z1771,(R (R Z5395 u26 26) u60 60),Z1771,Z1771⟩,⟨Z2651,(R (R Z5862 u50 50) u60 60),Z2651,Z2651⟩,⟨Z3827,Z7018,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4219 u107 107),Z7199,(R u84 Z186 84)⟩,⟨Z1046,(R (R (R Z4829 u76 76) u96 96) u107 107),(R Z7734 u28 28),Z1046⟩,⟨(R Z1946 u46 46),(R (R Z5512 u96 96) u107 107),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u121 Z3046 121),Z6748,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4367,Z7332,(R u71 Z365 71)⟩,⟨(R u121 Z1279 121),(R Z4979 u96 96),Z7802,(R u121 Z1279 121)⟩,⟨(R u121 Z2117 121),(R Z5671 u42 42),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3424,(R Z6844 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z621,Z4543,(R (R Z7451 u28 28) u116 116),Z621⟩,⟨(R Z1600 u96 96),(R (R Z5331 u26 26) u107 107),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2430,(R (R Z5790 u50 50) u107 107),Z2430,Z2430⟩,⟨Z3645,Z6929,Z3645,Z3645⟩⟩,⟨⟨Z779,(R (R Z4688 u50 50) u60 60),Z7627,Z779⟩,⟨(R Z1817 u107 107),(R Z5412 u26 26),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2691 u20 20) u60 60),(R u58 Z6089 58),(R (R Z2691 u20 20) u60 60),(R (R Z2691 u20 20) u60 60)⟩,⟨(R Z3895 u76 76),(R Z7043 u28 28),(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨Z268,(R (R Z4262 u26 26) u96 96),(R Z7248 u28 28),Z268⟩,⟨Z1079,(R Z4852 u76 76),(R Z7751 u28 28),Z1079⟩,⟨(R u7 Z1986 7),(R Z5564 u60 60),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6767,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4411,(R Z7357 u28 28),(R u65 Z427 65)⟩,⟨Z1378,(R Z5040 u60 60),Z7826,Z1378⟩,⟨Z2198,Z5704,Z2198,Z2198⟩,⟨Z3458,(R Z6861 u116 116),Z3458,Z3458⟩⟩,⟨⟨Z650,(R Z4596 u107 107),Z7473,Z650⟩,⟨(R u65 Z1694 65),(R Z5355 u26 26),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z5816 u60 60) u107 107),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3722,Z6973,Z3722,Z3722⟩⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R Z4716 u60 60),Z7653,(R u82 (R u65 Z845 65) 82)⟩,⟨Z1833,(R Z5431 u96 96),Z1833,Z1833⟩,⟨Z2825,(R u58 Z6337 58),Z2825,Z2825⟩,⟨(R (R Z4000 u76 76) u96 96),Z7073,(R (R Z4000 u76 76) u96 96),(R (R Z4000 u76 76) u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4014 u76 76) u107 107),(R Z7080 u116 116),(R u1 Z5 1)⟩,⟨(R u65 Z854 65),Z4728,Z7659,(R u65 Z854 65)⟩,⟨Z1838,(R Z5436 u96 96),Z1838,Z1838⟩,⟨Z2832,(R u58 Z6497 58),Z2832,Z2832⟩⟩,⟨⟨Z288,(R Z4271 u26 26),(R Z7253 u28 28),Z288⟩,⟨(R u82 Z1103 82),(R (R Z4860 u42 42) u76 76),(R Z7756 u28 28),(R u82 Z1103 82)⟩,⟨(R u7 Z1995 7),Z5580,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u128 Z3245 128),Z6773,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z440,(R Z4422 u96 96),Z7369,Z440⟩,⟨Z1386,(R Z5054 u60 60),Z7831,Z1386⟩,⟨Z2247,(R Z5710 u42 42),Z2247,Z2247⟩,⟨Z3500,Z6866,Z3500,Z3500⟩⟩,⟨⟨Z657,(R Z4607 u107 107),Z7480,Z657⟩,⟨(R u65 Z1703 65),(R (R Z5363 u26 26) u42 42),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u128 Z2486 128),(R Z5824 u50 50),(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3739,(R Z6980 u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4059 u26 26),(R Z7143 u116 116),(R u65 Z29 65)⟩,⟨(R Z940 u20 20),(R (R Z4778 u50 50) u76 76),(R Z7694 u28 28),(R Z940 u20 20)⟩,⟨(R Z1870 u116 116),(R Z5472 u42 42),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2873,(R u58 Z6677 58),Z2873,Z2873⟩⟩,⟨⟨(R u71 Z321 71),(R Z4303 u26 26),Z7274,(R u71 Z321 71)⟩,⟨(R u71 Z1161 71),(R Z4886 u76 76),Z7773,(R u71 Z1161 71)⟩,⟨Z2035,(R (R Z5626 u50 50) u96 96),Z2035,Z2035⟩,⟨Z3321,Z6807,Z3321,Z3321⟩⟩,⟨⟨Z499,(R Z4455 u96 96),(R Z7413 u28 28),Z499⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5240 u96 96),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R (R Z2316 u41 41) u46 46) u61 61),(R (R Z5753 u42 42) u107 107),(R (R (R Z2316 u41 41) u46 46) u61 61),(R (R (R Z2316 u41 41) u46 46) u61 61)⟩,⟨Z3546,(R Z6883 u116 116),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z707 7),Z4636,(R Z7588 u28 28),(R u7 Z707 7)⟩,⟨Z1752,(R (R Z5383 u26 26) u107 107),Z1752,Z1752⟩,⟨(R u121 Z2548 121),Z5851,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3799,(R Z7000 u28 28),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4111,Z7173,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 (R u82 Z1007 82) 84),(R Z4801 u76 76),Z7719,(R u84 (R u82 Z1007 82) 84)⟩,⟨Z1919,(R Z5498 u50 50),Z1919,Z1919⟩,⟨Z2914,Z6732,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z338 7),Z4342,Z7291,(R u7 Z338 7)⟩,⟨(R u84 Z1220 84),(R Z4941 u26 26),Z7791,(R u84 Z1220 84)⟩,⟨Z2070,(R (R Z5652 u60 60) u96 96),Z2070,Z2070⟩,⟨Z3378,Z6830,Z3378,Z3378⟩⟩,⟨⟨Z553,Z4502,Z7440,Z553⟩,⟨Z1574,(R Z5302 u50 50),Z1574,Z1574⟩,⟨Z2403,(R (R (R Z5777 u42 42) u50 50) u60 60),Z2403,Z2403⟩,⟨Z3613,Z6911,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z746 71),(R Z4666 u60 60),Z7614,(R u71 Z746 71)⟩,⟨Z1788,(R Z5400 u26 26),Z1788,Z1788⟩,⟨Z2658,(R Z5869 u60 60),Z2658,Z2658⟩,⟨Z3861,Z7023,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4232 u50 50),Z7220,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1056,(R (R Z4835 u76 76) u96 96),(R (R Z7739 u28 28) u116 116),Z1056⟩,⟨Z1954,Z5521,Z1954,Z1954⟩,⟨(R Z3069 u107 107),Z6755,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4387 u107 107),Z7339,(R u71 Z370 71)⟩,⟨(R u82 Z1322 82),(R Z4988 u96 96),(R Z7810 u116 116),(R u82 Z1322 82)⟩,⟨Z2164,Z5680,Z2164,Z2164⟩,⟨Z3434,Z6850,Z3434,Z3434⟩⟩,⟨⟨Z629,(R (R Z4556 u42 42) u107 107),Z7457,Z629⟩,⟨Z1605,(R (R (R Z5342 u26 26) u42 42) u96 96),Z1605,Z1605⟩,⟨(R Z2449 u107 107),(R Z5797 u107 107),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3665,Z6937,Z3665,Z3665⟩⟩,⟨⟨Z799,Z4696,Z7636,Z799⟩,⟨Z1822,(R (R Z5417 u26 26) u60 60),Z1822,Z1822⟩,⟨(R (R Z2743 u54 54) u61 61),(R u58 Z6245 58),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨(R Z3974 u76 76),(R Z7051 u116 116),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4023 u76 76),(R Z7116 u116 116),(R u1 Z12 1)⟩,⟨(R u84 (R u82 Z894 82) 84),(R Z4736 u76 76),Z7672,(R u84 (R u82 Z894 82) 84)⟩,⟨Z1849,(R (R Z5441 u60 60) u96 96),Z1849,Z1849⟩,⟨Z2848,(R u58 (R Z6549 u28 28) 58),Z2848,Z2848⟩⟩,⟨⟨(R Z295 u66 66),(R (R Z4280 u26 26) u107 107),Z7258,(R Z295 u66 66)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R (R Z4866 u42 42) u60 60) u76 76),(R (R Z7761 u28 28) u116 116),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u71 Z2010 71),(R (R Z5596 u60 60) u96 96),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3257,(R Z6777 u116 116),Z3257,Z3257⟩⟩,⟨⟨Z472,(R (R Z4434 u96 96) u107 107),(R Z7381 u116 116),Z472⟩,⟨Z1391,(R Z5201 u26 26),(R Z7835 u116 116),Z1391⟩,⟨Z2279,(R (R Z5723 u60 60) u107 107),Z2279,Z2279⟩,⟨Z3506,Z6870,Z3506,Z3506⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4618 u107 107),(R Z7484 u116 116),(R (R Z677 u30 30) u46 46)⟩,⟨Z1713,(R Z5370 u26 26),Z1713,Z1713⟩,⟨(R u128 Z2490 128),Z5831,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3754,Z6985,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4071 u96 96),Z7155,(R u65 Z33 65)⟩,⟨(R u84 Z945 84),(R (R Z4788 u26 26) u76 76),Z7699,(R u84 Z945 84)⟩,⟨Z1894,Z5485,Z1894,Z1894⟩,⟨Z2877,(R (R u58 Z6709 58) u116 116),Z2877,Z2877⟩⟩,⟨⟨(R u71 Z326 71),(R Z4310 u26 26),Z7278,(R u71 Z326 71)⟩,⟨(R u71 Z1169 71),(R (R Z4891 u50 50) u76 76),Z7777,(R u71 Z1169 71)⟩,⟨Z2042,(R Z5634 u96 96),Z2042,Z2042⟩,⟨Z3335,Z6811,Z3335,Z3335⟩⟩,⟨⟨Z518,(R (R Z4462 u60 60) u96 96),(R Z7421 u116 116),Z518⟩,⟨Z1490,(R Z5266 u60 60),Z1490,Z1490⟩,⟨(R (R Z2321 u41 41) u61 61),(R (R (R Z5759 u42 42) u60 60) u107 107),(R (R Z2321 u41 41) u61 61),(R (R Z2321 u41 41) u61 61)⟩,⟨Z3574,(R Z6891 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z716 7),(R Z4644 u60 60),(R Z7594 u28 28),(R u7 Z716 7)⟩,⟨(R Z1762 u66 66),(R (R (R Z5388 u26 26) u60 60) u107 107),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u82 Z2596 82),(R (R Z5855 u50 50) u60 60),(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3806,Z7006,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4191 u26 26),Z7189,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1023,(R Z4806 u76 76),Z7723,Z1023⟩,⟨Z1923,Z5505,Z1923,Z1923⟩,⟨(R u121 Z2956 121),Z6741,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4350,(R Z7297 u28 28),(R u7 Z342 7)⟩,⟨(R u121 Z1265 121),Z4952,Z7795,(R u121 Z1265 121)⟩,⟨Z2077,(R (R Z5663 u42 42) u107 107),Z2077,Z2077⟩,⟨Z3386,Z6834,Z3386,Z3386⟩⟩,⟨⟨Z561,Z4523,(R Z7444 u28 28),Z561⟩,⟨Z1590,(R Z5319 u26 26),Z1590,Z1590⟩,⟨Z2412,(R Z5782 u42 42),Z2412,Z2412⟩,⟨Z3618,Z6919,Z3618,Z3618⟩⟩,⟨⟨Z754,Z4672,Z7618,Z754⟩,⟨Z1794,(R (R Z5404 u26 26) u50 50),Z1794,Z1794⟩,⟨(R Z2662 u116 116),(R (R u58 Z6021 58) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3880,Z7031,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4244,(R Z7225 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1067,(R (R Z4839 u42 42) u76 76),(R Z7743 u28 28),Z1067⟩,⟨(R Z1973 u118 118),(R Z5540 u60 60),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u128 Z3116 128),Z6759,(R u128 Z3116 128),(R u128 Z3116 128)⟩⟩,⟨⟨(R u1 Z392 1),Z4396,Z7344,(R u1 Z392 1)⟩,⟨Z1358,(R Z5000 u60 60),Z7819,Z1358⟩,⟨(R (R Z2183 u110 110) u122 122),(R (R Z5696 u50 50) u60 60),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3446,(R Z6854 u116 116),Z3446,Z3446⟩⟩,⟨⟨Z637,(R (R Z4582 u42 42) u60 60),Z7464,Z637⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5346 u26 26) u50 50) u96 96),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2453 u107 107),(R (R Z5804 u50 50) u107 107),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3671,Z6959,Z3671,Z3671⟩⟩,⟨⟨(R Z808 u96 96),(R Z4703 u60 60),(R Z7646 u28 28),(R Z808 u96 96)⟩,⟨Z1826,(R Z5421 u42 42),Z1826,Z1826⟩,⟨Z2761,(R u58 Z6289 58),Z2761,Z2761⟩,⟨(R (R Z3986 u26 26) u76 76),(R Z7058 u28 28),(R (R Z3986 u26 26) u76 76),(R (R Z3986 u26 26) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4030 u76 76),(R Z7130 u28 28),(R u1 Z16 1)⟩,⟨(R u84 (R u82 Z901 82) 84),(R (R Z4745 u50 50) u76 76),(R Z7676 u116 116),(R u84 (R u82 Z901 82) 84)⟩,⟨Z1857,Z5453,Z1857,Z1857⟩,⟨Z2856,(R u58 Z6585 58),Z2856,Z2856⟩⟩,⟨⟨(R u7 Z306 7),(R Z4286 u26 26),(R Z7263 u116 116),(R u7 Z306 7)⟩,⟨(R u7 Z1137 7),(R (R Z4875 u76 76) u107 107),(R Z7765 u28 28),(R u7 Z1137 7)⟩,⟨(R u71 Z2018 71),(R (R Z5606 u60 60) u96 96),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u128 (R u126 Z3293 126) 128),Z6785,(R u128 (R u126 Z3293 126) 128),(R u128 (R u126 Z3293 126) 128)⟩⟩,⟨⟨(R (R Z487 u66 66) u76 76),(R Z4440 u96 96),Z7385,(R (R Z487 u66 66) u76 76)⟩,⟨Z1424,(R Z5209 u96 96),Z7843,Z1424⟩,⟨(R Z2289 u107 107),(R Z5736 u60 60),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3522,Z6874,Z3522,Z3522⟩⟩,⟨⟨Z683,Z4623,(R Z7488 u116 116),Z683⟩,⟨Z1739,(R (R Z5375 u26 26) u42 42),Z1739,Z1739⟩,⟨(R u128 Z2500 128),(R Z5839 u50 50),(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3759,(R Z6992 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4088 u107 107),(R Z7161 u116 116),(R u1 Z39 1)⟩,⟨(R u84 Z952 84),(R (R (R Z4793 u26 26) u50 50) u76 76),Z7705,(R u84 Z952 84)⟩,⟨Z1899,Z5489,Z1899,Z1899⟩,⟨Z2888,Z6716,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z330 71),Z4316,Z7282,(R u71 Z330 71)⟩,⟨(R u71 Z1175 71),(R (R Z4899 u60 60) u76 76),Z7781,(R u71 Z1175 71)⟩,⟨Z2054,(R (R Z5640 u50 50) u96 96),Z2054,Z2054⟩,⟨Z3353,Z6815,Z3353,Z3353⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4468 u96 96),Z7425,(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5283 u60 60) u107 107),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2339,(R Z5764 u42 42),Z2339,Z2339⟩,⟨Z3593,Z6897,Z3593,Z3593⟩⟩,⟨⟨(R u7 Z723 7),(R Z4652 u50 50),Z7599,(R u7 Z723 7)⟩,⟨Z1767,(R Z5392 u26 26),Z1767,Z1767⟩,⟨Z2620,(R Z5859 u50 50),Z2620,Z2620⟩,⟨Z3823,(R Z7014 u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4204 u96 96),Z7195,(R Z164 u20 20)⟩,⟨Z1038,(R (R Z4824 u60 60) u76 76),(R Z7730 u116 116),Z1038⟩,⟨Z1931,(R Z5509 u96 96),Z1931,Z1931⟩,⟨(R u121 Z2963 121),Z6745,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4362 u60 60),Z7325,(R u71 Z362 71)⟩,⟨(R u121 Z1274 121),(R Z4966 u96 96),Z7799,(R u121 Z1274 121)⟩,⟨Z2081,(R Z5668 u42 42),Z2081,Z2081⟩,⟨Z3415,(R Z6840 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z609,Z4535,(R Z7448 u28 28),Z609⟩,⟨Z1595,(R (R Z5325 u26 26) u60 60),Z1595,Z1595⟩,⟨Z2426,(R (R Z5786 u42 42) u60 60),Z2426,Z2426⟩,⟨Z3641,Z6923,Z3641,Z3641⟩⟩,⟨⟨Z774,(R Z4682 u50 50),Z7623,Z774⟩,⟨Z1814,(R Z5408 u26 26),Z1814,Z1814⟩,⟨Z2672,(R u58 Z6065 58),Z2672,Z2672⟩,⟨Z3884,Z7037,Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z262,(R Z4254 u26 26),Z7239,Z262⟩,⟨Z1074,(R Z4846 u76 76),(R Z7747 u28 28),Z1074⟩,⟨Z1977,(R Z5556 u107 107),Z1977,Z1977⟩,⟨(R (R (R Z3232 u59 59) u61 61) u64 64),Z6763,(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4404,Z7352,(R u65 Z421 65)⟩,⟨Z1373,Z5037,Z7823,Z1373⟩,⟨(R (R Z2188 u110 110) u122 122),Z5701,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3452,Z6858,Z3452,Z3452⟩⟩,⟨⟨Z646,(R Z4592 u107 107),Z7470,Z646⟩,⟨(R u1 Z1672 1),(R Z5352 u26 26),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2463,(R (R Z5812 u60 60) u107 107),Z2463,Z2463⟩,⟨Z3689,(R Z6969 u116 116),Z3689,Z3689⟩⟩,⟨⟨(R u1 Z823 1),Z4711,(R (R Z7650 u28 28) u116 116),(R u1 Z823 1)⟩,⟨Z1830,(R Z5425 u50 50),Z1830,Z1830⟩,⟨(R (R Z2769 u118 118) u125 125),(R u58 Z6321 58),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨(R Z3996 u76 76),Z7064,(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4044 u60 60) u76 76),(R Z7134 u28 28),(R u65 Z25 65)⟩,⟨(R u82 (R Z915 u66 66) 82),(R (R Z4749 u60 60) u76 76),(R Z7690 u28 28),(R u82 (R Z915 u66 66) 82)⟩,⟨Z1866,(R (R Z5464 u42 42) u107 107),Z1866,Z1866⟩,⟨Z2863,(R (R u58 Z6645 58) u116 116),Z2863,Z2863⟩⟩,⟨⟨(R u7 Z317 7),(R Z4295 u26 26),Z7267,(R u7 Z317 7)⟩,⟨(R u7 Z1145 7),(R Z4882 u76 76),Z7769,(R u7 Z1145 7)⟩,⟨(R u71 Z2023 71),(R (R Z5616 u42 42) u96 96),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u128 (R Z3315 u96 96) 128),Z6789,(R u128 (R Z3315 u96 96) 128),(R u128 (R Z3315 u96 96) 128)⟩⟩,⟨⟨(R (R Z492 u66 66) u76 76),(R (R Z4448 u50 50) u96 96),Z7389,(R (R Z492 u66 66) u76 76)⟩,⟨Z1447,Z5221,Z7847,Z1447⟩,⟨(R (R Z2293 u76 76) u107 107),Z5744,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3531,(R Z6879 u116 116),Z3531,Z3531⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4628 u50 50),Z7581,(R (R Z702 u94 94) u110 110)⟩,⟨Z1744,(R (R Z5379 u26 26) u42 42),Z1744,Z1744⟩,⟨(R u121 Z2541 121),Z5844,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3764,(R Z6996 u28 28),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z88,(R Z4100 u50 50),Z7167,Z88⟩,⟨(R u84 (R u82 Z998 82) 84),(R (R (R Z4797 u26 26) u60 60) u76 76),Z7714,(R u84 (R u82 Z998 82) 84)⟩,⟨Z1908,(R Z5494 u50 50),Z1908,Z1908⟩,⟨(R (R Z2902 u54 54) u64 64),Z6725,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z334,Z4322,Z7287,Z334⟩,⟨(R Z1205 u20 20),(R Z4924 u96 96),(R Z7785 u116 116),(R Z1205 u20 20)⟩,⟨Z2062,(R Z5646 u96 96),Z2062,Z2062⟩,⟨Z3372,Z6820,Z3372,Z3372⟩⟩,⟨⟨Z547,Z4486,Z7435,Z547⟩,⟨Z1557,(R Z5292 u50 50),Z1557,Z1557⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5773 u42 42),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3608,(R Z6907 u28 28),Z3608,Z3608⟩⟩,⟨⟨(R u71 Z739 71),Z4659,Z7604,(R u71 Z739 71)⟩,⟨Z1773,(R Z5396 u26 26),Z1773,Z1773⟩,⟨Z2652,(R Z5864 u60 60),Z2652,Z2652⟩,⟨Z3829,Z7019,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),Z4223,(R Z7200 u116 116),(R (R Z189 u66 66) u76 76)⟩,⟨Z1047,(R (R Z4831 u76 76) u96 96),(R Z7735 u28 28),Z1047⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5514 u96 96),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z3048 121),Z6749,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4368,(R Z7333 u28 28),(R u71 Z366 71)⟩,⟨(R u121 Z1280 121),(R (R Z4982 u96 96) u107 107),Z7803,(R u121 Z1280 121)⟩,⟨(R u121 Z2119 121),(R Z5672 u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3425,(R Z6845 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z623,(R Z4546 u60 60),(R Z7452 u28 28),Z623⟩,⟨(R Z1601 u96 96),(R Z5333 u26 26),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2431,(R Z5791 u107 107),Z2431,Z2431⟩,⟨Z3647,(R Z6930 u116 116),Z3647,Z3647⟩⟩,⟨⟨Z780,(R Z4690 u50 50),(R Z7628 u116 116),Z780⟩,⟨Z1818,(R (R Z5413 u26 26) u60 60),Z1818,Z1818⟩,⟨Z2719,(R u58 Z6145 58),Z2719,Z2719⟩,⟨(R Z3939 u107 107),Z7044,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨Z269,(R (R Z4263 u26 26) u96 96),(R Z7249 u28 28),Z269⟩,⟨(R (R (R Z1098 u18 18) u30 30) u54 54),(R (R Z4853 u50 50) u76 76),(R (R Z7752 u28 28) u116 116),(R (R (R Z1098 u18 18) u30 30) u54 54)⟩,⟨(R u7 Z1987 7),Z5571,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3237 u59 59) u61 61),Z6768,(R (R Z3237 u59 59) u61 61),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨(R u65 Z428 65),Z4412,(R Z7358 u28 28),(R u65 Z428 65)⟩,⟨Z1379,Z5041,Z7827,Z1379⟩,⟨Z2207,(R Z5705 u60 60),Z2207,Z2207⟩,⟨Z3470,Z6862,Z3470,Z3470⟩⟩,⟨⟨Z651,(R (R Z4599 u50 50) u107 107),Z7474,Z651⟩,⟨(R u65 Z1695 65),(R Z5359 u26 26),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z5817 u50 50),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3733,Z6975,Z3733,Z3733⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),Z4719,Z7654,(R u82 (R u65 Z847 65) 82)⟩,⟨Z1834,(R Z5432 u96 96),Z1834,Z1834⟩,⟨Z2826,(R u58 (R Z6409 u28 28) 58),Z2826,Z2826⟩,⟨(R Z4002 u76 76),Z7075,(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4018 u76 76),Z7101,(R u1 Z6 1)⟩,⟨(R u65 Z856 65),(R Z4730 u60 60),Z7661,(R u65 Z856 65)⟩,⟨Z1845,(R (R Z5437 u50 50) u96 96),Z1845,Z1845⟩,⟨Z2833,(R u58 Z6509 58),Z2833,Z2833⟩⟩,⟨⟨Z289,(R (R Z4274 u26 26) u42 42),(R Z7254 u28 28),Z289⟩,⟨Z1105,(R (R Z4861 u42 42) u76 76),(R (R Z7757 u28 28) u116 116),Z1105⟩,⟨(R u7 Z1996 7),Z5585,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u128 Z3246 128),Z6774,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4427 u96 96),Z7372,(R Z461 u26 26)⟩,⟨Z1388,(R Z5056 u60 60),(R Z7832 u116 116),Z1388⟩,⟨Z2249,(R (R Z5715 u42 42) u60 60),Z2249,Z2249⟩,⟨Z3501,(R Z6867 u116 116),Z3501,Z3501⟩⟩,⟨⟨Z663,(R Z4611 u107 107),(R Z7481 u116 116),Z663⟩,⟨(R u65 Z1704 65),(R (R Z5364 u26 26) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2487,(R Z5825 u50 50),Z2487,Z2487⟩,⟨Z3741,Z6981,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4060 u26 26),Z7145,(R u65 Z30 65)⟩,⟨(R Z942 u20 20),(R (R Z4782 u60 60) u76 76),(R (R Z7695 u28 28) u116 116),(R Z942 u20 20)⟩,⟨Z1871,(R Z5474 u107 107),Z1871,Z1871⟩,⟨Z2874,(R u58 Z6689 58),Z2874,Z2874⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4306 u26 26) u60 60),Z7275,(R u71 Z322 71)⟩,⟨(R u71 Z1163 71),(R (R Z4887 u60 60) u76 76),(R Z7774 u116 116),(R u71 Z1163 71)⟩,⟨Z2036,(R (R Z5630 u60 60) u96 96),Z2036,Z2036⟩,⟨Z3322,(R Z6808 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z503,(R Z4456 u96 96),Z7417,Z503⟩,⟨(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R Z5245 u60 60) u96 96),(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R (R Z1472 u25 25) u30 30) u61 61)⟩,⟨(R (R (R Z2318 u41 41) u46 46) u61 61),(R (R Z5754 u42 42) u107 107),(R (R (R Z2318 u41 41) u46 46) u61 61),(R (R (R Z2318 u41 41) u46 46) u61 61)⟩,⟨Z3547,Z6884,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z710 7),Z4639,(R Z7591 u28 28),(R u7 Z710 7)⟩,⟨Z1755,(R (R Z5385 u26 26) u107 107),Z1755,Z1755⟩,⟨(R u121 Z2550 121),(R Z5852 u60 60),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3800,Z7002,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4116 u60 60),Z7179,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 (R u82 Z1008 82) 84),(R (R Z4803 u42 42) u76 76),Z7720,(R u84 (R u82 Z1008 82) 84)⟩,⟨Z1920,Z5500,Z1920,Z1920⟩,⟨(R u128 Z2924 128),Z6733,(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩,⟨⟨(R u7 Z339 7),Z4343,(R Z7292 u116 116),(R u7 Z339 7)⟩,⟨(R u84 Z1221 84),(R (R Z4942 u26 26) u42 42),(R Z7792 u116 116),(R u84 Z1221 84)⟩,⟨Z2072,(R Z5653 u42 42),Z2072,Z2072⟩,⟨Z3382,Z6831,Z3382,Z3382⟩⟩,⟨⟨Z555,(R Z4506 u60 60),Z7441,Z555⟩,⟨Z1577,(R Z5310 u60 60),Z1577,Z1577⟩,⟨Z2404,(R Z5779 u42 42),Z2404,Z2404⟩,⟨Z3614,Z6912,Z3614,Z3614⟩⟩,⟨⟨(R u71 Z748 71),(R Z4668 u60 60),Z7615,(R u71 Z748 71)⟩,⟨Z1790,(R (R Z5401 u26 26) u60 60),Z1790,Z1790⟩,⟨Z2659,(R Z5871 u60 60),Z2659,Z2659⟩,⟨Z3866,Z7024,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4235,Z7221,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1058,(R (R (R Z4836 u60 60) u76 76) u96 96),(R Z7740 u28 28),Z1058⟩,⟨Z1957,Z5529,Z1957,Z1957⟩,⟨(R u128 Z3103 128),Z6756,(R u128 Z3103 128),(R u128 Z3103 128)⟩⟩,⟨⟨Z386,(R Z4388 u107 107),Z7340,Z386⟩,⟨(R u82 Z1328 82),(R (R Z4989 u60 60) u96 96),(R Z7813 u116 116),(R u82 Z1328 82)⟩,⟨Z2166,Z5686,Z2166,Z2166⟩,⟨Z3441,Z6851,Z3441,Z3441⟩⟩,⟨⟨Z631,(R Z4562 u42 42),Z7458,Z631⟩,⟨Z1614,(R (R (R Z5343 u26 26) u96 96) u107 107),Z1614,Z1614⟩,⟨(R Z2450 u107 107),(R Z5799 u107 107),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3666,Z6939,Z3666,Z3666⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z4699,Z7637,(R (R Z805 u76 76) u96 96)⟩,⟨Z1823,(R Z5418 u96 96),Z1823,Z1823⟩,⟨(R (R (R Z2744 u49 49) u54 54) u61 61),(R u58 Z6257 58),(R (R (R Z2744 u49 49) u54 54) u61 61),(R (R (R Z2744 u49 49) u54 54) u61 61)⟩,⟨(R Z3976 u76 76),Z7053,(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4024 u76 76),Z7122,(R u1 Z13 1)⟩,⟨(R u82 Z895 82),(R Z4739 u76 76),Z7673,(R u82 Z895 82)⟩,⟨Z1851,(R Z5442 u96 96),Z1851,Z1851⟩,⟨Z2852,(R (R u58 (R Z6561 u28 28) 58) u116 116),Z2852,Z2852⟩⟩,⟨⟨(R Z296 u66 66),(R Z4282 u26 26),Z7259,(R Z296 u66 66)⟩,⟨Z1129,(R (R Z4868 u76 76) u107 107),(R Z7762 u28 28),Z1129⟩,⟨(R u71 Z2012 71),(R Z5597 u96 96),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z3263 u125 125),Z6780,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z473,(R (R Z4435 u96 96) u107 107),Z7382,Z473⟩,⟨Z1392,(R (R Z5202 u26 26) u50 50),Z7837,Z1392⟩,⟨Z2280,Z5725,Z2280,Z2280⟩,⟨Z3517,Z6871,Z3517,Z3517⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4619 u107 107),Z7485,(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1734 u42 42),(R (R Z5371 u26 26) u60 60),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u128 Z2497 128),(R Z5833 u60 60),(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3756,Z6986,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4072 u96 96),(R Z7156 u116 116),(R (R u65 Z34 65) u66 66)⟩,⟨(R u84 Z947 84),(R (R (R Z4789 u26 26) u42 42) u76 76),Z7701,(R u84 Z947 84)⟩,⟨Z1895,(R Z5486 u60 60),Z1895,Z1895⟩,⟨Z2878,Z6713,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z327 71),(R Z4311 u26 26),Z7279,(R u71 Z327 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z4892 u50 50) u60 60) u76 76),Z7778,(R u71 Z1171 71)⟩,⟨Z2044,(R Z5635 u96 96),Z2044,Z2044⟩,⟨Z3341,Z6812,Z3341,Z3341⟩⟩,⟨⟨Z519,(R (R Z4464 u60 60) u96 96),Z7422,Z519⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5268 u42 42) u107 107),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2332,(R (R Z5760 u42 42) u107 107),Z2332,Z2332⟩,⟨Z3575,Z6892,Z3575,Z3575⟩⟩,⟨⟨(R u7 Z719 7),Z4647,(R (R Z7595 u28 28) u116 116),(R u7 Z719 7)⟩,⟨(R Z1763 u66 66),(R (R Z5389 u26 26) u107 107),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z5856 u50 50),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z3808,(R Z7007 u116 116),Z3808,Z3808⟩⟩⟩,⟨⟨⟨Z141,Z4199,Z7191,Z141⟩,⟨Z1025,(R (R Z4807 u50 50) u76 76),Z7724,Z1025⟩,⟨Z1924,(R Z5506 u60 60),Z1924,Z1924⟩,⟨(R u121 Z2957 121),Z6742,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4352,Z7298,(R u7 Z343 7)⟩,⟨(R u121 Z1268 121),(R Z4953 u96 96),(R Z7796 u116 116),(R u121 Z1268 121)⟩,⟨Z2078,(R Z5664 u42 42),Z2078,Z2078⟩,⟨Z3388,Z6835,Z3388,Z3388⟩⟩,⟨⟨Z564,Z4527,(R Z7445 u28 28),Z564⟩,⟨Z1591,(R Z5320 u26 26),Z1591,Z1591⟩,⟨Z2413,(R Z5783 u42 42),Z2413,Z2413⟩,⟨Z3619,Z6920,Z3619,Z3619⟩⟩,⟨⟨Z758,(R Z4675 u50 50),Z7619,Z758⟩,⟨Z1797,(R (R Z5405 u26 26) u50 50),Z1797,Z1797⟩,⟨(R Z2663 u116 116),(R u58 Z6037 58),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3881,(R Z7032 u116 116),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4248 u60 60),Z7229,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1070,(R (R Z4840 u76 76) u107 107),(R Z7744 u28 28),Z1070⟩,⟨(R (R Z1974 u110 110) u118 118),Z5541,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R Z3121 u116 116) u122 122),Z6760,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4399 u50 50),Z7347,(R u1 Z398 1)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z5010 u60 60),Z7820,(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨(R (R Z2185 u110 110) u122 122),Z5698,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3447,Z6855,Z3447,Z3447⟩⟩,⟨⟨Z638,(R (R Z4584 u42 42) u60 60),(R Z7466 u116 116),Z638⟩,⟨Z1659,(R (R Z5347 u26 26) u96 96),Z1659,Z1659⟩,⟨Z2454,(R (R (R Z5805 u50 50) u60 60) u107 107),Z2454,Z2454⟩,⟨Z3675,Z6964,Z3675,Z3675⟩⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R Z4704 u60 60),(R Z7647 u28 28),(R (R Z809 u76 76) u96 96)⟩,⟨Z1827,(R Z5422 u107 107),Z1827,Z1827⟩,⟨Z2764,(R u58 Z6301 58),Z2764,Z2764⟩,⟨(R Z3990 u76 76),Z7059,(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4031 u76 76),(R Z7131 u28 28),(R u1 Z17 1)⟩,⟨(R u84 (R u82 Z903 82) 84),(R Z4746 u76 76),Z7677,(R u84 (R u82 Z903 82) 84)⟩,⟨Z1859,(R Z5458 u50 50),Z1859,Z1859⟩,⟨Z2857,(R u58 Z6589 58),Z2857,Z2857⟩⟩,⟨⟨(R u7 Z309 7),(R Z4288 u26 26),Z7264,(R u7 Z309 7)⟩,⟨(R u7 Z1139 7),(R Z4876 u76 76),(R (R Z7766 u28 28) u116 116),(R u7 Z1139 7)⟩,⟨(R u71 Z2019 71),(R Z5607 u96 96),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u128 (R u126 Z3301 126) 128),Z6786,(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨(R (R Z488 u66 66) u76 76),(R Z4443 u96 96),(R Z7386 u116 116),(R (R Z488 u66 66) u76 76)⟩,⟨(R u84 Z1429 84),(R Z5212 u42 42),(R Z7844 u116 116),(R u84 Z1429 84)⟩,⟨(R (R Z2290 u76 76) u107 107),Z5737,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3524,Z6875,Z3524,Z3524⟩⟩,⟨⟨Z689,Z4624,Z7571,Z689⟩,⟨Z1740,(R (R (R Z5376 u26 26) u42 42) u50 50),Z1740,Z1740⟩,⟨(R Z2502 u110 110),(R Z5840 u50 50),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3760,(R Z6993 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4094,Z7162,(R u1 Z40 1)⟩,⟨Z958,(R (R Z4794 u26 26) u76 76),Z7706,Z958⟩,⟨Z1902,Z5491,Z1902,Z1902⟩,⟨Z2897,Z6718,Z2897,Z2897⟩⟩,⟨⟨(R u71 Z331 71),(R Z4318 u96 96),Z7283,(R u71 Z331 71)⟩,⟨Z1182,(R (R Z4901 u60 60) u76 76),Z7782,Z1182⟩,⟨Z2057,(R (R (R Z5641 u50 50) u60 60) u96 96),Z2057,Z2057⟩,⟨Z3355,(R Z6816 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4474 u42 42),Z7428,(R (R Z543 u76 76) u107 107)⟩,⟨(R Z1499 u125 125),(R Z5284 u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z5766 u42 42) u60 60),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3594,(R Z6899 u116 116),Z3594,Z3594⟩⟩,⟨⟨(R u7 Z725 7),Z4654,Z7601,(R u7 Z725 7)⟩,⟨Z1768,(R Z5393 u26 26),Z1768,Z1768⟩,⟨Z2623,(R (R Z5860 u50 50) u60 60),Z2623,Z2623⟩,⟨Z3825,Z7016,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4208,Z7196,(R Z165 u20 20)⟩,⟨Z1041,(R Z4825 u76 76),Z7731,Z1041⟩,⟨Z1937,(R Z5510 u96 96),Z1937,Z1937⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6746 u116 116),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4364 u60 60),Z7326,(R u71 Z363 71)⟩,⟨(R u121 Z1276 121),(R Z4977 u60 60),Z7800,(R u121 Z1276 121)⟩,⟨Z2082,(R Z5669 u42 42),Z2082,Z2082⟩,⟨Z3420,(R Z6841 u28 28),Z3420,Z3420⟩⟩,⟨⟨Z615,Z4536,(R Z7449 u28 28),Z615⟩,⟨Z1597,(R Z5328 u26 26),Z1597,Z1597⟩,⟨Z2427,(R Z5787 u42 42),Z2427,Z2427⟩,⟨Z3642,Z6925,Z3642,Z3642⟩⟩,⟨⟨Z776,(R Z4683 u50 50),Z7624,Z776⟩,⟨(R Z1815 u107 107),(R Z5409 u26 26),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R Z2689 u20 20) u50 50),(R u58 Z6077 58),(R (R Z2689 u20 20) u50 50),(R (R Z2689 u20 20) u50 50)⟩,⟨Z3885,Z7038,Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z265,(R Z4255 u26 26),Z7242,Z265⟩,⟨Z1075,(R (R Z4847 u60 60) u76 76),(R Z7749 u28 28),Z1075⟩,⟨(R u7 Z1981 7),(R (R Z5557 u60 60) u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z3233 u59 59) u61 61) u64 64),Z6764,(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4407,(R Z7353 u28 28),(R u65 Z422 65)⟩,⟨Z1374,Z5038,Z7824,Z1374⟩,⟨Z2194,Z5702,Z2194,Z2194⟩,⟨Z3455,Z6859,Z3455,Z3455⟩⟩,⟨⟨Z647,(R Z4594 u107 107),Z7471,Z647⟩,⟨(R u65 Z1689 65),(R (R Z5353 u26 26) u42 42),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2472,(R (R Z5814 u60 60) u107 107),Z2472,Z2472⟩,⟨Z3696,Z6970,Z3696,Z3696⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),Z4712,(R Z7651 u28 28),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1831,Z5426,Z1831,Z1831⟩,⟨(R (R Z2770 u118 118) u125 125),(R u58 Z6325 58),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨(R (R Z3998 u76 76) u96 96),Z7070,(R (R Z3998 u76 76) u96 96),(R (R Z3998 u76 76) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4046 u76 76),(R (R Z7135 u28 28) u116 116),(R u65 Z26 65)⟩,⟨Z928,(R Z4750 u76 76),(R Z7691 u28 28),Z928⟩,⟨(R Z1867 u116 116),(R Z5465 u42 42),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2864,(R u58 Z6653 58),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z318 71),(R Z4297 u26 26),(R Z7270 u116 116),(R u71 Z318 71)⟩,⟨(R u7 Z1146 7),(R (R Z4883 u50 50) u76 76),Z7770,(R u7 Z1146 7)⟩,⟨Z2024,(R (R (R Z5619 u50 50) u96 96) u107 107),Z2024,Z2024⟩,⟨Z3317,Z6790,Z3317,Z3317⟩⟩,⟨⟨Z493,(R Z4450 u96 96),(R Z7390 u116 116),Z493⟩,⟨Z1461,(R Z5222 u96 96),(R Z7849 u116 116),Z1461⟩,⟨(R Z2294 u76 76),(R Z5750 u60 60),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3533,Z6880,Z3533,Z3533⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4631,Z7582,(R (R Z703 u94 94) u110 110)⟩,⟨Z1746,(R (R (R Z5380 u26 26) u42 42) u60 60),Z1746,Z1746⟩,⟨(R u121 Z2542 121),Z5846,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3793,(R Z6997 u28 28),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4102,(R Z7168 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 (R u82 Z999 82) 84),(R (R Z4798 u26 26) u76 76),(R Z7716 u116 116),(R u84 (R u82 Z999 82) 84)⟩,⟨Z1909,(R Z5495 u50 50),Z1909,Z1909⟩,⟨(R (R Z2904 u54 54) u64 64),Z6727,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4327,(R Z7288 u116 116),(R u7 Z335 7)⟩,⟨(R Z1207 u20 20),Z4930,Z7787,(R Z1207 u20 20)⟩,⟨Z2067,(R (R Z5648 u60 60) u96 96),Z2067,Z2067⟩,⟨Z3373,Z6822,Z3373,Z3373⟩⟩,⟨⟨Z548,Z4494,Z7437,Z548⟩,⟨Z1560,(R Z5296 u60 60),Z1560,Z1560⟩,⟨(R Z2347 u125 125),(R (R Z5774 u42 42) u50 50),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3609,Z6908,Z3609,Z3609⟩⟩,⟨⟨(R u71 Z740 71),Z4660,Z7605,(R u71 Z740 71)⟩,⟨Z1777,(R (R Z5397 u26 26) u50 50),Z1777,Z1777⟩,⟨Z2655,(R Z5866 u60 60),Z2655,Z2655⟩,⟨Z3830,(R Z7020 u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z194,Z4224,Z7201,Z194⟩,⟨Z1049,(R (R (R Z4832 u50 50) u76 76) u96 96),(R Z7736 u28 28),Z1049⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5515 u50 50) u96 96),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z3055 121),Z6751,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4371 u96 96),Z7334,(R u71 Z367 71)⟩,⟨Z1282,(R (R Z4985 u50 50) u96 96),(R Z7806 u116 116),Z1282⟩,⟨(R u121 Z2126 121),(R Z5673 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3427,(R (R Z6846 u28 28) u116 116),Z3427,Z3427⟩⟩,⟨⟨Z625,(R Z4548 u60 60),Z7454,Z625⟩,⟨(R Z1602 u96 96),(R (R Z5334 u26 26) u50 50),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2441,(R Z5793 u107 107),Z2441,Z2441⟩,⟨Z3649,Z6931,Z3649,Z3649⟩⟩,⟨⟨Z782,(R Z4691 u50 50),(R Z7630 u116 116),Z782⟩,⟨Z1819,(R Z5414 u26 26),Z1819,Z1819⟩,⟨Z2735,(R u58 Z6173 58),Z2735,Z2735⟩,⟨Z3947,Z7047,Z3947,Z3947⟩⟩⟩,⟨⟨⟨Z270,(R (R Z4264 u26 26) u96 96),(R Z7250 u28 28),Z270⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4856 u76 76),(R Z7753 u28 28),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),(R (R Z5575 u50 50) u60 60),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u128 Z3242 128),Z6770,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4416 u60 60),(R (R Z7360 u28 28) u116 116),(R u65 Z430 65)⟩,⟨Z1381,(R Z5044 u50 50),(R Z7828 u116 116),Z1381⟩,⟨(R (R Z2210 u41 41) u59 59),Z5706,(R (R Z2210 u41 41) u59 59),(R (R Z2210 u41 41) u59 59)⟩,⟨Z3471,Z6863,Z3471,Z3471⟩⟩,⟨⟨Z652,(R (R Z4600 u50 50) u107 107),Z7475,Z652⟩,⟨(R u65 Z1698 65),(R Z5360 u26 26),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2479 u64 64),Z5818,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3735,Z6976,Z3735,Z3735⟩⟩,⟨⟨(R u65 Z849 65),Z4720,Z7656,(R u65 Z849 65)⟩,⟨Z1835,(R (R Z5433 u42 42) u96 96),Z1835,Z1835⟩,⟨Z2827,(R u58 Z6425 58),Z2827,Z2827⟩,⟨(R Z4004 u76 76),Z7076,(R Z4004 u76 76),(R Z4004 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4020 u76 76),(R Z7105 u116 116),(R u1 Z7 1)⟩,⟨(R u84 (R u82 Z891 82) 84),(R Z4732 u60 60),Z7667,(R u84 (R u82 Z891 82) 84)⟩,⟨Z1846,(R Z5438 u96 96),Z1846,Z1846⟩,⟨Z2834,(R u58 (R Z6533 u28 28) 58),Z2834,Z2834⟩⟩,⟨⟨Z293,(R (R Z4276 u26 26) u42 42),(R (R Z7255 u28 28) u116 116),Z293⟩,⟨(R u82 Z1108 82),(R (R (R Z4862 u42 42) u50 50) u76 76),(R Z7759 u28 28),(R u82 Z1108 82)⟩,⟨(R u7 Z1997 7),(R Z5586 u60 60),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u128 Z3247 128),Z6775,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4428 u96 96),(R Z7375 u116 116),(R Z462 u42 42)⟩,⟨Z1389,(R Z5197 u26 26),Z7833,Z1389⟩,⟨Z2251,(R Z5716 u42 42),Z2251,Z2251⟩,⟨Z3503,Z6868,Z3503,Z3503⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4614 u60 60) u107 107),Z7482,(R (R Z675 u30 30) u46 46)⟩,⟨Z1706,(R Z5366 u26 26),Z1706,Z1706⟩,⟨(R u128 Z2488 128),(R (R Z5826 u50 50) u60 60),(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3752,(R Z6982 u28 28),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4064,Z7153,(R u65 Z31 65)⟩,⟨Z943,(R Z4783 u76 76),(R Z7696 u28 28),Z943⟩,⟨Z1879,(R Z5478 u107 107),Z1879,Z1879⟩,⟨Z2875,(R (R u58 Z6701 58) u116 116),Z2875,Z2875⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4307 u26 26) u60 60),(R Z7276 u116 116),(R u71 Z324 71)⟩,⟨(R u71 Z1165 71),(R Z4888 u76 76),Z7775,(R u71 Z1165 71)⟩,⟨Z2038,(R (R Z5632 u50 50) u96 96),Z2038,Z2038⟩,⟨Z3326,Z6809,Z3326,Z3326⟩⟩,⟨⟨Z514,(R Z4459 u96 96),Z7419,Z514⟩,⟨Z1485,(R Z5246 u96 96),Z1485,Z1485⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z5757 u42 42) u107 107),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3550,Z6885,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z713 7),Z4640,(R Z7592 u28 28),(R u7 Z713 7)⟩,⟨(R Z1760 u66 66),(R (R Z5386 u26 26) u107 107),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u121 Z2551 121),(R Z5853 u50 50),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3801,Z7003,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4119,Z7182,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 (R u82 Z1010 82) 84),(R (R Z4804 u76 76) u107 107),(R Z7721 u116 116),(R u84 (R u82 Z1010 82) 84)⟩,⟨Z1921,Z5502,Z1921,Z1921⟩,⟨(R (R Z2927 u116 116) u118 118),Z6735,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4346 u50 50),Z7294,(R u7 Z340 7)⟩,⟨(R u84 Z1227 84),(R Z4948 u26 26),Z7793,(R u84 Z1227 84)⟩,⟨Z2073,Z5660,Z2073,Z2073⟩,⟨Z3384,Z6832,Z3384,Z3384⟩⟩,⟨⟨Z557,Z4510,(R Z7442 u116 116),Z557⟩,⟨Z1578,(R Z5315 u26 26),Z1578,Z1578⟩,⟨Z2407,(R Z5780 u42 42),Z2407,Z2407⟩,⟨Z3615,(R Z6915 u116 116),Z3615,Z3615⟩⟩,⟨⟨(R u71 Z749 71),Z4670,(R Z7616 u116 116),(R u71 Z749 71)⟩,⟨Z1791,(R Z5402 u26 26),Z1791,Z1791⟩,⟨(R Z2660 u116 116),(R Z5872 u60 60),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3868,(R Z7025 u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4236,Z7223,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1060,(R (R Z4837 u76 76) u96 96),(R Z7741 u28 28),Z1060⟩,⟨Z1963,Z5531,Z1963,Z1963⟩,⟨(R u128 Z3104 128),Z6757,(R u128 Z3104 128),(R u128 Z3104 128)⟩⟩,⟨⟨Z387,Z4391,(R Z7341 u116 116),Z387⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z4990 u96 96),(R Z7815 u116 116),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2171,(R Z5691 u60 60),Z2171,Z2171⟩,⟨Z3443,Z6852,Z3443,Z3443⟩⟩,⟨⟨Z632,(R Z4570 u42 42),(R Z7459 u116 116),Z632⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5344 u26 26) u96 96),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2451,(R (R Z5800 u60 60) u107 107),Z2451,Z2451⟩,⟨Z3668,Z6940,Z3668,Z3668⟩⟩,⟨⟨(R Z806 u76 76),Z4700,Z7642,(R Z806 u76 76)⟩,⟨Z1824,Z5419,Z1824,Z1824⟩,⟨Z2757,(R u58 Z6269 58),Z2757,Z2757⟩,⟨(R Z3983 u76 76),Z7055,(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4026 u50 50) u76 76),(R Z7128 u28 28),(R u1 Z14 1)⟩,⟨(R u82 Z897 82),(R (R Z4741 u42 42) u76 76),Z7674,(R u82 Z897 82)⟩,⟨Z1853,Z5447,Z1853,Z1853⟩,⟨Z2854,(R u58 (R Z6565 u28 28) 58),Z2854,Z2854⟩⟩,⟨⟨(R Z298 u66 66),(R Z4283 u26 26),Z7261,(R Z298 u66 66)⟩,⟨(R u7 Z1132 7),(R (R Z4869 u76 76) u107 107),(R Z7763 u28 28),(R u7 Z1132 7)⟩,⟨(R u71 Z2013 71),(R (R Z5602 u50 50) u96 96),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u128 (R u126 Z3291 126) 128),(R Z6783 u28 28),(R u128 (R u126 Z3291 126) 128),(R u128 (R u126 Z3291 126) 128)⟩⟩,⟨⟨Z476,(R (R Z4436 u96 96) u107 107),Z7383,Z476⟩,⟨Z1393,(R (R Z5206 u26 26) u60 60),(R Z7838 u116 116),Z1393⟩,⟨Z2282,(R Z5730 u60 60),Z2282,Z2282⟩,⟨Z3519,(R Z6872 u116 116),Z3519,Z3519⟩⟩,⟨⟨Z679,(R Z4620 u107 107),(R Z7486 u116 116),Z679⟩,⟨(R Z1735 u50 50),(R (R (R Z5373 u26 26) u42 42) u107 107),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2498,Z5836,Z2498,Z2498⟩,⟨Z3757,Z6987,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4079,Z7158,(R u1 Z36 1)⟩,⟨(R u84 Z948 84),(R (R (R Z4790 u26 26) u76 76) u107 107),Z7702,(R u84 Z948 84)⟩,⟨Z1897,Z5487,Z1897,Z1897⟩,⟨Z2884,Z6714,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z328 71),(R Z4312 u26 26),Z7280,(R u71 Z328 71)⟩,⟨(R u71 Z1172 71),(R (R Z4893 u50 50) u76 76),Z7779,(R u71 Z1172 71)⟩,⟨Z2047,(R (R Z5636 u60 60) u96 96),Z2047,Z2047⟩,⟨Z3351,Z6813,Z3351,Z3351⟩⟩,⟨⟨Z531,(R Z4466 u96 96),Z7423,Z531⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5271 u42 42) u50 50),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2334,(R Z5761 u42 42),Z2334,Z2334⟩,⟨Z3589,Z6894,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z720 7),Z4648,(R Z7596 u28 28),(R u7 Z720 7)⟩,⟨(R Z1764 u66 66),(R Z5390 u26 26),(R Z1764 u66 66),(R Z1764 u66 66)⟩,⟨Z2613,(R Z5857 u50 50),Z2613,Z2613⟩,⟨Z3809,Z7008,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4200,(R Z7192 u28 28),(R Z162 u20 20)⟩,⟨Z1028,(R Z4812 u76 76),(R Z7725 u116 116),Z1028⟩,⟨Z1925,Z5507,Z1925,Z1925⟩,⟨(R u121 Z2961 121),Z6743,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4355,Z7300,(R u7 Z344 7)⟩,⟨(R u121 Z1270 121),(R Z4964 u60 60),Z7797,(R u121 Z1270 121)⟩,⟨Z2079,(R Z5665 u42 42),Z2079,Z2079⟩,⟨Z3390,(R Z6837 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R Z572 u28 28),(R Z4531 u50 50),(R Z7446 u28 28),(R Z572 u28 28)⟩,⟨Z1592,(R (R Z5321 u26 26) u50 50),Z1592,Z1592⟩,⟨Z2415,(R (R Z5784 u42 42) u60 60),Z2415,Z2415⟩,⟨Z3620,Z6921,Z3620,Z3620⟩⟩,⟨⟨Z770,(R Z4676 u50 50),Z7620,Z770⟩,⟨Z1803,(R (R (R Z5406 u26 26) u50 50) u60 60),Z1803,Z1803⟩,⟨(R Z2664 u116 116),(R u58 Z6041 58),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3882,Z7035,Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z247,Z4251,Z7232,Z247⟩,⟨Z1072,(R Z4842 u76 76),(R Z7745 u28 28),Z1072⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z5545 u42 42) u50 50),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z3211,Z6761,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z415 65),(R Z4400 u50 50),Z7350,(R u65 Z415 65)⟩,⟨Z1368,(R (R Z5027 u60 60) u107 107),(R Z7821 u116 116),Z1368⟩,⟨(R Z2186 u122 122),Z5699,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3449,Z6856,Z3449,Z3449⟩⟩,⟨⟨Z641,(R Z4587 u42 42),Z7468,Z641⟩,⟨(R u1 Z1663 1),(R (R Z5348 u26 26) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2459,(R (R Z5806 u50 50) u107 107),Z2459,Z2459⟩,⟨Z3677,Z6965,Z3677,Z3677⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z4707,(R Z7648 u28 28),(R (R Z810 u76 76) u96 96)⟩,⟨Z1828,Z5423,Z1828,Z1828⟩,⟨(R (R Z2766 u118 118) u125 125),(R u58 (R Z6309 u28 28) 58),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨(R Z3992 u76 76),Z7061,(R Z3992 u76 76),(R Z3992 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4039 u76 76),(R Z7132 u28 28),(R u1 Z18 1)⟩,⟨(R u84 (R u82 Z905 82) 84),(R Z4747 u76 76),Z7681,(R u84 (R u82 Z905 82) 84)⟩,⟨Z1862,(R Z5462 u60 60),Z1862,Z1862⟩,⟨Z2858,(R u58 Z6597 58),Z2858,Z2858⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4290 u26 26) u50 50),Z7265,(R u7 Z310 7)⟩,⟨(R u7 Z1141 7),(R (R Z4877 u50 50) u76 76),(R Z7767 u28 28),(R u7 Z1141 7)⟩,⟨(R u71 Z2021 71),(R (R Z5609 u42 42) u96 96),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u128 (R u126 Z3302 126) 128),Z6787,(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩,⟨⟨(R (R Z490 u66 66) u76 76),(R Z4444 u96 96),Z7387,(R (R Z490 u66 66) u76 76)⟩,⟨(R u84 Z1435 84),Z5214,Z7845,(R u84 Z1435 84)⟩,⟨(R (R Z2291 u76 76) u107 107),(R (R Z5741 u50 50) u60 60),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3527,(R Z6876 u116 116),Z3527,Z3527⟩⟩,⟨⟨(R Z700 u110 110),(R Z4626 u50 50),Z7572,(R Z700 u110 110)⟩,⟨Z1741,(R (R Z5377 u26 26) u42 42),Z1741,Z1741⟩,⟨(R u121 Z2535 121),(R (R Z5841 u50 50) u60 60),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3762,(R Z6994 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4095,Z7163,(R u1 Z42 1)⟩,⟨Z969,(R (R Z4795 u26 26) u76 76),Z7712,Z969⟩,⟨Z1903,(R Z5492 u60 60),Z1903,Z1903⟩,⟨(R (R Z2899 u54 54) u64 64),Z6722,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4319 u96 96),Z7284,(R u71 Z332 71)⟩,⟨Z1197,(R Z4902 u76 76),Z7783,Z1197⟩,⟨Z2058,(R (R Z5642 u50 50) u96 96),Z2058,Z2058⟩,⟨Z3357,Z6817,Z3357,Z3357⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4478 u107 107),Z7431,(R (R Z544 u76 76) u107 107)⟩,⟨Z1553,(R Z5286 u50 50),Z1553,Z1553⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5767 u42 42),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3595,Z6901,Z3595,Z3595⟩⟩,⟨⟨(R u71 Z733 71),Z4655,Z7602,(R u71 Z733 71)⟩,⟨Z1770,(R Z5394 u26 26),Z1770,Z1770⟩,⟨Z2632,(R Z5861 u50 50),Z2632,Z2632⟩,⟨Z3826,Z7017,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4211,Z7198,(R Z166 u20 20)⟩,⟨Z1044,(R (R Z4826 u76 76) u96 96),(R Z7733 u28 28),Z1044⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5511 u42 42) u96 96),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z3045 121),Z6747,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4366,Z7331,(R u71 Z364 71)⟩,⟨(R u121 Z1277 121),Z4978,(R Z7801 u116 116),(R u121 Z1277 121)⟩,⟨(R u121 Z2115 121),(R (R Z5670 u42 42) u60 60),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3422,(R Z6843 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z620,Z4539,(R Z7450 u28 28),Z620⟩,⟨Z1598,(R (R Z5330 u26 26) u42 42),Z1598,Z1598⟩,⟨Z2429,(R (R Z5788 u42 42) u60 60),Z2429,Z2429⟩,⟨Z3644,Z6926,Z3644,Z3644⟩⟩,⟨⟨Z777,(R (R Z4686 u50 50) u60 60),Z7626,Z777⟩,⟨(R Z1816 u107 107),(R (R Z5410 u26 26) u60 60),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R (R Z2690 u20 20) u50 50) u60 60),(R u58 Z6081 58),(R (R (R Z2690 u20 20) u50 50) u60 60),(R (R (R Z2690 u20 20) u50 50) u60 60)⟩,⟨Z3886,Z7041,Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z267,(R Z4256 u26 26),(R Z7246 u116 116),Z267⟩,⟨Z1076,(R Z4848 u76 76),(R Z7750 u28 28),Z1076⟩,⟨(R u7 Z1984 7),(R Z5558 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z3234 u59 59) u61 61) u64 64),Z6766,(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4408,(R Z7356 u28 28),(R u65 Z424 65)⟩,⟨Z1377,Z5039,(R Z7825 u116 116),Z1377⟩,⟨Z2196,(R Z5703 u60 60),Z2196,Z2196⟩,⟨Z3456,Z6860,Z3456,Z3456⟩⟩,⟨⟨Z649,(R Z4595 u107 107),(R Z7472 u116 116),Z649⟩,⟨(R u65 Z1692 65),(R (R Z5354 u26 26) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5815 u107 107),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3719,(R Z6972 u28 28),Z3719,Z3719⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R Z4714 u60 60),Z7652,(R u82 (R u65 Z843 65) 82)⟩,⟨Z1832,(R Z5429 u60 60),Z1832,Z1832⟩,⟨(R Z2771 u125 125),(R u58 Z6333 58),(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨(R (R Z3999 u76 76) u96 96),(R Z7072 u28 28),(R (R Z3999 u76 76) u96 96),(R (R Z3999 u76 76) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4047 u76 76),(R Z7136 u28 28),(R u65 Z27 65)⟩,⟨Z935,(R (R Z4771 u76 76) u96 96),(R Z7692 u28 28),Z935⟩,⟨(R Z1868 u116 116),(R Z5470 u42 42),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2865,(R (R u58 Z6665 58) u116 116),Z2865,Z2865⟩⟩,⟨⟨(R u71 Z319 71),(R Z4298 u26 26),Z7272,(R u71 Z319 71)⟩,⟨(R u7 Z1148 7),(R Z4884 u76 76),Z7771,(R u7 Z1148 7)⟩,⟨Z2030,(R (R Z5622 u96 96) u107 107),Z2030,Z2030⟩,⟨Z3318,(R Z6791 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z496,(R Z4451 u96 96),(R Z7393 u116 116),Z496⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),(R Z5233 u60 60),(R Z7851 u116 116),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,⟨Z2295,Z5751,Z2295,Z2295⟩,⟨Z3534,(R Z6881 u116 116),Z3534,Z3534⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4632,(R Z7586 u116 116),(R (R Z704 u94 94) u110 110)⟩,⟨Z1749,(R (R Z5381 u26 26) u42 42),Z1749,Z1749⟩,⟨(R u121 Z2544 121),(R Z5848 u60 60),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3794,(R Z6998 u28 28),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4103,(R Z7170 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1001 84),(R Z4799 u76 76),Z7717,(R u84 Z1001 84)⟩,⟨Z1911,(R Z5496 u50 50),Z1911,Z1911⟩,⟨(R u128 Z2912 128),Z6728,(R u128 Z2912 128),(R u128 Z2912 128)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4330 u42 42),Z7289,(R u7 Z336 7)⟩,⟨(R u84 Z1209 84),(R Z4935 u60 60),Z7788,(R u84 Z1209 84)⟩,⟨Z2068,(R (R Z5650 u60 60) u96 96),Z2068,Z2068⟩,⟨Z3375,Z6823,Z3375,Z3375⟩⟩,⟨⟨Z550,Z4495,Z7438,Z550⟩,⟨Z1563,Z5297,Z1563,Z1563⟩,⟨Z2401,(R (R Z5775 u42 42) u50 50),Z2401,Z2401⟩,⟨Z3610,Z6909,Z3610,Z3610⟩⟩,⟨⟨(R u71 Z742 71),Z4663,Z7612,(R u71 Z742 71)⟩,⟨Z1782,(R Z5398 u26 26),Z1782,Z1782⟩,⟨Z2656,Z5867,Z2656,Z2656⟩,⟨Z3832,Z7021,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4227,(R Z7217 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1051,(R (R Z4833 u76 76) u96 96),(R Z7737 u28 28),Z1051⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5516 u96 96),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z3057 121),Z6752,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4372 u96 96),Z7337,(R u71 Z368 71)⟩,⟨(R u82 Z1316 82),(R Z4986 u96 96),Z7808,(R u82 Z1316 82)⟩,⟨(R u121 Z2128 121),(R (R Z5678 u60 60) u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3428,(R Z6847 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z626,Z4551,Z7455,Z626⟩,⟨(R Z1603 u96 96),(R (R Z5338 u26 26) u60 60),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2443,(R (R Z5794 u60 60) u107 107),Z2443,Z2443⟩,⟨Z3661,Z6934,Z3661,Z3661⟩⟩,⟨⟨Z783,(R Z4692 u50 50),Z7631,Z783⟩,⟨Z1820,(R (R Z5415 u26 26) u60 60),Z1820,Z1820⟩,⟨(R (R (R Z2740 u49 49) u54 54) u61 61),(R u58 Z6209 58),(R (R (R Z2740 u49 49) u54 54) u61 61),(R (R (R Z2740 u49 49) u54 54) u61 61)⟩,⟨Z3955,Z7049,Z3955,Z3955⟩⟩⟩,⟨⟨⟨Z271,(R Z4266 u26 26),(R Z7251 u28 28),Z271⟩,⟨(R (R (R Z1101 u18 18) u30 30) u54 54),(R (R Z4857 u60 60) u76 76),(R Z7754 u28 28),(R (R (R Z1101 u18 18) u30 30) u54 54)⟩,⟨(R u7 Z1992 7),(R Z5576 u50 50),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u128 Z3243 128),Z6771,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R u65 Z431 65),Z4419,Z7364,(R u65 Z431 65)⟩,⟨Z1384,(R (R Z5045 u50 50) u60 60),Z7829,Z1384⟩,⟨(R (R Z2212 u41 41) u59 59),(R Z5707 u60 60),(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,⟨Z3472,Z6864,Z3472,Z3472⟩⟩,⟨⟨Z653,(R Z4602 u107 107),(R Z7477 u116 116),Z653⟩,⟨(R u65 Z1700 65),(R (R Z5361 u26 26) u60 60),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5820,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3737,Z6978,Z3737,Z3737⟩⟩,⟨⟨(R u65 Z851 65),(R Z4724 u60 60),Z7657,(R u65 Z851 65)⟩,⟨Z1836,(R (R Z5434 u96 96) u107 107),Z1836,Z1836⟩,⟨Z2830,(R u58 Z6457 58),Z2830,Z2830⟩,⟨(R (R Z4010 u42 42) u76 76),Z7078,(R (R Z4010 u42 42) u76 76),(R (R Z4010 u42 42) u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37491 ok37491)
