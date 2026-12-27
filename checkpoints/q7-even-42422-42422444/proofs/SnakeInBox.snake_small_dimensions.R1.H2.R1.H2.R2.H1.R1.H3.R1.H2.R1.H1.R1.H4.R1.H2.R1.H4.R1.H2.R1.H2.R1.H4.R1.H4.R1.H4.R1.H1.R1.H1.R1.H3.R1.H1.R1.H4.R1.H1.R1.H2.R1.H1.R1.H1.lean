import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s32077 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3457383) (lf 155653) (lf 155653)) (node (lf 12819095707) (lf 7527136356769936703512) (lf 12819095707) (lf 12819095707)) (node (lf 105015911309471) (lf 1026926280639807552) (lf 105015911309471) (lf 105015911309471)) (node (lf 1576312652513787934) (lf 7969876220142187741192) (lf 1576312652513787934) (lf 1576312652513787934))) (node (node (lf 42333143965709) (lf 119857236639755) (lf 42333143965709) (lf 42333143965709)) (node (lf 12148056197) (lf 8855256896282189807644) (lf 12148056197) (lf 12148056197)) (node (lf 13490512067) (lf 8855446067257749012544) (lf 13490512067) (lf 13490512067)) (node (lf 196819494158374) (lf 7305604288900155785236) (lf 196819494158374) (lf 196819494158374))) (node (node (lf 14161191059) (lf 15704997899) (lf 14161191059) (lf 14161191059)) (node (lf 846773498580123812) (lf 9150395803058917769260) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 121509793800333) (lf 1117024657037197396) (lf 121509793800333) (lf 121509793800333)) (node (lf 1818814) (lf 7969714100451206758426) (lf 1818814) (lf 1818814))) (node (node (lf 14563942553) (lf 128657893621771) (lf 14563942553) (lf 14563942553)) (node (lf 12148170901) (lf 9150449850652492824628) (lf 12148170901) (lf 12148170901)) (node (lf 1728659) (lf 1704016) (lf 1728659) (lf 1728659)) (node (lf 3309867) (lf 7674737340853250474026) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597603) (lf 3539321) (lf 1597603) (lf 1597603)) (node (lf 106113677910173) (lf 8265060162915189489688) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953575585) (lf 1080976073238118476) (lf 12953575585) (lf 12953575585)) (node (lf 1843297) (lf 7305577262904345001996) (lf 1843297) (lf 1843297))) (node (node (lf 918820095555379332) (lf 900814492534374444) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 15503581351) (lf 1053947876390469660) (lf 15503581351) (lf 15503581351)) (node (lf 114912455614661) (lf 1117002666804412488) (lf 114912455614661) (lf 114912455614661)) (node (lf 129207784521898) (lf 7969849205141493235732) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 86321931657363) (lf 1116998268757737483) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819243183) (lf 900814489111822380) (lf 12819243183) (lf 12819243183)) (node (lf 14027448523) (lf 1080992568731107428) (lf 14027448523) (lf 14027448523)) (node (lf 3178761) (lf 7305793443383040573466) (lf 3178761) (lf 3178761))) (node (node (lf 981871590655615122) (lf 1117024657037197323) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1581239) (lf 119858847711284) (lf 1581239) (lf 1581239)) (node (lf 122060287918230) (lf 5682263782215928414216) (lf 122060287918230) (lf 122060287918230)) (node (lf 3359031) (lf 8191327250706466537534) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221601413) (lf 819738704125280280) (lf 13221601413) (lf 13221601413)) (node (lf 8265006124671624741008) (lf 8486511163792654336024) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 15235342531) (lf 1117015865373425760) (lf 15235342531) (lf 15235342531)) (node (lf 123709890961569) (lf 7231844329804901122060) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 1695879) (lf 864790088797028363) (lf 1695879) (lf 1695879)) (node (lf 102816082665643) (lf 8855355975473992138780) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410416455883) (lf 1008918473160163404) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943823) (lf 7969687076654419230742) (lf 16040943823) (lf 16040943823))) (node (node (lf 84022336846697872777953286) (lf 1026932871938015243) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11879702701) (lf 1008926174841929772) (lf 11879702701) (lf 11879702701)) (node (lf 62127843418185) (lf 93467883945996) (lf 62127843418185) (lf 62127843418185)) (node (lf 3162391) (lf 7969876233336327274528) (lf 3162391) (lf 3162391))) (node (node (lf 121506840682651) (lf 7527046284777389129752) (lf 121506840682651) (lf 121506840682651)) (node (lf 103916399583387) (lf 1053967669210677300) (lf 103916399583387) (lf 103916399583387)) (node (lf 16711950553) (lf 7969687068957837836296) (lf 16711950553) (lf 16711950553)) (node (lf 3293511) (lf 118761215164496) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9739988966106397196292) (lf 128653061193739) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 29140078338053) (lf 8412490002516081475612) (lf 29140078338053) (lf 29140078338053)) (node (lf 125907840344261) (lf 8855355995265201438784) (lf 125907840344261) (lf 125907840344261)) (node (lf 15772442787) (lf 7305766414088694906892) (lf 15772442787) (lf 15772442787))) (node (node (lf 9731940489) (lf 128654941151284) (lf 9731940489) (lf 9731940489)) (node (lf 26941055082509) (lf 9150593952646429409308) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921869) (lf 1117021364139524172) (lf 44535388921869) (lf 44535388921869)) (node (lf 16174940336) (lf 7305793441184017317910) (lf 16174940336) (lf 16174940336))) (node (node (lf 18143619751945) (lf 136348502523988) (lf 18143619751945) (lf 18143619751945)) (node (lf 8855301943827497320592) (lf 900822192135667764) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 114912724066449) (lf 108862389141536) (lf 114912724066449) (lf 114912724066449)) (node (lf 3473693) (lf 118758262374436) (lf 3473693) (lf 3473693))) (node (node (lf 8117414157133615890572) (lf 1053941279052169240) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12685058221) (lf 981896881167237174) (lf 12685058221) (lf 12685058221)) (node (lf 122610245066907) (lf 7453232278088559411208) (lf 122610245066907) (lf 122610245066907)) (lf 3539285)))) (node (node (node (node (lf 286739) (lf 3408241) (lf 286739) (lf 286739)) (node (lf 14966841503) (lf 8412580072309605793816) (lf 14966841503) (lf 14966841503)) (node (lf 12819292335) (lf 109963645714504) (lf 12819292335) (lf 12819292335)) (node (lf 123710025195679) (lf 7674737322161552801800) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 81000834017446539126980612) (lf 1026906483658555403) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 125906229502117) (lf 102265051054108) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 9150611986836148224064) (lf 1646665) (lf 1646665)) (node (lf 130857387704518) (lf 6125039689778361270292) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 12013756563) (lf 900825487650652224) (lf 12013756563) (lf 12013756563)) (node (lf 846773498580074636) (lf 918836590108311596) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 990904631520952460) (lf 1117015867520909408) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3187075) (lf 6272640667264605274138) (lf 3187075) (lf 3187075))) (node (node (lf 10404098780955983101962) (lf 1035953265466703883) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 846776247694688404) (lf 8265042163909842763828) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 186922882998340) (lf 5682227753418909384712) (lf 186922882998340) (lf 186922882998340)) (node (lf 3506477) (lf 111062083518506) (lf 3506477) (lf 3506477)))) (node (node (node (lf 2483101701) (lf 3383707) (lf 2483101701) (lf 2483101701)) (node (lf 88521223381137) (lf 119856968663064) (lf 88521223381137) (lf 88521223381137)) (node (lf 12953460897) (lf 125356808634452) (lf 12953460897) (lf 12953460897)) (node (lf 1585320401457315920) (lf 7453160222693544607756) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 647185) (lf 94563637493771) (lf 647185) (lf 647185)) (node (lf 1368229) (lf 900805693018800156) (lf 1368229) (lf 1368229)) (node (lf 119310502125705) (lf 1080983770759037000) (lf 119310502125705) (lf 119310502125705)) (node (lf 13503521126143398363182) (lf 107762072190996) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 99516339658901) (lf 119860190306376) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040452267) (lf 9150485875051465343020) (lf 16040452267) (lf 16040452267)) (node (lf 13893198023) (lf 76974940848136) (lf 13893198023) (lf 13893198023)) (node (lf 3293449) (lf 108861986488346) (lf 3293449) (lf 3293449))) (node (node (lf 1286173) (lf 7084252369413516525592) (lf 1286173) (lf 1286173)) (node (lf 1581237) (lf 1080962874132299828) (lf 1581237) (lf 1581237)) (node (lf 1777753) (lf 7674512142180183867400) (lf 1777753) (lf 1777753)) (node (lf 3309887) (lf 114362363281476) (lf 3309887) (lf 3309887)))) (node (node (node (lf 7231862348606289805445) (lf 900803497418096664) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 2886000675) (lf 1053967667331629080) (lf 2886000675) (lf 2886000675)) (node (lf 1613893) (lf 131957100331120) (lf 1613893) (lf 1613893)) (node (lf 1013431976714764448) (lf 7969714092754625363980) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 927837191354318982) (lf 98961684070407) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167038635) (lf 1026906483659014172) (lf 129205167038635) (lf 129205167038635)) (node (lf 129207314784459) (lf 1117004865827668044) (lf 129207314784459) (lf 129207314784459)) (node (lf 8855513644349823500462) (lf 7969714098252183502870) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10268893331) (lf 1117004866834595916) (lf 10268893331) (lf 10268893331)) (node (lf 16174686383) (lf 1080983768879988780) (lf 16174686383) (lf 16174686383)) (node (lf 53331750363153) (lf 87970862596116) (lf 53331750363153) (lf 53331750363153)) (node (lf 3293463) (lf 108862389141536) (lf 3293463) (lf 3293463))) (node (node (lf 103914386186381) (lf 8412490000317058220056) (lf 103914386186381) (lf 103914386186381)) (node (lf 102816351084699) (lf 1080992565509881908) (lf 102816351084699) (lf 102816351084699)) (node (lf 16711884953) (lf 7453205256490795139080) (lf 16711884953) (lf 16711884953)) (lf 3244363))) (node (node (node (lf 9740205143287027277830) (lf 774704900767711243) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 10773132750418740527108) (lf 837768497206820892) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1026932878649893058) (lf 1026926274868314176) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 23891583012) (lf 108861046964236) (lf 23891583012) (lf 23891583012))) (node (node (lf 10805715081) (lf 1116991671687872523) (lf 10805715081) (lf 10805715081)) (node (lf 1351104630041640972) (lf 9150611967044938924060) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1495239061920104460) (lf 15705260116) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 15168323762) (lf 8191246163922941165590) (lf 15168323762) (lf 15168323762))) (node (node (lf 10330573015638421454868) (lf 125358956118023) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12550856883) (lf 1008908583192756276) (lf 12550856883) (lf 12550856883)) (node (lf 132506252353737) (lf 114360215797796) (lf 132506252353737) (lf 132506252353737)) (node (lf 3211553) (lf 7969876236634862157862) (lf 3211553) (lf 3211553))) (node (node (lf 6375612447) (lf 8264961083723387158552) (lf 6375612447) (lf 6375612447)) (node (lf 1564735) (lf 128655074951222) (lf 1564735) (lf 1564735)) (node (lf 999920078253867162) (lf 7305676339897124077576) (lf 999920078253867162) (lf 999920078253867162)) (lf 3342687)))) (node (node (node (node (lf 1204357) (lf 3539313) (lf 1204357) (lf 1204357)) (node (lf 53328528777241) (lf 900803493995544600) (lf 53328528777241) (lf 53328528777241)) (node (lf 35738356162593) (lf 128656283746376) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321375) (lf 7969903241739952013320) (lf 15101321375) (lf 15101321375))) (node (node (lf 95118293082253) (lf 1080949679992307723) (lf 95118293082253) (lf 95118293082253)) (node (lf 30239724199971) (lf 128655343976476) (lf 30239724199971) (lf 30239724199971)) (node (lf 48933703852103) (lf 981896882375196744) (lf 48933703852103) (lf 48933703852103)) (node (lf 1071983720075411622) (lf 7969714097152671875092) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 29139004465171) (lf 119859653435456) (lf 29139004465171) (lf 29139004465171)) (node (lf 7449485359) (lf 1026922981165400108) (lf 7449485359) (lf 7449485359)) (node (lf 6376005711) (lf 131957100593264) (lf 6376005711) (lf 6376005711)) (node (lf 3260675) (lf 7231889373497756303386) (lf 3260675) (lf 3260675))) (node (node (lf 120407194837147) (lf 1117018060974129252) (lf 120407194837147) (lf 120407194837147)) (node (lf 170428463505430) (lf 9150485879449511854132) (lf 170428463505430) (lf 170428463505430)) (node (lf 1531272257522401300) (lf 6493884492663606050824) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3260721) (lf 108863462883376) (lf 3260721) (lf 3260721)))) (node (node (node (lf 2483200005) (lf 123154362793995) (lf 2483200005) (lf 2483200005)) (node (lf 123708011454621) (lf 1080947480969510936) (lf 123708011454621) (lf 123708011454621)) (node (lf 5033730115) (lf 123159933567072) (lf 5033730115) (lf 5033730115)) (node (lf 1585320401054597152) (lf 6272586616372495335436) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 647215) (lf 1008900880973791243) (lf 647215) (lf 647215)) (node (lf 11879620745) (lf 1053952274437046300) (lf 11879620745) (lf 11879620745)) (node (lf 936859236700815496) (lf 8855446071655795523656) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 132507192090831) (lf 7969930269934786052116) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 702645114753925252) (lf 1035937874518523976) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1450033) (lf 1053954474534076460) (lf 1450033) (lf 1450033)) (node (lf 16040714439) (lf 96766150443016) (lf 16040714439) (lf 16040714439)) (node (lf 3244301) (lf 118757591285786) (lf 3244301) (lf 3244301))) (node (node (lf 18143888187405) (lf 8412417942723020161048) (lf 18143888187405) (lf 18143888187405)) (node (lf 2040001) (lf 128657491656756) (lf 2040001) (lf 2040001)) (node (lf 66526426865737) (lf 6493929528659879837704) (lf 66526426865737) (lf 66526426865737)) (node (lf 3473729) (lf 111063962566726) (lf 3473729) (lf 3473729)))) (node (node (node (lf 319495) (lf 119856968171531) (lf 319495) (lf 319495)) (node (lf 11476983971) (lf 1117021360649863192) (lf 11476983971) (lf 11476983971)) (node (lf 55530505183301) (lf 981894682815037504) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504023779) (lf 90169349013516) (lf 15504023779) (lf 15504023779))) (node (node (lf 3288473613) (lf 119858847449099) (lf 3288473613) (lf 3288473613)) (node (lf 1053937981860438178) (lf 1008926173768187932) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 129207314768067) (lf 1080983771027472460) (lf 129207314768067) (lf 129207314768067)) (node (lf 202317723713584) (lf 7305658333195195957270) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 6715326495144419672198) (lf 123154362794068) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16174686381) (lf 9150593961442522431532) (lf 16174686381) (lf 16174686381)) (node (lf 114912858317001) (lf 1212436) (lf 114912858317001) (lf 114912858317001)) (node (lf 3490073) (lf 130852622024736) (lf 3490073) (lf 3490073))) (node (node (lf 121506840682637) (lf 837768496938385432) (lf 121506840682637) (lf 121506840682637)) (node (lf 846779546229620890) (lf 102266795884598) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 136903761928345) (lf 7305649318299359805448) (lf 136903761928345) (lf 136903761928345)) (lf 3457357))) (node (node (node (lf 13490069641) (lf 102265050595339) (lf 13490069641) (lf 13490069641)) (node (lf 12148056227) (lf 981883685282676764) (lf 12148056227) (lf 12148056227)) (node (lf 1026932878448541828) (lf 1116998268757901376) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15369781444) (lf 118756651761676) (lf 15369781444) (lf 15369781444))) (node (node (lf 14027202705) (lf 109963646132296) (lf 14027202705) (lf 14027202705)) (node (lf 97318390292621) (lf 837768498280562732) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301387) (lf 128657893621844) (lf 121510062301387) (lf 121510062301387)) (node (lf 25233924184) (lf 8191327228716233981974) (lf 25233924184) (lf 25233924184))) (node (node (lf 10268893333) (lf 15705260043) (lf 10268893333) (lf 10268893333)) (node (lf 12550824083) (lf 1116994974249844788) (lf 12550824083) (lf 12550824083)) (node (lf 8855446076609906966728) (lf 1441840) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3195173) (lf 108862791794726) (lf 3195173) (lf 3195173))) (node (node (lf 4228112407) (lf 918836588766134296) (lf 4228112407) (lf 4228112407)) (node (lf 1432179870104141854) (lf 1053967669344895030) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 15101305051) (lf 7453277314084833198088) (lf 15101305051) (lf 15101305051)) (lf 3514795)))) (node (node (node (node (lf 1335431) (lf 3424633) (lf 1335431) (lf 1335431)) (node (lf 87045020344130017658339344) (lf 1053952274168610840) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1441187619047604256) (lf 119860459159628) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14967070927) (lf 118756383326216) (lf 14967070927) (lf 14967070927))) (node (node (lf 112710479093893) (lf 810742494416699403) (lf 112710479093893) (lf 112710479093893)) (node (lf 10847144912193109417990) (lf 7527136358968959959068) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535120437257) (lf 119860189888584) (lf 44535120437257) (lf 44535120437257)) (node (lf 129207851638955) (lf 7969741118750436147220) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 46732801155093) (lf 1035933476472012864) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243495) (lf 981890283426283564) (lf 4228243495) (lf 4228243495)) (node (lf 7449731147) (lf 8855464099248444571744) (lf 7449731147) (lf 7449731147)) (node (lf 3449251) (lf 8191120065332397817882) (lf 3449251) (lf 3449251))) (node (node (lf 102815008776339) (lf 131957099724811) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819292311) (lf 8412634130898297126964) (lf 12819292311) (lf 12819292311)) (node (lf 14967054487) (lf 7969624018563054534664) (lf 14967054487) (lf 14967054487)) (node (lf 3424565) (lf 107764890763326) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10000343173) (lf 774702707851493400) (lf 10000343173) (lf 10000343173)) (node (lf 7084274890716363292816) (lf 128657491427352) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 14161584323) (lf 136354073100408) (lf 14161584323) (lf 14161584323)) (node (lf 123710025179345) (lf 7674539165976971395084) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1433745) (lf 1116987274648551468) (lf 1433745) (lf 1433745)) (node (lf 1400875) (lf 981896879422406684) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 1080992566852059208) (lf 1663051) (lf 1663051)) (node (lf 16175194287) (lf 130851816718356) (lf 16175194287) (lf 16175194287))) (node (node (lf 810733705035423876) (lf 112159246417996) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 62125695672337) (lf 1026915279752036396) (lf 62125695672337) (lf 62125695672337)) (node (lf 53331750412361) (lf 118756383326216) (lf 53331750412361) (lf 53331750412361)) (node (lf 3260687) (lf 91270202834976) (lf 3260687) (lf 3260687))) (node (node (lf 1279038238836817932) (lf 6641602569237720039448) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105016045559987) (lf 8486511179185817124916) (lf 105016045559987) (lf 105016045559987)) (node (lf 53332287234073) (lf 5903651732698609958920) (lf 53332287234073) (lf 53332287234073)) (node (lf 3178821) (lf 118760544075846) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1368199) (lf 1026904286984699928) (lf 1368199) (lf 1368199)) (node (lf 1351717) (lf 7527046286976412385308) (lf 1351717) (lf 1351717)) (node (lf 97926090784102505085681668) (lf 981896881838325824) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15772475619) (lf 7305676342096147333132) (lf 15772475619) (lf 15772475619))) (node (node (lf 5435957257) (lf 1026919677798285323) (lf 5435957257) (lf 5435957257)) (node (lf 1417261) (lf 1117012564825276444) (lf 1417261) (lf 1417261)) (node (lf 1053962173263995074) (lf 1053967670821290060) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 16175186128) (lf 7969786155846221561878) (lf 16175186128) (lf 16175186128))) (node (node (lf 48929945346069) (lf 126452897726548) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953460881) (lf 9150666019036560490540) (lf 12953460881) (lf 12953460881)) (node (lf 132505178595529) (lf 111061009776666) (lf 132505178595529) (lf 132505178595529)) (node (lf 3244315) (lf 7674737337554715590692) (lf 3244315) (lf 3244315))) (node (node (lf 8117288054694580748428) (lf 810731501447970840) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12685107373) (lf 7379562420672666271798) (lf 12685107373) (lf 12685107373)) (node (lf 121510733439179) (lf 6494001586253917896712) (lf 121510733439179) (lf 121510733439179)) (lf 3391829))) (node (node (node (lf 221195) (lf 918820090991050763) (lf 221195) (lf 221195)) (node (lf 125906229436579) (lf 8855247889082935050268) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630151028807) (lf 1080983770222166080) (lf 56630151028807) (lf 56630151028807)) (node (lf 1892455) (lf 7969669061156398088212) (lf 1892455) (lf 1892455))) (node (node (lf 1812127763) (lf 14631256075) (lf 1812127763) (lf 1812127763)) (node (lf 103915728511141) (lf 8264952087519248678956) (lf 103915728511141) (lf 103915728511141)) (node (lf 121509793849485) (lf 1080989262411497556) (lf 121509793849485) (lf 121509793849485)) (node (lf 1802428) (lf 7231844337501482516506) (lf 1802428) (lf 1802428))) (node (node (lf 10805780629) (lf 136354072559627) (lf 10805780629) (lf 10805780629)) (node (lf 20669964308) (lf 981890283963154484) (lf 20669964308) (lf 20669964308)) (node (lf 8855446076609906933904) (lf 1622086) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3260711) (lf 8191327237512327004198) (lf 3260711) (lf 3260711))) (node (node (lf 10805829783) (lf 1026922979823222808) (lf 10805829783) (lf 10805829783)) (node (lf 106115691372703) (lf 918839889582719040) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101304989) (lf 7969849198544423469064) (lf 15101304989) (lf 15101304989)) (lf 3457381))))) (node (node (node (node (node (lf 286725) (lf 3285391) (lf 286725) (lf 286725)) (node (lf 14966579355) (lf 864774696976515096) (lf 14966579355) (lf 14966579355)) (node (lf 12819325111) (lf 128655746875456) (lf 12819325111) (lf 12819325111)) (node (lf 1576312652513787934) (lf 8191237149027105013768) (lf 1576312652513787934) (lf 1576312652513787934))) (node (node (lf 42334217805837) (lf 1008892087498440732) (lf 42334217805837) (lf 42334217805837)) (node (lf 15369412773) (lf 864793393506025500) (lf 15369412773) (lf 15369412773)) (node (lf 13893181639) (lf 9150593972437638709312) (lf 13893181639) (lf 13893181639)) (node (lf 131407143526599) (lf 7674539170375017906196) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10403111059) (lf 131953878499339) (lf 10403111059) (lf 10403111059)) (node (lf 792728653582860428) (lf 819749695819005996) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 990906280989769924) (lf 1026943874973335648) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 15973728446) (lf 87971265249306) (lf 15973728446) (lf 15973728446))) (node (node (lf 7969714099905612644488) (lf 1080987063388209163) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12685058213) (lf 7527172400960118521908) (lf 12685058213) (lf 12685058213)) (node (lf 14698569923) (lf 1769560) (lf 14698569923) (lf 14698569923)) (node (lf 3391789) (lf 108863060230186) (lf 3391789) (lf 3391789)))) (node (node (node (lf 873787397950718084) (lf 3187075) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 123705863954589) (lf 8412634115505134338072) (lf 123705863954589) (lf 123705863954589)) (node (lf 12953559217) (lf 1117004870257147980) (lf 12953559217) (lf 12953559217)) (node (lf 53332690018337) (lf 7969660049559096819724) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 918828891648401540) (lf 918828887084204043) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 15503646887) (lf 8855301932278463594524) (lf 15503646887) (lf 15503646887)) (node (lf 119310502125765) (lf 1008926176720977992) (lf 119310502125765) (lf 119310502125765)) (node (lf 1957999) (lf 104463537258516) (lf 1957999) (lf 1957999))) (node (node (lf 99516071190675) (lf 918844284206678088) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040468655) (lf 981894681472860204) (lf 16040468655) (lf 16040468655)) (node (lf 14027448519) (lf 1117021365750136932) (lf 14027448519) (lf 14027448519)) (node (lf 3211529) (lf 7969876230037792391194) (lf 3211529) (lf 3211529))) (node (node (lf 981886983952629915) (lf 6346382606463792283672) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12953510041) (lf 1008905279020630068) (lf 12953510041) (lf 12953510041)) (node (lf 118761350283414) (lf 5903624711100845686792) (lf 118761350283414) (lf 118761350283414)) (node (lf 3424567) (lf 118760007204926) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074183301) (lf 102264783036440) (lf 11074183301) (lf 11074183301)) (node (lf 8265006124671490523280) (lf 1053965468308340760) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 14161633475) (lf 128658162794596) (lf 14161633475) (lf 14161633475)) (node (lf 123709890896033) (lf 7305631306099873546252) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1433759) (lf 900818890580885556) (lf 1433759) (lf 1433759)) (node (lf 129204361732267) (lf 9150503880653881835548) (lf 129204361732267) (lf 129204361732267)) (node (lf 129206509478091) (lf 1026932871938080844) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040943791) (lf 8191048005539336503318) (lf 16040943791) (lf 16040943791))) (node (node (lf 10256524826167014998022) (lf 1035940071326973963) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 106114751783085) (lf 1026940573351444524) (lf 106114751783085) (lf 106114751783085)) (node (lf 62128917192781) (lf 96766418878476) (lf 62128917192781) (lf 62128917192781)) (node (lf 3211543) (lf 107762877497376) (lf 3211543) (lf 3211543))) (node (node (lf 86322065875085) (lf 774702704428941336) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015911276715) (lf 8855464075059188760628) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101272217) (lf 84671522357256) (lf 15101272217) (lf 15101272217)) (node (lf 3342663) (lf 122060286967896) (lf 3342663) (lf 3342663)))) (node (node (node (lf 79791760533807327459983364) (lf 1080947482513244184) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 55528894341157) (lf 1053936881274028060) (lf 55528894341157) (lf 55528894341157)) (node (lf 112713432342661) (lf 9150503900445091135552) (lf 112713432342661) (lf 112713432342661)) (node (lf 8634112179769926238370) (lf 7969876222341210996748) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 10805715085) (lf 128654940471307) (lf 10805715085) (lf 10805715085)) (node (lf 11068262641749675245580) (lf 8486529180390187106332) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 44535388872717) (lf 9150666036628746534988) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859795) (lf 107762206408726) (lf 1859795) (lf 1859795))) (node (node (lf 48930482233365) (lf 136347495596043) (lf 48930482233365) (lf 48930482233365)) (node (lf 12550840499) (lf 918836590645182516) (lf 12550840499) (lf 12550840499)) (node (lf 132506252353741) (lf 114359947362336) (lf 132506252353741) (lf 132506252353741)) (node (lf 3490077) (lf 7305676356389798494246) (lf 3490077) (lf 3490077))) (node (node (lf 2214846491) (lf 8855247886883911794712) (lf 2214846491) (lf 2214846491)) (node (lf 12685058205) (lf 1053954475205165110) (lf 12685058205) (lf 12685058205)) (node (lf 122610245001371) (lf 7969741112153366380552) (lf 122610245001371) (lf 122610245001371)) (lf 3244383)))) (node (node (node (node (lf 548899) (lf 3441009) (lf 548899) (lf 548899)) (node (lf 1318945) (lf 1053947876122034200) (lf 1318945) (lf 1318945)) (node (lf 12819292319) (lf 119860190724168) (lf 12819292319) (lf 12819292319)) (node (lf 1843423) (lf 7969885227341442498568) (lf 1843423) (lf 1843423))) (node (node (lf 81000834017453136196747268) (lf 1035913685262712860) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 125905692565637) (lf 119859250954268) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120453701) (lf 1117021363334217792) (lf 44535120453701) (lf 44535120453701)) (node (lf 130857387704486) (lf 7231844334202947633172) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 14161240211) (lf 105558753935367) (lf 14161240211) (lf 14161240211)) (node (lf 3288719403) (lf 102266124795948) (lf 3288719403) (lf 3288719403)) (node (lf 990906280989720716) (lf 128658163056740) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 3195139) (lf 7305658335394219212826) (lf 3195139) (lf 3195139))) (node (node (lf 1270030489893355530) (lf 128658162089995) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 1499191) (lf 8412616116499787612212) (lf 1499191) (lf 1499191)) (node (lf 186922882998292) (lf 5903588682303826657288) (lf 186922882998292) (lf 186922882998292)) (node (lf 3522861) (lf 8191327239711350259754) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4630585349) (lf 83571943604235) (lf 4630585349) (lf 4630585349)) (node (lf 123705863938201) (lf 1008889885857841176) (lf 123705863938201) (lf 123705863938201)) (node (lf 869299194305052832) (lf 15704997972) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1585320401457315872) (lf 7969669056758351577100) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 253963) (lf 119858310512647) (lf 253963) (lf 253963)) (node (lf 1450151) (lf 981894680399118364) (lf 1450151) (lf 1450151)) (node (lf 119311039013061) (lf 1117012567778066504) (lf 119311039013061) (lf 119311039013061)) (node (lf 1648378493358686254) (lf 7969885233938512265236) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 99516071190661) (lf 119860189790219) (lf 99516071190661) (lf 99516071190661)) (node (lf 12819226791) (lf 918828887621337132) (lf 12819226791) (lf 12819226791)) (node (lf 14966972619) (lf 84671522357256) (lf 14966972619) (lf 14966972619)) (node (lf 3326217) (lf 7969903251635556663322) (lf 3326217) (lf 3326217))) (node (node (lf 18143888236565) (lf 702645110390882328) (lf 18143888236565) (lf 18143888236565)) (node (lf 1482905) (lf 1116991671688134708) (lf 1482905) (lf 1482905)) (node (lf 53332287332425) (lf 7969660047360073564168) (lf 53332287332425) (lf 53332287332425)) (node (lf 3350935) (lf 118760409858116) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 918817895927611416) (lf 1105927) (lf 1105927)) (node (lf 11208532131) (lf 8855464059666025971736) (lf 11208532131) (lf 11208532131)) (node (lf 55530505150531) (lf 136355146842232) (lf 55530505150531) (lf 55530505150531)) (node (lf 1013431976714698912) (lf 8191075021639542636556) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 1187857) (lf 98965106884660) (lf 1187857) (lf 1187857)) (node (lf 129205167055019) (lf 128653330120732) (lf 129205167055019) (lf 129205167055019)) (node (lf 120410416439491) (lf 1008926176989413452) (lf 120410416439491) (lf 120410416439491)) (node (lf 1974385) (lf 87970996813846) (lf 1974385) (lf 1974385))) (node (node (lf 12282175639) (lf 1117004865827602443) (lf 12282175639) (lf 12282175639)) (node (lf 132504104607919) (lf 1117012565899018284) (lf 132504104607919) (lf 132504104607919)) (node (lf 62128917192721) (lf 90169885884436) (lf 62128917192721) (lf 62128917192721)) (node (lf 3326231) (lf 114359947362336) (lf 3326231) (lf 3326231))) (node (node (lf 121506572230797) (lf 1053936881005592600) (lf 121506572230797) (lf 121506572230797)) (node (lf 855787295844221098) (lf 1117021362528911412) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 136904298930377) (lf 7674566185375712411656) (lf 136904298930377) (lf 136904298930377)) (lf 3293515))) (node (node (node (lf 9731907717) (lf 810733703893778460) (lf 9731907717) (lf 9731907717)) (node (lf 10773348923200854310916) (lf 7084360458003596869660) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 918844288368394372) (lf 1035933474257272896) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 195719848296484) (lf 7969903243938975268876) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 14026940553) (lf 128655075369014) (lf 14026940553) (lf 14026940553)) (node (lf 1351106279510409228) (lf 1080992563899269148) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1495237412451287052) (lf 131956025983060) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2039929) (lf 108861718052886) (lf 2039929) (lf 2039929))) (node (node (lf 10330573015638421454856) (lf 125358956118027) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12282388643) (lf 1026922981702271028) (lf 12282388643) (lf 12282388643)) (node (lf 123709085524113) (lf 1359910) (lf 123709085524113) (lf 123709085524113)) (node (lf 3244321) (lf 107763280150566) (lf 3244321) (lf 3244321))) (node (node (lf 2080595991) (lf 1053942378563813400) (lf 2080595991) (lf 2080595991)) (node (lf 35738356211759) (lf 1026940574022533174) (lf 35738356211759) (lf 35738356211759)) (node (lf 999920078253801626) (lf 7453250292487068925960) (lf 999920078253801626) (lf 999920078253801626)) (lf 3408225)))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (node (lf 53330676293661) (lf 981894680130682904) (lf 53330676293661) (lf 53330676293661)) (node (lf 175926223028272) (lf 1080973874214862920) (lf 175926223028272) (lf 175926223028272)) (node (lf 14967070927) (lf 111059801817096) (lf 14967070927) (lf 14967070927))) (node (node (lf 112710479126669) (lf 1116978478555529244) (lf 112710479126669) (lf 112710479126669)) (node (lf 56628540203047) (lf 1080966175620202524) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120453641) (lf 8265060189303468556360) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407411962059) (lf 8191075026037589147668) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 46732801122323) (lf 119859652853771) (lf 46732801122323) (lf 46732801122323)) (node (lf 3154468903) (lf 128655344107564) (lf 3154468903) (lf 3154468903)) (node (lf 7449747535) (lf 136355147104376) (lf 7449747535) (lf 7449747535)) (node (lf 3293443) (lf 7305676349792728727578) (lf 3293443) (lf 3293443))) (node (node (lf 102814874558611) (lf 128658296324107) (lf 102814874558611) (lf 102814874558611)) (node (lf 170427993604118) (lf 918833285667848244) (lf 170427993604118) (lf 170427993604118)) (node (lf 14564352199) (lf 7231754255613330292744) (lf 14564352199) (lf 14564352199)) (node (lf 3309873) (lf 7969903263730184568880) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630683653) (lf 126452897726475) (lf 4630683653) (lf 4630683653)) (node (lf 106113677861009) (lf 1116976278525345816) (lf 106113677861009) (lf 106113677861009)) (node (lf 5033746499) (lf 125358956822628) (lf 5033746499) (lf 5033746499)) (node (lf 123710025212121) (lf 7231817308207136849932) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 81605370723245044590002182) (lf 1026915279751708683) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1351817) (lf 8855337961075482624028) (lf 1351817) (lf 1351817)) (node (lf 972888033719779464) (lf 9150593976835685220424) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132507192090799) (lf 114359142055956) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 810733705035423890) (lf 128656283328584) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 62125695688749) (lf 8855355984270085161004) (lf 62125695688749) (lf 62125695688749)) (node (lf 16040845519) (lf 108860778528776) (lf 16040845519) (lf 16040845519)) (node (lf 3162383) (lf 7305649331493499338784) (lf 3162383) (lf 3162383))) (node (node (lf 10477894764999764770828) (lf 1053928084912439320) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 16711688345) (lf 1080983769416859700) (lf 16711688345) (lf 16711688345)) (node (lf 48933972287513) (lf 7305586267904576503816) (lf 48933972287513) (lf 48933972287513)) (node (lf 3506497) (lf 7969930297422576746566) (lf 3506497) (lf 3506497)))) (node (node (node (lf 581639) (lf 1008889885857349639) (lf 581639) (lf 581639)) (node (lf 12013887651) (lf 6641602571436743295004) (lf 12013887651) (lf 12013887651)) (node (lf 55531042054213) (lf 1053952276852965440) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772459235) (lf 7305658327697637818380) (lf 15772459235) (lf 15772459235))) (node (node (lf 5435957261) (lf 1008905279020367879) (lf 5435957261) (lf 5435957261)) (node (lf 1053944579064430763) (lf 1026940572277702684) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 981897982156300482) (lf 1117012568046501964) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1657386792661942320) (lf 7305676347593705472022) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1253401) (lf 123151745449995) (lf 1253401) (lf 1253401)) (node (lf 106114751766673) (lf 1053967668673806380) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085573325) (lf 114359276273686) (lf 123709085573325) (lf 123709085573325)) (node (lf 3522841) (lf 7305658340891777351716) (lf 3522841) (lf 3522841))) (node (node (lf 103914386137229) (lf 7084360455804573614104) (lf 103914386137229) (lf 103914386137229)) (node (lf 855786745484361882) (lf 1008908583326974006) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1117015867454455960) (lf 7453223270889304653832) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3490125))) (node (node (node (lf 13490135177) (lf 864776894657298443) (lf 13490135177) (lf 13490135177)) (node (lf 15369281699) (lf 8264952078723155656732) (lf 15369281699) (lf 15369281699)) (node (lf 1026932878649892996) (lf 1008926176184107072) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15369781412) (lf 8781623033578455236620) (lf 15369781412) (lf 15369781412))) (node (node (lf 7674638256168252833928) (lf 112162668904455) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 103915460059301) (lf 7527082324569524437036) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912724082829) (lf 1080987063388209236) (lf 114912724082829) (lf 114912724082829)) (node (lf 25233924184) (lf 118757322850326) (lf 25233924184) (lf 25233924184))) (node (node (lf 88520954929289) (lf 131956026171504) (lf 88520954929289) (lf 88520954929289)) (node (lf 6863008549520194945170) (lf 7379562419573154644020) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8265082710607389065360) (lf 114362363281476) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3227941) (lf 8781541983078813581350) (lf 3227941) (lf 3227941))) (node (node (lf 6375596055) (lf 102264782618648) (lf 6375596055) (lf 6375596055)) (node (lf 1432179319744348190) (lf 1080992565644099638) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 14832853197) (lf 7969786148149640167432) (lf 14832853197) (lf 14832853197)) (lf 3539297)))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 1597575) (lf 1597575)) (node (lf 87046200935750735069642768) (lf 9150485864056349065240) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 175926222913568) (lf 1008918479200059468) (lf 175926222913568) (lf 175926222913568)) (node (lf 14967070879) (lf 8781623031379431981064) (lf 14967070879) (lf 14967070879))) (node (node (lf 112711552835717) (lf 102266124468231) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282290339) (lf 864776895999770652) (lf 12282290339) (lf 12282290339)) (node (lf 48933166948361) (lf 1008916274136907848) (lf 48933166948361) (lf 48933166948361)) (node (lf 130857656139978) (lf 91269397528596) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 46732801187861) (lf 1035933474257109003) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449468967) (lf 8265006130714777223212) (lf 7449468967) (lf 7449468967)) (node (lf 6375989319) (lf 9150612004428334268512) (lf 6375989319) (lf 6375989319)) (node (lf 3482023) (lf 7969786158045244817434) (lf 3482023) (lf 3482023))) (node (node (lf 120409073901723) (lf 136355146424440) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015642841239) (lf 1053954475070947380) (lf 105015642841239) (lf 105015642841239)) (node (lf 14967005383) (lf 8190984947447971807240) (lf 14967005383) (lf 14967005383)) (node (lf 3473717) (lf 7674737351848366751806) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13221568645) (lf 774702701744422923) (lf 13221568645) (lf 13221568645)) (node (lf 8264866511433774596240) (lf 1080983767537811480) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 15235326147) (lf 1026943872825852000) (lf 15235326147) (lf 15235326147)) (node (lf 123710025179297) (lf 7969687071156861091852) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1695889) (lf 1116987273641295883) (lf 1695889) (lf 1695889)) (node (lf 10994466657705893576714) (lf 8265060165114212745244) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12175202411205714526218) (lf 1117021363871088712) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16040943847) (lf 6272586621870053474326) (lf 16040943847) (lf 16040943847))) (node (node (lf 1237015) (lf 112155823800331) (lf 1237015) (lf 1237015)) (node (lf 11215908654132681342992) (lf 128654403862572) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 62127843434569) (lf 1114120) (lf 62127843434569) (lf 62127843434569)) (node (lf 3293455) (lf 93469226123296) (lf 3293455) (lf 3293455))) (node (node (lf 1279039888305586188) (lf 837764098891808792) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 105016045559979) (lf 1053965470187388980) (lf 105016045559979) (lf 105016045559979)) (node (lf 66526963769369) (lf 6272586614173472079880) (lf 66526963769369) (lf 66526963769369)) (node (lf 3162439) (lf 122059079008326) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1630343) (lf 1026904284635267083) (lf 1630343) (lf 1630343)) (node (lf 29140078338083) (lf 774704903452196892) (lf 29140078338083) (lf 29140078338083)) (node (lf 112713432342723) (lf 8265060184905422045248) (lf 112713432342723) (lf 112713432342723)) (node (lf 15504007363) (lf 7453250294686092181516) (lf 15504007363) (lf 15504007363))) (node (node (lf 3288604689) (lf 1035926879402246196) (lf 3288604689) (lf 3288604689)) (node (lf 26941055131685) (lf 8412724189696705167388) (lf 26941055131685) (lf 26941055131685)) (node (lf 1053962173398212802) (lf 9150611993433217990732) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175186096) (lf 96767089967126) (lf 16175186096) (lf 16175186096))) (node (node (lf 18143619768329) (lf 15704162315) (lf 18143619768329) (lf 18143619768329)) (node (lf 16174817457) (lf 819754093865517108) (lf 16174817457) (lf 16174817457)) (node (lf 132506252353743) (lf 91270202834976) (lf 132506252353743) (lf 132506252353743)) (node (lf 3277083) (lf 108862657576996) (lf 3277083) (lf 3277083))) (node (node (lf 8117414157133615939732) (lf 981883685014241304) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12685107357) (lf 864791189650931766) (lf 12685107357) (lf 12685107357)) (node (lf 121510733439131) (lf 7010510420318724866056) (lf 121510733439131) (lf 121510733439131)) (lf 3424597))) (node (node (node (lf 352267) (lf 85770967351324) (lf 352267) (lf 352267)) (node (lf 12148121765) (lf 9150395794262824747036) (lf 12148121765) (lf 12148121765)) (node (lf 12027628456416746422278) (lf 1117012567241195584) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 61029808136231) (lf 82473304375316) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10134659219) (lf 125356808634379) (lf 10134659219) (lf 10134659219)) (node (lf 97318390243469) (lf 8412526040109193527340) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510062301381) (lf 1117018059967332436) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040845503) (lf 7305631313796454940698) (lf 16040845503) (lf 16040845503))) (node (node (lf 10268876937) (lf 1026943867054456843) (lf 10268876937) (lf 10268876937)) (node (lf 169328347742228) (lf 8265006135112823734324) (lf 169328347742228) (lf 169328347742228)) (node (lf 8855446076609772716176) (lf 1654858) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3309863) (lf 118758396592166) (lf 3309863) (lf 3309863))) (node (node (lf 12819112095) (lf 128655343943704) (lf 12819112095) (lf 12819112095)) (node (lf 12953575607) (lf 105565599203392) (lf 12953575607) (lf 12953575607)) (node (lf 14832738461) (lf 104462731952136) (lf 14832738461) (lf 14832738461)) (lf 3506533))))) (node (node (node (node (node (lf 548869) (lf 3309935) (lf 548869) (lf 548869)) (node (lf 12819095703) (lf 981890282084106264) (lf 12819095703) (lf 12819095703)) (node (lf 12819325103) (lf 1116998273187381312) (lf 12819325103) (lf 12819325103)) (node (lf 15101321435) (lf 107761266884616) (lf 15101321435) (lf 15101321435))) (node (node (lf 80999653353768227677749252) (lf 1008892084880637963) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15369281669) (lf 900822190525055004) (lf 15369281669) (lf 15369281669)) (node (lf 15503794375) (lf 1053967670015983680) (lf 15503794375) (lf 15503794375)) (node (lf 131407143526567) (lf 7969687075554907602964) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 12013723795) (lf 136351925198968) (lf 12013723795) (lf 12013723795)) (node (lf 846773498580123788) (lf 1053942379905990700) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 936861435992506508) (lf 128657894621280) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 15973728446) (lf 7305649328194964455450) (lf 15973728446) (lf 15973728446))) (node (node (lf 1269787) (lf 1117015861950873696) (lf 1269787) (lf 1269787)) (node (lf 12685058197) (lf 900818887158333492) (lf 12685058197) (lf 12685058197)) (node (lf 14698569875) (lf 1818718) (lf 14698569875) (lf 14698569875)) (node (lf 3440941) (lf 8781541985277836836906) (lf 3440941) (lf 3440941)))) (node (node (node (lf 872488965) (lf 3219847) (lf 872488965) (lf 872488965)) (node (lf 123705863954585) (lf 1053954473191899160) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953559201) (lf 14631256148) (lf 12953559201) (lf 12953559201)) (node (lf 53332689952801) (lf 81373255860236) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 918828892453732493) (lf 94563637493767) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 127005875298467) (lf 9150449837458353291292) (lf 127005875298467) (lf 127005875298467)) (node (lf 119311039013063) (lf 1026940575230492744) (lf 119311039013063) (lf 119311039013063)) (node (lf 62129856897103) (lf 7305793440084505690132) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 99516339626131) (lf 109960223162440) (lf 99516339626131) (lf 99516339626131)) (node (lf 11745452199) (lf 8265042159511796252716) (lf 11745452199) (lf 11745452199)) (node (lf 14966989007) (lf 9150666049822886068324) (lf 14966989007) (lf 14966989007)) (node (lf 3227913) (lf 7453376403172240179226) (lf 3227913) (lf 3227913))) (node (node (lf 981886983818403986) (lf 6641530511643681980440) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1499289) (lf 1026919677798547508) (lf 1499289) (lf 1499289)) (node (lf 122060287819926) (lf 7231790284410349322248) (lf 122060287819926) (lf 122060287819926)) (node (lf 3522871) (lf 7453376426261984362564) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221666949) (lf 864774700399067160) (lf 13221666949) (lf 13221666949)) (node (lf 2617548835) (lf 8855446045267516456984) (lf 2617548835) (lf 2617548835)) (node (lf 15235375299) (lf 1080989267377651812) (lf 15235375299) (lf 15235375299)) (node (lf 123709622460577) (lf 7453205258689818394636) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1695903) (lf 900818886352863243) (lf 1695903) (lf 1695903)) (node (lf 102815948431523) (lf 119857237098524) (lf 102815948431523) (lf 102815948431523)) (node (lf 120410282221763) (lf 128656551346252) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040911055) (lf 6125039690877872898070) (lf 16040911055) (lf 16040911055))) (node (node (lf 10256632915856673923078) (lf 128656551280647) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 132503030849709) (lf 1035947772606201900) (lf 132503030849709) (lf 132503030849709)) (node (lf 62127843418129) (lf 114358605185036) (lf 62127843418129) (lf 62127843418129)) (node (lf 3227927) (lf 7674737335355692335136) (lf 3227927) (lf 3227927))) (node (node (lf 103914386186389) (lf 981879286967664664) (lf 103914386186389) (lf 103914386186389)) (node (lf 105015911276699) (lf 9150611980239078457396) (lf 105015911276699) (lf 105015911276699)) (node (lf 16711885001) (lf 7231844327605877866504) (lf 16711885001) (lf 16711885001)) (node (lf 3457353) (lf 130856380121176) (lf 3457353) (lf 3457353)))) (node (node (node (lf 9740205138888510980100) (lf 1116976279532273688) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 55528357404677) (lf 8855211860285916020764) (lf 55528357404677) (lf 55528357404677)) (node (lf 125907571875973) (lf 119859653017664) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876069) (lf 107761535320076) (lf 1876069) (lf 1876069))) (node (node (lf 11879456909) (lf 1080962874132037643) (lf 11879456909) (lf 11879456909)) (node (lf 1351106279510458404) (lf 1053967667600064540) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1495239061920104516) (lf 123159932829780) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1859763) (lf 7674737329858134196246) (lf 1859763) (lf 1859763))) (node (node (lf 48929945329673) (lf 123159933149280) (lf 48929945329673) (lf 48929945329673)) (node (lf 12148170915) (lf 102266661666868) (lf 12148170915) (lf 12148170915)) (node (lf 123709085556881) (lf 118757993938976) (lf 123709085556881) (lf 123709085556881)) (node (lf 3522845) (lf 7231916401692590342182) (lf 3522845) (lf 3522845))) (node (node (lf 2214846487) (lf 9150395792063801491480) (lf 2214846487) (lf 2214846487)) (node (lf 12684992669) (lf 1008906378532257846) (lf 12684992669) (lf 12684992669)) (node (lf 120410684874907) (lf 91268592222216) (lf 120410684874907) (lf 120410684874907)) (lf 3277151)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457393) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 53330676293663) (lf 8855301930079440338968) (lf 53330676293663) (lf 53330676293663)) (node (lf 7084410014100092207262) (lf 1008916280176803912) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15101321375) (lf 8191246156226359771144) (lf 15101321375) (lf 15101321375))) (node (node (lf 95117487743109) (lf 1035913683047514123) (lf 95117487743109) (lf 95117487743109)) (node (lf 125906229436549) (lf 1008908581582143516) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933166964805) (lf 9150666030031676768320) (lf 48933166964805) (lf 48933166964805)) (node (lf 127008761233574) (lf 7305631310497920057364) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 7748434236364146507923) (lf 105562176651328) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288719399) (lf 119859251085356) (lf 3288719399) (lf 3288719399)) (node (lf 5436465227) (lf 1080989269525135460) (lf 5436465227) (lf 5436465227)) (node (lf 3227907) (lf 7969741122048971030554) (lf 3227907) (lf 3227907))) (node (node (lf 1270031589404983306) (lf 1080989263955099748) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 34638307581975) (lf 1053952276047659060) (lf 34638307581975) (lf 34638307581975)) (node (lf 1531272257522401300) (lf 6124949611188743929864) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3178801) (lf 7969876242132420296752) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1409392645) (lf 85770966892555) (lf 1409392645) (lf 1409392645)) (node (lf 106113677893777) (lf 1026904284635758616) (lf 106113677893777) (lf 106113677893777)) (node (lf 1597507) (lf 131953878499412) (lf 1597507) (lf 1597507)) (node (lf 1585320401457250336) (lf 82472767504396) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 385055) (lf 119858310512651) (lf 385055) (lf 385055)) (node (lf 1368201) (lf 8265042150715703230492) (lf 1368201) (lf 1368201)) (node (lf 119311039013001) (lf 8412724213885960978504) (lf 119311039013001) (lf 119311039013001)) (node (lf 132507192090855) (lf 108861583835156) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 99516339626117) (lf 1008916276754251848) (lf 99516339626117) (lf 99516339626117)) (node (lf 16040452263) (lf 981896880496148524) (lf 16040452263) (lf 16040452263)) (node (lf 16040714443) (lf 87970057289736) (lf 16040714443) (lf 16040714443)) (node (lf 3178765) (lf 111061009776666) (lf 3178765) (lf 3178765))) (node (node (lf 18143888236557) (lf 981870490874511384) (lf 18143888236557) (lf 18143888236557)) (node (lf 2039989) (lf 1008926175378800692) (lf 2039989) (lf 2039989)) (node (lf 66526963769429) (lf 81372987424776) (lf 66526963769429) (lf 66526963769429)) (node (lf 3408193) (lf 122058944790596) (lf 3408193) (lf 3408193)))) (node (node (node (lf 73735) (lf 83571944095768) (lf 73735) (lf 73735)) (node (lf 11476967587) (lf 9150611964845915668504) (lf 11476967587) (lf 11476967587)) (node (lf 55531042021443) (lf 1117024661466447984) (lf 55531042021443) (lf 55531042021443)) (node (lf 1013431976446263456) (lf 87970325725196) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1140957193) (lf 98961684070411) (lf 1140957193) (lf 1140957193)) (node (lf 129205167022243) (lf 1080949679992766492) (lf 129205167022243) (lf 129205167022243)) (node (lf 129206509461699) (lf 1026940575498928204) (lf 129206509461699) (lf 129206509461699)) (node (lf 62129856716849) (lf 7305649325995941199894) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10671546515) (lf 14630838356) (lf 10671546515) (lf 10671546515)) (node (lf 12953460909) (lf 1053965469650518060) (lf 12953460909) (lf 12953460909)) (node (lf 101553310987325458780586000) (lf 114359142055956) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3408153) (lf 118757993938976) (lf 3408153) (lf 3408153))) (node (node (lf 121506840682645) (lf 8855211858086892765208) (lf 121506840682645) (lf 121506840682645)) (node (lf 855787295844221082) (lf 9150666023434607001652) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123709622395033) (lf 7969714090555602108424) (lf 123709622395033) (lf 123709622395033)) (lf 3391821))) (node (node (node (lf 10268778629) (lf 810733698323546123) (lf 10268778629) (lf 10268778629)) (node (lf 10773348927598900822020) (lf 7527082315773431414812) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8412634141899923931268) (lf 128655746039872) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 195719848296484) (lf 111060070252556) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 11879587985) (lf 1116992771199516683) (lf 11879587985) (lf 11879587985)) (node (lf 97318390292645) (lf 1117021360918298652) (lf 97318390292645) (lf 97318390292645)) (node (lf 1495239061920055308) (lf 136354072559700) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 25233924184) (lf 7969903249436533407766) (lf 25233924184) (lf 25233924184))) (node (node (lf 10330573015638421438472) (lf 126458468032614) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12282388627) (lf 128655344173108) (lf 12282388627) (lf 12282388627)) (node (lf 132505178546321) (lf 114360618450986) (lf 132505178546321) (lf 132505178546321)) (node (lf 3277089) (lf 7453376409769309945894) (lf 3277089) (lf 3277089))) (node (node (lf 4228112411) (lf 864793393237590040) (lf 4228112411) (lf 4228112411)) (node (lf 35738356211743) (lf 128657491673142) (lf 35738356211743) (lf 35738356211743)) (node (lf 990912328639266970) (lf 7231916385199915925512) (lf 990912328639266970) (lf 990912328639266970)) (lf 3440993)))) (node (node (node (node (lf 1597573) (lf 3375481) (lf 1597573) (lf 1597573)) (node (lf 53330676293657) (lf 8265042148516679974936) (lf 53330676293657) (lf 53330676293657)) (node (lf 175926223028256) (lf 1117002671233892424) (lf 175926223028256) (lf 175926223028256)) (node (lf 1827035) (lf 114358336749576) (lf 1827035) (lf 1827035))) (node (node (lf 112711552868493) (lf 1116978477548142603) (lf 112711552868493) (lf 112711552868493)) (node (lf 10846928735012479320070) (lf 1116994972639232028) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933166964745) (lf 8412634141893413404744) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407411962027) (lf 87970862596116) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 29139004497941) (lf 1008911876090232843) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243499) (lf 1116994973712973868) (lf 4228243499) (lf 4228243499)) (node (lf 5302214727) (lf 1117024663613931632) (lf 5302214727) (lf 5302214727)) (node (lf 3318163) (lf 7674611231267590848538) (lf 3318163) (lf 3318163))) (node (node (lf 120407060603027) (lf 1080990361923141643) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819292339) (lf 981896881033019444) (lf 12819292339) (lf 12819292339)) (node (lf 14564352151) (lf 7305541231908302716936) (lf 14564352151) (lf 14564352151)) (node (lf 3375413) (lf 114361021104176) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630814725) (lf 702645113813434392) (lf 4630814725) (lf 4630814725)) (node (lf 123705863905425) (lf 1008926173499752472) (lf 123705863905425) (lf 123705863905425)) (node (lf 13356277955) (lf 15705260218) (lf 13356277955) (lf 13356277955)) (node (lf 123710025212113) (lf 7305604284502109274124) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1187975) (lf 1035922479140667403) (lf 1187975) (lf 1187975)) (node (lf 1450121) (lf 9150485866255372320796) (lf 1450121) (lf 1450121)) (node (lf 972891882211819656) (lf 1053967670552854600) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16175194343) (lf 118757188632596) (lf 16175194343) (lf 16175194343))) (node (node (lf 810731505810817156) (lf 1080973870792310856) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 62126769446959) (lf 119858310840364) (lf 62126769446959) (lf 62126769446959)) (node (lf 1712209) (lf 111059801817096) (lf 1712209) (lf 1712209)) (node (lf 3211535) (lf 7674584212968361459744) (lf 3211535) (lf 3211535))) (node (node (lf 1279039888305635348) (lf 8855139800492854706200) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 2039961) (lf 1117012566435889204) (lf 2039961) (lf 2039961)) (node (lf 66526426865689) (lf 7969669054559328321544) (lf 66526426865689) (lf 66526426865689)) (node (lf 3522881) (lf 8191291226307494019142) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1122439) (lf 1008889888475185176) (lf 1122439) (lf 1122439)) (node (lf 15235113123) (lf 837764099160244252) (lf 15235113123) (lf 15235113123)) (node (lf 55531042086981) (lf 9150485886046581620800) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789635) (lf 7674593209172499939340) (lf 15369789635) (lf 15369789635))) (node (node (lf 2214731785) (lf 1008905281637974068) (lf 2214731785) (lf 2214731785)) (node (lf 1053944578930204834) (lf 128657491460124) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1053955576194228418) (lf 1053965471798001740) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 202317723467824) (lf 7969759134248457289750) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 18143619768341) (lf 125353386082388) (lf 18143619768341) (lf 18143619768341)) (node (lf 132504104607917) (lf 9150611975841031946284) (lf 132504104607917) (lf 132504104607917)) (node (lf 132505178595533) (lf 93468823470106) (lf 132505178595533) (lf 132505178595533)) (node (lf 3162395) (lf 93469494558756) (lf 3162395) (lf 3162395))) (node (node (lf 121506572181645) (lf 7379508360984463310872) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953559227) (lf 1026922981836488758) (lf 12953559227) (lf 12953559227)) (node (lf 122610379350219) (lf 7969732104954111623176) (lf 122610379350219) (lf 122610379350219)) (lf 3244369))) (node (node (node (lf 7379382255801213173892) (lf 900805696441352220) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 99517413499043) (lf 8412526031313100505116) (lf 99517413499043) (lf 99517413499043)) (node (lf 1630279) (lf 1026940574693621824) (lf 1630279) (lf 1630279)) (node (lf 125909249589412) (lf 5903633724897170210836) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1543675923) (lf 112162668904459) (lf 1543675923) (lf 1543675923)) (node (lf 95119232770189) (lf 810742496564248620) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793849541) (lf 1117015860944044116) (lf 121509793849541) (lf 121509793849541)) (node (lf 2040024) (lf 122055857782806) (lf 2040024) (lf 2040024))) (node (node (lf 10805780631) (lf 131956025982987) (lf 10805780631) (lf 10805780631)) (node (lf 1482805) (lf 7527136372163099492404) (lf 1482805) (lf 1482805)) (node (lf 8855378520966094717072) (lf 1605700) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3162407) (lf 7969903258232626429990) (lf 3162407) (lf 3162407))) (node (node (lf 6375858207) (lf 119859250921496) (lf 6375858207) (lf 6375858207)) (node (lf 12953575611) (lf 1117021362663129142) (lf 12953575611) (lf 12953575611)) (node (lf 14832853149) (lf 96766150443016) (lf 14832853149) (lf 14832853149)) (lf 3391845)))) (node (node (node (node (lf 1335443) (lf 3473785) (lf 1335443) (lf 1335443)) (node (lf 87046201075363972919787536) (lf 918817892505059352) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12953575613) (lf 1026932877709574220) (lf 12953575613) (lf 12953575613)) (node (lf 1827023) (lf 122054918258696) (lf 1827023) (lf 1827023))) (node (node (lf 112711552966797) (lf 102266124468235) (lf 112711552966797) (lf 112711552966797)) (node (lf 15503515811) (lf 981890282352541724) (lf 15503515811) (lf 15503515811)) (node (lf 48933703852041) (lf 128656282910792) (lf 48933703852041) (lf 48933703852041)) (node (lf 130857656139946) (lf 7969786154746709934100) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 83417800140907063963435012) (lf 128655745875979) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449600047) (lf 8855301941074556616748) (lf 7449600047) (lf 7449600047)) (node (lf 7449731143) (lf 1117021365481701472) (lf 7449731143) (lf 7449731143)) (node (lf 3514795) (lf 7969849208440028119066) (lf 3514795) (lf 3514795))) (node (node (lf 120409073868947) (lf 136355146301451) (lf 120409073868947) (lf 120409073868947)) (node (lf 855784546461073558) (lf 8855355988668131672116) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14966907031) (lf 76974940848136) (lf 14966907031) (lf 14966907031)) (node (lf 3506485) (lf 108864402407486) (lf 3506485) (lf 3506485)))) (node (node (node (lf 10000375941) (lf 810731499300257799) (lf 10000375941) (lf 10000375941)) (node (lf 8265006124671624773784) (lf 1117012564556840984) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 13624729795) (lf 128657894359136) (lf 13624729795) (lf 13624729795)) (node (lf 123710025113761) (lf 8781343810401557757964) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1302663) (lf 102266661404683) (lf 1302663) (lf 1302663)) (node (lf 1342096881098178570) (lf 8412634117704157593628) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 1486229663507824650) (lf 9150666034429723279432) (lf 1486229663507824650) (lf 1486229663507824650)) (node (lf 131407411994831) (lf 7010456384819777716246) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 30238247673875) (lf 119860458258443) (lf 30238247673875) (lf 30238247673875)) (node (lf 11216124826914795126800) (lf 1080958476085788716) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62128917192783) (lf 81373255860236) (lf 62128917192783) (lf 62128917192783)) (node (lf 3326223) (lf 96767761055776) (lf 3326223) (lf 3326223))) (node (node (lf 88521223397517) (lf 7084324427007554584600) (lf 88521223397517) (lf 88521223397517)) (node (lf 105016045559963) (lf 8855446060660679245876) (lf 105016045559963) (lf 105016045559963)) (node (lf 66526426767385) (lf 7305604282303086018568) (lf 66526426767385) (lf 66526426767385)) (node (lf 3211591) (lf 130855172161606) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1122313) (lf 1035911486239457304) (lf 1122313) (lf 1122313)) (node (lf 55528357404707) (lf 981879287236100124) (lf 55528357404707) (lf 55528357404707)) (node (lf 125907571876035) (lf 8412634137495366893632) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504007331) (lf 93467883945996) (lf 15504007331) (lf 15504007331))) (node (node (lf 5436088337) (lf 1035926877187244043) (lf 5436088337) (lf 5436088337)) (node (lf 26941055131661) (lf 1053965468576776220) (lf 26941055131661) (lf 26941055131661)) (node (lf 1679437) (lf 1053968770332934220) (lf 1679437) (lf 1679437)) (node (lf 132507124760752) (lf 7969849206241004863510) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 48930482233367) (lf 131950455947348) (lf 48930482233367) (lf 48930482233367)) (node (lf 16174686353) (lf 8264961099116549947444) (lf 16174686353) (lf 16174686353)) (node (lf 123709085556937) (lf 96767761055776) (lf 123709085556937) (lf 123709085556937)) (node (lf 3391773) (lf 7969903257133114802212) (lf 3391773) (lf 3391773))) (node (node (lf 8117414157133615939724) (lf 8264952076524132401176) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12953559213) (lf 1053947878135300150) (lf 12953559213) (lf 12953559213)) (node (lf 121510733373595) (lf 7231871349203642138632) (lf 121510733373595) (lf 121510733373595)) (lf 3473749))) (node (node (node (lf 614411) (lf 85767544340491) (lf 614411) (lf 614411)) (node (lf 11611185285) (lf 819740899725983772) (lf 11611185285) (lf 11611185285)) (node (lf 98531217785703672605851654) (lf 8412724209487914467392) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 196819964190790) (lf 6272586620770541846548) (lf 196819964190790) (lf 196819964190790))) (node (node (lf 10403094675) (lf 126456320548966) (lf 10403094675) (lf 10403094675)) (node (lf 103915728511117) (lf 1053941280394346540) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724033677) (lf 131957099724884) (lf 114912724033677) (lf 114912724033677)) (node (lf 1949918) (lf 7453205266386399789082) (lf 1949918) (lf 1949918))) (node (node (lf 14563877013) (lf 1035951068658057312) (lf 14563877013) (lf 14563877013)) (node (lf 169328347742228) (lf 8412580087702768582708) (lf 169328347742228) (lf 169328347742228)) (node (lf 1794259) (lf 118761215164496) (lf 1794259) (lf 1794259)) (node (lf 3195179) (lf 96768432144426) (lf 3195179) (lf 3195179))) (node (node (lf 14966595743) (lf 1080966175351767064) (lf 14966595743) (lf 14966595743)) (node (lf 12953575599) (lf 119859653853248) (lf 12953575599) (lf 12953575599)) (node (lf 1008927827197264028) (lf 7305793433487435923464) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 3539301))))) (node (node (node (node (node (lf 155659) (lf 3342703) (lf 155659) (lf 155659)) (node (lf 14966579351) (lf 8265006119719660945432) (lf 14966579351) (lf 14966579351)) (node (lf 12819325087) (lf 918844287629230152) (lf 12819325087) (lf 12819325087)) (node (lf 15101321435) (lf 7453376393276635529224) (lf 15101321435) (lf 15101321435))) (node (node (lf 81000833945388945089052676) (lf 1026906483658555399) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 99517413499013) (lf 918836589034569756) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486430125394151096454) (lf 8855464081656258527296) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143297191) (lf 84672327663636) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14161207443) (lf 136351925075979) (lf 14161207443) (lf 14161207443)) (node (lf 846771849111306380) (lf 900822191598796844) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 990906280989769868) (lf 1080987070501879904) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 3162371) (lf 7969732114849716273178) (lf 3162371) (lf 3162371))) (node (node (lf 10404098780955983101962) (lf 1117015860944044043) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12148056213) (lf 981894682009731124) (lf 12148056213) (lf 12148056213)) (node (lf 48933972254741) (lf 5460866824533992112136) (lf 48933972254741) (lf 48933972254741)) (node (lf 3457325) (lf 7969903260431649685546) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1409359877) (lf 3416479) (lf 1409359877) (lf 1409359877)) (node (lf 123708011454623) (lf 9150503878454858579992) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557105825) (lf 123157785346132) (lf 106115557105825) (lf 106115557105825)) (node (lf 53332287299617) (lf 7305586270103599759372) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 918828892453707908) (lf 94567060373548) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8486322024707295297670) (lf 7527172387765978988572) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912455614601) (lf 128657491820616) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129856897071) (lf 7969876226739257507860) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 86321931657349) (lf 119860189790215) (lf 86321931657349) (lf 86321931657349)) (node (lf 12819226795) (lf 1053952275510788140) (lf 12819226795) (lf 12819226795)) (node (lf 16040730831) (lf 1117024664687673456) (lf 16040730831) (lf 16040730831)) (node (lf 3260681) (lf 7674737332057157451802) (lf 3260681) (lf 3260681))) (node (node (lf 981886983952621714) (lf 837755302798655512) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 2039991) (lf 128654940733492) (lf 2039991) (lf 2039991)) (node (lf 122059885166742) (lf 7305577260705321746440) (lf 122059885166742) (lf 122059885166742)) (node (lf 3162431) (lf 108864805060676) (lf 3162431) (lf 3162431)))) (node (node (node (lf 13221798021) (lf 864774695634010123) (lf 13221798021) (lf 13221798021)) (node (lf 2885984291) (lf 9150593950447406153752) (lf 2885984291) (lf 2885984291)) (node (lf 8338874188302428700867) (lf 1117018064396681316) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1013431976714764496) (lf 7674566187574735667212) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1695919) (lf 918833285130780683) (lf 1695919) (lf 1695919)) (node (lf 129204227498147) (lf 1008892084881096732) (lf 129204227498147) (lf 129204227498147)) (node (lf 129206375243971) (lf 1080976068271833164) (lf 129206375243971) (lf 129206375243971)) (node (lf 16040911023) (lf 7305631311597431685142) (lf 16040911023) (lf 16040911023))) (node (node (lf 10256632915856606773254) (lf 128656551280651) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953460911) (lf 128657491591212) (lf 12953460911) (lf 12953460911)) (node (lf 62128917192777) (lf 1146892) (lf 62128917192777) (lf 62128917192777)) (node (lf 3277079) (lf 7969885240535582031904) (lf 3277079) (lf 3277079))) (node (node (lf 121506572230805) (lf 8264916047727113371672) (lf 121506572230805) (lf 121506572230805)) (node (lf 105015911211163) (lf 1053968768722321460) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564270233) (lf 7305631303900850290696) (lf 14564270233) (lf 14564270233)) (lf 3195211))) (node (node (node (lf 9740205143286557491204) (lf 774704906874748956) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 55528894275589) (lf 9150359765465805717532) (lf 55528894275589) (lf 55528894275589)) (node (lf 125907840311429) (lf 1008911876090396736) (lf 125907840311429) (lf 125907840311429)) (node (lf 23891583044) (lf 7674737324360576057356) (lf 23891583044) (lf 23891583044))) (node (node (lf 14026940557) (lf 1116991672695062580) (lf 14026940557) (lf 14026940557)) (node (lf 1351106279510458380) (lf 8855464061865049227292) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 12248998395249496195084) (lf 125358956118100) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1728691) (lf 7969885235038023893014) (lf 1728691) (lf 1728691))) (node (node (lf 48930482233353) (lf 123159932829707) (lf 48930482233353) (lf 48930482233353)) (node (lf 12148170899) (lf 119859251150900) (lf 12148170899) (lf 12148170899)) (node (lf 132505178579089) (lf 1310752) (lf 132505178579089) (lf 132505178579089)) (node (lf 3178785) (lf 7305703377987562766374) (lf 3178785) (lf 3178785))) (node (node (lf 4228128799) (lf 7084369463003828371480) (lf 4228128799) (lf 4228128799)) (node (lf 7084401006900703232156) (lf 1035927976699134006) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 999920078253867210) (lf 6494019600652427411464) (lf 999920078253867210) (lf 999920078253867210)) (lf 3318163)))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 1106053) (lf 1106053)) (node (lf 35736342732825) (lf 9150449835259330035736) (lf 35736342732825) (lf 35736342732825)) (node (lf 1581121) (lf 1026930678686318664) (lf 1581121) (lf 1581121)) (node (lf 15101321423) (lf 108860778528776) (lf 15101321423) (lf 15101321423))) (node (node (lf 112709673787525) (lf 128653329661963) (lf 112709673787525) (lf 112709673787525)) (node (lf 8412526040113556504708) (lf 1026922980091658268) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 40136939708425) (lf 918844280784126024) (lf 40136939708425) (lf 40136939708425)) (node (lf 130857387475110) (lf 7674566191972782178324) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 1220629) (lf 105558753935371) (lf 1220629) (lf 1220629)) (node (lf 4228259887) (lf 1008908582655885356) (lf 4228259887) (lf 4228259887)) (node (lf 5436465223) (lf 1117018066544164964) (lf 5436465223) (lf 5436465223)) (node (lf 3252619) (lf 6494019610548032061466) (lf 3252619) (lf 3252619))) (node (node (lf 102815008792731) (lf 1080989262411497483) (lf 102815008792731) (lf 102815008792731)) (node (lf 170428463505446) (lf 8855337974269622157364) (lf 170428463505446) (lf 170428463505446)) (node (lf 186922681532436) (lf 6272523563778688778248) (lf 186922681532436) (lf 186922681532436)) (node (lf 3211569) (lf 107763951239216) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483134469) (lf 9060384779) (lf 2483134469) (lf 2483134469)) (node (lf 123705863938193) (lf 128653061685272) (lf 123705863938193) (lf 123705863938193)) (node (lf 4765294659) (lf 136351925076052) (lf 4765294659) (lf 4765294659)) (node (lf 12986944728738332016672) (lf 6125012663782550487052) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 647199) (lf 1008900883591462956) (lf 647199) (lf 647199)) (node (lf 1450149) (lf 8412616103305648078876) (lf 1450149) (lf 1450149)) (node (lf 7969930299079227113608) (lf 1053965471529566280) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16175194347) (lf 111060607123476) (lf 16175194347) (lf 16175194347))) (node (node (lf 6641530511650192507012) (lf 1026930675263766600) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040583343) (lf 8265060173910305767468) (lf 16040583343) (lf 16040583343)) (node (lf 14966972615) (lf 93467615510536) (lf 14966972615) (lf 14966972615)) (node (lf 3195149) (lf 8191327230915257237530) (lf 3195149) (lf 3195149))) (node (node (lf 15944730714125) (lf 8264843990133075312664) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581209) (lf 1026940573888315444) (lf 1581209) (lf 1581209)) (node (lf 53332287332377) (lf 5903633718300100444168) (lf 53332287332377) (lf 53332287332377)) (node (lf 3440961) (lf 130855037943876) (lf 3440961) (lf 3440961)))) (node (node (node (lf 188423) (lf 119856969080856) (lf 188423) (lf 188423)) (node (lf 12013838499) (lf 1080992563630833688) (lf 12013838499) (lf 12013838499)) (node (lf 46734412161093) (lf 900825484228100160) (lf 46734412161093) (lf 46734412161093)) (node (lf 1013430876934635680) (lf 7231862344203410636812) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 2214731789) (lf 119858848129076) (lf 2214731789) (lf 2214731789)) (node (lf 837765199746654370) (lf 1116978477548601372) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 129207314800843) (lf 128657491853388) (lf 129207314800843) (lf 129207314800843)) (node (lf 202317723713616) (lf 7969732112650693017622) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 12282159251) (lf 14630420491) (lf 12282159251) (lf 12282159251)) (node (lf 11879686289) (lf 8855446056262632734764) (lf 11879686289) (lf 11879686289)) (node (lf 101553901350691461298454544) (lf 118757188632596) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3424537) (lf 122056528871456) (lf 3424537) (lf 3424537))) (node (node (lf 103914654638221) (lf 9150359763266782461976) (lf 103914654638221) (lf 103914654638221)) (node (lf 855787295844155546) (lf 918836590779400246) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 136904298930329) (lf 87970057289736) (lf 136904298930329) (lf 136904298930329)) (lf 3440973))) (node (node (node (lf 13490004101) (lf 819740903148535836) (lf 13490004101) (lf 13490004101)) (node (lf 11611185315) (lf 810733700471226396) (lf 11611185315) (lf 11611185315)) (node (lf 1026930679425286276) (lf 1080969471202066496) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 125909316706469) (lf 8191327223218675843084) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 14027071633) (lf 105565599039499) (lf 14027071633) (lf 14027071633)) (node (lf 103915728511147) (lf 9150666010240467468316) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912724082885) (lf 1026943867054456916) (lf 114912724082885) (lf 114912724082885)) (node (lf 3080313) (lf 114359276273686) (lf 3080313) (lf 3080313))) (node (node (lf 84122774184073) (lf 126458467762187) (lf 84122774184073) (lf 84122774184073)) (node (lf 12550824099) (lf 1080966177230815284) (lf 12550824099) (lf 12550824099)) (node (lf 132506252353681) (lf 114361021104176) (lf 132506252353681) (lf 132506252353681)) (node (lf 3178789) (lf 7674737338654227218470) (lf 3178789) (lf 3178789))) (node (node (lf 6375596059) (lf 900822190256619544) (lf 6375596059) (lf 6375596059)) (node (lf 11732417495893667069982) (lf 1053965470321606710) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 999919527894007962) (lf 7305703361494888349704) (lf 999919527894007962) (lf 999919527894007962)) (lf 3490145)))) (node (node (node (node (lf 1204359) (lf 3408249) (lf 1204359) (lf 1204359)) (node (lf 53330676293649) (lf 8412616101106624823320) (lf 53330676293649) (lf 53330676293649)) (node (lf 1441187619047604256) (lf 112162668970060) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14967070879) (lf 8191327221019652587528) (lf 14967070879) (lf 14967070879))) (node (node (lf 95118293049477) (lf 810742499986800684) (lf 95118293049477) (lf 95118293049477)) (node (lf 10847144907794593103878) (lf 7379562406379015110684) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933703852101) (lf 9150503904843137646664) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407411765419) (lf 90169885884436) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 46731190542357) (lf 1026926274868150283) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449468971) (lf 864785692092792876) (lf 7449468971) (lf 7449468971)) (node (lf 6375989323) (lf 1053967672163467360) (lf 6375989323) (lf 6375989323)) (node (lf 3326211) (lf 7969759136447480545306) (lf 3326211) (lf 3326211))) (node (node (lf 120409073885339) (lf 1117019160485757030) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819292327) (lf 8265060178308352278580) (lf 12819292327) (lf 12819292327)) (node (lf 14967054535) (lf 7453115184498247565320) (lf 14967054535) (lf 14967054535)) (node (lf 3391797) (lf 8191327243009885143088) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9463472261) (lf 702645106632753163) (lf 9463472261) (lf 9463472261)) (node (lf 123708011454609) (lf 1026940572009267224) (lf 123708011454609) (lf 123708011454609)) (node (lf 13624713411) (lf 131956026589296) (lf 13624713411) (lf 13624713411)) (node (lf 123710025212065) (lf 7453178237092054122508) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 1302673) (lf 128654403534859) (lf 1302673) (lf 1302673)) (node (lf 96768164659336) (lf 918820091528314908) (lf 96768164659336) (lf 96768164659336)) (node (lf 972891882211803272) (lf 9150611991234194735176) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16175194319) (lf 122055723565076) (lf 16175194319) (lf 16175194319))) (node (node (lf 810733704834072708) (lf 1117002667811340360) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 62126769446957) (lf 1008900880974118956) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843434573) (lf 114358336749576) (lf 62127843434573) (lf 62127843434573)) (node (lf 3244303) (lf 90170691190816) (lf 3244303) (lf 3244303))) (node (node (lf 1279039888305635340) (lf 9150287705672744402968) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1116998272919437464) (lf 8412724202890844700724) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 66526963769417) (lf 82472499068936) (lf 66526963769417) (lf 66526963769417)) (node (lf 3547567) (lf 114362497499206) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1237127) (lf 1008889885857349643) (lf 1237127) (lf 1237127)) (node (lf 8338730055520019054755) (lf 7084324429206577840156) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55530505150469) (lf 918839882737614912) (lf 55530505150469) (lf 55530505150469)) (node (lf 15369789603) (lf 7969741114352389636108) (lf 15369789603) (lf 15369789603))) (node (node (lf 3288473609) (lf 1008905279020367883) (lf 3288473609) (lf 3288473609)) (node (lf 1053944579064422562) (lf 1080983767806246940) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1053962173398221003) (lf 9150593979034708475980) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 132507191877809) (lf 7305703369191469744150) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 13745439023113) (lf 125351037141003) (lf 13745439023113) (lf 13745439023113)) (node (lf 132503030833297) (lf 1117021361992040492) (lf 132503030833297) (lf 132503030833297)) (node (lf 123709085573321) (lf 108861986488346) (lf 123709085573321) (lf 123709085573321)) (node (lf 3195163) (lf 96768029491236) (lf 3195163) (lf 3195163))) (node (node (lf 6936696433977169445004) (lf 7527082313574408159256) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12685107381) (lf 128655344189494) (lf 12685107381) (lf 12685107381)) (node (lf 122610379350171) (lf 90169080578056) (lf 122610379350171) (lf 122610379350171)) (lf 3342673))) (node (node (node (lf 106507) (lf 918820094950866972) (lf 106507) (lf 106507)) (node (lf 125905692565667) (lf 1053941279320604700) (lf 125905692565667) (lf 125905692565667)) (node (lf 56629748359235) (lf 128657491755072) (lf 56629748359235) (lf 56629748359235)) (node (lf 15369535652) (lf 7674521155976508391444) (lf 15369535652) (lf 15369535652))) (node (node (lf 1812111379) (lf 12482936843) (lf 1812111379) (lf 1812111379)) (node (lf 103915460059277) (lf 981883686356418604) (lf 103915460059277) (lf 103915460059277)) (node (lf 112713566560397) (lf 128658162090068) (lf 112713566560397) (lf 112713566560397)) (node (lf 1810621) (lf 6272613645666841002010) (lf 1810621) (lf 1810621))) (node (node (lf 14563877015) (lf 136354072682616) (lf 14563877015) (lf 14563877015)) (node (lf 20669964324) (lf 864790090139303988) (lf 20669964324) (lf 20669964324)) (node (lf 8855446076609906966672) (lf 118760544075846) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3211559) (lf 114360350015526) (lf 3211559) (lf 3211559))) (node (node (lf 10805829787) (lf 1008908581313708056) (lf 10805829787) (lf 10805829787)) (node (lf 106115691372719) (lf 900825491073204288) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101305037) (lf 7305766411889671651336) (lf 15101305037) (lf 15101305037)) (lf 3424613)))) (node (node (node (node (lf 1597587) (lf 3506553) (lf 1597587) (lf 1597587)) (node (lf 88521357631641) (lf 981896879153971224) (lf 88521357631641) (lf 88521357631641)) (node (lf 106115691421857) (lf 128656552181836) (lf 106115691421857) (lf 106115691421857)) (node (lf 1826975) (lf 130851011411976) (lf 1826975) (lf 1826975))) (node (node (lf 774704907479523460) (lf 864785690750451723) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12282355879) (lf 8412580074508629049372) (lf 12282355879) (lf 12282355879)) (node (lf 12101460473106039078920) (lf 1080973869248577608) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 130857655943338) (lf 96766955749396) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 83418980732527781374738436) (lf 1116998269764829248) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702699) (lf 9150449846254446313516) (lf 11879702699) (lf 11879702699)) (node (lf 7449862223) (lf 9150666047623862812768) (lf 7449862223) (lf 7449862223)) (node (lf 3547567) (lf 8191210137324945391642) (lf 3547567) (lf 3547567))) (node (node (lf 837756402579759250) (lf 1117024658043895920) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1499317) (lf 9150503893848021368884) (lf 1499317) (lf 1499317)) (node (lf 122060287918278) (lf 5534689829625983565832) (lf 122060287918278) (lf 122060287918278)) (node (lf 3522869) (lf 7969903271426765963326) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11074117765) (lf 810731504870522904) (lf 11074117765) (lf 11074117765)) (node (lf 8265006124671624773776) (lf 8412724187497681911832) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14161600707) (lf 1080987068354396256) (lf 14161600707) (lf 14161600707)) (node (lf 123709890961617) (lf 6493974566855176880140) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1433735) (lf 864790093561856052) (lf 1433735) (lf 1433735)) (node (lf 1342097980609806346) (lf 1053954473460334620) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 113813212455107) (lf 119860458324044) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407411994799) (lf 7305604289999667413014) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 30238650343447) (lf 1026932874287022156) (lf 30238650343447) (lf 30238650343447)) (node (lf 91882494649641645491191824) (lf 1116987273641623596) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 53331750395977) (lf 87970325725196) (lf 53331750395977) (lf 53331750395977)) (node (lf 3195157) (lf 104464342564896) (lf 3195157) (lf 3195157))) (node (node (lf 103914654638235) (lf 7379472332187444281368) (lf 103914654638235) (lf 103914654638235)) (node (lf 103916399648939) (lf 9150593965840568942644) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101272265) (lf 7453178234893030866952) (lf 15101272265) (lf 15101272265)) (node (lf 3227975) (lf 118760812511306) (lf 3227975) (lf 3227975)))) (node (node (node (lf 40133852209157) (lf 128653062103064) (lf 40133852209157) (lf 40133852209157)) (node (lf 55528894275619) (lf 8264916049926136627228) (lf 55528894275619) (lf 55528894275619)) (node (lf 125907840311491) (lf 1053954475876253760) (lf 125907840311491) (lf 125907840311491)) (node (lf 15772442819) (lf 96766418878476) (lf 15772442819) (lf 15772442819))) (node (node (lf 5436219409) (lf 128654940471303) (lf 5436219409) (lf 5436219409)) (node (lf 24741897609229) (lf 8855446047466539712540) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921925) (lf 1080992567120494668) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507124760752) (lf 8191210135125922136086) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 48929945346057) (lf 131948912214027) (lf 48929945346057) (lf 48929945346057)) (node (lf 132504104607889) (lf 864793395116638260) (lf 132504104607889) (lf 132504104607889)) (node (lf 132505178579145) (lf 107762877497376) (lf 132505178579145) (lf 132505178579145)) (node (lf 3440925) (lf 8191327236412815376420) (lf 3440925) (lf 3440925))) (node (node (lf 8117414155484147122316) (lf 8412526029114077249560) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559197) (lf 1053952276181876790) (lf 12953559197) (lf 12953559197)) (node (lf 122610245066955) (lf 7305658325498614562824) (lf 122610245066955) (lf 122610245066955)) (lf 3490133))) (node (node (node (lf 1155085) (lf 119857237516316) (lf 1155085) (lf 1155085)) (node (lf 15369347237) (lf 1053942378832248860) (lf 15369347237) (lf 15369347237)) (node (lf 12027736546106338197510) (lf 1053965470992695360) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 196819964190758) (lf 7231817312605183361044) (lf 196819964190758) (lf 196819964190758))) (node (node (lf 12013707411) (lf 126456320278539) (lf 12013707411) (lf 12013707411)) (node (lf 103915460010125) (lf 8855247897879028072492) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510062301325) (lf 136355146301524) (lf 121510062301325) (lf 121510062301325)) (node (lf 1949886) (lf 7674566195271317061658) (lf 1949886) (lf 1949886))) (node (node (lf 10805780617) (lf 1035951066443415563) (lf 10805780617) (lf 10805780617)) (node (lf 12148170917) (lf 1053947878001082420) (lf 12148170917) (lf 12148170917)) (node (lf 1728707) (lf 122059750096976) (lf 1728707) (lf 1728707)) (node (lf 3244331) (lf 7969849217236121141290) (lf 3244331) (lf 3244331))) (node (node (lf 10671579287) (lf 1116994972370796568) (lf 10671579287) (lf 10671579287)) (node (lf 12953575583) (lf 1008911882130292800) (lf 12953575583) (lf 12953575583)) (node (lf 1826911) (lf 7453367386077380771848) (lf 1826911) (lf 1826911)) (lf 3359079))))))
set_option maxRecDepth 524288 in
private def p32077 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15ca40dd06308f91e3e03b878e90270144821470980a61c22407c1e520a91c3e18c870e900f01dc83e480583ca4282401c1e5211d20060f2904a8fef12747fe4065809a0192030c04d00c1019e026806680c70134031429580a20a52044c0770111022e03b808a857b01ec15e418980f206220c6c079031911f6029847c810b01dc042447b80a611ea23fc05308fd0a660288298828f013c0a34143809e050a0a2c04f028905060278140897701f425d44bd80fa12f2043c077010d0afe03d82be831701e40c547a390361e8a3a7c81b0e9d1fc640d87f68f9b209c3e64783904e1e0a3aec8270eb91c36409870c8ee7204c3b947b790464232383c8230e0d1ed63db87b48f3f1edc3cf478b8f6e1e2a3b2c7b70ec91d4e3db87528fdf1fc43f747df8fe21f7a3e9c7f10fa51d8e3f887628fff203c40047d1901e1f423e2c80f0f891fe640787f88fd320a43ff47ab8f56201a3f3c7ab0fd11f5e3d587d68fcb1f9c402477190061f923b6c8030ed91c2e412870a8e2f20943b8400d8e2e0032389c71300191c46388800c8e1b1c34006470b8e160032383c7070019061e02681e301ae058401381ab030d42ae19386af07ea0b5a3e3c0510f8d03de0f180f6854f0164153448780b6121a0a8c05702a101d602a8074a10705c48414fc980b23f2210cc32f20dd061e10c806081ef01e407b81ab030d42a632f80228f0f203c3c3505781ae415a0ecc3dd0601075e0ec86f703ad429e2e286f4a14b15f42f750a38afa17b2839c6af0e051ea63f387a88eab208c3aa477b801a41cc3bd50a181ea05540a0509f83f2032239cc4850b450a5e02882968b3b16741ce40b38e7202ca3e0c0510f8142762e6864ea13703c484cc52501910d1e1a380c8a12f0d2406450958f761c82408c8110f6e1ed420d503f8bfe169a3e3c313207d1ef63de87bf904a1f1a39bc31f01910d5e1ab80c88e6702cc39987371046204c39087bf212a11ea387c1ed00f21c3a84ac00500c9424e1c680088e1f03e41c6870ea123159c064473d8e7a02ca847c04d02b6050a846c7330165410e8218296a117010c1c3817d025d4186026906080d30134034506180520182825c15b01aa0c34004c04d20c21f9c3bd82950012000c8255061809a1ca43a49060a11306a410d47c181f207ac03d838d030e1f04843d05d0eb1414600680b320a21c2a3c0c7e70f0142161268304a10703ec83647c38f561f0a39ac7350165420619186d8a0ff41e420d4219a0d6086283ec04d019a0214031907b8e4a1cc23e0c0f902810aee03d82ba85f7039417d87c0a0f320643d75077a0ea27845d3811714ed41d683a811502322b2a83aca2f023626ca839c7e70e251c7638e87dea0e315ec31548199036206239dc73b01651f6641387d8a0df149c064471581c21c52836c057040a0e640a8506b8ed61c964098724a0af014482b470f809e1c3a834c0ef0c8a0902833c3770e8b40dc377470f81661cdc3878745028d415e01380608e5f2094397478d8f1a0cf23e0c03f013d1df6412877c8eeb0344170833c8e2b00dc04f47098eea1dec38487150e421f0482b50658e6e02ca82bd05700c9418e3bd87e70f814186030800102811e3e042833b0e5e20943c7505f8a42032282dd05b0165416682c80b2a0bb204c3a2505b8e8a204c39b50598e723fec0a047938e2a1e4a82bc00508f91d064118740a09b013c8265055809e00a406a815b101b0184059880d0e411d6e401875aa0a7208c3ba4757904a1d5a3ddc8230f75414641287348ecf1d9c10d504f81b60864059880d0ecd413607c877981661cdc387874502851d1e3a388030ef1412e0a0806120931d044118720a08f1da439fc8250e7d411606d903ca0871dec05987150e75410619382d2a07f092414a503d86761e36059878d101b208c399471b8e3620323d2c6b50dfd1c7e38f87a48e3b1c7440f503b842218aa81cc0930a1540de40b8797904e1e5a38cc8190e321ebc20950358662104a819c71d0fde18aa818c7ef0e3a1ecc20a502f842a10523d0c8290f4140b610984148f331e6420a87190f5d40ae03984b4a05317cc37c50278ace1b7a3edc81b0fb51d4638e8750a04b08c43275023879a0f3c1b782d0a0434064374501f8ebe407640d8798a0370d7c1a580c8a033007400f8662a02f095419482d0a02b0f7c37c5013864e0b3a3dcc32505a1116622c800d0f72208c38350118be61324281500f8dda18a42bdc81910361fb22b8c571017615ea806c011003e11aa805c24f049a0f42804c3cd07a20934803c32705a10bce12682f3059d40161fa83cca00716742cd810c9fdb10f47f647a78a5210f426d43f187b20f4219fc30f067e0fc43c688230f4d40061ee86f89fff02ec062823a9ffb12447074ffb90061d1a7fcc0c100453fde29584da9feb06042e9417381d207e40b982389fe71b6437083230a6603227f8c5f70a0d3fbe37185a0848717dc285423d848602dc11e4427884e03b41b04fed8a52134a7f5c6430df13fa614186769fcf07f411d86370df11286291805b094210d42434fe58a42134a7f1c5bb0de13f862fd8fdf87ca1be27eec3df1fb717ec37c4fd986520b4a7ebc251059d3f563778fd38cd2205c3fac8270fe93f462fb86f89f9f155c2b580c89f9b042c0d04fcb866e1b527e4c251064a0a9a7e3c33705c9) (ReplayFast.packedGroup 6 0x48b608b8115119548ae8b38816a4530f5437c52278d6a1bf22c6c58d244b1f84911c79f06f547ae0a591eb243948862fc864aa43f0fec380521d8afa179c90dc4730b4d48662288666a06f40dc1bd521788a6459a179c653218a0bcc34d521589921422909c6510ce145b63398671008e45b2908d01d06f1483e1f2809d0609483622e84650045482e02080a6a413096433452078fe2202a8b5d16b0ff9481613d8302a40717fc316520187d21bfa8ffc10f0b1547f62a086cea3f71b8c2d351f986261eda8fbc55d0c9d47d62ff86a30e0547ce22a8666a3e317ec28351ef88aa16228f6c35b0dc147ae2e385a0a3d316d48f3c11923c5479608d91e386f21e7c8f0c8210de1477e08a8378a3bb1b941c451db8b1647661bc879f0fc1475e38d86cea3ab15f430a85ee8e3f0e44378871f1041474e8a4858aa3a3182c32451cf8e3a162a71cc1b1035638e28e6c6af0dbd3f4e7e986ec9c9306bc72451cb84a6095437451c98dd209541e851c7a2e20f9405051c581e215da383c051048a1c1a8e1c519086619ec23f51c189aa136c8dfc5f3227546f603e85170f6d46ee07691b983f603228dbc0ed236b07f406451b3863e0bb48d8c24d059d46be2de8a2ea35b3f147bd867b1f71467602b919ca34307ec8d083b7047209041f191ab8bf21be28d4cfc9056d469e371868c927f469c4918453127d469e22a844f125d469636891a38e3620728d0c1fb0482467e2e086f4a33b016c2d2519b8a621bf28ccc59708821bf43418486a32f165c3445195808604d28c9c687054d464630585a0831307ac07c8188a31f0c84206518da11e1cc283dd07b010943560668025212a18f42b981a921a9047e019811ea3170c9c064518981ae01828c3c63703a208fa8c2c70b0e451de60278778a307092415d518181ea06bc0f59086a2ff011c011505b8cb61ba2239c52908e505160f2905b028945f610083c7064e10328bdc3c7202545e615c83caa2ef40743d751758bf602740f045cf8fea19a209cc5cf0bf21922099c139002204ca179c32905e545ce073857688e710f4243446988d20054239517181ce028a8b7c04109ee45b621b846aa2d71e7c1bb5169899243e28b3c7f50ccd459622a84eaa2c70a241c45161832e077a8afc14b0b4d45761ad86daa2b71b8c3398671008e10e4235515985920fc28abc6530d3545562f984c90bcd454e2fa914ca2a31954338514f8fd618a28a6c1970bd1452e318857b8af61bc28a4c7df103e1bc28a3c2150c6145162248666a287195c32a8022a28316b42c58589021e11240f0850b041644fe29a8630a27b065c89dc57d0bd144e6305864a86af0d141ab513787b21be288ac6b90d6e032488e897f8ade192a47fc6b90191223647f888d12fe182c88a86fca26b1bc4899d079082944761178223019125be19b82e692370cbc36448ff911a25fc48d896f21f222344bf8607223a1c0437e869711fd44ae08d81b891ff01e403d8d5511fe0ef437c511d8dfa14b44c9c6c913130cbc380491b8be225ba46ec3e9082922d6164869c911b264c446912b123623fc37c807700f644741ec83d70ec222d446e878705d2096413189892263194c339512b91fe25bc894c3f5132b1854380494385920f2a446c943225222324a1d12b1236447c3b087d112de01f403b85f3128644942748995225f14d4896c6af0db144ae03c807d11fe0fd4380896f0bae17546ac51298bea25ba893c24d05a1449603e80772245446e88d875ea247150c27451218662082c215511f80f201dc0db511d80f201dc1ed888d036f084c0db511b90321bc288cc525222f15bc06451158d5e264a889c52d0d91434603e85190f6d3c7e07180c89dbf17cc2f64ec380820282121c4d709b610dc1214ebd9d7a07ac76f4ebd9d863af40f98f1e9d8707c40f681f51d85425607790d09dbf07bc0f68ede88fb11f484a8064a13307f40779098a22306c404243ef861e10441f7510f8cb21a6a886c7a907dd442e2fc81e0a21317c42fb81a100220282883c0370141184e30991058afa179a881c1ff0206067a880c5e11f9943fe2e6864ca1930214864821aa1fb07fc0b88150a1f707c41c68140a1f315f42f886050bcd43de0cf81a30216179a87ac72100c942a633090a8a1e71a0c37450f183a2073c37c50ef8c16191a21fc441087e1ba23e1c7c308f51f1e27f81d101411d1e1c680f50f8e1d1c0a050eda08611aa875c523090d43a635b86fca1cf016c06450e58e4214443db50e380ae081406450e188461be286fc60b0e0143761038150a1b71b0437e50d98ca619c286bc6af0d3d427e02b909ea1ab137404350d3818e15ca868c63d047d433e104840ca19b0c84104909a8d631ac40644219840a015c10c50cb8436021c864c72f0ed1431e1cd86e8a18b194c350506ba0d6086a861c38b081943061bb87970f5a104a313c627043542fe7fd8710a17b10d423550bb804211b23b3c7b70ecd047e2c3811ea10f050c8438188a1731c9403250b78a6210d424350b5881a0cbc37e4829873220a2859c205216303ec0a850af83d603e40a150ad8ad21b82850c55f0dc101a63928068a11f1c94030508d80c241f639087411005418e82e8142a0ab4124030504b8bee08fa821c43b08721ba27fec1ef0f6d20a6836810507a2209e206832f104b182c37e482381de)) (q (ReplayFast.packedGroup 6 0x3c2fd8fc31f89108e02c805b0d1e015c02a8423070a0d446c585b7235a386c6da8de31066246428e831b03ca091410b88129b17096402d80571b1619cc938c6e30b4549be02c825924db015415b4fc5802e003c09a8fdb02613efe29c8efb80aa34da721c31921251aa63548539091208347218fb31f7e3e8c77d4fbf8912030405a848f092a3eac7e0857309ba13bc23f8fbe9f6712247e24efb818202d402d8fb324be15e2721c6a91c863bea7e2c20d1d493f0e1d581369df712241068efb1f4716dc2d589609df7016c1068ea51f71390e3548489041a123c24a8e431d4a3eaa721c4950d5214e4244820d018202d47528fc10ae613ec7218f4d02f23b9e74986f89c87125410684890d523a9406080b50a723f042b984fd1ce203342778fbf0a2a01f402c8f7b1f86015c721804b02b63b9c33d81451f8a1bec7d14ee7a01e265a721cea51de51aa629c8489018202d402c9087091e12547598e9b1d5215e42b984ef09fa13ec36584dd1d5e389403e8515086600940668e430d523ae2721ceb500ae39ec02c8e9b11b71b5c74f86f9061a20347218e94901b012c46d81e5101911fe21985150cf212ec23f47bd817a02d43de4e4383023a4a354c31b0cf61aa23dfc025231a021a2a4c5491df606bc7214549836206ac71a45398f7e1274244820d0a92054c29c81cd1d4a3b9a0e6c0bd016a08ec74981cd0df114e62a487bf0a72016c02b926d02ae3baa936c539210f016c7564d33a4561bca2a4c7bf0a7215246999087093a016c02b8eeb1f723ab40c0802701ea42347a4526781ee3afa843c49d0a721224106805b0ba63ee26e1c4c90d3534ce3df8499093a14e41068d3310ca1bcc40b87d9021e16444264145871a0c640a24d3380b605f47dc47bf80b614e402a8d328e1f02742854539841a151c29c899f09221bcc40b87d90922122c2a3858912b914e62458493092214e429f85490a6a1224106805900aa006c00792671c323d3c6f28e0508d6174c0a987bf0db2369c37d8dc30e1e37ea3dfc49300aa083424484911c323a946d68f4f24ce1efc7fa89089d4b05f42e947bf83ca03d484381431b861d0c2f187bf1d4a384a3dec181048112ee3de84ba9d4b10cc25d4db983d641326d3c0bd002e068492281a69b431b9c2d34d8b9172239c13189909b0f205c496c79706ed24364228da31b0e06b46d04845908a362c0d78db8908b06c40d58d888cdb098c336420d87621bd410680bd016a369c0a982410b8a2114486892d0c2a24a2486c153108202f405a890c908b02f405a81530482005c0078ea512123d3c0aa884524d701546d6447d8016000c23e52658df60e727a7c05700aa36da752c05b00ae124c775815b1e91369e1da820d1b4e14d49328f4f0db1369e37a90a70b92212245fc3db117d369602d8da5092612647524da580b601546d3848b1b4949a639087bb08f5499e02d80551f76124c70e4f4782321642773c05b00ae124c773815b1e8d499642a854710c5498e02d80550969495e8b58668841b083437a5255802e003c09883e302693a4e05e80b504820f7c11d492d82a6005c0078e93108a24b2749c0571de924b60ab815b1d2521161d68134841b02f405a85c9075a0ec4120892d041a2154422821324aa20d28bac3e522e9495600b800f026a210c46ac3db109e22fe2fa819703b50836496820d07620eb42e488bf042a495446a48bf876224b410683ad0b9222fc92ac055002e003c09a9257023236b2496c20d017a172405a83b1121b0904484c0551b9d08361d883ad0b9216a402c80551212083442a884524aa20fa106c5a9075a0ec4484890d041a171449692631185243602c80551196254448692558c5e1fac3f987970f6a0ddc20d82591eef0cc415b4909841a17241d890a71081236e02b8e76908324b442482151211083600b85c9001e0eb409a80bd016a0ec412083a70b52016402b805524aa236c10688411cee2154422883f0c521fac3f987970f6a0ddc12c82b70662104c1f486ff1e9f1abc42f4e7782b6058473d4841802e003c09a805b00b2015c7658f491e9e3ce474a867b02ae3d4442086fb08f30e3479f420d891202f405a8241018215e47a580c1016a12242bc805b00b2015c06a8e7710aa20ac4228841041a3ddc7db8eef1d660a4c23c80f50ef1495624480c1016a015c929925f0af249547a58e7782b6058473b48db92fa217448c88db12b20854931c1190c5e0de4930d01d0fd9497e02d80590d6a1a3a92ec3d70df13f6e1f18fdaa45b0fd41ea842a90d721ac916525b8bea1be292cc05900ae100c1b4839ca4af21344a8821512194956424885510b2453c426525380b60164328868ca29f485c8a743ef83ce0fba384c709052d494637186e704ad493e1ec83cca17309143eac31b052d15362a690b90fa9493601b80e100e9492e2988486a4931af432c86888fcb13dc3e5c43709a517862f081a68d5312ec35487e50f95491e04f80a3248b0f6c7ed524381c606f404f52418afe1114374523f808a11c291ec5f30982184a843c1eb01f206ac0aa9086a477085489a5239a4661ba291bc2370aca192a91ac3e503ba442c07e81a6a46714b4349844509a948c688e9220a45f48bc91889b102322b22918c115023628b2917c9df14ea045c5d2522d906a213408d883e90d748b4435811910f5) (ReplayFast.packedGroup 6 0xdd46f4824505a2374486c828e849301ec124870a8b0f00b40a3c0cf010d034e02d8055070a382c02b8db301ea034c3de840f00aa016c02b8db3084237dc0f880591bbe10a46f7830d071a051c886874881a7016c02a83851c16060432280571b6618ec70681f301a50e1602a805b00ae36cc24480bd016a006c0078159129a16ac2c385b11bfa11ac6d48769070a17dc11f823b076626123b4c05500b6015c6d981590b52043c05e801703063a1c42a8dbd0b4a18140d043858df2015402d80571b6603d402c8ddf100a050c3a487a9070a36f43b48df706320e341f9438580aa016c02b8db30036003c23580591bbe02d403c91811b2a45bc27e809f1c0e382417b82fd0a1a37bc1c280df209936a6244894d0036003c02d80550b0e37f423584dd0b56015c6d9815901ea043c05f8019035217ec70d8d95005a3ab47518dbd03be07ac1ed83e502860b3c3a18de90e5e021c04580d11b513ab602a805b1b2a043c6e381e1019e10ca751c1bf0df1386e244801b001e11ac02d805509fa1fdc704494d9c362532743c05500b6015c6d981590b52043c6e38183035620d270dc5a900b6015c2d285ff0c0a08344a8c9510b6e25823b4c0bd002e1da2402c05500b6015c6d980bd002e07c40f58df71b7a1da60df83bd033d073e00d800f1c35034e02a805b1c1218ec70685110c8201646ef8489017e02f405a804b0036003c00c8de708d61be426e8425047206a40e783db07ca36541678077005a034c0438de923f21cb2219c05500b6015c6d981e501ea01646ef80bf017a012c219821b0ed61da482e8757100a43ec1c58df7083a10341de80f71b7910ce02d80550362365405e80b500b6015400b800f035206ac7d1809e839b06c48654001a4f600040e684330912030405a857300aa3ecc6d64433886600046f3c05b00aa34dc7074da985be37bc1578dd08847016c02c868c839b49ec2198001084607321c2c30d0709108e00b800f0c7e17e4211817d0261073693d8001039a1be249cc489127134de69b8da589163812211c0551b4a36a21c2c3131bcd073602a8dad02fa4952000c1cd0056000493d84231d0e3a8c3228eaf03d2035431f862100b6015c00b800f1d5a3bac37c817d070a04bc0d48e249d5f016c7a44ea39d0e122400090869d0f073424c80011d6d39ee1c688009c4b056c6b9d06b00c1236e1708088897710848d041cd8866000402d8fa6800312ec24784330d5249ec2478433039a1914000815b1abd07360008153091e10cc02b8ea9039a056c77141cd839a3d0a000d27b0866123c000817d1d5100062118433091e124c35481f30a36236c7d4882b00b601640258f6b00023e3c36b868f1f6a3eba46dc433091e124c06080b5091249ec46d85791f51236e2d485c110ca236c426480da4fa050a354c0571dc512ee249848f1ae610ce244801b001e11ac2118433091249ec00b800f02fa04d41c3801b08de17fc9418672886713742118fbf0a3649ec2ff80bf017a02d402c804b250a10cc2fb84bb03e649ac7598e9b09de13f42b186451d5e389474a86f900fa03340ad86a9000205147438e9f1d460ef4870836122ea43da25dc0571cf510ce94284231f7e122493584dd0a36030405a805900ae012c7598e9b1cf613ec27784fd0af207cc7578e2500fa10cc01280cd0976470c75c86d71d3e0c34000880d02a63b9c74a52859f7e01542498dac9f7f016c7df8eac8c07180c39e4fbfa4f612247df528380b6015c8fd5281817a005c0d3927f87b60682354c15b0d51421e93d80c1016a15cc7d99086a4fb1d2c301c7e70c051c7638e85888d530354354527b884649e62ff919c8003035c18687b70ef21c8400080609d63124c758526d80aa49d493652779f4e126c7dc5275892a49ce2498fc0923f267c19b891ea4df07c4849526d9c3201542488e149c3717dc23544239c36108c7e1c60b23393ed633d885c9f4736f47acc3d9033d387602c926c8e8b01542468e048c67016402a8f7688ff1d141bc44238846015470e847f1c3618cc0be926e9e8b065c1b483cc927324fc49c845112a9108e70d847f08463f0c247849900b63d1431c8fba9e8b016c02b8017001e3ed4772817d0c7604d40988f45070e06a406a815b03ca3e8c7ac4fc388fe05f423f8e1b1f8618cc937d2550df13f0e2448fad1f7f006c007846b1f6705f47e24fa3a0d6418270dce1b1f6611fa70dc423041a261402a89510b623864211820d130a25442d88e1b091e254446dc8db0de53ade02d8fb69c37108c106898508fe12244a885b11d4a016c7dc4de3903a1bb26eac79706f125f67db849d1f71236e40b87d90b2111fe84384230912030405a805900ae49ac249848f092a3ad47598ea91d3639ec75b8639106215e42b984dd09de13f427d8eaf1c4a145423f8025019a25f433d88db1d711aa60d687be88471884354842324d5246624485d288472464310820d0d52122402d805508463a9470549198c4208347d14423841a3e8c35484231232122410685d300aa005c6ea8d8b870e465248cc17d0d521d3e02a8e1888471aa429c820d00aa108c7d1862f0fda20643a7816d12321bc4432491982fa05e46e6442384b21aa424480c1016a016402a8fbf0af2108c36b82b690271944339442389123efc06080b50ae615e49378489041a3a9421186f9002e))) (q (q (ReplayFast.packedGroup 6 0x140423541bf81ea050a069c1f30285002600480d30002016c0df8f910f7a203c004800101a60c5c02d8489018202d4007873f12fa15cc8e38fea862f0c5c07a815701ae122406080bd016a016c02c804b12fa39a44a68f711f620c3482b87210e461d0439790fb1f3a108486a88af1f75253600d800f09de11aa457c1f323791ef6244800101a600243a38181037e0c5c0ab882b115e10843de863b02ae016c02c804b1ee23edc7c88fbb061a036482b81f321c922be18b805b00b23dc47db8f911f3a0c3406c926e901f0024069805b091249dc3a38426900b0f6c42147c1866e106a3dfc63d23391d1e06080bd016a0604322823b0ae617ec773464f861a49ba213cfa709323eda0dfc05b0912006c00781bf084e11ac93b4539855e19ca213c4290f7a190429c41bf88521efc02d80bf017a02d402c8057002e14e44be86f9037e08fc11c90950ac6054c21382ef07b20e940cf840d1d7a3dc47758f830e8e3e720dfc3e50352016c4be84290f7e02fc05e80b500b2015c00c83610df2158c0df8e9307b6054c1d282cf081a3dc47758f831e521f047ce45398a7210a405f80bd016a00640c082390df20f6c1f282cf055e016c02b8eeb1eb63e0c734815705be20e229cc42900b614e4327873e8f7f02f405a85fb20951cfe4be84fd24ed193e05e80b5030243c411c4539816a003c05080a303a23f7a270c1f11c8500260048eae823b03d42704009823a1434069800900020354013864f062d14363108538823b0474069800100ae016c77280f502c2078e06a80272119002600081a903c606c402d80091cd1138683e9056862717cc2834009801202d400780a1017a005c81481a083c706ac02d8f2880130474069800100b602d402c8057001e1bdc39f864b0012078c0d481ab0f7e126427085491e163c84050809f09ee0bdc17f8f251e263c1403e850d1d7e0c4c40747bf80b6399c3b48f268c9f079471241e381a600040b0873f023a1bdc325862101aa009c02d805709c20184393876d043607940f18ebe89c318149404009823a1bdc39f864b0c9e034c0008161021e122405e801b002e003c03f81b1100a0f6c0eb81a70bc63fc4004849908d606c40b080d500b63e9427087be8013016c02b80091dc920162e188348e7f047439f80d30002058406a802700b6015c03087210eaa20147728f27110706ac0c4480581a600040b080d5004e0184390875500b6015c29c926701aa009c02d81e51c4a06ac6ab473f80b61da439f8e68900702fc05e83bd08191cfe00081b10ed21cfc0f280d302c2035401380bd00b6016400b88030a723dbc004819f07820ef47c08f9b0626424a004c05900b63dbc0f2816101aa02fc05e801907b60f941ef82cf1f020c4c849800921863e6a401c1e501aa389239fc00100b6015c7728e270a721cfa3b4c0bd016a005c00781c91eb2027a39fc0bf00b6015c00c81b111060f6c1f282cf115e3b4c16e82df1dae0abc766411d823a079418bc05700b63baa08ec0d30002009c24480c1016a016c08e857309ba0c5c31f873f0e62051c734473f82c20354013908e8c7f030405a84890ae613fc37c4431a31a051a18bc3170912030405a811d0ae61374069800102c20354013805b00ae018439087230e821cbc0a3863f1c4d0c5e06080b5091204742bc857301a600040b080d5004e016c05f8057001e006427e84f300c21c843918741062e0bfc92382cf08623b8431fc0f5100510c6013805b00b2015c0258f711dd63ec47c180f50ed10c5e06a805b017e02d4025800f003238741a886d7248e0b3c18b84311f7a43447d8443186360c4c7c2431780b6016402b8ed11eda3d8c7a98f7300fa0c5c28c880e823b034c000816101aa009c218811c886718fc37c4431a11e1daa08ec62101a600040b080d5017a016c02c8057002e086c0d481b1023a394c2a48e27033e10c41de83c11cc21d1c72c4431817a06a400b805b0002034c08e854903420e162f886f8823b06a405a800f014217dc27e84f30df202d40d4800f013e06ac0b080d5004e02f402d805900ae012c00b82f705fe0f640cf8f251e0a3c4c7908f0b1d7e10c483080f504921c8a069c05b00aa000405f80b5001e0e1470580d31b8e047439f8e090c7e10cc06780db1b2a37bc37c90e105fa471c2b18360886718fc310805500b6015c6d9815508661be239fc62100aa016c02b8db303ca03d40aa814320ba1dac05e80b501ba086c21981a9036206ac6ca8dbd22121be208ec05500b6015c6d9800101a6371c0f280f502aa050c82e876b0e921e4c7fd87430912047470480dd0a72086c0d481b10e7e365229cc6250a711cfe06e805500b6015c6d981e501ea05540a187490f263fec02c8ddf016a012c007809f05b220146f4873f05e2151c29d8def10620c34059480580aa016c02b8db303ca03d40aa81430e861df402c8ddf0626460a08ec05500b6371c06080b50ae615e4365811d100a00b40198d9509fa37f2402c4dd0e5e015402d80571b6603d402c8ddf0096051c6ca84fd1bfa13cc39f8e071bd21da621882488e7f02d4007809f05b2016402d80551bbe0bc46f7830d01b60cf20a3c1b1028d047626e873f0e5e015402d80571b66371c0aa80f500b2377c08780bf0096003c00c81a922ea161c6ca84fd09e637f4703803308620474124807d0e22) (ReplayFast.packedGroup 6 0x154000848f1b6d000604380330012000408e805709263bbc02b84890e8e1aa4765848900ae073c06080b50ae6137401380d502c210c47164087806600240008087023a18e43228057028205140f48ef4828b015c76541418c8a015c765848f0912015c0a08ee300ae073c716414182c203540138621036235ca08ec05700aa00cc6db40878066021c7a740f58e621dcc13540878066015c00484931aa500ce0048141091e124c0438fa90e8a12243a38033000205040ab882b0012123c043874501ea122406080b500b205142bc85d3041a3d0c7b581f30a36035408e87791f1e0c6c36b8fae828b00040a081570012123c01380870e8a03d424486210c723d0c06a8dc7043505060438745000200240a08155028906f60de80a0828b122402a8d370a6a0a5a0a0c08700661d1424481410ba608340a285ff2505051602a884d0ce221642298e04828300cc3a281410b8221920a0c033010e000407a80090282122c287862100aa213c3028e0303e620320a0c7450b521bcc40e87c5093e00cc426844f1096114c42c85f7010e182c37c9283028a19d2043c08709121d1400081410492055c14bc0551c2a1d1c6e742498e8a09240a08087089200cc2d4884d0b8221542c487d90fd618c2124c03308921d142d4886501a621320e6c951103d05060a0874500660734310891883c740fc31441cd82821884000815504161224019805b00ae006c007820d0bfe4a0c2d3846f08d619cc2be8da7028a1be418b8db31b2905160008383100a21aa0a0c00102aa00cc3a288550b8200cc3a2800102aa219442684490b52034e38e86f0815b1f642c44087801201542498d3a8067021c02c80551bca1d142e1800900021d140438033015a143c0c081530b5203d402585c91212079406e850d028620c44c2905d028a1de43b5830d043a02be38c86f2815b02b4244818102a6015439f84dd1a5a00b407a880e815b3bec2448055039e3672044c5e3034100ce04387450302054c00080f50012122406080b500aa022406980ad12120794057857309ba13cc0198d9303621ef42c340338912030405a857309e613740f280f500aa00cc0f1872f028e3672057c15303020a5c48480af01ea188431c82f5085e00cc0a08249086505060f2805509ba13cc0a080a90a3607346cd414180b20154025833d1bb205046c8433d83ca03d402c805501b607346c6833d1b35092605a800f238e092217ac1e500b201546ee8ded1c060c3406d851b0ef10926060801b09aa134c20e89390e52194c40185e5072a1ba2057c0f500aa0bd405781430e921ea41f785150492373a28ac0551be9092602c8055049237921f7c0551bf509261c683ee815b00243a2808701a60a5c044818102a6000405682490a2a0bd602a8dcf00aa37d407a805900aa0bd46ed830f0ed10bd606d81e501ea0154025830d20b20e346fd424980aa384a056c0090e8a021c0698297011206040a9800101ea016402a804b003202b46e48de11bfe37c40f2842f0066036c0f187570e5e1c2c12482451bd6374c17a917b110636fa17ac2d905ea44446cb40ad80121d1404380d30112000405f80bd0a2a18fc20e8741015a02d400783d9248d1d0614b818102a603d402c80550e8237746f6830d1b8a1da60f288ae8e831bdc284841d0e520e944014729821e015442281d710f6113c43b463f8e8a021c06981810002122406080b500aa18fc21985730a1217ec2f98da7108a21fa31fc4330c7d0cf60f9894c852f0cf403e8055052e13cc7094297852e122406080b5086615ca19ec07700aa367214bc07900ee01ec05f80bd00aa005c00c82971b12363c1e082cf07ca067a14bc07900fa02d402a800f0ed2471c2798dbe83c71d0c0a140d3810e379a056c3a5081902260438745001200046f3805501121b5c70f805900b61a3c02a80f500b2012c1578de51c0a375c33d842f00660914419877b2171022624480c1016a170c2bc40878e8a06040048489091e0a5c0f18087039e3d0a043c1e30e8a060402c8f3903c6002400080270e8a03d4043818102a6393405682af1e6d021e0f182970e8a06040008dbd010e033406b8e3e810f122439f84dd0302054c07a80c1016a3cf482b87210e82034c043833d1c961b2c31c8578810f415c391872f004e021c044433da0ae0c343948793067a3934043c2d901ea415c390874121f61c8c39780270032021c16e81af1e063cfc8bd8f3a9b7b078c004848f0e8a06047a141e38002054c0f1421b83ca03d46de905d0ed6086c0d88e649b8f03540e790551b7b034c7d64297801200043a2818102a6078c2498f4a815b091403b80cd20c21c843a090530e0e050c23b80ad052d36ce00081e381ea078a6d4c1b1035638ea3a2c0090e8a12546c149518fde18c23a2c0090e8a49b23a7c05b00ae169430289768e8b00043a780090e8a1efc02d80570b4a17fc10689510b5616c44c2474582b2043c244805b00ae01540c185a50bfe36a430287450036003c0e78d951b4e11aa6d4c855041a16dc4324d95821e015442281d71069355e8d385a2929b0c34457c0db0ef11cb620d86310fde1eca148c7f91bc50506016807701ea07940a380cf0e621cb482e870d0f6e0a440a0480f83ca051c3ded0630e611cfe00d800f08d5073e06080b5001e13f42b991c7039e1be218bc01b001e)) (q (ReplayFast.packedGroup 6 0x1c6437743b986623e6a175c2eb1da61c048748405080e136c26b80c90886111437483b91bc541ee37b85f903420f426f1c35d1bc5381e2218e06a07317ec81c4e079c0e17242cf50798232162a6edc6571bb541ae2d584530b11418e023846ea0b311548b35055803a0b42826c5a90969352e2fb8d4a9f1f3e3c3fd504b855e1b823f4c7e91029163612c84490b1940de21883bd0e0140d61319256a02f1e6c3fc866885d70bac2f987010df20ef4218500584c63f527ebc35d0dc13efe1f490349f7b420437045e58bca1ba27dac2631b0d3ec62be814b0b413e8e2b1864a9f37082c20d4d4b8ac6191a5a9c5630db12cc61ae90968fef12142cf47f18426083c4ee45d98abe1b62275c57d0b3d0bae2ec87f11f6a13ac56585d91f6a13ac25c87f71676331467b826301060ddc3cd87870fa20bac7d884e88fef3ed45d384eb8bb21fc427587f7157e298c572845515fb098c8b5866a8fef29dc3f8c5f50ee643a43fb44eb8bb213ac08d87f11f461fc40d48b3104c63e6c26a8021003e005414781371a951fc60d48b5319b2020c7cd84d5003e005405381371a7913ae25c8b9b15fa2f0422a808309d61f3c3f886669f77429c5c64fb59d5a3e6c26a4fb3807e029a3e2c26306ed1dce2fa83db0f8909a63b982689f630cc429a86e09f5f14b40644fa388aa386a6b9c2d1063e35ca7cdc5210a5a1b6279ec03f014117661ec8f3b1eb217647d18f3d21d2135400d835701923e6c1824f3d816e031426a801501423cf27d6d2230ff93e962d691d29f4702e4063834509aa0c1400a80a09f37039c3704f9186a23d4a7c7c7df0b213e1675684d49f0717c489b4f818b0a06742f44f7388aa3dba7b8c52109a9176679d83d90bb13dbe08d8e1b86f2386c3ce4f6d88aa00ca2ecc7010df21bf41e185d924713dae20187009ec70d443704f5b887a14a426a4f598bea44da7a9c27f06013d3e21b8db29e7f08142d34f3d86a20c1279dc5f3226d3c8605b8f209e53084c1078a3e9baf0f746eb4f27a06e1bc26cac4db0a42142a656cd95153d285e50b8cad0b7a28fa50bc5b70b76285a792c21313653c860d080bb003e136a789c2131e17151c3184f05800224da781c01f002a04d277dc09d07ca3ae277ac5ad0de53ae675c86ee8ac315840644ed380363b4a779c20b08293bae2bf80229dcf41fc3784ee386a20c22770c4490a6a1c3a10fc21f01913b5e151868e9da7030426d4ed1888a136a766c4030e093ae62fd8817103e1f643f791409d6f14d4367458f8b1e3ace3ef87fa9d5b111421b86709d47095412686729d2716040114e878b5a16c46574cb18b5a16c46584e698dc6167a732c6510d1139860ff81030341396612c8d879b0e1bca729c79906f139361fa87009c9715743234e498a5a38fe92084da9c4b160407d85a69c3f046c70ec2130375386e3ef858e9c2748942c54e0d90121b3a705c34d1b2d3826575811b19f9381e221801f0b4e49041b481509bdf046c6f74e0380460dc46ffc5810dd137f608d8ad49bef16040a785a69be3046c08c89a89bdf084c6f6c37922ee106a6f5c5670dc137a620387009bcf106c6f2d0790ddd378e37c84f10dc1378624284329bbf16b42c84ddd86a60c226edc24d0ce9375e1a683089ba7118433a4dd188c6142a6e4c5ad23c9371e233828b0ce93716577811b1a0136fe0fb80c89b7b0d5436f49af8232046c4d74db384fe19d2461c001118536a613f86769b4f16ac2d68cba9b3b09fc3394d9b902e1bb26cbc27f061136561088a089b270ca436e4d918236163243ac00110e924ce00089329b1f00044924d8d842606d26c4c215134935ce19486da84a3094419282d69aa702e405b82d7003a067a69bc11b130b47642c8497d869e0c224a6d1030b4d24662d585ad1721153606c854c91b717e491a48af8b7648ea446c0cf21911e3e068878e852f14b414b48838afa47aa2f0c6e50bc10e5629a839490ff00bc46d48778be6485209cc22b0271201e0fe918686430c848dd42bb862a0aea3eac025100d051e2fa87d48113080c044402d805a051a387c5fb0e1d21561969192909717d489e4845820643f2419c1fd21291f1e07187c690630f54802482b8cf6223231fc3630c7d042e101810a901f080c880480d8d2a405a402c3251fad200e01f828e8fef135c26a80210886453416a47d5832e17aa3e2c1970f7b17a437383d08f73407c1bc47798a8618a23b5c33108551da613182e88e9320643774747a32e1bd23a2c07b00ee098c3a0c2e90e531e1438ed01d06ed1c261fa86fe8d53171c2d2463f87ae0f2a2f0c3cd07a60f6480b45878dca1a320f2c1e502b6390a28dc6d50a2b468c379447d81ae11f2286c36307ae0f3224fc0e70149125629683290d2e1b2223ec47d0e1110ce2be86150b3d10c630a913a884f010c09b441d9b52392478043ef81e203b432643958926109a1c1c3831c2a1fdc70c4383a4ea25f2125c0250495042e08585e0867b091418c8294862f0384883416f807203ec0b7813085eb197401142978d2e4702135c2510f71092e066907b00c10926081906c8437197c263869a83e717e47ef41eb804e46220e7c24b054d05061648300823b010404f40f980f203e40f59050806748ac37740098cf61f52000c057001200cc0008f4f092a3bca043c5fb03c10006019800900ae) (q (ReplayFast.packedGroup 6 0x61c7915313864e0b5a988c44309a54c3e78d84111e0114be2978486a61b13142814ff98bea16140ca8ff9250a17b27fcc5f525d617a426a81951ff14c2e0c885e8a5f31b8497c86daa61316dc60453078ce61b9432a865707124c16092802296432c942d68b20a6070d941b38022a5ef0dac97b530196522d442d58b3ea5ff031424352fd8b2a1ba297dc57d25d54be62938572a5ef0db401152f58a4a15ca508d2f5142216ec64d52f58b6a16b450a528b842a470e29f86309437470c50d928b19e93a8e75182d6a5e716041b686e8a5e302748f8515fa2be174a977c0ff02021ba2114c0bb018a090210fc229043d4bb62fd85088fab38643ea8e70a5d717d42f352e98ca63672973c1050b454b9604881dc91b74474064809111b53d3e2c285e88f7b0f9432982c90d3a1ef49728f4e9923151c8888c90a5cb0b241f2809d04fe0c1a971c09106091ef60cb85f50f7a1bec1e74f4f8592194c350869d0a5a3d3c26952e1831e0f3a96fc58309a912fe007801b00aa016c23884b284873fc412184bf1fed4b764ec85bd170926fe96e85b10b6a26fa96ecb210b7a270a8d7d1af0b6216d450c51afa35e327238ec71d0f0a0b9286ec5a321ba167a148c29124314b6e00088a0a59f065c2f651178ab6445a95ec4850b7e12ca95cd2cf257a4ae495e8ce8a5b3112401952d78806437a96ac6a310494b2622a92c8a3ef16fc8fb52d38b8608ac8e841398c1604e486f52cf87764b3c89e8d12a5a30fd486f52cfa33e0eea25dc22b097504e62fc85c10272192411784baa59b1e0c17451ff8fb247fa965c3db080e063c1e652c988a6325a963c405258b1ae437f45cb8b961bd2961c5f9222a1bf284ec55d21394b061059220a57f10148a083ca8acb15942a980c8a57b0eec89ec5f90c0e44f295dc5a7090a174a959c5a90de1196e37482f58cb60bd293bc65d24ed4a5e0cb83cca52b17fc381522784e20a04011505b8afe416a1ddc3bb252e47e4682929525651ad635a92270db6433436c5295a52a16b48fc92b98de2491440b8ccf0fb247ba95bc61d0df94a5694a92b5a3f2344a959d1f919d11e3606f86cd06221e32958d1090191324e22a845319254abe3fe87f50f6a202420992010da14ab604c8086a55704641bc514f8b56453a954c33724cd4a9e3d687c0a39347248035295a48a4a52952c5cf10114a8e10a872ca5430cdc408c8110da94a7e19b8fcb253b464c209514f8a8e453a706c547242e383294dc6ff0ac314cc38045518aa2158294ac3bb252a4a5e8fc8d0aa52b0eb485383db252e4a6c94a845124b62bf45a3529b87b6496c5d85299a3f231da94bd1f9194d4a568fc8ccea2f7065c8bd52938dc20ac4258529183b6077401e8134a51f04644c2528d8ba21bd21ddd1f90775451e2a19146a51716e465051938e361ec21ddd19307762ec28dec0c50ae5464e1ed86f906c646f40e39192a38b471407880c706c11d1e3288746a4eb1a8c2ff86fca4031a8c90044478afe120422352158afe1ba2146c12d051a0e221ddc37524ea0ec48fc92750776491437a85a919d231dc8538ccf242a329c3f5853f0c6208541da8a38a5130cdc36843bb9a0a17d40cb8615077617aa943c57d0dd14a1629584d4a4eb47e493a8bb0a50314d42ff8628a4f71adc2ac86d8a4eb49d46895277853a1a3293acd0519d216b48f086f10f3e205c1bb87d924df0964936c589089219da8a6c24d229949ae2ff8700a4cf085420d47dd8b56113c29f858909ca1f443ee52478bfe393291cc1db03be038c05152358026008423552158fb248542c451bda37a40243395223850a19da90acccf089e329a8fcc615109547ae19b8718a3b3117c33a51c3a386286a8ebc5ad0b6216d450a51c788c219c26cac5fb002a02642338d94a38716bc2d98cb2a37b1b9432b9006923324645c88bbf0b562eaa48cd1bd123216dc5c251bd971216c45d14a1b948e286c2d58a32a37713042814849800221228d3d183079540e60779038a343064c804519789ae430e29590c2a3270a0c1c4518980aa016c05a80c123114636157842aa31315dc258517b87b645ec1e681fb03b5461e1e6918386de0dc4011491f923e22e28c0c5471f9545ee0ed81df01c609028bbc3e90e0136566ca8508a2d70cdc209514d863e0b42811c3f520460f3c8a0c3290dfd444e1e5880d0dd144462a1853f19514426116842aa19720742a091d68f331e641bb4d6d87d21c0a3edc36908060f3227bc36908060f2a1ddd0cb086e442488883bb218613521ddc2eb1c9a112427a846109de13dc1dd82eb1c9a35b47b787da9c13046c1bc47db94c62ac455085470b560cdc37e86a30da616243ed880a9adb382470d43bb99fa2cec64e8c6d0a8e0cdc38086f907d20eec8608d4505be35b2888c44919e23dbc56e510d82362ac2884d0cb086e491426c84d50ee6031c75182d0a20f1ee40dd51018a86020c27450fd866e37b287dc13321cb08f46a450d58cda481c7e550d186de195c37450cb85d6484c38086fd080a444a864c33704c64302861c52d0df942e62d491e2a12f1e0c40b509582a2169a849c2130c55423e10881b4a11b14847c2500787a2401c1e650878a7e18a26f3c2131bcd420637283caa0e341c4378507d822a1ee40dc4f9b821e0de2769c083036d378e32b82730ce5376e6ed82d08e33) (ReplayFast.packedGroup 6 0x4f66567811914f54f5e2d685b514894f5619686fea7a71ae436d4fd78ada3f5a9e8d1b70db14f3e2b686e0a53f039c07084b4948f196434e4a158d5e1b6486686da93d307f472648538cb21aec34e42a194861aec33c8a15147e4a7c52282a1148e214c4e3937713ed214e4298857200a27741cf83a913d2281c19b86ef103a208438d87b50f823f2c368841303ce037428983eb0d554f3604883088543290c15083ad13ba0ec4503929f148a285451f86590d764ddc9dd89c705520aac19b82631ead0a861d883a71486196435d93c127761bfc15090cea7970c9c867494d929a17ba9e4c4430bbe136a9e3d2ef004548069008412a787196424293618d761a2285dc0132175418606b9060a53f25949b04f9584b23f5250aca150ca219c4233845f12ca378c70189f6942b194450a8a430d761a2488793c71fd928563288d9d138e28844b29361148a28542a0857127863e549e48a470dea0ec41558a070d1a4a7c2cb9176a7934f0c510896526c2291450a854110fd4f0e328896526c229149e18a070762291c1d489dd0dde205c3cb837704b244c452153c78ca22594338935f08ca11742c286e9230627da9e2c5711b014f0e19b8d9d138d1d1e3a386fca6834d0401151b78a6646da9e0c6bb0df94efe2648146a77b187c380531f84064c7a9ddc6bb0d15372e06b80db01be372a185c04d01ae0c2c05950cd8dfa433437f533d8dee0c1201bc037267917962f283d081130b241e783cb0dca042404486a09df316b46c34e81819a01922b0c5610d91390619482d69c674d243804e238c8e03bc3244e219c4206bc0d58e409c4338cc0d88ef89b6336c47104df39c463a140d68e909b633a340d68e8090ff202c36a40f5805e0b8407a887e8f231db43c8415b9b62059c0ad8ed89b6336c40ae8df2a7730f7c0ee53b7a3960b3a9dac201078e43da9d9c52b0f95404e8e590128aeb02dc0628574a763020c4e753af80f601e4718462781ba189a9d6c03902694eae0748240a17f147c28986288727013c028839282870e4c0a1804f217d4ea62648edea74f17c430385e8a74b011c14753a38c2a45da9d0c3d707114e7e08b8590a73b0a0c409438f8206169a0a1c38f072607c40a1539b8dfa18549ccc52b09a54e5e37385a0a7274e4c4e385ad13854e5659f8b510b5e273a9c9c5bb0b6a2cda9c8c54108a24e3e3679207a40e199a9c6c4d10bcd4e2e1ee835508554e260239314a2e713cc8b953878c2a4bea23ec30d08f94e1616582c107750c9619280c885a70b4c16782550d354e0e073852109e6028400a84d2a703194c34e537f8d5e1b6a9bec6af0d394dce9b98d86a6f716a437a537987d249aa9bbc65911694dd60cb86e70799407e1bc901f03694dce12c82b6a6e3037c20d517b8bea45ea9b7c19726db0f6c1e640098a3a0914004536b8d2e13529b4d13707754d9e2dd9350a6cb112429a84aea69f123c7d450718b5a41c24b2c9652697016c02b93478afa18542d350f582ae05546e7470780521c1c87a5185a30a0192992c3550db5250e1ec8942a5db22d416490808ef7112429a84b0867b09143bd833c9c170f7470552cf813a4bb27a7c5f5259d0a361f1828c82830f640a0487f81a221fa403c0e3100d20a62f89324903717d47a74063840a20a2004c67b10360022015c4990056018a6dcc0791b712f5e99183ba86870d4c1a180c88e7b4d2c39e8bed11d717c49a347ab93121bf239ec53526ca209439e8bdf0f562fcc475919f17e923ae41286a3269e16f428ac5150d9d1eae41290df11d615bc47f840717ad1cf62b5856921be16fc3058219065e169424286c88d571cf43d586aaa6cb149c41253638d8e1bfa9a7d34b13d64d3c2e191d0a6c31ad43d2535f8ce2378c906480b8e92202a9aec3e10df14d6e022846aa6b31844325534b91d6182c37e870103f60cbc9a5935781de41ba9a5d34b17ea4d3c30585c10c8d4d2e9a5935714fd4d2e30587010dfa0cbc9a58bdd07d24d3c10588eb26b244729abc60b0e0207ec37e832f26962f741f4934f041623ac9ab89eb046a03249acc5270c8e16a489a535797ba06a410581530472105407787af0c8e2064959534b8c164d2c38053558dfe0ca495f83cf02120682336c337255e19b29a9c237269144ce89986eea6a304548f148ff8d6e23fa9a7c5f117d94d369a490dea6970fd45eb51b7864646da9a4c3ff07fa03229a3c6070c953a1e7438c9d0b6e33c26eec0911bb93c3634e88050d21390e6e08f1d1e1a390c7605345829e168c29785a0a6870aa41ce5341a5ee37fa99fc46724454cf607080a2a5d717d4975533b8cee19cc32a846aa673195c139829b06d6095a3abc7570e454cde1ef823122154bae97585ed0c26080c06453358cae09dc33953338202077a0fbc1f7034d4cc60f081dd01fa4652997c04502694cb67fc8022a65707ec0eb53298046064c8c353278b763302992c60522754c8e1ed91aaa6432014345531f84120f3298ec3e3032604940ef4f4f832a3d3a8afd15f0b3d0c7e18f83230d394c6e8b69156a37b02dc8de5319808e19c20ffc24d05a9040e0ff810302a14c5e10081a6a62b10dc0115309a61230342d88c26a61316b49844f419b9a3a446d5815b1cf13c8e1aa83089d9316b44f94dcd9b9a36d40b08ec89b9b05540ab8dcc830f3d047008f8d1d4e))))) (q (q (q (ReplayFast.packedGroup 6 0x19e402e8d67030205fc69c5087a9762dfc1138bbb0416084c45f8a768e5b084c3964fbb866214d436a4147844e2eeca608b9b028e14fc7dd47dd8bea4da20a3cfbb26f653045cd8ba7089e089c5dd94bb16fe2ec45b687dd0b1212e43ec87eb210e18c42ff8213028e29daa60d4c1248a2db2a61c61508621c04124921ca9830ed411394bb047a27845bf8bbb14ee084c5d38133297f045c74a54bd86be4f3aa5dcbb122522db2a5cc61921d152d690b8d9a80bb12645c6805d178e14d42248485096152ce08b858aa95b1c3c1dd54ab842a16bc31542278c16089a8d2d1a50ddd40962fc9024a7df11846d44e4b822e474a470c5f927dd09a613487308a2b17347254227a95652cca5694b3044e2f2428a85350c9616fc86f8b8d0a822e6ca5a83e9041652cc2d488e126a652de89a8b7ea96b48f45d84515844e2f24a5985a9104a1a8c28a54b38e022384a558e230c92191c37e94b18a4e3d52a57d0df1eaa20929f2c52d1049089e113860b11c252ac711864921be07ec9f24227974e089ca56c5c11795089e1138b9b295a2e3422785c313c216a430588e10de2205c3ec85911762045c4148a7703224b0a113d4af1796089c3058d4b0b522dfc37688210f6a3e8c1059177a2ee1052a57c60b0b82352a9a6c5c30b49089ea5588e1044e182c470864b0ab615bc9a64227846e089c9f24eb39d66199aa56c5bf0ad2182c32394ab8be22ec27d1c5f71f4552a630386fc9ea70f741a68f52a94f0cac7e483caa94b046c0da4ff188d211bc0208ff0a893149ca2454a38c361bf2a50d49d0191527ea4e80c90c3638caa4ec61921b54c2e97584cf0192185e30b930aa9371aec887549987b617d40cb923886e704141b9549786120c0c1ec8e40a7a34f443705495a80a10faa49c5a301f64372a48c2cd04ad3eb67d6866886570cac153548f8d464fe27d8c6151f61522635186cd2911523630a948b8afa4552a44d2030e09521e13185ce9017202c3674ea1822a046454d4e9da6924ef447f4e998c1e3a4636286fc9cf7118433b4e799d423a7473c8dab1d2239ec74c54858026007409850cf8656433a5c2cb8b170611545c242f5825a049417a545581c6029285ac50b0be6136c2825047a16a1c02313c17121064ef40a8411f82c6189c823811ea4d351542879268a907077401e81da9dd7010c01f81de820304047755481a2860a2433a547f81fa0682050c03d01410dfe1bf86e8a8fb171c39c51118d5e1bfa648cc9122223342a3dc6a1060e14b43f254798c124c2a16ac021059e0b54194821aa8ef132486b5475878e042aa39c2c907b20c1aa38c5430d9d51a609694689dc709f477153d3825a4e829afc34927a5488e9af8de32286483491146b386aa1b82358c6b30d6151be1f09303071151b61079134a8d70d3c15b4ed7890a3b5a9f4c6f727d151a614393a0a1ff08d487f527fa4fe0f2aa33c5bf0b4946d608b811914e53ebe7d78117023229e27d7cacd022a2ea272fce51158a04545d04e51822e0464538432d80b20cb47d742dd8a5646d216dc2dd1cbe394416d8e5ca8cb287451085ad144d518e2fa84310c2a47e49fc87010322220c35c840ca2c70f841b3812522c551862f9935ca8bf1a8c9c0545d859a483486c545b85921a828dcc4c90d413df6073809e9eaf09fc40947b78a2207d43db4f55865e46e216fc3df08550b7616e8f7d05be3d5a16ec2e105ba3d52995c2012655516619186d706c14e861b193a0a8af013439954558926510aa29c6530ce941be078906ea8a3136c26a85f30bd11a1634286e8a89f493c13583d2a89b14b434991c0a897144c18e9064a0df0c8c83754498dae15e2a23d1cb05ad1a2e32c86970d15511621f8486a2ff410c8bf544381b201929e4c52b2791510606488ff21d2149436f4a1b9436284650891d70b7a16dc515543f8b6a16ec677543d86a24feaa1dcc7d0b5a31a2a1ccd050b5a33a2a1bc6ef0fd21a0273ac5930dd1057e0af816502ce39d2a15c3d9285550d66388aa502362e029cad393272950ce1f386f8a86350c4a198a5b0232294aa19c115022e2bd2a18c9c31346046c4dc530b8bea4c2aa17c5fb0a0550b668e85af19fd1df630790e88e871d0c3be82ba826f011409b542b87e208041e55429844a1932a13c2250c91509610185d70345508e07384ff25e911e676584791e71508637483c30d41507e084819ea7671acc36d4ded822a37b26d2c4931b4913d627a85d5276550761399130a8371bd43578a150dfa1b642ff86390419506640982a7056d505e0419106a82b020c69e54138a8618c26f9c083023606ea20ec41d1be5504612c8812a81f0aa4181540d87f6437a6d8c08309d915262a48db0a8170f64182540987aa0f3a9b0c65926c1501e2af86f708c2142c33b82fb21415016010801f06e54ac61f292b0a8070f64a0182c5234d500e011819d230d5006329801f05920dc445a90c507e214b40ce84d2a7ff0b241ec814127fb0c1c07280a0a7f70f8413d8300a7f3185437e53f782220de29fac5bf21dd4fce1228376a5630d0c9584a41854229029f8c35121414fbe1188648a7db326c08d8aaca53f12cc25a929f09fb13f476153eb83e206fa9f4c2250c1a19229f3c11b15694f9647f8824a7c7187487453e195c2046c67a53df86921b6a9eec9e504c629329edc61f0b41) (ReplayFast.packedGroup 6 0x5d602785a90dee02f405b80c50c1a52bc32441738a5e49c206bc64902ea07e4a1140d19d960f641ee8bfc819f450c1458676809f4c9c02785c30dee43ba027d327074a0f6476583e5264e05cc0d180d10b86035c17e8e3b05f23c1c01781530c420f7416c88271e3a013c78081e7111a033c20e817102f60aac721404f81a24c9c2e183d91d960f940b981a301ae0bbc78b8f1d062a0bf45e48e3b01e2054c1ee883302f205d40bf919d1e5e3a1476085a51fde3af46e093eb009e1454066905d03da3caa06bd327074a4c9c2e183d91d960f940b981a301a23c6c0a9862107ba209c78e830f03d64c3c11a883302f205d40bf919d1e5e16947f78ebd1d0a3b046e08515037e013c06b8f2b20ba01f40f6c51720c907ae16c830f02a607b4780817902ea05fc7428ec11b8207ac82493ea83db079c10e41738b864fa2068d3270b861bdc305864902ea034499385c30dee182ca13919d1c46054c3108ecb0b4a3fbc28a81730682170c2d28523233a03220b9cf971f2605cc76c40d1a64e170c37b860b233a192471180d103da169429194ae83db0864412417383de0aea068d3270b861bdc305864902a6188476583e507ba0b64068938305ee0bfc0b981ed02ea0c2c19682471f160aec76a432d9ebe3b3c15dc51724fa42ba123c153048e0aec3bf872520ba4184857817f1b690c2e7c38f5d1dda091c3a190ae82e73e847cf8f7f03de145c30087e30ee2417418590af1bf205cc76e40d1a64e170c37b860b284e46743248e2302a6188476580d11f4207bc0ba8edd0b4a3fbc85785150e963e7c3f385170c01034699385c30dee182ca1386491c460344196426f84de09f401140d181a20c3c0f693270b861bdc3059427233a192471181530c423b2c0ba817f0b4a3fbc29186030c9e0cec2708515a0be10f47f687a70a2a0b0c34e86bf21d513867768e1109c23dd2327cef11c2e193c7bc460386620c94a07433b80f2145c3018db9009a36d2196c30f02a639bc0bc817502fe34f47158d99215e035c7fd8db90e4e145c28f90571cd639cc1968e56843b036c19d87910439397e72f8a290236276aa2cd459275e2742a2cc115022e2d92993d32707ca0f7437b860b0c92508ca26c1fb2779508e71182390c914f6638090ef20464742993d3270b823b2c1f083d927b22d9ca11811b23a63b2ca24c3d91871508ea11944787d2437aa11ca29041e045472953d987ca3b2c1ec8a8aa64f170476583e507c20f749938a9b154a29ac8f389a8a64f2de499391e518c94c9e2e08c7aa5d7046c3dc94a49e133c249ec8117022a2eaa784ca33136e046c4f24ecb87ba0f641f284458dee18542188701088a4baa75dce9521ea3b2a6ddc5b5264d20067878ef71e123aec4008dbaa80f2edc53a821316f91a0e2b186e0888b15f437b861527f210c438091150812102c8b985e70a5a440c22292330d26067c2d3801d23321a0c33194070d914eee10a820f15194ebe9d78a890232269a9d7c11b022a27ca9b4d36918594c36986805ca6d32a4c08d8b6ea6ab084c08d8e52a65318146a5530d9522046c61551738afa18548b953079852382454752eb8402411a91bc2132265484e1a0834f019147de19a8c7f15ba083c521519b948a283410989b4a2e744ec88185a0a28348cc2f344ab8956128493851158afa185421887010dd20804a0f5109a1fe4872692cae7178633e48f28d24a1ff1664881913aa13b1abc9fc50878dce511a83dc61d2335069608481a4a04703bca5845158bee1452313c0fb0c4d3fe6222944c81130f640444f2587be4422185c07b06152dfe00e8b7e9bbb0f7c6ee46b58d6a1e92791c0f128913a062b590fe8c6b18d4a114e0781e251626f4c659277507661aa81d8804b009474045218a4245ca192c05906492f2e2fb9236979301dc9d744fd81ce13f25e3c40526a92f061f19306977717e488a4ba787b64ca25cdc57d25d51e36289878c971b10f470340f9809e03e2031c24900c52dfe0088ff8897708bc25d46b5a4be1ad253bc3fd228127862f8907a91c717cc98648df87ba3c8a3dbc5f721391b362fb91f6895f0f5481144758c3637a20dec0e30379105e2308502866b0cd4108821515410cd67928a0a844f11542d68d3280bb051c5e5822717762e9c2d6833507d20174a5d94b6866b105c380405d88ea2e341138bbb174e01745e0833529762dfc1098a7700562f240a38bcb1a66112422a8b9b0abe52b45b64475974e01745e08335028e52d45e5405d80562f24a5d8b7f044e2eec1098a77042a278402e94631761105e30a8bb080bb2e9c02e87d9066a484c224858880bb0cd440b805c866b089c5dd8147179616b45d3405d828e1bc45e5402b828e2f2c1138bbb174e16b45d88b6d23a61bb40878817103e1f643f785890892421c31894130a6a151c5cd94ad171a29dc08b89e10056171c6b2402ba9762dfc1138bbb028e2f2c5d385ad0dda01745e391d316da207c3f78bb1021e421ca098b9b102e1f642c484490c6214d4a568a77022e27842a38b8d0a9618ac46f88e30b8e00aa18dc3350d4e1b42015c53508921bb441087b5103a1ffc0bf84af1a7211d401586810cfa1c8418d86cd0f6e105a02ec1471796089c5dd8ba70b5a474c5b686ed103e1fbc5d8810f210e504c5cd88170fb2162422486310a6a52b453b811713c2)) (q (ReplayFast.packedGroup 6 0x56c2da895882b71bd40ad80011262015402d84b50f7e1bd40ad80550306217402b8017001e3d0409892552355056e4cb818310ba244405e80b5114102fe37a82ff02f2060c0008911017e02d402b8055126e21944c884bf084e08544b28ec106c2247c0ad44bf80aa016c0008937096a14d425984490306016425f82b704f60edc92c8904897f0cc41a8899f240e1b52213c05500b6000449b84b5030602fc05e80b500b212fc15b83610dae3b041208426897f264445c805500b6000449b84b50a6a12cc224818310ca244405e80b5003209649d283870cd61fec3fe87ef0f6a1f044cf8ec112ca0904318815980ae01540af8daf02b2368a17fc179018202d402d805505fe12cc25a8461097e15dc3a782ff097e015402d84b50966118405a80c1233e15da25fc2ff02f23b0437a80bd030602d41208965122221944b082150b5e3d3217fc1790dea3c120bcc183000205e4319862f0dde20843da84bf109224bc17f82af04fe4b6c488805700aa0cdc0ad87c0897f24440bc86330c5e1bbc40e871b102e1f6402d8055096a14d47e5873f10be016c02a84b3089212d44aa84bf0aba1aa242fc1790c6618bc48886ef103a1c6c02a805b096a14d47e5873f00b6015448886ef103a1c6c25a85351f9602fc05a805910be0d8445382b70b6a09641418d87112d217e02d80571d951cfe0c1885910724ba442f463383061cfc40b86f10c6639bc7608965124716ec42646338e7e205c37881830c66212239fc179030600043cb87d90e7e39cc424892f0cee3fa412c88c306fa04646c7473f8306016c02a873f109212d4760853512ca395c426473f8306244405e80b50e7e363c76088a192ca09042dd82151e991cfe22480010d523b0439f932912511aa62da8183017a02d402b805512ca09046e68dde8c5f000406080b500b6015449a898d096612d4230857712e618148ce41798dde205c3fa86a9127205e496c86651ce600cc0c180bd016a015c02a8d8f124a16d47ed8fc504723d020bcc6ef102e1fd4332817909ba199c2248ed482f31bbc40f87ef25b224440c18001017a02d402b8055002e003c73989351246230c80288a10c5e1c3c11c8875025e04540bc8f408c5f060c00085350ac6259442085bb24f218ba76ac9251ce7016c02a84b29273060c02d80551092451425946a98dde205c3fa805900aa19a412c8f770dde207438d81830da21aa435188491ce618ce2da8d8e85ff44c44994183800224e41d582ff03060ed412c896120ce232a17fced50c66060c1d588cb0dde244402b8055102e20843cb87b506f2106c087820b05fd3b560c183b512c13b3e1f2809d0611060e0c183b51d25060e2e381828d53016c02a803326ca21fa0c1c05b00ae1aa42ff805700aa182c4b285ad20e21bc4105881723fe060a765d2711b393b062b492629d7b0fa48394e9da33a3e9430589649d274d2c4bb4e858b52474a49fc00112734d2c4944925927e24e4492420da07e0832739c05b00b246b2737c05b00aa16a42d684b50ad2259272bc5ad24f2403a721c6590d761a4271dcdc30dc64552488d34b122138de1eb8fd09c5708b49724e0f8dce161416683d0872b0e5470a934f1f6d369634d86a106524eda1cac3951b4a383a29fc53f180e150c609453f8a7e151c6104e238aaa42423a3c6bb0e8d385e1078e949c230cec2d14df988164ef26e0d2c70dfe1b6436d86fd080e426a6dcce9d26921bfa0d7c403222106ae0d581af035a3a3a0d5cd3d0356391a6dac5f51b67075c1dd81a69b3f013c184448b9f563ee42458fc09b3301dc03e8e368bbf177c2959310964b0f641e549e1a42a4d02446c6e90b0b161444648e3a8fa15fc749488d8b06008a213cf511e9219ec79c40d781ae168209bc427026e19d2419d45b0a5a22d23abc6531b6503de1088a9480c303dc3ab80608fcf1984163869c8fc70f6416483048f4f49fc1e9479193c2192a3b8c52d26d51d2e0ce858502191d0e03c8ffc8e4f08041e2941e8af302dc06285788e4b4044940915482e705cc7f7464f8b6216b4592403980aa00e49e3460d8242075a301c57d0b4118067d789b50236278a297c6ff236e1c0206ac45b11c5018601380d502c20182291c3f505bd145e2fb8563023b1b8428380e50239033e06793352419145616493808a0711547c791f2823b141c08e850289fb14d447544e18a5a1f2a15dc6070e01087612c8798809f0874765804f289103463cb82f6809f3b2c1f283d915160f647658c2507c20f941da81330576046c27080d104260f7402790e489c33b2c02783d9186107b61a8827f22621b6c1f2827f1b521b8499a81ec883b080c0d1433b886a41ec243432d8a861b5210ec04f1d960f6410e8c30862b118486c421d9d960f6415d821d23c616b4612430b8e021fbc2ff909285ff171c0c142fd975a16b45d042f78fd61eb410a82f7205d0be68a4906a85ef4de431542ef87d2444215dc3d907c23b2c5b3421d87b20f847658b67043a0f6476583e502362a2a123cb65074a4eba10ec3d91d9630920bac46128a5013e1ec83dd0dee013c2d4817503d507e629684d283df09fc1a886770db64cd489886e103db13f4a4b41eb8c161c048e881bf83f6411a0aec15d1b3d05fe18b8302819f033c3384179841e057c6d141758c160f940ba804f0b520f7437b83a52845) (ReplayFast.packedGroup 6 0x4c12005d0cb0dd9000600083b10015003e08c922520f1002e000800f01be005c00583a90269002e013800100320f7c005834d017a02d400d8017001e015c1578055014611c499b81e1226236d202ac001003201540054057800210a40054027927e000400c800b06b6009c8c480558bf64382013c93f00aa016c00584b1001e037c00b8001075204d400c834d016a15740519336803300041d48059001e005c06f812f016a002c000834d013e0064432889311ce045469e808312923c1421486cd12ca08446a440198032037c41f884d10d642e474e401980324d2c467401980160004007801701be04bc02b805510d642e400c8429004d0166007801701be04bc0058001069a22e444b883910ce045496d8059003216fc4b28fa5114d01662da88a6801310bc00440198002015c02a84291e81002e06f893f00b2015415b82590016219400c896100b601542598449016202fc473401990ca02c4473893f015214d402d80570b52258408c837b0f3a1fbc4bb85bf12ca15f40f1400b80aa016415b893f016202a400c85bf04b214d44b285a900b6015c2bd900f0c6217fc2d3857d0182002c42740c19b0e232a005cfe3102e1f64005858a8033015402c82b70a6a030405e80b500b6006c00b800f09663f0c4b2934b233a04d42ff8019028a15dc238937f04fe2f5c0518db3041618b43f688191fc6210a0a2c0b5017a08ec435800f002e04d48ce896500b601542598059056e00040608057003215dc8ae86fb1cf239bc49140198032118427d81592749037e1d78000815302c406f893f00b601540ab8145102e1f6493185a9119602a42c44159a00200020abc93f01be016402a92630b524dca0a2c05b00aa413437840df927e02c44738001075e219402d8055096211244b080bf8232386a058c3a9000102163bc927528e1019609f81f50e3d012e2da8029822e140a013c15f02ba0562012c5fd0df1002e02b805502aa05846db400584b244c2000c0010306210c05e8183016a05e405f85bf0482000406f8005021e2352002c0bf0002060c4268e85052500060bc80bf0b7e0002001c3db1e8900064888293017e16a44b2821500ca24444b28215017a060c05a824100aa373c4888965042a02f40c180b50482009c06f81a90002055c00580030ede1c5c3dd87550e4600940028e8f1c8e070c0c48efe800b060c000805b002e510c002802900963a346c58f328097143c23d400b804e055c05f891112ca085405e8183016a090404282930b52000402d80550096005c0078375026a394c7738fa51d1a3a3c0f883191b9620bc28787328007009c0ab891112ca085405e8183016a09040428001002e3abc058800b000609149348e8f1b163cd2058c965017a060c05a8241122208540138157002e02c479b8d8b1d2902c60588293005200cc13640b182f2016c02a80a9889212c2042c911061e259410a80bd030602d412080591e71019629a914a804f016402b802702f202fc0c180bd016a06f40a28ec4804f24440bc80bf05fe108c05480b102d6056c04282930dd6037c05f85a903060004213881f0ea205a401380650e42414c14c838b076e23f438f83e306c60fa494b896c884f0a4c95980be884705ac04282930306000405e80b500b6015c0de830f12ca0904763847d1fc641fc48841bd922205e417f80be82d724440bc80bf05fe05e405f8183017a02d402b80551b5e05162df8240810b02fc0bc891105fe0a4c05f85a912221bc441087b5103e1d4440e871b01be06a40c18001017a02d402d80570096003c0b4816b004e0514763824120d218ec3108ee51dd2036428894430a9a1c84391872b09ba1cbc3eb854f0f82021418d8e270e8606f475f4145852602fc2d489110de2207c3a8816902d6009c41087b501be06a40c18001017a02d402b8145048241a43108eef01b2143ca2187230e561cbc3eb854f21e21f040428e2c861f02fc2df817885ff08542df8964852705e405f85c51d25037e0bc80bf0306244405e80b5002e003c11c85c50b7e04c44b282930426037c43294bf12c1037e0bc80bf0b7e25941498911042602f405a8183047216a40008ee70de2205c40f88210eba1fbc3da911f212618c420a851101be0c3c0fa82fe852705e405f85c50b52060c43d8893052621ac8e9429382f202fc2e2889310f616fc4b2815b111624440c18835042a41c42d486f1103e1fbc3188511105a005c0078131017a02d411c800100b60164025839f10de108c09f842702ae03647448e8d05261cca213c0bd016a060c11c8908884702f405a81830472051217fc05b00aa3584a2b8d2c82f302fc2d481830002244405e8017109205e41d6893705fe21d4107913507d223c4286934b03410bfe05f817907c60eb40c191ab0ba505e600080bf02f224dc0c188c3109216a48f38d8e841b181490e41798002016c02b8929233e15f4106415b80b601640ad868d0cb224ca0adc15b017e171421186591335056e05f925f00b2016c0c1800112221a34929815b125e21642df928305fe25520adc5a902f2016402d868f0d4624440c1868d02b6218c2df928312ba0bfe4b285ff042a41c20adc6f3102e20743fa871b02b505e60c1800108464a0c37985ff0c16207c4b288412065056e02d80550cce1dec36740bf80b6016402b8d57017e060c42e86f5132e))) (q (q (ReplayFast.packedGroup 6 0x4ec329800900b615f421986e908e617bc1e490c482f305e400485d30c2a1c0400486150afa04ec329805b284205dc90d413b8012185409d417199424b2465b413b827605e400481f10b52286c0b8860283e304ec0bc8ea51b0504ee00486150012016c9e0813b0b5215f421993f90e0211cc9258441284104ee004909d03e200242f984690bea05e42b88d851aa235d46c0870107d2015c06f8b8527da04ec312913483e305e400480bd03e216a450d857d0c2a10c47d884330bce10f429484870d76214c8be870483e3002430a81f083eb1abc37e41f182f24f040048d830ba605dc90e41e3800216149c6802283c34e841b183d7032e4efc7759159247105e600481570b5205e20abc5f102ad060e2f886070dc6179c34994a882f3002430393c100b63dac0c18178837b1abca5441838b86360a0bcc5f10c0e02a20afc3db22c101a65c48b8300d22e3a0adc0012151055e000860727b252a209dd3e71941037e02b80bd16e602f402d840317b2314c1f4800923f2185454b8c4f023638243ca879d0f421f7c1c8858b027616a49cb815680af02f406f8057075a315206fc15b00af037c02d836307ae002402b83892106055a02bc00100b60d8c1eb800904b20a0c138828100ae22342c2801f033a4ea41e893a708da1a642b88d811faa35d46bd84df1929056e1d680df00b632f40ad8331066e2ca416493fa82b7016c06f8cbd06c60fa420987ad0f621fd438d815b0d461b420adccbd001252a465992870ca632dc33386d5089214d42a19011192d055e2be861527f2180c2d386e90d82466206fccb901be0eb465d40df87d202f4629805b08062f7c00483ab1432185402d80df0826105419b820f164e2ac4a34801a81bf1ebc3da87a323c20e442d4813b0c0501a62a1938e80af000413892270cbe2232004c001001232a406f8dc100b5002605e8c5101be1bf40048ca700b60cc419b8b23059222d489b87e30d3e197c27c9398801302f462880df0dfe0fa420987b30fde00240ad8ca3017a314406f86fd0bfe060c64c40099956057c0ab80df02b6328c05e8c51194e24ac493805b00d2015c59182c9116a1f9c28a869f09ee1b946528473294e00cc0048fd480d31bbc41087b5103a1c6c19b8fcb0f8247ac6b8854b03ce085415a944b00d234ea0afc0df017a3144653805b1bd24ddc5918337055635c206fc001017a3144653805b0d461b0c35786c11952057c65580df07d2101c0648ca700b605e402b8b2305920d3c18092e927f609646529257170d05e694483372539057e65386af19521a8c0ab40df8e02329c3578ca90d861a8c0ad8ca3017a314402d80df016e07f4101815f059205e4591836125960cdc6ae82131555057e02d83cf07b6015c555821302bd062694482632549060ea5583b5142505e6653805b05922c8c15c8337251220243c182e504b20d8c5c394872262329206fc001194e1b0436180c902b61c043578ca90d46328c05e8c5100b60ed4509821502be2c8c1a780de801335e40048d6a82b7329c02d816b02b6183c86d416b880a1b0c37f415f8f82464c944415b82b6467c655415b8002329c02d815b19521abc88886fd080e446436c415d8c164f020adc001017a3144653805b0dde20843da81570d461bf437f820907d203242098331066e2c8c16487e3116a1a7c04a81598cbe4e620abc6ef103a1c6c05e8c51194e016c8d2928906622c8c164814127f609648338b8681bf022404887e2817b000402d83d507ea02f406f86070c22183c65383b119561bfc88886a30d8632a406491a5046e1daa06fc00101be0ec46558ca7194602f42ff805b07ea0f5437f91110d4614cc3618ca9234a1bbc198881f08561fbc105944d0c5603242dd8233142505162f99228825f0ae4a2f40df8c2a02f6726805a815344ec081921c80b7302c02d8c0d0be2181c05e820b0c9202a42e08c14815302f41058c0b00b6303447585350be2181c32485a918221bb440e871b01be1a8c35780a881bf4fe4605405b9822016c84e8c0a80b73044605948d00b62654605405b9816185429f86210ae2301c60980bd181635fc311805b182a4fe435186ed234651c202dc05b17ee0ecc60893c100b62fdc1fd83ff017a302c4f78211150a17d440d8151243902f602d8bf7017a0ec460a40bd9822302c84e8c11181602f406f861527f245cc87f86bb2439037e3758c0b0be217cc60685710a7e4c246be8ff51ac502f602d8bf71816027e1ef925a80b7302c02d8b61017a027a060c6070c91027e02d8b61150a027c10783ab13dd027e04f8c151816030460680df23c21ed4303917681bf17c42d491728183016c5b083ab150a084c310809f182a103c4f7823d0b76174c6b240bd87c6496a04fc05b075a2d8202dc05b1812303404f89ef016b04642d780d106f1027e04f83b5182902c630a85a080b7027c02d8c14813f30246088c0b013e30349848dc91b0e1bc45428259102e1f642c4844928a6303c22a8fb5180e2c1c04e8876813f47a44f78c0b0be2027c08d92d3150902a63678c12813f302c2f891e913de103c8f185a91f6207aa02dc001181617c430394a900b317049ec405796460f646054055a06218c2013c2c50bf60274013843908861422013c00107b62e9c01183c72665006e000877322a60b142c2401983ee078200bc001025a) (ReplayFast.packedGroup 6 0xd8c8034d7b903632626bcc1331a7935c686f860b179620ba6b5c5b1001135862de85b11459355e11883ba8f4f100c3d34d3b92721932696c6e30c0e4504a5441ed83da3e4265ed381218a32ee36084d299734bbc0984cb5872e0ada659cca524664fe2657c14b269932a62c09344994f10249624ca58c2a4412651d2870cae1f5a650c1190b6a3c9a64fc5f9202913ae87c8f5b09d5326e9eb8cf30b7628c264ccde3050a008a2a9c5530c95325632992f298ab4a141754c539e7a0c12628c0231082305622f867082e719540b94c13a0324bba498c40b126100de9058037096d30469af8df927c6303e4378deb019115b66fc93e310de1b849af856d1095301e1a8814097ef28fc2d68a2c97b30d5c3704bc183860c1a5ddd48301464ee25d3c57d0c2d0b4e169869e97374bec88190a4971f15642b680c8971713140114b8588c642d25c1c40901912dce01e830884871a0c072824296c30fbc598c56f0dc12c9e2da85b113a92c1e1a890ac846b08d44264ab38c16230a275c60509d5000e2018002854b0a943464aad8a662122362c6c70d8a0322555c3371dcd2a9e038946a87f30fe40644a9787b24bb2542c1010dd128662bf865a942b03f40984a138422504a4f7c5b51c9527861bc805c933f44ec2be89969337134434d49978ba6040c2d0499184620b7a4c6c11b08fd1afe8b4805c8d7b1af435f80c88a531af49248529221d25de1b482070406513c1ce49739cc20e724b6c0831a7d05663578159222125969af82938dc2159c4254159852605624b0c37121b925760a0805c8ac3158437f495986620502461c8c30df9255610787c08a2b185428a49499c820c1249fc6bb0e0924e605d80c5047124de0c78342926b187406445058a4e1412499d317034e24c63088700925f187474840198032077a494c1a72771249e307861107fa1dba492c2591fa5248e7dd870e923f0ddc1bc82591223043c1dc49098992526a1dcd17507723b3a482c29d24a123fe823932b0e0123f697f90b091e3218c39580c901ce442a473d4850711238e1fa885f9e4a0d669f1885e868f0d641a348db901e06841b8911291ab181c72648cf81ca0292000c0011b7d232e0008e22911b0004446458580021612461c00127b122e600089e0914f0004471452f800214ba137c00104dd22860009212819f00040674897800252ba449c0012615222e000902290f70004a4f487580024f42437c001166121ae000945c90cf0004a3748658002520216ec00105b90406000810090c70004918465b8002196a17ac00105e91ac600086b090bf00046dc485d800245fa42cc0012711213e000906e909b00047aa484b80025102424c0012561210e0009402908300048a1483f8002380a1a3c001068d20e60008e32906b00048d3434380020d0a417c001269120b60009352903300049ab47ed800223fa3eec00124451f5e000932c8f7f00045d3421f8002087a3ddc00117351ebe0008bc08f47000498a479580024c0a2b2c0010ac91dee00091168ee7000497b476f8002236a2a8c0010aa11dae00092268eab00048c1474f8002461a3a1c00124191cde00087368e7f00048c5432180020c821abc00106ad1cce0008f1e8e57000488e472180022eea38fc00121311c5e000901a8d9b00047f940c980020322354c0011f9d008e00080228d1f1abc16481590df919ae2fc92d28c93084c3e046338bee09b6000860b0b8209b2317c65f2429015e30380568c4717cc21845c982b622d227ec7c11f96082c27e45c58c0e4e9c96f85ea8b5f1154553454f80021abca3b949d0a9a528c1618357204e52822a6c6af099251dc1698327222114fe7ad85ee8a2b44248b9450f80021c0420592c289f343dc2f544df830a10c225fc45522ce1fac404808488fb185490f447b8a6a4b02236c5b505c9110e2cd93b688730b5c72083270dfd109e32c8f0c8847013c04e830687670a8c6f44293864e0b4c149901282b3435c0ac937c86f70c3c36c431f8002285218cc35126fd0c3e00090cc85ff000437e8e990e021a8c1978eb724610b9682c8d9a85334d847f6949a85274c442ef90da84db4f64412424185924204a2d41f7814e482c01f945283c30dc40a4874a82f30f6c9ba8f4e828f00049ab8e071ab904ee18f80e506c1037e7f89010817b02f41e393a8817b132437d869e816345549df86e300d1015e2fa805680b7020c6a3405780020f5c0cb81e122a604b470740098012015c4ca40598afa02c202bc0bd00ae314c1f48059195e016c004813b0fba2ac464e9355028e0eb409d40598012181ca548001027600242f8805880af002402b813b0c2a16a438093c1076a15f421985a108e6092485240578276506c00486150276002402d870127823dac20380570ca615f4374942106e211cc21985a70b920542034c5f3099246e49da85ea80af04ec38080df00ae0fa437e86a300b60024425948d03e207dc0bc806883ef2aa464f8c9b191e084c2a1805482f305e45598aad155e2a9c2a18455271d01a65c58b8500d107c62e0815682f3046c8ed413b801204ec65d81790b52055c74341798012185409d8cbb193a002402d86f1102e1f642c5810f02f232d44258ab10236017414193a082f3043c02d8fd504b24e84425910d00b904ee0bc813b0ca6002435d8dc3263505e6004861502f2)) (q (ReplayFast.packedGroup 6 0x1bac1468c8506a21bb440b8e2304f63b3c62f905918d9388e37583b69b6b09648334cad995a36d2518c8251236149c49c91388c0318047d78a308a2317e486f88250a22246a3c6d41106ed1a062fc90df104a246c1f485271de644e2288c527097644e2146c27f051a0eda20cc27b06a250f49ae830903aa4d7c9d09087071104fe2fc8ee481b308540b4816d0c6218ac09f80d90a22515c340867d071a1e3420c49358c3e24d26fdc44f0b11366667b92ab149100be7b08ecf005e0aac1228f7a9b130a0c73d4d7f9c461f726bacb8f0dc135b675a8e1902c23d32656c1ef22c6033a3f8cecf17c509463f88250982b2f8c4f58bdf041e470c5e3c73d17dd2dfe9d08c1e96e71a8c3038d6c96432a8c10a8ade85eb0bd47948cad18f925de83d919882e719440b94401880225da542c3dd1c55057e2fa815e84830f6412049b1803e2dfa4cbc6551829224e03c8d98867b51ec34e405180a20cf2026c04d23091cde0618bc68cb715f4449421984324c02327cbf1200a2c1217aca9f1362085456d42519b1229ca10ccb210c9e16dc59b40fb957e0b9456540278756086413d825106c64e8417a80fb27a6108c09280270cb503ee10c83e104f6239c17a897d04a24e841b186eb1fa203ec04d8309060e24bc797873681f70d8c0988a85020203f407d850d0822101c202893492fb02544be438f8be615f430a838f132e10c2208d2bb1fdd0bd610c827b04a24e841b18b7327a6049417a8a850822196a5b9cb7304320f8413d88e704a24e841d4839f1dba3c725b9c21904f609449d0810f1eae1bac2348b73069e0d040048d751436437c74c8407019135d68e98d7519ee11446624b73843209ec12883e111ce4e845b98d7e9bd7474c6744d7f821e1bac098810101fa03ec6bf85a92322286a6bfc6eb1b06174c8e993a719d11a367ce8dfb091e3e62134c309060e0d0416b425187520942017c4dd05b206a404e8e71005e09a404542519afe08641cf827b07c2121493b8e851b9a0e24a4986e30d1a094415582ad240a37ac94f4e859afe0e7c2df8c351e563c726c7c6e71b1e4e9a6bfc39f1afe46bc6c14d7f8dd63cdc2e94219a73a08623fbd20b1e35161e2298451182d0cd604c804884331ad41d5839f07520cd410c8d11189217c492e43358dd6161c00482191b82174c77683348b0f161c242927704320aa46bf8e850fed35fe1b18c488fef12146bf857d1a21161e242868d0dc6161c93b82190fee35fc742c3d7189135fe1c494930b7e35fc78e47f7890a1a3410c82590fee3f4c69047f78dc616a43fb860b193508661cf82189acb31dc8b58b46866b08f46b283351d0a0a8279cc6ef1e6b20843da881d0e360cdc900928884330eac1d4821900123cd479c88250c16437c35183e924ba17e48d7800b8dda002c40e871b0d9e14d479e864b041644cc5508a0b13de31b279ec5f10bee333a79cc6eb1436174c1dd823d1aca0cd41508add13de33c279ac2191e6a3cde86f8827040220a461a4f3580121bac50d8c4318560be461e4dc18b6e16f41504219873e370410c83ab1e69086610c83ba9e6b370461a8f2b8bea0e3a6e0c3a91e560eac6e04f33880e1014064438f890a15f41c74dc186c60f5c78e85bf1b813cbe203931f0e013cae1d58f1f952230ac4f789fa9e3b08f48fb8d669e372c4c6a38a910106307a786c6ff0c3a20ba783c3f50ac13c1611885f9266e03f49dc4edd8b7e121476e4257853a095a00dc5f5117e057c10580970c5617fc00d4f018416148a10cc5f904313b76a4986e30afe040401c8edc9de31f045304eef84b219ca114c1df04520002776cd1123f23122774c6071d321bf43638862843308649fa4ee58b7e2aca69dc5bf0c16246c10c8d3a9db316fc76c4ee382a2007c26a4edd808a4af276cc60b21be10843264ed58b024b9c3744257858a095a765d4111b0d155e18b91a8871f18541c7913a8433155c10c891a9d8f20bc86f4ec5842218c275bc4851d6d3b062928ebf8a4e1bf275bd0a50fee169c2e38102914f0524453491ba1be246c41242198ad6121486f860b104a16fc10c85a4920b2ef42d68ba888230b14482433f88220cfa757c50d0c7e063c9c280c8840f1b8c372810d040e3a7610287009d27187c37e4e91976e16b45d24e8f87ca025c7714e89811a3b8a143c317056d06661ec801f002220d43a782c103320322095c28702564e82742cadd041e31fa36ec0c921c64f6a2acc5590d6e1b7273cc5a10946169a739d1fb0ce139be9de87ed0dfd395ea5e835885f7157c73d8461238e428417d86552169394e2d68c2896c32e9c30a90468ad315a430593e3104a16fc86f8b61109a1932719c35b215938b620393bc9c4f33dc68b8dc915c9388e1b883d70506401c07e93a08e970dc43a54bf7a87e2fda707c57d2276179c8818f5b0b49380e5d3857d103642526f5c3e3075637341c4812d0202524a6e6c6e706ce43726e5c209040a16926e0c48524ee401c6dfc1030b46203c2d248e786ca239a6dccb8f0db900de24f80368f5f0a0c146c7af0ce61b941464db587c250f413d83511f920c2415b83ab249936160418d849b5f16f49a84d2d8be234b2629cc530601368e9af82a69b17362c97c4d8f8c0e1c9c38048db8406236a6c5c0e70609361608b8d3c926724cc0c88607208d35fe6888c49032e) (q (ReplayFast.packedGroup 6 0x1cc43ac877f0f92019c045818b057a12f46978d291a5634d4162809b033a2e2a07dc60901f5048e2d48ab2818317c406040fb803603ec09186ef102e1e5c02e8e0906f24c347c18ce88247006c07d86ef102e1e5c02e837915aa3e0c98640fb81f6006c02e81230dde20843da88170f2e13143d7cadd159616b44f04669957e382466240fb8036048c37788170f2e017441087b501f6131670481df99e233a49d1902c81f703ec56e85ad1595048e00d800b03be048c09582890b86211463b412383be002c63f84c518da16b437688170fb2048c60144c598fe006c550805d04eb372463641df98be32147b68c6c8257006c094caa100ba11fc08d8c6c8037002c26286ef102e20843cb87b50252006c48f805d07ca282c8ba822b0416207c3f788170fea1ebc0958c43187a2c6c770916682570f9450591750456082c2fd809d03be04ac0c993a104b209d40178535163619a468b4b1b8b5a18c24cbc44f0011006e00d866b00151ebe5bf8cf68037002c1d587af19e2006c4f08e87132e34123d7c01b16a616b43d789e18dde205c3ec89e080372c6c66a800b198a16b437788170f2e04a400d4b1b8dde205c3fa8b1b1a2e47cc6784b1b963616b45a94b1b80161bbc40b87970252207c3f78b53044e2c6a5bfcc2b24124e825a9cce923f230aa4f0c05d24de419a094c10f0252278200dccd50dde207c3f78e2b0036307a58dcc430036342a582c54328e2504c3bc86d5217e0c440f4904e898b0f9437c85f518ed07862e18ab280db15f42f981e1194a434426280230136119c0368048949f17cc6524a0b85120e245058a498dca4762505c2890712219c3728dc693d717cc8b941bf889206fa4e5cf5718d521162f8882921f218147ad8e0f0b4a21149d049979362033a4a2d3871eb610ca432c357279a0322304c3ab0015145e747933a88c7026c231804889b721bc36f4225932e145c5a986830a5a21bc26d82250c123e8a091c28902564e8408781231bbe1124432424384861b320dfc259037d002e00585a9128a28bc2d68a4302ae28e24a2c00b0b6a16ec4a28c6d159633c410794472265251600585bb0b6a33c4615913d19d1248e2d689f68fef280c2d68a068fe327642d689dc8f8b084458d478da1e6169a3a8c20f16411a062e990dc8c9f330c2a18cee8a1b305c2a18c2688f33fdc175426b9be23a84501402f8e1e1e8c978402797460b945cb400b801627ac0138a7f1c962fa2013c00b004e2f744f5802f0f5e2fcc37988210f6a207438d88170fea2fc4334866704b211245f482e508a62f8c5ef85fb037e2c143e08fcb042a14d49fa8bee837f248c767402f8016009c5f98bdd13d61bcc41087b5005e2c143e08215178d00be00589eb004e06fc5ee8bf30de620843da881f0fde09fc01741bf97ba01745f986f310421ed440f87ef17e2193c7ea8259005f2f1c10a841b28260cc43f8402780162f744f586f310421ed440f87ef1dda29fc107841b06623c7434190ad1829002e376881710421e5c3da81bf04d600bc005847900ba009c28688251236437c293893907d223ac6b28d108a1b1bb441087b5102e1f648fb86810b1614343e089cb13de298a286ca4f022e2baa005c02f04d606fc0278751004e09ec286878d104a437c3058d3b0d460fa400580088f1b33f45278e4b15d514368fb8f1f0dda20843da93a10836105419883e90612143401e8a148ea300bc37688170f2e017423cd07506f10a3652791df15d500be13581bf005e0a3401385110dda20843da84788d0328bc59d8cfd255233c223cc3bb18922c4c4fd92a918790a36017826b037e1bb441087b5102e1e5c02e8cad0f8a3664146878d0d010a361dd80d9985647a44fd402f9c461ebc711802704d606fc288827b004e0b6437688210f6a1bac06c8ecf066200bc4fd9267187900be13d8ecf0682108c2fd809d06ea0d8ca34931d058a008c01792cb2086174c2a8870e81b31bb440f87ef051a03645248d211a2e451c66c40d98dda20843da881f0fde1d4440e871b0ffe205c1728a25128a337c66e894719aa0c6c90b80d9021e2dfa146ca2f19fa33148a38cf084d7282c1358aa11c9631b2135d299180506fe1468e231d123bb413584791fd235fc0df87f69aff0a0c33986551bc63fa471b8d7f26b64e8223cc479037e3a1462141bf8bee158c86f860b037e44e223cc6ed102e1f643ae8e3701f611e412c8fd519ee392c524447986c60f5c47393a1200e043c0c2858b036a083c517426b9dda3a2437688210f6a207c3f791f7082a0fa41358a91187a49ac849426b8dda20843da8e89051a3bb48fb841507d208f4711863f0a1a09ac08184789ddb388c3d7828d1c463bb47948c43227a342a794c3e325723f447424eed8776310c1dd8fdb1d0b3a146154e898dda205c3ec8a0b1d122a84a598c6c9d13388c63687af190a0b947ed8c5e9c8327ec9558c2a995b272c9558b3a88331f14621428d851a10647118027195a390477640fb81f62b92720c27b009e239ca1e93e3104a437c35c8e41080e03249d08e891de7304c0984eed84f6013c1a883090dda20843da91f7082a0fa49ae8e6f0e02025476ec6150bf9106620c8e229d0b0b9460f4e2b9a0a342c1138cce8833013c20c428d8dda205c3cb8a0b051a2a848ef805d004e32b46428c6d05ca317ca308c76851b) (ReplayFast.packedGroup 6 0x28a0ddc36307ae03e41f483cd022e0eac0dd803106c60f5c1f483cd02060614087825d04ca16a42dd85b500b23392132d11b23c2474c3da8265158e083c0da42659b1a08543e08a5a84bb09742d48059146a16b4514425da3c2474c3da89c31356192451541bb822e0eac08183a9047a0bd40dd93a105660abc4fe80a3139106ee087818517ee446c8f081b50f6a3bc208bc3a90756061408b801b1fa6446c3798259102e4e843ec810f0b16280c633908f1535045e17a8c7d153e28242dd911b036a045c63440f987520eac07c81bb04ba1d4413241bb8376466c132cc9b22690976457913323d607361078a5e837747ac4e39237134503e61d483ab047a2fbc07c81cd04ba2a8c58e8c8118c208442dd8083223606ec69f810f1f664e8212ec6ef1faa48ac40f82590fde4e8408784190036474c62b8a131535073664382f518fa31742dd8fe30a86073207cca0d140e26f44d48a0913ce2804377854301063f5440b881d102a48ac43f825904ca09743ae87cd0e361e84225833906664e8488094710722043c28c80f903712fbe1d483ab07ae40a450283d7205208f46398a9d0422359a5f6d1d318c92fa61548de897c708541078ae097bf11546134bdd87522fe25ead007155251fa557c3d1121a51fa548ca0f15222a92554c0c305a224322c7c4550b1e47ca549c48128cd27f619b8d5c82ff0ad40bf42578cba095a1b2c4d30d4101be25984b710aa381c15b401987c60e241b383650bf60b5400c802300de0cd248fc65926421a72486c3cb04020f4214ec0170cb20a723cac473216e1a6a35ec3e1061100661b383650dca1fdc2648018853b0a74a4845ed86c6196413d8141116a0b241a7942b0d7916be5498c2d022e27f2051c90d123e36b200cc3e30146010400c4503955216bc55744978cc639d20d3ca091406140c50040a386ce00643ca9239014602dc0d34491832e17d42c184d10bd910ee010801f0876116c3fb827b005e3c8c767448d8cbe0b5616a8a4886c30c8c1b0448b891612347d484911f4d123624b848d1f6d2f4e67a8d010a8633225e8c58f0ccd2f3e9fe8300978f2f1c5e78cfa8fef1a843fb869a979f113c2298cda978f11442298cc88a7f165c29f4b8b8be23e025bfc4810b4d2a46108820f19051e561b1879505aa2a425b0c487249611cc06382d296a7030c05b8360969b040c85983cc96271b0495b4ab18c2a4fe42c290a509a21a4c3ca86e895231b94524879494ff1b9c1048f3e9493131c3504a1980662fda3ddc4cf0c25132e5d384cb0f75168e21f85a28eff1dfc24c4a0b93e60844544449b8ba6286c24d477f8efe11ba47ec673102623f2249cf4b09263d22486ce771d750e0e1c190bd0931152641285271235126e2b88a0a835b1524486848f1c4234f424d81ad1cfd282e2348a0a893b37fc50c802289373a2c2478e8c8933126424e849b092e385224ece05093a3ea247ec6e30dca19540b9838911fa524a505c499001118fe1dd82cd0c7d12667d58fc1093238624f0c5fb08d1247e87a8db68997132c0644845a8a61e8c86247f786520b3a3f4c15b0d391ebe7b2848f1ecd1dfe21a83828263007c00a813085db0bb48a645c58be217123acc3230d911d3e8df8ce08e7b15042278db08e63383493a914e8cd74e1c23984328a1f182c28746698fd21bba304c9310be2137c30394a909f214b426a85c509fb007c0cf44df88060aea20ccc5b08aa319a00dc7f70b7616d4633400b8832002c1d5801a898b1124915401b803609d453f8bef00ba37245f4441980361cf213ac01b17da04ae8fc8b608253096417440fb83ce1d9a045cbd117a62f541138bce8037182407d801b00ba04ac13a812908fe022c11286ef10421ed440e871b08320172112ca6302362cea045c01b011603ec112800a84eb0174833825908fe04ac07d82750115106620c811b19d213f467e441995aa13f457542758832046c13a8ce888332b5413acd2d0ce504ae005866b01f7182437788170f2e03ec02e808b0fb20ddc12c8c3d098a30aa07dc01b0116017437788170f2e0ddc12c83bb02561d7407d84190cd238246788ce904ea17cc26f46698f5e022a262c5ad24d9106637788170f2e017433487af010619dc9058d4684eb379c17081b6825731fc13a8aa08117002c1d586ef102e1e5c00d800b00ba04ac04584190dde205c3cb900514c6382459d408b811611fc087822b117e342c216d005168d04ae00d805d01161bbc40b8797077604ac20ccae51c1233da095d00501f72d345318dc91675022e37788170f2e1064589406d8bee0782018cf952741006e30480fb0036017423f803101164c32018c12b0dde20843da88170eba0174833825908fe03ec018806d023633c48168de707d20cc461583d9061201fc04d81b7030a493c524874e80db006c548801b001603ec02e803108fe043c833825900da2b52018c05d003603ec005847f006210b408d808b185510b6548808b87b23f42018c05d02521bbc40a87a1072620843da88170eba419c23f803104b2022c088811b12b633dc678825f205a379c1f483ed066230ac1ec830900fe026c0db81850e9e10b438687590319022e54886ef00ba2b945658add08fe044c833825f102a1e841c980310b5a223c37788170fb2137416c81530b12485c56a844d15621c2c38680730e46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18423181b480c3286c2e98f4d1c323ad40308f3080eb00641f0827b11ce0e7c050897d0752002c18493fb01363f2416182b700ea06d4080816f197224d47f781c38952169a0dac3e10712219c37284c708b6111a092d159038651ca050c019073e0ea40058319014200641d4839f001609ec0da8381025a0494317815b002e1ba4163925105564fea0dac3ab014200641cf83a900160f848d5827b0dd60e2437386e506ce06d415a8341069e196c1b082f1067a1a847f6852109621a021b0cb1311424cac9de41b5803209ec1f083890dca0e7c1d4800b06124fec04880971f920b0c43381b501920adc03a848114fe4ef20dac4cd0d821a6a050c01907520e7c005827b036a028419cd3ff007a51ca050c3ab00320f8413d81b507020ea41cf800b06c20d3c0508307024615f430a86e90d2a1bf20dac3a900320e7c00583e104f64e841c486e5071a006413d83e107120d9c9d083ab06720e7c37583a907220f8c1b082b5069e06d42d48a1b1b9a12dc2418576836b08f41e680a303690f8e6c7812287972f3c350869d002a32ea0dac9f3036a27e21c8c01904f60f841c483670dce4e841d5833907520e7c005844908d20d8415a8341069e0e4450c823d07960f360a8906d27790f2e37980a3245627e21c8d0df0b7e2c4c36e438d8d5e44449be93cb0df90d8600c839f07c209ec184855727f50ce600c83a9073e002c13d913080330e7c00c828307520cce898800a85ab490428442658902125a0f5c44f08a62af20e6c15b05aa008a0d3c15b1336008a0c1c663250d058610a81cc82b3112407cc535202101be30a80591d3a411a018c6af213a056437e401987520e7c00c801b863e002a00cc39f0752002c37580310756006400d80f90b523584305882521be07ac5898009208e4f0436181fb0dee17e405b82051b96193436e8a93094e12842c0876b11ce01ba07cc0f913f2300460e8c45162230a4378833723c2205c77387b50fb2082c61984131bf6162c06088eb0c0e0fa40048161095a15ac38183611a6103e60058fdb00d230ca00dc0f9003616a486f815707d230dc58691eb17f9006e8f086f10f6a205c3ec801b0666060c5fc82e517f5060e378881d0e36069c0c18b0a834f1bc41728f351611006e13281a70035099661685af0b15069e0d381b585ca2a1c4f789f083073f2c3e08c250c0e11ea07cc5f71fb603e42d481ea80d3181c0c180690e0103e607c86f1185a16bc8e740f98016478437987b5102e48ac224801b01f2069e4f98a8912aa2c2a07cd2170012157480880f880372a0c4f689ef17f500661d4839f00160eac375803100322fdc8f087b50671006600d83a90dd60e7c005803107560064a4681a68033006c1d4839f00161bac0188019291a30da00cc3a90dd647843da801b073e0eac0058031036a3f4c3798259102e00644f98b0b184e4aa45fd401987c60ea4005921723a6002408791dd0031006e1d486eb073e002c01883ab04ca006c64d9393066e21fc28685b5124509961d486eb073e002c01883ab23c21ed4132833993f230046228c3b25522c42132c3a9073e002c37580310de2205c3ec8265066730848f78c2c84cb1bc440f87ef23c21ed41d4922b04ca2ffc5fd822717b909961d5826517be1154a09821513e509965848c1b255227c20dac1b504ca006c64d8f39272509968f087b504ca300417a8c450f822c42132c25d04ca2ffc5fd822717f1099613282e513e62c2c9dd87c084cb2c245438c1b13e208443e0425d984230fc1138c2c836b048ca46800a834f30c42dd89f48247309407cca8b13de27d202bc6bb123d00c607c803100731abc412403181f200e42fc80570246069c01881a707ae03e47e883630752043c5f691e10f161bc440e922b23a61c6c59a8cbf19d63f2c8f5833709c60fa48bc82e6834f0ea463a8d0d16863cd4378403987ae03e41d58363075200e49d0825904e20a040da81a70b52182c41290df0c5e20fc7f7880d00c506d630385f11716078a0d3cfd519ce28dc7258ad2807303e41d5825d036a0f5c07c8fd1075604c491f9485021e0ea40ae81a70b52189c1c383a90c1620942d28fef249600e403741a787ae3f440d390df07d2474c562946d1451069e0d38a9d18b200a463241b581f20eac0da825d8c0e17c49e081bb9dca02a20dac3d706c62abc1d5948502620e1c07c83a90c16209486f8b13278220341f484070e7e529c01c81b50b520fbc15b41b598ea44d451b820f15a5045e157937e81f30c7c08b93a1050209c412c83a906c603e41d5917b036a3f548bd8bf703760fa412e41b580363f4c63a411786c618bc07c83a906c60eac0da810f04ca045c0e1812d024a056c1c3802329220b3431f82ab07d20ccc16d88af169d0cce16d89cc84cb326c8e98c6e836b03e4096810f06c60eac1d481b5022e065c199826523d50cce9ca91d3166909961f4863f04bb18bc3df41bb946e48ec68141b5821e006c08b819717d9045e1b183d707a20b34317801681f30d8c1eb80f907d20f341d583a9022e06ec12e803106c60f5c1f483cd020608f41e58185021e09943a88c9b07d2478488d8753036a05a4540838d1ab63f2456b8615127d09964da8a451b1a446c2d48059147509761b183d7079a0eac08183a9047a061417a8a4b1a322b9c7f188170eba06d408793a10566) (ReplayFast.packedGroup 6 0x1c0419786c920f614b44a6420781720d141938c53060a13fc36f40298d7600a4a4d41c3956e02145634029805240020c1cc17185a309c505941282e327d460c8a8b142630da0b7cb8f1b7905361058421252a18aa098cd1b15d2084c6444101a126084c2ff8ebd082902860788572811b49ec17d40458dde205c61987f5184a47cc60c403d89920bca014c5d50df9006653b91b0802f0e7c1d6803d06c600a482d80450032023413d8257002e4e82046c029007a0d8c82d804500320f5c04693a1053a46ac1dd408d807a0d8c1eb80290ed62fa48d04045805200f41b1905b07ae185402283d1214a0a5c8df939a808b0eac01e83630afa1ba430a8029020602342084019805200f400c8045014217b468940a1807a0d8c1eb8029075605bc32c86bb0dd21a242cd93c0811b2094305878c808b00a401e93a100322fa4689403d875a0e7c1d58029075202342be8615008a00f41c086e90cb20e3c20880a1029a42c201ec3a9011a011430a8029071e04c4222810104f600f41c48367014104c62fa8e03090a267a080c08d00520ea4022838f0c2a15f403785d3090a015c2d380a102060d9c1038dfe808b437c4148201104d00f601486bb148e0a64887868b099e134401e4029875a0e7c0808029008a012671693e3258e303a022c029008a4914080404582e204041b183d70052012413d83ab12fa4e840988ef3013601141848307068224d42b086fd080e032424a8504826352341648aae80930eac00c8171075204040148049291a070c63d404986c60f5c01483a90092099409882710ed60bc49208a4e82630d8c1eb93a111ce04c40c1816e84cb17dc51841c3803200a408083d71fa20ea411e948d147a2f8c6b3417182020f5c0148283075636247e885d311f904b635788cb09b504962338674820300a400c8c39291a312a053cbc702e10296350869b0d8646c2031ccbd086e4312018cfc905b500a61cf83ad075600c413d83e100c60d8c9d08b4d00524f4c0f980a5294e005c08085a3087e174c2d38aa70c3a24d42028eae814b0b145e083d080530e7c03183ab00620f841b1827b27422d3401480a50c2a15f419585a70dd210fc4738662814b00a41d680191a25028e7ad8e0281430f340e1406380320eb46258029806209ec01483632742049419c4029873e0ea405086150afa00a41c086e9208e4fe43809233040217ba014c0a100620f8413d839f07560e241b380290bea0f345d387bb1142018a014c019006209ec89883ad073e02841d583a900de16a44ff8c23185e311c0148a9480c709ec1f083890dce4fec35e8fc90586024404b82b7126a219c5bf924c80630e7c1d583ad00620f5c1b180630c2a15f48fc86e91a5a028c8e481030c06169c21f85d3014e128ca428fe904c9028e1d4803106c60e7c03191f9075615f43748d2d047a0eb400c80a50c2a0f5c84e8661294e028c0878387169a04b430185a7064a16a42e984a9094a2f8c15b833108361eb43ec8d630b162f4a051c3630afa1ba4330862f2742029c140838c80c700c41b183d7073e0eac03180a302de4b2c1dd8361104a182c39043618a220eea0b7d48517a9028e00c83ad00c60e1c898810f02dd018e018836307ae0e7c9d082710506018c554900900920bc40d0876b104a437c30585110976485495f880d06c1018e01893a105660a04141827106c60f5c1cf83ab075a00641d481170c5e20fc3b584710dc6018c24d80a303260f44086880d0dfa400c2cc84b2814711c4052823d064a028c5f18d5f19a6343c22a8cec80c71b8c41290df0c161a5403185a70b4216fc4bb42f195520eec8048049034100c6018839f075204ac05040498b024082018c3ad003201240188c4a838718542be806f208e1c042d382010a7d028e1788a0e80930eb400c8365073e02941d483ab064a30e430a857d00de174c6258049070e521431381c3208e0a9c5a982b680930eb41d583a9073e006461c806f0ba6111411e804904e20a0415980a3071b040c55840498afa185447383890dca0d9c6d283cd09a2169c01184a309520122103c207021a16648234365873e00641d690df0752209c100882918710cae1c083e104f60e7c1d593351b3a3fa4a5386e30caa01148768aa7142a210c5e784070e7e18642f792330df90a9e153832b27a90d863bd8790864b273c513805b136d0bc658f8aa518c63614638412d847a04b2053d3a10e961daa052cfb3119e1c5405280a7056e02e400982a684533f6482086fe836b07ec38041a58be23b92096c12d163d05be6698d0f0b1e33b2096caa518c62a444b64015802a004c36186c1059e0d92091c69d0d3e197c26940a1875a023600c8c3880eb0804030c2030e01006600c83a9073e002c03086bb0fce19641f0827b00ea086c6f482ab0612026c4338087a5de008a03ac01907520e7c0058061293609ec6f493610a520a6421e803d807a0aac35e403d8d761f9c32c8075070200f444640758d76291c433808d29460c92030c0a10756018400c83a9073e002c1f08fd104f625f404e8ecf084651cc1a082c700ea04b400b821b098e10ec96740758bf608a40434061875200641cf800b01420eac13d948d00c2026ca39812280c30ea400c839f00160f840508fd1075609ec03a82b50dd608f4a468061070228548ac812280c30f849d08389034a)) (q (ReplayFast.packedGroup 6 0xd6c2d48af913ba16f41ac800900e200dc0184029875e0a842d081c3069a005c01486f3102e1e5c0ec4029854216840c186b503860d346cd87970dda0a3440e881f0e361fbc042817100523122150c3af0af5060e0e185a1069a005c15083af0de6205c3cb818303b30f840a08a8726ce27c20c1c1c3044e16840ec83af05420d3402287970dda207c3f78183051b0f741fa814108560a3410585188543070c00b804503b20ebc2ab41c3808a17b433c85af03862aec9a883af1481070e2f686b50b5e01141d782a10de6205c82c86f3103e1fbc40e871b26a2070c56f45af8bda011435a85ae8bdb16841a680450bda0ebc3018a2126a22aea301c2e523c6309c0a08a43022a2b720ecc1d90b4117b62d08045069a005c0ec8bbd005605045b441d9874207622dfc6190df916861d7857b0b4217b42df8fd323d2098c4e045ed844e16fe7e9826314b64d444e145a18af601147e9826314be4d444e3457b802e01142bd85a08b5f005c5de802b16d21aec38445a18b42168e376881d103e1c6c3f785a313ae29b45b192472075168e2d185af13c62744a38877907ea47d22d7d03b042217fca098e4d16dd168e53c8a69248e1de22abc4710aae168c5c98e4b13ad168e1138519042227622d0cbad22522da22bdc0170aef0c7c02e455794de089c536404b972e29cc5d1804b13b9152651f8adb26a22eda29fc5b700110c4618890448a53401452c45198af6504a28bcdbb0b7611b2259c4b316c913ae13180831c9d116e59392dc808b50341d784eb008a005c22d4511a45e11fc5d289df0b6a474a022c15d008913ae0e884eb002e1444300847e8a232f0c5d48a79173a012c4f1445b88b600aa286ca4b15ce477c5e1450992ba2d92282c34d07ba375c2ab8300806300c415b4045808a437c76c83fd07fe1aa2022c3af0c16074427e92d1008913f62f880a889d7209435b835b09d513d635b86fb105e20b44bf44eba1be2cc441744db803e32a205ec65f149102c605e80b085f316b417c44cd83525162143c1a91cbd07660ec8fc906b60a1c46f44bb89fa3dc225bcddd10f511160739171088a004498b44b396c6089c5cb8455245511c62388b9c8937126c68c44b18b624792044c0890e0112ae57c8af3044e2bd2254c9590659126e5738dc919f1125e164824128122a5c296893688db2e8c23689dc892b0fa43518a9688e32ef41138ba8887f11545b243d188a200221d6d40524810e062d8844f01a50746409801482e70f6c27b40d98b8613aa00ac3811b520eb40b9801508ca07441c0913108ba1dcc99a80d8875b05cc1c083e5002a07443ed81930fb90e0633b849702e644c41dd8c3503a205cc00a91310701036606c8c3484d3329c6fc80c881b326c41b240158cee05cc06c83ad002a125c0e883d1186a05cc06c81d1092e00541d683d1246a0f94134916f270d0f461f2840309ee4e142b040d9802a125c0b9801703a20eec61a8b6d01b217d423843ad82e6145c1d68015092e10fc0b943ad802a05cca5c8f85270d00560b98015092e514c32987950dd6074424d83ad092a286c2e983d109470f9492d4495874a074200ac173092e514c32987950dd607441d6849500290eb60e89453093615c4375836921da00ec1d28a1b0ba60eb224dc653194e108c35791110d361bf420184f50bbe3f7c9db449782e617e40e89131092e4b5c48d88250a5a184c61a449783a2143c0b9429b8536524224acc950ca618542be928706d61d0c3ca915e88f716447288e5f1359118e09990771a9d05ce0b99131002e017422dd07508fd05ce0b99131002e07442e38fb108f6118ca1c845a88f7052c2e386730cee1b947f784ab0dc21b64155926488e3185444144639236182c83d8cae82e7005c89881d10296116c2d481730ce5116e22d861500ba3dac98691e288b737ac5d88dfd19d1111e34d85df0e090e06232845d0ee60e02222c2310bf20f7c5dd4137a5de04da21dc3a103a10cce11885f91e0a24a2106c5f1041909d6232845d0f7d07468988445186a0ccc21d913104ea40041a68dd703a2148a222c43b066644c413a85f5200110fe1dd8c348877005c21d913106660eec13a86ef102e1e5c5b683af1c810bfe2fc860b22720bfc2a4443ba2620ccc64f8274886f0b0c18041e9967a382453240db8622036c0f4903c88471abc9c0441987ea4442208c3f508563ffc4f48732866744c4199801700ba0f8e23f83af20e90f8602e8abf23be28921d6c3ad00110f5e1fa83d50ca614e421543d18ae235f46488c30875b34e49398d7687570414374433d87b20b2419e439f899246e416380230b0a3b7c08486e8872b1bdc1844391a7fe0104a39438f840603221c6c5a90bee2aca122d2d507190056a298653246a403406386c3002a0b3c42240f5848a03d21c6d1fd00110e260bb85a6870f25cc9274381a50e195465140c7a702455c16780c70f950d9e1ca84b100110d96420888c8187030c205856086c71aec9c043618c7215941a0c4090e010cbe239924b0d3d0cae29385250e050b2e16580c8864f3bac91c43258d861b0406440a3a70e185405142f18b763b2214eccf10a86331214bd47123ea1de2141ce19049639c2140d1cb087109ee1fe936284af523412b42718b6a27da132c92f090a15f430a870127823adc2d383ff1dc5095e2be861527f2) (ReplayFast.packedGroup 6 0x91c00580450d5e013c8888e930df2081c20642a1866236d40a040b18d5e44449f18e93080a04b2022c24701b2002c35785d9008a0364123800b01621bac00482a104320b5e3798817242e2cd2058c6af0a9e370c37180b122210116123804485434014019845317410a461668834851b485c00442658d5e1762123c017048e0a341f18291054203641328a8b184a372461842a181b217dc800428d848e0174146829187ea0222146c0d916ce09961ee9028848f03641238265051a4014375829105330ebc9ca4291828a29748f28b34851b0994802847f14aa046c5854265848e017406c8265051a051417e428d848e017413280d9028a29c45d08e4b075e276a132c0d900661124377881f16ce2d943f78b690992404443b85ad0e4a3df437180130fed091e12383d51fa20362123c0d9048e40141c68b0d00d208948f1424781b201740348b668483173c5b381eb84c62c320ecc4c928b6090437180b0836f1ab499241a5803e068206ccf95001b005c01481d1001a2e6455e847f0236330a014c01701b200a400681d1031b389c02e40d9805200340e8805d08fe48bc06c8d0a805306dc0ec81d1005200340c681a503d611fc24d811b0c9e21fc19883371852050459c41eb976e501c7488519178506de0ec81d1001a06dc56d8ac90b5a1bc440b80ad03d6140c2e38d8283b3074400681d9036d08ee1b4811083b3170c0ec81570dde205c3cb8baf1c12339a0ecc15715a506960ec898d034a33ba0eccbb71d221bcc40f88210fde1ed408041b783a20034288418d802e00a40e8800d16fa2a7c4c68c6882e3013c1f3408192620c9437e86ff0c1e2e0a006c01701020634006805d157e33146e48cd4801b0634040800d005205c41b48403128644440db81d916ea2e4c5cb8af3173a16b41098aaa82e306340408a8702e22e4c5cb84b31de90636040800d25ae06320ecd00508fe046c59541b78a5229b20c6ca8716c605c623f811b182d04464a18fbf0281020600b808081d3150c43f408181020034802811108060da423f80e9128605c2074c0e908fd0206088800d005200cc22a8b7700ba29bc20191111752063404092d717450636198833702822bd20b8c3a520e90446088803308aa0034123847e822310fc01940e9874a50c2040c2130a862042029cb77200a2c5a006c00d01d205c400b805300524014005808108fe04440c68dc91bce0cc45958141182d06365608a8714b2050419891a5092a1c62088cabb02363302040c0291532316c6e48c5680a700a40058b75172e2e7453682130dde2d8c41087b508361f04198814115e501462ff83e9127d003601480e902e2005c00580331faa115c22a844b001a1bbc40e88150e361e841c98051200a097c029811103b21bbc41087b5103e1fbc40e871b102e1e5c3ae93f71bce084c88f902d0e261c4438683ed07d61e4c3ad818d036e02043ba84e320ca51c428f862c83b3296c54484a91599044680286ef102e1e5c6138cf3158e254c59b93f702821c3419891a510fe1c642a283ed2895014e6338c6f17f612a458b405180521bbc41087b500162ddc2598ba314de084c20d8331028211c43e084aa801b00a4074803308a200247ea844b08aa115c0058bdb03b211fc00693c317cd003612f86ef102e2074410875d0ffe1ed45f28a7d0222447c8168051286e19fc029851d0f8600320ecc01716b5070e40f85b712a1069610982ef2265060e5fd8c07162d05c6014801a81d303a40c180170052002c3778033102e1e5c0e18009034a401423f81d9182e2adc65f817123be34b43038089106628747408f3283b3046c5438ab91f0629620d2c017034a2e520e1c0170b0e114c5c98cbf200a34b423a8b2b106622840a04183802e00a400586ef0066208422a845100121ed40b881c308fe060c0ec82c907b20504198841307d2090454b8b252466363c1e541d98016309454485f10c0e13342e68e81284e0c9437e418397f631941358d2d0c0e11d474081828387005c5b28ba10a1234b423a834f03070c9445a41718052002c0b8900508fe2cd458594310be2181c23a85cd1d02191c19286a9080a1c0a0b8c81d0e3605c45bb417f9e6a2bda0b8cba915ea2e848f58b73251103a601480458072002a01bc451006500c62db829080530ebc014804503a22fdc00b80e90a9200dc1fa83d50de2207438d91e10f3e14342d18171006214620b8cabd26a2288a074c01701d20fd4888805d245e11fa074c017006f2dac37688170f2e0de400b922e80634484196402987420ebc0188037005216a40228dc1001205c41a683dd04f60fd472686ff085627a438f823b01d22a9c34384b482e30d3413d8265090a0a6493b82d7060605fc94f4037875e011401480311b8200242d4803707ea393437f86bb095e040c4078738806f00a401880450b52370400480371bc20a6478d403180620e842824071a00a2c2a025c5ad16c900c61d78045005200c400b804b0b7601c40b89005138105c62dd817107ea40144e686ff0a861a8c4054171a00a26ea038c017009616ec4f189a513ae26e42a1808300ba2c4c4e883f51c9a05ac9de8935068e0fd41ea842b082203bc6a2404b80e2012a018c3af074200c4014804500e31bac8029394806300a42d48017006216ec2db89b9134a275c0048083006e351a018c045002e))) (q (q (ReplayFast.packedGroup 6 0x2c01a854d002e03f401a80670ac6081a07ec6f3102e005c1204067804e002c8968035808a0a0c04e8067006a009c005818b01fa157400485b10b7a09144f940fd802e1c3c97884c301fa088c11540fd813a0f942fd917501fa0772141c067002e062c14189bf200a116a141c03504e304fc022425d8bf602646e8418b806a01142fd81e080cf005c01386eb076e0114033818a84571cac45082c3241d062e01386eb002e0edc0c58035004e45a400540df8992037a0c5c22b0012005c0c5422b806a011411587b6806b005c01a421b898e008a01ac0270dd60edc01a80270016523410d42458fc60abca39421b808a0274013800b1faa0964a39809d07ca309475c8c30806b00d4013800b291a081e103900505f9081e59a85ad168100d6022803500cf019c15982b51d9d019e04e82d902a606a40338282806b00d40048027001652340c5c6f3102e485c16b9005174100d60a9804503521224039803505b202743ea8067830205f48ba403580e612240a98045006a49147e980270de6207438d800b00ce00cc22490110a6a2bc45af8fcb16dd019e013800b09921374802826704be00cc23f889b1616227422681130e1a1c2c3e48723097a019c69a406987b61be201ac0730de6205c49285cf0912054c022820707b6009c379881d0e36002c122803515ee2eb45bc8ba123d64a2475c83e90d46026410d8246806b009c00580450066112401a84dd0352401412f847f166a22b4455810f089a044c19a870b0e221c4c38687230eb61e043e4806703160af425e8d2b1a5e34d40c986970d3201a2122cbb3200a2d22103c6f30482205a013c017004d078e2fa881b03c505e62618527285d05361ef83f525964afc7268aad0dfd03f607e932e825b3c3437e40db892e1f8a051c0c90aa246ea034c21b0d3a0b340114065824e4ab2025c7f10b6a16ec5d14027804e3f74022402780d2009c0258045075e16a403280a30dd636eca3240a3808a0ebc2d480650146022e178808a814701141a683af0b520194377881d0e36326c33283f5277a1bfc79286a303d2286436784550539022e1388c268097012c0228027200a16a403286eb0531012e02280270b5201940258b970b5a2e4a032c065069a022a025c0270b520114025834d075e022c28b87f0811708c447089910182148c493404b804e1bbc40e871b00d201142d4806508e2012c1fa86ff075e1a8ca38820680cb08c447090250182183c30883471322148c2228332804f011406d834d075e01a4379881d0e36009c032808b01460fd429181791e4a08840f48cce814701140518c1713e2046460c8f2704b20532045c34d04620ebc4c8852307fa0ffc610813f0c160bfc0ae8b1309fa1dba032c0690de6205c40e871b004e036c82c812d069a207c3f7804500ca0fd429183af02f2082c045829719c907a61928a96811733cc923862a80cb1bcc40b881d0e3620543d09059025a521c40f87ef081e01140d4808b0726019412e414d87be10dc25b4065984e23dc032408b8cca022a096c34d008a0f7c2fc8231075e264429183fd07fe04b42fc8c2d027e182c17f815d162648743b740db80d21bcc40b8027290e207c3f7804501b62ccc0a69487165e0b74584414da5a22c2206dc069004e1bcc40b9059290e207c3f7881d0e36103c02281a9167a2c0c45288a901b6019459b40dba0b2521c9688b0a804f01a4379881f0fde207438d8817008a07a41a68245004e036c0a6805c81b7011403486f3102e207438d81e9048a009c238840f103e1fbc16c8b630f9a41643bc9125065a51c4a0988c90a3e036a122c34d0bf208c41d789910a460ff41ff8245173a04fc412860b22720bfc76086bb01521dba122d059175204fc12241e980d21bcc40f87ef103a1c6c40b804503d211c4013829116c60b761fa83bb029a0cc48d286a30dfd05361fa8f250a460884192814c85234164196941316ca0cc478041e983d24b445b141e98de6205c82c92d116c901963bc9413065a51c4582851f00ca0c420bcc3df032e17d40bc936f03d2502454286e7270a0b748a94249903e1fbc40e871b102e1f348928b04848f0a443df41e9832e17d40f4420788da2e5a0f4d36d06e24a42096d0830492076a051c0a3186901a6022835b00d215640968fd7105d04b61ad885e80d31bac022806906b6238c1d780091436174c33284690b0e3eaa034c04506b626442fc84f51049012e0258b68808b005c06c824700160114034812d05de1bbc8338259013607a4103847f0236401459a4207903a1c6c10341e981b2091c005812d00d2419c12c809b0dde205c3cb9005008a07a2177c6ef200a419c40b881d04b21fd438d809b14ca29748a28158825b04b4034824700160364a46847f02363092096c24700160364a468a8a80d3091c02280d9001601a4096948d17661bbc41087b51faa096404d8b7915ee47ac3e083e90426437c5d642cb86e209ba103c4c502b3132480888770a6a039c36786a31c76528c34f8619059504b60348247008a1bbc40e871b01b2002c5358a7114f207645298fcb02b200ca034c247001603645348b670dde207c3f78069006611245b48b5f2022084c5b285351635026e1ec82c928e6026c04a80bd0eaa20d44868f33064a130c34f404581b2091c0058045040e0b2404490d7080e1014261812c840f) (ReplayFast.packedGroup 6 0x11a12ac8750473191431e8643118506d640986770ce61b8c0da86450c7a09520dac1b50852005c36c80ed076e0d2411c86b70e5508e6498823884ab12842cf41b5836a0ea42128feb0dbe095437c41b58db61adc35c872b166208e430881b4859f289c9d889b684ab190431b804684a70b3c9c0424d849a35ca08ec25328ee3cec2f9825517ae4d7c23a88cb023909562f9925d05d6130430d851e84a73cec1e084c91ae6095412985f30aae4f243744557a4ba0baa1e0c5f30df20f0485145558f7a01722a7cf091af1085e10b93710c61109e35d827b084e4f02298cfe1099512ce13f833c82eb05d40e842f397660174021c5310966074413f80430c0e14c41c284b303a2153c17984d10aaa35ec1f345558a62010c2a785f10ca6327c88a454f8a62010c329913d1b1e4a1a021c5310966074412c8b9d120a2dbc2a48aff0a9e431415c824d008616147a7855480872bfc259853103a209645ce8043007e057c2aac6ed14f2205c04192cc8a9f14c425981d1050a13442988b6f0ca61d5494345498ca6516c13b828b2802134401145318dde2f0c2988bbd0a9200245d488170fea47cc5ce85f71dc915265d485b10de6205c82c8bb30d7e2e72298cbc300ba2ea41138b9d291a2eca259d48d00b90c2e10991350de60fa4185881e8317278c259818b06b6006c294c9e50887506c02e418b83160172213c3630886109a28fc86f12c91476334867e8a2f025c182443b84b2495a19ac43b0a3a0cd428b83b50875145e563840f002e2e8c515823d0266045470b4335866a2cdc1f2925b19c910ee00b8ba319ea0cd459b8cf1184e145c6778db506790cd619a8c67074210ea28ec3b118cd10ee19a8c6708760ec467a443b866a319c00b8ba3004e419c677825908750cd6613851d19ea005c5d1851f19e60cdc2948335200a33ba294c6a323490cd619a8cf5081e002c9c082b919ca0ccc0e882590e39147e19a840f0a3a006c67a451d8a3a33cca0d8cf08a3b0cdc6728017076a2e8c515849323f22b1a19ac3a719ea309c1b48cf10806005c8888ba319e6401419b8cef0ca61ba46728335234914665c78bd88a2f33c46138ce5206a495c59b825902820d3c1ec925b0112101c45083250b7d14460a985a90dea286a286c5f70bf20032284c5050e550d061a090468a0b181c4c494a88a070f1c98944fd8d2e3f62063c4e1018d13d629980c889e3005c099402989ba00a2275ca2b042626aa271c44b0e7d1336a089066899709fc0e843cba91a48f430a83ca83c70f941848301012e078a246c41323261b4a0b8c1710c2a40da1c1c04f04fe19dc24691311fc23f441c18f1c852f0a5c8cd4499a3ee3a521c1c27f0cee44c41c183311fa212347f0801709320ed4645805d1a3a33fc6f78aec898f34046468bcd15de37bc68f4499a2620e94005448d87ba0d341c1448ba4a216121f7c48d1b550e0e37c8501061106060c0823c805f154412e802e8647045410891068563005c023c04706460022023c647064617e46a583ef001a0ac424580470705122e6a586470bf20fbc00682b109310fbe82583ee85630ac437043ef86460fbc33b8673102642dc73443efa33e191c2fc8d4b0c9a1b841a89455064611a405383ef0a6221bca1481331e123aa21f7c48b0cee2e4465b8c97156a2ca405384ea8647191c2fc864d215a0fbc1918e33036a08e2191d429215a0fbc191902b0a620322262c7c115f5043637186e5021912f62f994c2896f2dec5de833715f112d6853800889674dfc02e44a984121cfa1c8c3db1fa2100c3ed84f70006064c2548391059a0b141dd44ab84624632254c46728a636521c8c84123b21efa19ec6530f7a0b24a29833d23720e4205cc3f507aa125437f8e4d09361d6405c832908560c148788fe6893712542b044978bf209b224ac7bd0111124e1078dec891b3ac47554471851609dc011446d8926373a1b9c75507a5093e1278372859f46cc36d4297964208443a88c8083ff009c005406983fe17e4034829683ff0c7c1dd81fe852f093416791b3276607fa06dc3f501b602220a4c65321b24ba43ee913108ba171c2308149014a016414b445783b2194c1648dc7017a1d548ac942b1f9a1ba21c9c75708be0e4a225c0b9016e1032223c4f10df1111637f90cf0df90c3e36b830e887f49047b844378172434a208c36d2041005673d801487c74f744e7428f803a004414743e185de169a1e5c9930df906ae0d58eff035638e4741439f8b5a14621c9c6531b8e0e7a1c6c157040e23aa17dc55f08c239ec7ee929321b2120c17d4361a1b244c464a845d19310d666f1933f18a10cd635184470667194c6e143118ce219cc02388b886070f643ed42ff95da046c67f42fd967e046c53342f1a0b21fac94542ef8b2a431a0adc65f0326056c137809728e50b76186878e85af16cc7a340df891a037a169c36912850af61b4829907b24afc2018560853b002414dceb320d50a661b4840312850a5e7f68fe520550a4630c80c88507132480888770fee004c7be424580860a3a120c4c305a508ae1b4829a83c70b1c0f1420792620d820eec65b09961f5a0c5cca7222244b420588ca82df1ac40b7412188a6114462b40fd8d5e473488886fd0412232a033c011032a048491c4035808a3f8401a80670ace1554013800b01fa3ccc88840fd804e)) (q (ReplayFast.packedGroup 6 0x2be45d6948d00b504be32981170ce5016e5cb81d11f66016a07fc6ef102e20743c1871b010f3f1c097928880d3021c5de80ff00ba108c034820d28a61124069833481ff021c5de8bb7006605f45d6800f00ba00d40fa8475258e1abc5cb861910de36e41e84087835208d45dc8af911a6235c377881d10421c6c3da8087176e0bac5bd800f06364a248f58fcb0f820f6c35283e90416079c06e8bad117e1d9c2fa819726de03fc0a99290810f00ac329800f248a07445d6800f0bea12440cb83db064e402c7758086846b1ad411a8bb704aa009c5bd8035172e2d7457c867911a6235c5de84b723d621fc8d283eb07da14dc2a286aa84ab0174151800f0d76390c20183690b3a3b3211ac05d04aa214c15c8af90d6a08d412c81d112122eb212ac6bb0e12109a11acbbd16f63f1c84b86ee841b1bac0e88e7b1231081e1ef8f25085607f436241f185d62efa0becbad0006003a0abd4050c5d03c62a4833c8183005c263400f801e03040ab8c3a81830cd4078801716d2030462081f113ee05260be92aa81e330f40a480f083e34a340074149801e022c0608149187503060608335006a3db460d41c58066115419a415782ae429c6204157801e055c00a8259038a0cd400b8b69194227da0e2c00f01820ebc0a4800a82af003c3ee80111bc6055c453808a818303041d38c408183005c5b4833523d20e944fb400f8182003c6209309002e361c5b441bb890e0cec8a8400f876a030419a8c0d13ee16cc00b800f16d105f63ce87df20f1030612c80c1226230f20abc0171d962da2078d37b188103060608c412612005c5b480c11882478c00b8c3b16d2055c0608c4101e205f44fb81bb151a046c19a41bba3c6043c1d18bff200a1bcc58788210f6a39641dc417d802e30ec0608c41181a055c5b485bd02fa2ffc80286f3161e205c41087970f6a3f5412c81bb1f360ee20ddd351151905f60608c4118760e84078415782ae3104060cc3b018230320abcc0d183600dc61d40f1981a00d401b8c1a81831bd419a84530b520ed44fb8017251e2da205bc3dd06aa362c359403b82ae03c400b803b0afa030405b815d87ce3f4205bc03b03e202dca5486070e023a643638157274e08042b288eb046a005c26f83b6818317c489b81570be2181c2be80b7278252a43638701274e08042b28e9911d61ccc0788017007603240608d5302e20c120abd0f9016e3a6430393c10b8a1c0407886090076080482383bd22fa34b46c785e481e305f405b94a90d8e181c9e087011d3200ec2f8881b1dd2142445f80f10dce179c9d39479126615941cd8f5b1b4103c60be80b71d32142445f8ee902ae00ec30390f901e2081c27988fe81e343e405b8ee90c0e4f0421f40c181da03c447540b78be2078405b815d11d624c428286a9071a34b415d80c105de08320bec1bb02ba03040be84f0837715f49d381c523550576a54815d0a1214b487c415d8be21be42f88017007605c205bc6070be206ea054c26b14d500ee12a803b046e225a01dc0a911d6095446a86070be2057405b8bcb05624f0401d85c4856323ac0ae856b015217c446a851482bb095476340a98c0e1c0487c80c107fa0f7c12a860707fe23c4475882f02fa15ac1d48bcb243e23ac30385f11e0602a40ae8f7084ab181c12a8ebf11d50956062860711aa17c411893e509f109467a48f43091e373a121c3250b9108e65da91df15b1062e08e8478809703cc02589db0be648a44e840f38096062c26e89d3037a279415889df01e6116c376823910421ed412180af08360fa486f82508487012c0c589d3037a279426e82b113be03cc22d82390056276437688170fb2090c19b945313720e4c1a44249862a00aa0dec04b0c66012c4e8924505d9012e02589df049206f44f142498096277c15885288097012c2bb89e28097012c4f2919f214e275c4ee85430d964f12025c1d10096209435191a50486274c96889d08097012c4eb89dd0a86074441e825503521bcc28d824304910d26224847a83df128c0f741bd856227941d88349037a17dc158826d13c90d2615889e50dea0bb42d489dd13b2274425f924513ad0bb611e89d304a2359a158c05d13b61bac158948d13ad06f60de89d50b96275c158c9e5006611544ec41bd93b6274c4eb92190fea202415889e3037a0172158c5411f960ac44dc42eb8742009a158c54100ba4ba44ef845124321fec3fa87d310121b54276833100fe1f8c4e8425583a209fc4eb89a503a23ecc02d89b884870cdc13f89b88473116c376881d0e3608e4351805d0666276a11ccfe113724a247ee89d281e7275c23090d900b900ee25d90f6800300ec87c8ead0001011e33b86710caa3262000c03b0be2011c0008039250a3dc4325403ba33e00e4689804703a209fc01c860b0efa00ec0058f6b186900ee000803b008e074464f8fb31d8e15bc1af80f2844728f467685b3195507b698c8672807715a402382b30ce619dc32a803b08d506d61b48386808f00042b188eb0bee4d647d18039048500060da86450db218ec00082230e4100060da86410c8a1b8402386f9050a00e417681ed06b6005c07686d91f7a18ec1f385c312720004426909f0bc20f4c1b986710dce10d42d341b584aa06d486f888b036a437c2ad83210db506d615886d8808f467c00b82390db2095411c81b50b86) (q (ReplayFast.packedGroup 6 0x9c01a804500e62fe48fc8c5880e707fc01a81c50dde20843da881f0fde20543d088170f2e01148338379006609641b08cbf127a097c133848923d216b40898217089a287c0a187070b8e01cc69c43618bea18545d387bb1142078a188c6af27c642748888e9302461a3c27141c5838a049c01a8045165a47e458441c5838a049c0228227161647e459a41c5806a049c0e28b2e824f4014093421b8d9e47d431441f58bf650bc28580990435049e1b086f305d6005c375805d024e2d9c5bc81f5172a00d40d78f35069107d600b82e51741049e00b836100ba0baca46812716ea0b945bb412786860d84379881d0e360c4400b805d291a20843da881f0fde049c17981f50bfe186c30c86290a6a21bc8e64127a3d63f2c3e083e90a86082c10a8b63117e012c1ed8491024e091a188c34306c21bcc40f87ef103a1c6c00b831105b21bac53880331faa112412c805d050600321b0c343002e0c442d68a6f002e0d0c2d68b6523f22e821a1c017200a016a188c1a9008a40147ea8259001a005c02d8de50dd60174a46805d16ce06bc1d083490c922de2141c35b0e4a0d24371815905050a964ff8119185d0a7e1fb83f884ef114c759939e8467447c43642059586318c1098cd682af005c0ab41f984fe367a0d2c04f1c9a185430f861d0e6e0d0c49a82332459053e41a81a5079d052e8428308819f002c68940c38d3a07e43504047803a4f8c6fc86b510de06ec36d80cf0ce219dc02386e5029e030c9a140cf84d24f8c6fc886f0dc203bc073937f1bc60e84608801d04ee35cc0a583691ed6410c30a80ce8297052c00e93e30d6a06ec6fc886f26fe3044370908d04f609a4073827701de0e841d3915b201a08147088ea51b65052e00e93e30d6a06ec6fc886f26fe3044370908d04f609a4073827701de0e8400b814b029e08149978db284f718545cd934684ef013c6cf86f904ee4cf4337831106d210e2102c0170bfa50ca067c017201a4d6c6d985fd0df21e9c1f340c38df639ca00ec01d0cee15b400b90a7003a030c1fd83a504f619c2061c205019e030c00e90a7002e0e8413dc65304b236a413d828980560d2213dc27b077608f409982891e121262144d07708fd09ee1448c4a819f030c372814b2685030e338801d8186033c00e846508ba1dcc3a1814f0b020e7473c829f1269007600e87dc818709ec853846108ba033c10283610176135406187dd25e619bc0e88d1284f7119422e8773090a1944152849c840b3f5c73740cf88ca11743b98403040a4bcc45c9339019e0d8482042058806429c23086530cde0744625419f8b52286c242819f04f620c410288491b7d081650d84850b520e841dd8dbf095d067e3738960825b067c41c812d0d8624d20a8c57d08fa185402c93f9086639343808103040a12042418b9b237e054426a869307550f866769129185d088611082de83fb07f427a43d181060c8a1e5c5b90a8e3b12020c46f00820c221e0c6a30d390c86190852e876f51349d543a3a0f651120b0c161134626f410989c682c305843e28a5686ff13ac501429d8f5e37620cfc0bb0d8204b2034c06906fe003a034c9fb04f2429c034829d13f101a686c84492262096413c86f50b5201a44d389f31b22067c025429d853a27c4a4689f4853b0024228829d13e501a613c89fb283601a41d183b7078227b404f89f48783103c4fa85f5194a32cc335857d132a1854095847307c10ede03483cb13e90e8e853827880d327ec03483a704f101a613c86bb076201a21cdd0c309a90d0600b83b684f327fc00b804b068227e480289bb04f23f844f8839b0de6205c82c89f2873716a404585f9156509e67ea825904f20032134d3e304d10dfe01d89f4868327fc00b804b13ea00ec13c81d104b20a260458d8684f327d4a4689fa833f194c0f6913106fe0a2413c85810afe456c41f81cc8187185423e9387214a030c9fc8f6b0682067c364907b1bed0e4e1a88682871b16e42d98334871310641dd43878b6234ca0c5c18b18a90dce1f2851684571984115435b823a1532152c65d05490056409801486930bcc5e643278712174a18cc8db08390bbe2d88dfa85db12243bf42bb87ca2192158c2b91f8d0a8e13f838303a1094e08794988333094c89840b7a64a1acc99a835507ba0e0c05b93cf019e0a8c37c92e903310a8e99a8383016e0d549e786b3264a149c41741998022149c1aa83dd271606643e38948816f4c943598527104602dc855938a84ab12c419a423587ea1252034c4451bd1016e0348bbd00b60c6402e420da2223efc07e4069801e01a45c4805b041a2edc11a8b9700ba016c0ec8bac846b1504228921927221fec3fa86a30fa6202402e86d505920cc434f87e3097201fc273420d80b64ba402e417d9fc2115a034c05b214e2efc0348bb702fa4fbc5cb417d80b61374265406980b6003c8538bbf0dde3f5440b82590fea01a45cb91f3066901a604d805c80b7016c5df806902fa016c1da8bbe82fb07c402d8bbf0dea16a4025805d066a08345db90d9089205f45de8b7b15f202b44048bad291e4a22106c45317a22eb400791f9236907c602d83b1177d05f602d8443177d01a68538b8880b70174034805b176e1bac0be8bbd03e200cc7ea84b70892096443f8bad01f200320bec06900b62edc02281af001d016e02e806914e6) (ReplayFast.packedGroup 6 0x1e40038027102e1d7403b81551166055c00b81d1113222a40add12b113a49144344157915a205c3e681571146449401d88b082af194c19991b9065205148d8415582ae005c0aa4157800e009c40b878300ee01ec174825902ae056c3c1807b00ee0ba412c8007004e1f343cb800d03a20f7c2fa88fb12820de40cb9125021e076c118897a82b7205c3c1807b00ee0ba412c8007004e1d7403c815b11f64914444912b12ad056e2648007103a1c6c40b807900fa194c33a81750666112423386a30d9e14d418980ad1ab223dc92183d6815b35ac0564157800e25ac329867502ea253c224892b0b62034a0aac007004e205c3c1807700f62364094881d0e36001c0e88175118a234419986a30d9e151c01d81f082475034093410d8742019a078cfe1193e23d4892800e80cf0eac03388ef06d203c444f800700ee01ec80289170216205c3c182e904b2074448e865328a608ac23388b882171bbc00340f180ce23bc14c891c80cf0eac003807900ee01ec033889f0e8a245c3a4875f0f0a0ba4477825903a2243c895924510e5019e003800b00ce245c08588ef08ae03c4489410b8f7a23ba033c007008a23bc7ac8912800f001c0ff810b108e005c460812302aa001c0ff810b108e005c46080770246045403c81b8800f043400380670277005c44c4067800e048c086807900ee042c0ab883a800f019c1da813b002e048c0d980070096215c88f875f203a1d141bb8861000a216a003c13b002e048c0338007041e056c02d88e504661d943b187f30f66499c19886f50dc216a489f41b38276048c03b807b12de1e243c387630f62447c4aa885682b7048c03c807702af083c08a81b302ab1d7c80e91de8277467c0334123800e005c436810d10d201dc03d874104b2098c4449131111d0436091875f203a005c086800711022344704894e8247005c086800700f201dc44088d12256253a086c10d000e07fc00b803b10da230402d911f04261d8c3d988dd132904360ff807900ee0434091890f2256046c3dc4123821a048c0ff807900fa447c109875f0ec640743d983771c12106c20a825906620fa438088f707b244dc18485d70baa201c77e41238076043403c807702461e743b1912b0669048e01d8e090669047e3ed85d71ed504360ff800710e600ec442887d016a20dc085c3b500cd038600b88cc815723d4078894080cf07fc49080ab1342001c44a807700f6038445d896f0f121d8c03340e1933a25e405589a100fa01dc07087610fa2241c0ec803b1296448c4c340e1800e2254033c07900ee019a055c979000e22540ff89210156261c88f8907023a252c3b087d100fa01dc4ce912f09d102ae01d897880cf258c89582f8800f019c01d800712f1019e0038979000e241c0038067000623b2033c00700ce22ec00389071eb225e2033c007120e4914003897905b20eec1ed81ff000e0e2c03c807d00f617d40cb8d591aaa133c34b9385059a0d0410f80672906069a003c1ff233e02ac003801712ce23444a780b5076a2142003d1f9000d02ae00391f9122502662799170800f055403c807b002e042c861815b000e1c0437e87ab1ff213f478c809908960eb44268ef723822f2403c807b0d5e148409d8f151e1e189448a88b1066e260a04cc40b01920e2c03c807b17921ccc07080e507320e5c4004007800e1bfc0ad8155021607045e490c3002e26549de83a701323924a028ff681330c940ab809309a5001e0ad8155021607045e490c3002e08240038615232e38fc7fb809317065012003c10b02aa056c37d81c11792430c0d48007015601e403d86150fca3c44878869d02463bdc33085fb0df2026427981cd03a63c540868e7d023e166478b41c1a18601e403b880504521a6434b86ff0412404c39f85df012638bc71e859b0d2220ac71a415b821605540ad82290d2e1bf437f94752025056e0e0807702b5042e0aa810b038201e403e8f2c838307240b1c1cb0df1042e03e807700f6396c449822902c61c0437f810b101a36920b1c07700fa01ec72d8893074e45f20adc07b1a81055625188f9248a0ed4251838702aa430c1fb4155870e01dc0ad8d3d094601f403d8e5b11260f1c44983e500fa01dc38086f903823914428807d00ee05540b18e290b3239aa0adc38702b6224c0e38fde82b7128c1c383f7018a14ac1ce82c91066056c5e443f789ae1f8c1648bc9031e22821c3c3e524b623e41c38091012e02741f2807900fa0fac8fc91971ab10fae8ac82c906e20f3c20382428757005c460439d971a13621c3c1cb1fbd07fe0ff83b112f10d8603e80771cd90be600b88e883ff0ec4894890683c700d40f1833500e6324c1c3800883c701cc00482f9006a07fc0938361073a0eac12c906703c50eae5958c07182d0e761b08073006a323c66385710a8e36021b0c03100e60022148c01716ed078e00b8b9283bb078c16180910c360a420e2c1ff008a3e540a1c2c907b60504a3981110662039404b83710e32090c1f492e080e700d40ff8045038a01cc19a803308aa3f5412c8361199501ce0e28073044e009c0ff8035062201147ea86ef04b2207438d814319d647e4616414387ca03a4a3883310d460c240a083010fce025c0488c2505860772039c035008a005c0398b6323f22e52039c1c503fe00d402280731faa09641b08be080e7))))) (q (q (q (ReplayFast.packedGroup 6 0xa65918fd504b200a4059c50d1dc900a620183690dde207c3f7881d0e36012c7ea825f04ce09645a080b3168a00cc2248b47045600a49b6819302aa522410a83a513890556a3886cf165a14d40fa4029800e2d04377881f0fde20743ff88170f2e22ac0258a5d0052084c9fb8dc929121164217867c81670ecc5a340ab9bca106c209800703ce22ac8d2887f063a144c06e873b01661ea43b683f3071602ac8f48b34829f12d461c84b50096302c0ad8b0d200a30ca09dc04b096a002409d815507ea0f540a7817d04e605e48c6417da2624b441dd414f828a053c8988d12829f0f541fa8273050a46344f4817d029e29dc168417d93d20fd43299229238e17f431b8237064a1c0a0bcc27521b2355a0adcc39002a031c61a415582aa30e2063c2730ca6031c86c4155827605166da8014818f029423080c6827704ec6878145075e28da0a2d1e919cd04ee1d08027024740d45a5404b896a005c5da8b8702aa051457b804b175e048c013404b802e2ed400b8249002e2e54377881f0fde207438d813b00b60ebc02585bb010904ee00b83af1742012c64f813a828b005c1d081570289055600b84b5176a2e1c5bc8155066e2bdc0ab8baf02b605de13881e282b7005c0bb805c82af09fc00a4155802e017400b84b5176a1bbc40b8783170e21fc8d286a316f2055c5d7815b15ee05545ca803502ef0a645b341558a8605520adc6a3104a049a0abc01525d24e0412c82b115ed055600b882500b505160138bae827727bc53841298a8e4a8a07dc007066e46047e587c1063602bc06e853b01f5026608c8dd4807f00fc04c410582ee41b408292fc821705dc08140e19b0e2daa06fcdd303a1036e381884f0c95030e10a83348157078c022862121110276292838e8023068c0d08011029d01de528806900ee47e451e407780ee283c04e8a4d002e08d405582cf03ee153a055c077141e051451e409d80ee283c00b804b0cca027413c83f501120f8c7848fac813b01a403b8a0f0cca005c025807d07c6495a03ec3f507be036c1648701152e02441e78203064901de03b8a3c80f71abc0cc407794a209e403b8a4d081e194c9438369068101e601d85a914360164218801d020501de00b804b00ee289c51984551c363c24152840f00060d0203bd48d14a1010e5cf8a7b01062c02003c0070086205c37740438086042a033c4c302f21a6a021c0c302aa010c033893b11ee07644a7806782aa010c41087b50eba030c03c807700f602ac033807d01be005c46888f922560b24440809d1cb9037e12c80c303b224b400b88bc80fb01e43ae8077127a005c463912b11ea3d6443c4067800e019c006893d1eb223d2033c07d12d6030c003806711f208ec01a407d818601f403b84c903b2005c45e81b3013a39b2055c04301be199406180ab1279037e7f08017018605f40dc40438086062c12c80df027601e403b80670f0601ec4b7825905c6005c19887970eba0a1407088c7127a44ac094837d04a621e2070c273050a01e406186530eba01dc070897511ca13242c2912b0fee3d3c44840e1a6fe030a06fc0c30f06019c03b807b115225bc171895f06624dfa021c78300ee01ec0ab80e102ae1e0c0618067000e01dc03d813b024e1da44b782e70662005c46388d1008604742b190ad01bd04ee451813b00f21d7403b815a831744c406141578f06030c033807700f622cc4a0896f12d60d6c4c741558f9a1e0c061800700ce01f403b807b09ba05540c5815703a222cc4b782e7131e13a419885352399055e3cb878304b2055c00b83771131062e26e81c104b2062a0e0c00703a200344b58f5911f5062e26e8797002e0ddc06188d911a2152445e41558f9a001c0e3818b02aa078a070c8a90ed203820c5c7cd038e030c00380e1200a23dc14c88a882ab00ec4a740c382aa030c4a3810b102e1f340e3895a8187001c033840f0016062c06189808317001c0aa801700ba401445b818b111e37244ad418b800e05540338fd504b23794488847e82ab24044c5810b102e1e0c033807700f605544b788b707b2070437c41559332001c033840f021b002c078c001008d030e01d92d711f1019e0858067102e03c4061810d002e1d740c58154838f01f403b916483671d7403c80770365062e175800682ab01e403b88d911f6255c89588890bea48a2086c00705d625aa061c017021a205c3cb875d000e055415187970316030c08e88d102c700141bb40c38ca6058c914807900ee01ec0fb81c71d5a072406185dd1c6107260e3869722b9071e0b181f706c1062e003818b038e072412681d0839348a40c581c700fa01dc73684ff0a02376c1a58d92838f01f403d8f8883173ab40c5416380020e220aac00700f201dc472837704b207444af912b248a2242086c10d102d04a644e878300ee01ec09440b7800202da086c797002e001c03e807b120622f41bb82590cee47b49af913103a23a8c2778f8881e3205c3e68067000e04340138155002e058c80081c1046a03c40dcc1b9117907063e6807d00ee25c401d85f30381058e1ee898b11f60fd406d82c90112058ca0441c19302448c4a341b98eba01e403b8871225623da0d9d12b10e1055e03b807b05d105560038027102e1e0c03b807b02aa262c45b801705d209640e8895b00f21d7403b805d120244ac922888e82ab) (ReplayFast.packedGroup 6 0x31a400b8b07072607cc5bb8c4f08d204841da813304d63aa2029c00100a6467c6384053802e014c63441b99d5a07b441f41b3a83631b20d8c1b1074e04ac63241b198d2005c50181b1066a2ddc2e58c4f1536477c3cd87f90cce18cc09041b1802e18841da8a03066a2a6c5bb81531d42084487d406ba8364f8c7c2806b01b9068e85386b506b206ec2c0851f0c3e3cfc9de419fa7c603243f693de80d70004023857d132a04ac9fc91d50d720804393840d21a206741b280c9050a21bc03586730cae32d4a0c419987aa0fd441a4125824a07420c5cdb5001906266da81d082fb16dc19a415b87e61ea40ad4071985201c45b2417982f230bc8fc8cec82f30f840bc833518e22b3c1098cff02fa005c1f08c7117561e6412c8263226233ea0bec3e9132a33b20bcc03b19d900461ea8e4d095e0fd489483bb0e6e187c0d090550021059689489ea800f001c828404d800e01320b1c0070e15056e003873a829f059474a414387621bd42e08142829b0534108820f18e5053650282131469050e1da8128827f15cc97a90e8825300a4a0d80dc817f467c00b83b514762ecc68383b118f202d467540298052005c5d9801b19d6114c05f81118b664a3a05fc3b5147502ce229829a805302cc05f8111066a00a41da8a288053006c0888029071a0bdc09485cf19d20cc412c8141184904463328017003612241da826d0bf217dc5628133197e11a414384511d5102fe05981110036114c0148017076a02fc398813f146a0a1c0f989ac827f006c2298e1a822302cc1da801b081e005c0de85b3022209dc5384111803616cc01480171fc22e5417881f300b500a600b802902222bdc19b801b08a64abc3334111803600a42298111027e1fec3ef83b505ae271209fc01b08a6199a088c01b08a619b2014c017174200a459a40b38166006c00b83b118ca2de458c845315f902ce05983b118f102ce05983b10036319422983b5140a16cc69b8a9d1fc2316425f81f318e502ce00d801717421cc48cf805a80530cdca4381890f5a480200dc029003602cc68a80090b960ec46838017176631e467586f50ba202d451d40b3863e00a400d80b2821f09a46fc835d1ae9037600b80dd00b903a60418e1e81bb341463b8ce9016a28e2017c6b9068a1b6a00dc009005e395c00d402f803630dc1fa90df005d03661ea83f5095500be61b83d50742009c686802f03a2096400b8bb31a0e3be4675402f802e2ecc7ee8fd115ae341c6e48cea8037006c0178c3701b230cc03d8c3481b330640198455184900be00d8017005e002461b8b67186640149f88b0c811b339c4c68ad280e72cd40938ce68097340c1a18b40805f006c61b804b0bf600248e3855f082e49ec1328ed0803701cc00d802f27de0022017c0730036005c004808d1766343401a8299005d023613280e9001501ce00d801700e6002404482650016100c37f87010d6e100443790a080e7006c0398009062a3442039d2450097002418a808c803701cc004801b03a2012c20180dd0dfd012e005831f0036074412c80170095006e06c801b16923434138812681b3005c04481af1a1606bc00b8bb1035e10b2044cbb3169240146864073801201cc04480d901d234346838cd1044e33aa074c3d909ee0b041b484030dfe1c0435b931f0a3103660f1800b0d1e3432044c07325ae002c3478d0d18f237940e2407381120a64039801c8113074412c801700161a3c025d067176500a601480890546012a039d2d70015012e01480890222012c004807301d203647ea82590a1a15749fa40d981d204fc06c40e998ea30cc68590671bca096404d8143001901ce02580731a0630cc0878ccd1a160a84074410f9866342c6da809a80e70024088804b00e605340a7829917fa3f546f2847f04b2043c61282271b9230641dc8a8a829f30d4039802f029e16b42dd83a51451053e66782e519d100be1ec84f705820b141818369002e00bc23f83a520ed053600782991a09044608882a302770bac6194111a5a2012c25a81110d960fd403e83dd0e6e158409d8e4d07ea1bfc299922d13d206947ab83a107ea009c0cf8ad326a228da09dc3dd0e6e39341a9893482230fd43658e4d0dfe04441a68206822339341fa86ff0a6617fc09d802700fa3c1c3ac8a770a463d4c1058d0320e2339a044c029096a022408841458fd62024316820b0da60cc4916413b86d20532044cd13187201f61fa807d0111044625a8029009602cc63d813b04b230e49748d0f0592050419881450ffa1fd43da880902221b4437283c0828b026c66991f319d904ee1bb92e9202e343a059c4b51a2500be9658193005d00a602584b5027600a46558c7b0166053c6898b4b028a4e020a7cc7b029e344c32990c521b2471c27041558f2e058a0a7cb4b028b0ae46898005020f1ca47e340b3896a2d2c02590351a1d00a609d814f009600a4802800901661a8c0a28c75066e469206ec36908064d0c06e81731cc20f4a06ec80d06521ba4893810710d502ce01680ab88061bfa016d005028a31d45f58007066e40144b490670e3211fc37791a510fe096c18e83ed021e205c41085130f061ed43e0820b01ba1cec39a87810e5e0afc4b7807f036200b456980e907b6442c681402980962c8c0148145168500a6025813b16322c8c0a78fd504b202ac01480b303c5)) (q (ReplayFast.packedGroup 6 0x1bbc40b87f5024e47cc584417d9622311419b8c0082d7013c04586ef103a1c6c40b8797002e0cd46128c2d16ca305c1bb832d04b20cc40e8807102cb0f9418081dd061105762d8817c82a3485c19a814f8a8e086a045c3a50115043e1f292e31095022e3778817009e005c08783bb16da1f640458c2b20f227ea087c6ef103a1c6c027810f0b522844244801d17ee15b464d8163128a006a087c017009e0b640d486eb02a2329c0ae86b51d1e09a49f18df9021e024415d85d300120acc26d82ed1c3239c409a80ef029e092a0aec0190219054600b86ef102e1f640a8800319d22ec483c8a3882a3005c62486ef102e00ac615809913f5013e02781f3009e00640a886ef02ba05fc01d801702d5057600c803b02ba05440b286ee82ff00ec99180190dde47a4586803b0bf23cd40f08a0482a3013c0a8803b264630da0aed2d7002e00ec5b3815d0312013c49890df0c162094204856510c6488429690f123e105ae0bf8b7882bb005c01d818282a3054401c800a82a3143c027c16b02a2005c00c804f25ae05720c1c16716ce07ac619416b82a217dc00c86eb03c20d020b2c0351e6a2cd20a8c00d04b2005c00c804f00761bac0c58151001605940008145828a0d220b2c045002e2eba0a8d2d7002e05aa027c04f1fa2005c0a88165053205ae01d800d04b2059e8338b6682cb059401d8c3482cb4b5c0a8c2a3008a005c01d8baf008a00ec046414596f203fc57b400b8032002a043d06715ea021c1a4412d80362d2c63d8ad90a8e038e19b872c81c30ec400c83f501b2265468940d9876200641d780770842082c00b812d22221bfc4ca90df0e0208b407180ef0d4617fc61c807d01c20364669801902a2051457783d116b10546570941716a105162a18dd5028903661a480d900b5038600c80171e1103665cf80430a863512013cc4704c62dc200cc0270546006201ecfd10bee35c430590df083e154a00cc02700323f7401e80d907aa0fd472686ff063220c41b8835881b3005c01e8b6700323f7401e8a8b0dde205c3cb803d1c12309200cc0e1007a009c0e880d90032005c32980a5197a0e841d640e181b200f461a40d9804e07441fa8e4d0dfe036407083bb02d60f5c11681fc81c3009c0e880d9007a17f491440d987ea1bfc94d8e4d004e0f5401e80d90c221cdc18c80c9095e08dc1eb40db846217e44c880e10c1e036a013c03d004e04ee244801a8083418c0204027804e4b4401e813a804f0ebc37585d30742009c50b8d828207410c16a403d8c2a00f2070c34705bd00f61d780172252487c013803d00762fdc37788170fb201a45b59079185101e607080599ca6003a01ec059007a11f489485c727f226541ff810300f217cc7ee85150ca2445203cc07903a1040e9c391d504f6507c4bb928680f3005c1d6852d09aa48cc3b886bb250e0cbc127934680b3005c23e912927f2016430a8b9b00f20744919824f250d01e67ee8164807b027c0b3803b0dd600f42e9847d225218542be80792252194408182fb04ad040e3288653132a0ff49fc9129246609ec83d84a523da1b2203cc0170ce21ba41278e78807b00f4894847d27f2016430a815102062e6c7fc916c807b005c0b386eb0be640a403c9229007a118a0b3c1d11fba00ec375867708c2174c0b2406b876a4f8c00083b1034601aa0a7cd6d02ce053a0bbc3d903de3674372865527c605d40bb8701080e3ccc1ab86e101ce365a0bbc3d9226e00bc99a8001263e1bec28c83570dc20a4c31a85fd06120a2c3df409d813a080c366417586f61b6a090c995250e0f148ea40538b6e16ac6764037830a4baa00ac05318de048462b808118e21bbc40e871b006e005463581bb066a51c43518bfb26ee31b2090c037024231a400a89ca82c73f540df80328243014c0408c7118de1bbc5fd881d0e3600cc2248c6502b231b201bc037074e04846348b1718e240141484121802a060c6354015806e00541d38c70802b005400b8b770d4604846348c6d1b6a07441998c64802b020400a8c7081030e9c01b4015802e2ddc0908c69006e0e2c0298c6f12161bbc28e91a5102e207418687970ffe1c6c33e86cf0a6a05d458b93f3052a1ddc0bb825904c200546278c6d08ee151c0b183350c164fdc28680810c9608bc54d417582420a8c6344121802e2ddc0298679006e2fec15e9035162d00de01a8c7100a631bc0908c4f006e315c2a0919f278900de01a8c71024205d41da84bd18c900d601b803518d100de0908037189d00d601a800b09662fea01ac035052106c61ed8246806b014c0908c4f18de00d443f91a50a8e1a8c4128334806b002c0d8803518d2014c0908c4f18de05d4635906704b2514c58b86ef103a1c6c17081b30a8e0cd40ddc03b18c906ce32987950d9e1a8c8ab938122de13bc7e48e550cf6399a0d8c121189e1bbc40b87f518ae4864634801703a236d45bb4175830631a40908c4f02ea31c401bc035006e315a0c1c29102ea1334638417582ea0ed40d841758e8e31b2090c121214e31c2090c121001605d412c8177802e419c5bb4121a14e31c40bb8c6880a704846348c6500a60e9c63886ef102e1fd42b68c4f2432315c08e8bfa80a704840298c6882430484086c12f0219014e02981e3024306cc6384053824231c400b8b7720ce096402982d9030631b2090c0530002) (q (ReplayFast.packedGroup 6 0x943298007002e00c4023827f014a0eb464c80510b52194c5b08ed480a3011c13f80310b52009400c806f018d011e02780310ca6009406f93088063000c00c8017004a013c0978031066a00d43788817103a207c38d87ef008e194c06f8b6523c64da45448f131811011e3c186eb04b209fc043403180e24362012d41d0ca600940dc90c4804b000c329804f03da19c441f845f1d5a410c1df83c923aa0092003c0070ca200c435d836322ae399421e8047059a20fc1428124808f00c402b8f57000d00c6003804f0dd6005c00580470512013c003800b003a0024027815d0032002c00380470dde207c3f78003006209546e48015042618c42a38cfc80632bac56e8aa115963e94377881d0e3646047ab8224800f000c027800700120574018805100e62b94042c019009e057412a8dc906160052039c019002e016c53a830b16f90146018800b009e001c004815d0032014419a801500f60c2c00186b5159901463778817000e0a32018c00700120144377881700e6485c02781270dde20843da881f0fde05740018019066a0054018807b010a329c1068101156d021659e8299185901ee00c804f002a0cd4377881f0fde207438d881702ba000c2a381510c62100c1098a8880e71bbc41087b5103e1fbc02780070012057400180190dd6005c042807300b6501c53a807b16f9021600c804f02ba000c3758017066a0054564821300f7040431885471a4901ce02780510006001c004815d23a6046c0398a6105322a3a039c00300322a7c0278adb0dde20843da881d0e36205c3ec86eb02ba005c8c082ef1a4a2af4653820c80a301440018045009e001c004815d00e5014600b80190006011402780070012057402d9407174a2df489a805120e101e640b8797260d01ce37988170f2e0ddc12c800d12120232003d3c3000d019e7ea80ae800f000c003800d04b2005c02cd06700b9001e24480030032005c9e1800b0dde205c3cb801f0036100c1b480070be615f40b891131dad007e5b6930d06f1001e00193c30016001c2018369164a0b1416083030912007c76685e30035007e1ec852d1e5e154436280951e4203540ce8b850045001e0038f6b08060da459282c10606100440785510d8a025418986850369001e055800a8007016492280730006013c003805900ce0f6c00c800b002e01e412c900b00f6194c14280850112007c04587a300c6455c15c801b0d46057408986f3102e20743c1871b23fa31646c38fc715e5022e001800b21b201ea044c0030016016403c807307b6402c03d8653050a20fa042c4910eaa223203dc07300b20f6c03c900b0006019c00b8803048a057c03d407980b207448fc807a80e7016492280730006002c02c8193032e01ec64c90d920860f24031407380b2065c039807900f7000c02781e30036339c1c08ccc80f3491402c4073a48a0742033c00b00cb0b241ed8067060e1f8c1a7827d00c9019e1ed8091012e01961f58193031e090a02cc05907ca019202cc003009e078c03380730032001c02c86f1103a003c60e871b02f90166027800303c6019c02c40658006002c032807b009e006400b8067010a022404586c300f2096418380910cb501e60f180788117206c382869d0fd21b8c1b98617231d022640d85f50d2e0b0c1638705034e103410081fb290502162fa80190bd60644823407b8c2a0192039c00300ca5234005406780ca000c005948d00060194298800b0ca6074405284d11932185440d406580ce14c40324067809e000c0f18c33009e019c0ae801a80cf019c027800e80cf001c379881d0e3600640018067006a33ac00d91811669019e00380030016194c033867500e3112406940678032005c00586eb04b2419c0a240658006013c0f18c32800f000c18f800a8007013c04580030d5e1bf42ff911108160fa465386ef10421ed440f87ef0032001c19a801508260cc48e68535171e14fc31440078116000c0d7804f000e012e2d6800e800f022c00181af000e1abc37e85ff0dde207c3f7804f009614d4314800e80970d448e640078006022c0d7807b002e42740c14003800e0194001808b0532013c039808b000e100c14c800300ca013c377881f0fde207438d80170096022400d85ad029d01960458173059a013c9c283db0fb6064c1b4806503a2217486c40658ca605cc16683db0fb6064c1b492cb0806005c2fd839110ba019c06480932072040c99880650361001e04586ef102e001c0388fe10ca602140b380df0cea11240564167800e022c0388fe1002e194c12c80a502c713240b34085985a006400a804f066a1bbc40e871b1616460418a8c0880e3001c377881d0e36005c0428071185a058c6144085800e013c00b808502d62dac0938af082d7013c00b8efb00b505963608240810b47a41d28068800f013c00b816b000e096400785ad010a361c5b1408582d6013c003800f0b5a0964377881f0fde207438d8017010a044e6c382f2815f419c5b5400782d6013c04581d10032005c00785ad02fe02bc0b283310312001c7e98c1c815f30641138c32800f16b437788210f6a207c3f7881d0e3606246108bf916c623cc60e86d1042e02bc20d847f04be099c019844d0daa144c18e81e70226001a0c4c6ef103a1c6c1968227188905fe00786ef103a1c6c0bf8c1d02fb31140be832c82ff) (ReplayFast.packedGroup 6 0x4bc0038d128053001c6878017176a2b640278cec803f007c61b801f00322ff400b8029003e2d9a014c045003e2a2c10980290036151c0298c3926f618c43f58797076a0ddc12c91df00b100a601482130036151c0288c38808b003c00fc019002e012c022801f18e6016c683804d1a060ed40a68a3523be124c3cb83370f5a2d0420a83d91eae0fa439b849a809b00a4022401f8096011400b801f00ba005c5d9801916f2006c0148547175e1bd425985a901c62bda00fc04b008a006400d8029017e007c02b8213009a1e5c1bb8259076a016651b91311471015e1da8a04809b1eb43f5841507d2006c05f87010a8e480a022c04d00320114067404d809601340038d14809b0064026800718f5014e2a380518b6e452a026c01b00a201340038d0f1a12084c2a3881106620cdc5a5843b0281014600b8bb500b61bbc109854703850136003804d02aa1eb2026cd09042612cc3e08b4a8097012c0038ad880972b5400c8a9d15ae2b4400d80290a8e2b4c1da92e9135a297410a92a0808b001c02280bf1a2901160038045074e3422022c0070036100c00c83a71a260b4c029812c807b045408c8ac480330e8400c83b1007a343c00b8bb519da006c22983af022201da01ec017076200641d78077176a2b640258cd3008a006c00f803d1a11012e1d8801900962d2c1d8801919da006c1d8801915b2005c5da804502361cf490887ce80970ec400c8017008a0e0c669801b0a82382c03f83af00ee08e43cd87d109da113c67640458762012c0268d15008a3432027c01b00a60072026c0190762344c20c8c3880970ec400c8d15076204bc6894047866a26bc02d4035879a4d1a019c68710aa0084243403181da08fa016c00700ed00960188025005a28b40038cfb214e00240198ac9006a04ac6734035800e0ec467d4033871a0cd40038cfb002e2e948ef879707620bdc0404031800e467c67d402d800e0e9c67d4025800e0ed467d401fa3be49841e5400d8016003400f83b10012114c00b805d000e347457682ff1b4e16443f0879f1c11007e00583af002e0174003801f05fe2bb468e8489001a002c03b942d013208443a6816902da384c12f826707422fd4191813d1a6e0334226804c803f0ec4005400d8016001c1d88cfe8017005c02e800b002a001c67f8335001a41dc51783790f2e0bdc8538510801b001c1da8cfe8017003400b805d000e002a006c00d002e017456e8aa1016a0ed44d9400d8dea16a400b805d02360034004801d88a634da006c6f50302005c2e891f702663522005cd1d19162bb410992eb1ee6344c30a81850e9d001e00b8007003a002c4c6805c8017013c001801d001a049c003800b0dde205c3cb87f5002e007c02c8ad523e600cc53183d9060613dc1608259157e1124229819b0be600244be80a2803b001c0018acb0032013c00386ef10421ed40ef8014801b001c001804f002e063400386ef10421ed440f87ef0006013c00c810d001a0cd400a8cfd1596084c3e08b3b02ae32747438f0a801b006408680070006003457580070032043400b8003001a00ac8f489b3000e0e94005400d809e001c00b801d131a003402d401d8016005c17991e5003a32c2006cdc90055001e3758003009e005c018802d0dde0a6440b881d103e1c6c3f78007024e003402d8af520b2485c01985ad15e6006c2248282801b00940278007024e00b4377881d0e3600c40d78299000600d46e48b3d00663f54023844904b205640064025809e001c093802d0dde207c3f7881d0e36205c3fa8031035e0a64201800314b6297c53282270b5a199c0598a590436112407c801a800f00b437788210f6a207438d8031053206bc1c586eb0032000c0128007009e005c028804b15c62b6c54f888715ce2984037928922d61f042a5853d0d4e079c0ad405180e20d22025c0351b92005467c8649167100d64c68334805b000c012804f002e01440128019009e000c0228031002e012c02b802d0b5a50ec67c8ac9174a379c833833704b2026c59c402d8006011402580170032009402780310de2205c3cb802d013609f416483d904b202f441a83e906ee501c8998b7c805b009400c804f0006011400b86f110421ed440e871b102e1f64375804b00ae3494018806700e600d45648a610b1200b4224815880e70114038d407098a2df201ac0711b9200d43e08b3880e33724109803480df2a7c7e58a6080cf009400c804f0006011400b80070de220843da881f0fde207438d86eb1a4a00242a383410c62054ca03808515c62a7c44380fb14c1015e05880308097005c00c80250006013c18f80450dd6062c5d283491732501c1cf40318006009400b803100950146022805b066a263456d404b8096011403c86ee809701145b540318006009400b8031001a096403340318062329c88880fd08160d440b2886e806300c4616948d004a30cc023c07b003500c601886ef102e1f642c585890006009400b948d074a48bc229801a8063013c02540258006013c00c80170ca604bc01886ef102e1f64023802500a20c5402b8675089216241d291d680af005c00c8003025e0094028865304b209cc13f81630fed0146375800d04b209fc833834916be03fc57840478ca63bbc00b804720ce2d92023c019002a00c4377881d0e36205c3c186eb025e005c14c80868063)))) (q (q (ReplayFast.packedGroup 6 0x11409a80cf056d028605390a70d6a02cc05080b5002e4fe405b827a816b005c1d6839a8143029c05086b5076a12f2050d0290be6028405a94b9002e1764850855f0d720abc8708c0f07ce0aac30b825d0915028605090290be6400400b8fe102e1028606280a0819f004c15340c5a14e029a050cf63007202d4a5c86b5027e46f4050843701ce043c99e8514816f525492540b5816615f414040b3a836029e005909d0169017e35a8fc926fa198415340498d6a378c6d14039a33e00e40054041809201042018311001501061ee8041070a0002020c0c507ba0d5405b840f075e00b42e98a1b008206a47f086f9014e11a402f90f103aa072c926818680bf0d547c68009081e0b6446f8e6305660aa47008f6900be0b72020c0c507520ebc50d85d300120f741aa80b7016604cc37c80cf1d4e11a42808041086a13ec46f82b307dd033e00d80a6818b002c06780d1058605bc06281b706aa034c06a8221053e12a48718fc90d660adc25384ad0b49035635980d311be034400581b707ba1be41aa84ff062e0e848d440d3822e002a068c0cf07ba0d54850805718a5033e1aa93ce819b06540004007800e4f8201bc007006d007e003801e804f001c01340c7800e05e2021c007008503060038204817f001c06040bd800e0bf205cc0071b89029e00380a6816b001c61c40b3800e3c22058c007286902be0038c04815b001c64640ab800e3322051c007173d027e0038c628137001c6714099800e2b0a04bc00715c102560038aee8127001c5334091800e2e02046c00716e1022e0038b3e8113001c5ac4087800e2d42042c007163d02060038d1e80ff001c611407b800e2c5203cc007189901de0038c2e80e7001c5524071800e2a52037c007160101b60038a7a803b001c5674011800e3402005c0070016322c00e8c4b0022001c0058c8b18960fd494d806f016e01b47ab80b880db001c0058c8b189601b40d2401d800e0072037c007003a001c01b806d001900ee201870108021e941b483d9249e05dc89b880f023e10440d0400b800e002c68e801d8076344a005c00700da2bb400b805d19fe38243ce876305fe01bc207821300162d5c6f98ce11a26047400e400b800e005c02e806d15da103c310800b006e0bfc67f8e090f3a1d8c70e807f1bde0cc40fc406f800e312a036c0071896001c95a40698c2a0002033c4d1000101960cd83ce80c70f64a2d82c90bc90166a45800080af027c0004053897201462f38000809f17d4000404b860a140c0eb404598264eb201bc03700ee005c5e2804b15d204540228c89041e000c87d40378006346c0228017178a322467d803700962ba408d87b91c3a311c03f8d230fc60cc46f74037809e005c5e2811b006e336c0018d1b008a32245aa87b901d100de036800119f60114028813115d217cc00b8bc5006e10c2022cc47008a0ebc03b8c4719b6005c5e283f507aa03842158331069a2d54029803d15d1014e8ef80830f3641f43c3818505ce0ae41fa940880a347e4623404f80962ba2026c6230001012e01e8c46808b0f548148000807b47e4000402582f64eb200fc0f7001d007602e8d2716ae43f4645401b8be60002001c03b000300f4000801b003a2814001813b0012007c63985b9004a020400b8b79023244c42c690d8807b006c0008c76804b000400d80450005006e1d880028003005c09d80090036000c0128baf00d62ecc01e840f000204e402d8547003a03cc10a85b90c621fcc3da87c115ee15545b3403d804a006c00b8baf00ba194c3388017003600f402e8025175e0da41b6836b0dce194c339885904fe369201ec017003601740128baf0ca61ba409d800122b649145b340258286000a00dc01b003b0ed4001401b8006050c01e8001003600745a181f3004a02d4681401d803600f4001801d081e000409c80dd25d22d0405a8b348037000c16c8001092e006a01ec003000200f44e28143146e01ac05f8a3900b2096486c8107057201a49228062807b103c0018001028628dc0f992e901b9006e00d803d066a28d42d98148807b006c2448003081e04a4000804b146e01ac05f83370a8e01a41dd92450079012e00d840f071a02d417b80250f2e0ddc12c913101b9007e8cf8002803b0e9c001c01d0006000200ec01d0002344c0328c38803b005c5da801d0246343a00ec01d000230e43de8d12803b30e400f801d0002006c244804b07ea0384026804f07ae0eea027c0010bf24d6406d404d8ae215d406d404b9a262d2c00f8d1518f60cdc00e8cd3003615042448001264600f63298571005314e46b7401f800230e40978bd6803b00049228c388003007c0038001003a00a456c8ced1ede006c22781e10bee334a00ec0170002001c1da8bb480030004003801f00ee170400080070dea01da00cc4530011000600d8029002e00040038bb4800300f46d780010892054c01e8017050e00a42448223130a33b2000c03d0052007c00c800718f633b410780990f5a007468780011a2a1f045a587571a25007601e8029000e054c2448223003a33b201ec02915b2005c2de8a71007a474c5624029a33e007e00b801f005201ac0258143175d012e026804b003e00a4035814300362b4c6818a370b7203448ef404d876a00a2025c0190052007c0358045828631d2014c029000e3422014c01f0052) (ReplayFast.packedGroup 6 0x2e015801f0026042c00586e312ee01a42d3402b803e1b9c372802b00d21c0408285a6805f005c97780248057007c373859700560184003c01f0b2e41ec003402d803e0d9c83d85930b2e25dc73a802b00c2001e21e8473000e5142015c70100260f1403a8020800f4d842cb93c0800b001c0024029800e02a2000c00700560002013c00705e9008e00382968043001c823401f8dea000200ac00700290076853800080232b3400883350002001c2e080350066010406b4013874e0002008c007002a084c003800f0c4208f46b3400f876a0002005c0330dd1001e1d88000800b0054061837e800300ec002800d002e000c0008079011a01ec0078013015e0044003821300e1001e0008013015e000c0078017011a003403c800500f601fc2a18011042a00b410583370016001c01b86530052194c001800d0ae244c43ee80a5007e03343064007815e003403c8003001e150c03d8017011a001c86a401380ae0034000807900fe000c0078543000a01ec00580170026127c0fb8fb3004e35a2009c001000a01c402e800b01b2000c69f801f075e00b2008c00b0f821eb43cb837704b2098c898803680030014000400788aa01da002c00b25d200dc002807f00ee000c007800d00f2150c00b808d1ee647cc22a80710ff6013c01980690fa600c2002c003007a005c03e8021006e495c12c814106720cc40248d51000e02c4029832d0a86202440887f5042647cc00e4001807a00340008023017200440448095008a02b41bc879d0ec6000c04080e90136006c0094001800a008c0228003005e024c05e8087010a084c80f8185000100be017803b80d20164005402f804601140018005005e025c04c85430d9600cc034800100a2002c01d93c10096019c81a80370fba018c2b88487064e35f2017c0030027031c08d83750f7200cc034800100a2002c0c2805f2256020c0094005804601143658005003600bc00540058006001404980bd010e0de410987970f5a10541f48042800b1b2c034801b00161c0400283e9219200da029c0ab02360262011c017004601160348e4c804702440348022808701a4380403180a61392017c09f000a00dc00b804f0162163c00a400580e600d400b804f000a0d2402d8031008a07dc0378043005e0cdc6a14045802e01aa002c04f002e00d4022806503ee194c09b806d011e1c041f48005066e021c9aa808a800b0014860408f809e00d476e4065812e026404a80930a860cdc03486fd0e021a8c1f4848c808b194c0229401067a516c0338470808b013c01a86530dee01c40078045042600cc03486fd0e0201841f48697043a0192039c0170ca6013c09b80730162027c05784b303ee5054042406d8136025405c941501110116a1280450e021c9c3744065a8a60c1c180834f1d8500c602d80310691018e03280c70431017603d808300fd01261988351069a02fa011c00300d601b402d8213011a0284011809c807300cc0284023881e01bc00d805d001a018c02f83490076012402883370dc600e4350869b06520b3419281470046023c283409d80da016c109806b00de028c76987630f66003404e40a180b6103c035806f030a01740068349066e018c05180430a8600bc6b7849f1a85018e00d805f00c502763e0834880d700840464001806601a400040098a8e0022032c5ab001100062f4800080c717ac00040618bde000202fc4c90001012e26780008093066c00040458bb60002020c605000100ee0ce80008073160c00040358be20002019c57d000100ae8cf83b6804300341a4802b00420002018c543014500be0068b53002e01b402180910426233c01891c51c8d00861ec82c900420504a3980e5005e07a419284050b7e0322017c40700c90086010945b00c61344165402185921b9432f83f1033a09ba009c0a3013e03041bc800d0f2e4a9c04d400d801a02841d3831f00150036009800d1ec5004e00686e1056a00349f186e10642004c006912d0dea002a009c00d225a002c006912d0072004c1dd86b5076a008485380090676029a010c00d0dc20d749f192c706ce0084380840721cd00862cb83668027003437092c7225a12bc726835f0139003635a8039001a00bc00980f108060da418f8f6b289e0eec2008995016d004e017800d0d6a00e47e4805f07764b1c153801300420dbc0cc8033080e0184a2740338d6a0a9c0ba86d727c6004c7be8049039e017c7e48039033e232c5c7881901d6002401990bb04a202cc1da800a805f00d401783d9001a1ad418f817500761b5c7e481cf060100d6017800d27c638b415482ba801b38b49638039171e232c035831f006a0b640bb9137061e4be406580ef01ce03ac1ca804100161ad401c86f50e02165c022800d016a175c05b40458dea1c042cb80090d962784128868d0b32011414e8df503ca3b6a022c1e7067d010689b803925f2039c1ca940b07b2052c07580ef02ee1ad4201804122fa0f0c37a83a3016a003402583b51826011205ac009035211a40d68c13211501ae1fa80e1245a0cac38b4035816a232c01c8b8f00160c3c09f80bb006900360068ae4806b01ac00b86b50002031415b828f076a0e9c01a40c5890e11cc2208120816f06847e68109204102d601c88cb171e03ac3f692f50df902ce16d81608143028400040a7a3ee11b2022c017232a)) (q (ReplayFast.packedGroup 2 0x2402d80471a7a261400c8e9b1d2e3a7c4cb80f48013005c001801f0b5201a438083e9005a4934000800b004a075c00282b3001235340d5802900aa3ea400c8677004d002600f8003005a4934000800b00d200940eb80170012008c3008e94800b005419a80050022002402a4025802e009401789771c49) (q (ReplayFast.packedGroup 1 0x600180010af215c4009806900360134380802100720ef42234001802e000c00f85a900d21c041f4802d249a0004005802503ae001415682b3056a) (ReplayFast.packedGroup 0 0xd003a003c00980010016013480683cd00d200cc03080070b4d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32077 : (runProg 6 (evenMask 217) (s32077,get4 s32077 0) p32077).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [60] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6267 := (m.poolC false [12, 34] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6475 := (m.poolC false [20, 39] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6667 := (m.poolC false [36, 51] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6703 := (m.poolC false [46, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h54 h61 h64 h69 h84 h106 h107 h116 h118 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R (R u61 (R Z5947 u52 52) 61) u116 116)
  have u92 := (R (R u61 (R (R Z6563 u28 28) u52 52) 61) u116 116)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s32077 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3789,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z745 71),Z4827,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1591,(R Z5515 u29 29),Z1591,Z1591⟩,⟨(R (R Z2423 u43 43) u45 45),Z6859,(R (R Z2423 u43 43) u45 45),(R (R Z2423 u43 43) u45 45)⟩⟩,⟨⟨Z262,(R Z4091 u45 45),Z262,Z262⟩,⟨(R u84 Z904 84),Z4963,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u107 Z1793 107),Z5635,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R (R (R Z2637 u49 49) u52 52) u59 59),Z7061,(R (R (R Z2637 u49 49) u52 52) u59 59),(R (R (R Z2637 u49 49) u52 52) u59 59)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4407 u29 29) u53 53),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1124 u118 118),Z5206,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1968,(R Z5786 u106 106),Z1968,Z1968⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z7303,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u92 Z591 92),(R Z4659 u53 53),(R u92 Z591 92),(R u92 Z591 92)⟩,⟨(R u92 Z1317 92),Z5350,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R u61 (R Z6683 u52 52) 61) u116 116),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3524,Z7668,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3864,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z787,Z4852,Z787,Z787⟩,⟨(R u92 Z1638 92),(R Z5539 u29 29),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨Z2454,Z6894,Z2454,Z2454⟩⟩,⟨⟨(R Z295 u69 69),Z4206,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u84 Z950 84),(R Z4987 u53 53),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1845,(R Z5670 u106 106),Z1845,Z1845⟩,⟨(R (R Z2770 u118 118) u125 125),Z7141,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z467,Z4463,Z467,Z467⟩,⟨(R u71 Z1163 71),(R Z5248 u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2007 71),(R Z5857 u53 53),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3351,Z7370,Z3351,Z3351⟩⟩,⟨⟨(R Z647 u69 69),Z4723,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R (R Z5374 u45 45) u106 106),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R (R u107 Z2238 107) u123 123),Z6732,(R (R u107 Z2238 107) u123 123),(R (R u107 Z2238 107) u123 123)⟩,⟨Z3572,Z7791,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3990,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z809,Z4884,Z809,Z809⟩,⟨(R u65 Z1701 65),(R Z5570 u29 29),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2493,Z6938,Z2493,Z2493⟩⟩,⟨⟨(R u71 Z329 71),Z4263,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1051,Z5009,Z1051,Z1051⟩,⟨Z1899,(R Z5710 u106 106),Z1899,Z1899⟩,⟨(R u127 Z2865 127),Z7184,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z514,Z4531,Z514,Z514⟩,⟨(R u84 Z1209 84),(R Z5285 u45 45),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2042,(R u61 Z6055 61),Z2042,Z2042⟩,⟨Z3422,Z7464,Z3422,Z3422⟩⟩,⟨⟨Z682,Z4773,Z682,Z682⟩,⟨Z1481,(R Z5404 u53 53),Z1481,Z1481⟩,⟨(R u107 Z2274 107),Z6775,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3649,(R (R Z7844 u52 52) u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4035 u53 53),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z881,Z4931,Z881,Z881⟩,⟨Z1750,Z5605,Z1750,Z1750⟩,⟨(R u121 Z2551 121),Z7002,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4298 u53 53),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1088,Z5040,Z1088,Z1088⟩,⟨Z1928,(R Z5748 u53 53),Z1928,Z1928⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z7265,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z557,(R Z4582 u106 106),Z557,Z557⟩,⟨Z1232,(R Z5328 u29 29),Z1232,Z1232⟩,⟨Z2069,(R u61 Z6323 61),Z2069,Z2069⟩,⟨Z3455,(R (R Z7562 u52 52) u116 116),Z3455,Z3455⟩⟩,⟨⟨Z704,(R Z4795 u53 53),Z704,Z704⟩,⟨(R u126 Z1544 126),(R Z5456 u45 45),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2334,Z6812,Z2334,Z2334⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3827,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z751 71),Z4832,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u127 Z1597 127),(R (R Z5522 u29 29) u106 106),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2431,Z6864,Z2431,Z2431⟩⟩,⟨⟨Z270,Z4099,Z270,Z270⟩,⟨Z908,(R (R Z4969 u29 29) u106 106),Z908,Z908⟩,⟨Z1818,Z5641,Z1818,Z1818⟩,⟨(R (R Z2660 u116 116) u123 123),Z7069,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩⟩,⟨⟨(R u65 Z430 65),Z4422,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1128 u118 118),(R Z5224 u29 29),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z1975 u118 118),(R Z5821 u45 45),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3318,Z7320,Z3318,Z3318⟩⟩,⟨⟨(R Z621 u45 45),Z4675,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R Z1339 u122 122),Z5356,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R (R (R Z2157 u41 41) u46 46) u58 58),Z6715,(R (R (R Z2157 u41 41) u46 46) u58 58),(R (R (R Z2157 u41 41) u46 46) u58 58)⟩,⟨Z3533,(R (R Z7676 u52 52) u116 116),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3881,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z795,(R (R Z4860 u45 45) u106 106),Z795,Z795⟩,⟨(R u92 Z1649 92),(R (R Z5545 u29 29) u106 106),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6911,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4215 u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u92 (R u84 Z998 84) 92),(R Z4992 u106 106),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨Z1853,(R Z5684 u45 45),Z1853,Z1853⟩,⟨(R Z2848 u53 53),(R (R Z7150 u52 52) u116 116),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z478,(R Z4482 u45 45),Z478,Z478⟩,⟨(R u71 Z1171 71),Z5256,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2016 71),(R u61 Z5955 61),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3357,(R (R Z7381 u52 52) u116 116),Z3357,Z3357⟩⟩,⟨⟨Z652,Z4738,Z652,Z652⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z5379 u106 106),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2242,Z6743,Z2242,Z2242⟩,⟨Z3611,(R (R Z7810 u52 52) u116 116),Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z87,Z4002,Z87,Z87⟩,⟨(R u1 Z823 1),(R Z4890 u53 53),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1712,(R (R Z5581 u29 29) u53 53),Z1712,Z1712⟩,⟨(R Z2503 u128 128),Z6942,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4273 u106 106),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1058,(R Z5015 u106 106),Z1058,Z1058⟩,⟨Z1905,(R Z5715 u106 106),Z1905,Z1905⟩,⟨Z2874,Z7198,Z2874,Z2874⟩⟩,⟨⟨(R u107 Z523 107),Z4546,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u84 Z1215 84),(R Z5289 u45 45),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2048,(R u61 Z6111 61),Z2048,Z2048⟩,⟨Z3428,(R (R Z7472 u52 52) u116 116),Z3428,Z3428⟩⟩,⟨⟨Z686,Z4778,Z686,Z686⟩,⟨Z1490,(R Z5412 u53 53),Z1490,Z1490⟩,⟨(R u107 Z2278 107),Z6787,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3665⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4055,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z885 u20 20),(R Z4938 u29 29),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1759 u106 106),(R Z5611 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),(R (R Z7020 u52 52) u116 116),(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z365 71),Z4307,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5045,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R (R Z5764 u45 45) u53 53) u106 106),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z7275,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4625 u45 45),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u121 Z1274 121),(R Z5333 u29 29),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2073,(R u61 Z6383 61),Z2073,Z2073⟩,⟨Z3470,Z7608,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z714 7),Z4806,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1553,(R (R Z5469 u53 53) u106 106),Z1553,Z1553⟩,⟨(R Z2344 u125 125),Z6822,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3832,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z771,(R Z4839 u106 106),Z771,Z771⟩,⟨Z1614,(R (R Z5528 u29 29) u53 53),Z1614,Z1614⟩,⟨(R u127 Z2437 127),Z6870,(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨Z287,Z4111,Z287,Z287⟩,⟨Z928,(R (R Z4975 u29 29) u53 53),Z928,Z928⟩,⟨Z1823,(R Z5655 u45 45),Z1823,Z1823⟩,⟨(R Z2665 u123 123),Z7078,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z446,(R Z4438 u45 45),Z446,Z446⟩,⟨(R u7 Z1139 7),(R Z5229 u29 29),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1986 7),(R (R Z5832 u45 45) u53 53),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3323,Z7335,Z3323,Z3323⟩⟩,⟨⟨Z629,Z4686,Z629,Z629⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z5361,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6720,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3548,(R (R Z7716 u52 52) u116 116),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3947,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z800,(R Z4865 u106 106),Z800,Z800⟩,⟨(R u1 Z1666 1),(R (R Z5559 u29 29) u45 45),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6920,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),Z4227,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1008 84),(R Z4998 u53 53),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1867 u116 116),Z5690,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2854,Z7163,Z2854,Z2854⟩⟩,⟨⟨(R Z488 u106 106),Z4494,(R Z488 u106 106),(R Z488 u106 106)⟩,⟨Z1182,(R Z5264 u53 53),Z1182,Z1182⟩,⟨(R u71 Z2022 71),(R u61 Z5987 61),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3375,(R (R Z7393 u52 52) u116 116),Z3375,Z3375⟩⟩,⟨⟨Z663,Z4745,Z663,Z663⟩,⟨(R u92 (R u84 Z1438 84) 92),(R (R Z5393 u45 45) u53 53),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2256,Z6753,Z2256,Z2256⟩,⟨Z3617,(R (R Z7821 u52 52) u116 116),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4019 u45 45),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z849 65),(R Z4899 u53 53),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1724,(R Z5590 u45 45),Z1724,Z1724⟩,⟨(R u121 Z2535 121),(R (R Z6957 u52 52) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4283 u45 45),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1072 u69 69),(R Z5029 u45 45),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1914,(R Z5729 u45 45),Z1914,Z1914⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7220,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z540,(R Z4562 u106 106),Z540,Z540⟩,⟨(R u84 Z1221 84),Z5296,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2057,(R (R u61 (R Z6163 u52 52) 61) u116 116),Z2057,Z2057⟩,⟨Z3437,(R (R Z7488 u52 52) u116 116),Z3437,Z3437⟩⟩,⟨⟨Z693,(R Z4785 u29 29),Z693,Z693⟩,⟨(R Z1498 u125 125),(R (R Z5421 u29 29) u106 106),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2288,Z6799,Z2288,Z2288⟩,Z3675⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4067 u29 29),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z892 84),(R Z4944 u45 45),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1763 u106 106),(R Z5615 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R Z7032 u52 52) u116 116),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4374 u29 29),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1105,(R Z5194 u29 29),Z1105,Z1105⟩,⟨Z1952,(R (R Z5770 u53 53) u106 106),Z1952,Z1952⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),Z7287,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R u92 Z575 92),(R (R Z4635 u45 45) u53 53),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨(R u121 Z1280 121),(R Z5338 u29 29),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2077,(R (R u61 (R Z6527 u52 52) 61) u116 116),Z2077,Z2077⟩,⟨Z3489,(R (R Z7616 u52 52) u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z722 7),(R Z4815 u29 29),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1577 u29 29) u63 63),(R Z5495 u53 53),(R (R Z1577 u29 29) u63 63),(R (R Z1577 u29 29) u63 63)⟩,⟨(R u126 Z2377 126),Z6833,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3860,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z779,(R Z4845 u53 53),Z779,Z779⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5534 u29 29) u45 45),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u127 Z2441 127),(R (R Z6879 u52 52) u116 116),(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨Z291,Z4191,Z291,Z291⟩,⟨(R Z942 u20 20),Z4980,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1831,(R (R Z5664 u45 45) u106 106),Z1831,Z1831⟩,⟨Z2764,Z7103,Z2764,Z2764⟩⟩,⟨⟨Z456,Z4450,Z456,Z456⟩,⟨(R u7 Z1146 7),(R Z5239 u45 45),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1993 7),Z5840,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3333,Z7340,Z3333,Z3333⟩⟩,⟨⟨Z637,(R Z4711 u53 53),Z637,Z637⟩,⟨(R u92 Z1373 92),Z5367,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R u107 Z2222 107),Z6727,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3566,(R (R Z7774 u52 52) u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3982,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z805,(R (R Z4879 u45 45) u53 53),Z805,Z805⟩,⟨(R u65 Z1694 65),(R (R Z5564 u29 29) u45 45),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2485,Z6927,Z2485,Z2485⟩⟩,⟨⟨(R u71 Z321 71),Z4246,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1023,(R Z5004 u45 45),Z1023,Z1023⟩,⟨Z1871,(R Z5702 u53 53),Z1871,Z1871⟩,⟨(R u127 Z2860 127),(R (R Z7172 u52 52) u116 116),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R Z492 u106 106),(R Z4514 u106 106),(R Z492 u106 106),(R Z492 u106 106)⟩,⟨Z1198,(R Z5271 u106 106),Z1198,Z1198⟩,⟨Z2035,(R u61 Z6015 61),Z2035,Z2035⟩,⟨Z3386,(R (R Z7421 u52 52) u116 116),Z3386,Z3386⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4768,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1474,Z5398,Z1474,Z1474⟩,⟨Z2260,Z6764,Z2260,Z2260⟩,⟨Z3632,(R (R Z7828 u52 52) u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4026,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z864,Z4926,Z864,Z864⟩,⟨Z1734,(R Z5600 u45 45),Z1734,Z1734⟩,⟨(R u121 Z2544 121),Z6975,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4291,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1076,(R Z5034 u45 45),Z1076,Z1076⟩,⟨(R Z1922 u69 69),(R Z5739 u53 53),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z7244,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z550,(R Z4570 u106 106),Z550,Z550⟩,⟨(R u84 Z1225 84),Z5310,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2062,(R u61 Z6271 61),Z2062,Z2062⟩,⟨Z3445,Z7547,Z3445,Z3445⟩⟩,⟨⟨Z700,(R Z4789 u106 106),Z700,Z700⟩,⟨(R u126 Z1535 126),Z5431,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2326,Z6807,Z2326,Z2326⟩,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4079,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z899,Z4949,Z899,Z899⟩,⟨Z1771,(R Z5629 u45 45),Z1771,Z1771⟩,⟨Z2613,Z7049,Z2613,Z2613⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4391 u29 29) u45 45),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1113,Z5201,Z1113,Z1113⟩,⟨Z1959,(R Z5776 u106 106),Z1959,Z1959⟩,⟨(R (R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126) u128 128),Z7299,(R (R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u92 Z584 92),(R Z4643 u45 45),(R u92 Z584 92),(R u92 Z584 92)⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R Z5344 u45 45),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2081,(R (R u61 (R Z6647 u52 52) 61) u116 116),Z2081,Z2081⟩,⟨Z3503,Z7627,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z736 71),(R Z4820 u29 29),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1585,(R Z5510 u29 29),Z1585,Z1585⟩,⟨(R u126 Z2390 126),Z6852,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3823,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z746 71),(R Z4828 u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u127 Z1592 127),(R (R Z5517 u29 29) u53 53),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R (R Z2426 u43 43) u63 63),Z6860,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩⟩,⟨⟨Z267,Z4094,Z267,Z267⟩,⟨(R u84 Z905 84),(R Z4966 u29 29),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u107 Z1796 107),Z5636,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2651,Z7063,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z424 65),(R Z4411 u29 29),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1125 u118 118),(R Z5212 u106 106),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z1971 u118 118),(R Z5817 u45 45),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R Z7305 u52 52) u116 116),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z594,Z4663,Z594,Z594⟩,⟨(R u92 Z1325 92),Z5352,(R u92 Z1325 92),(R u92 Z1325 92)⟩,⟨(R u121 Z2126 121),(R (R u61 (R Z6695 u52 52) 61) u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3528,(R (R Z7671 u52 52) u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3866,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z788,Z4853,Z788,Z788⟩,⟨(R u92 Z1643 92),(R Z5540 u29 29),(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨Z2461,Z6897,Z2461,Z2461⟩⟩,⟨⟨(R Z296 u69 69),Z4211,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z952 84),Z4988,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1846,(R Z5680 u45 45),Z1846,Z1846⟩,⟨Z2825,(R (R Z7143 u52 52) u116 116),Z2825,Z2825⟩⟩,⟨⟨Z469,Z4470,Z469,Z469⟩,⟨(R u71 Z1165 71),(R Z5250 u45 45),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2010 71),(R Z5858 u53 53),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3352,Z7373,Z3352,Z3352⟩⟩,⟨⟨(R Z649 u69 69),Z4734,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u92 Z1426 92),(R Z5375 u106 106),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R (R u107 Z2239 107) u123 123),Z6733,(R (R u107 Z2239 107) u123 123),(R (R u107 Z2239 107) u123 123)⟩,⟨Z3575,(R (R Z7792 u52 52) u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3994 u29 29),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z810,(R Z4885 u53 53),Z810,Z810⟩,⟨(R u65 Z1703 65),(R (R Z5573 u29 29) u53 53),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2495,Z6939,Z2495,Z2495⟩⟩,⟨⟨(R u71 Z330 71),Z4266,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1053,Z5010,Z1053,Z1053⟩,⟨Z1900,(R Z5711 u106 106),Z1900,Z1900⟩,⟨(R u127 Z2866 127),Z7185,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R Z515 u43 43),Z4535,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1210,(R Z5286 u45 45),Z1210,Z1210⟩,⟨Z2044,(R u61 Z6059 61),Z2044,Z2044⟩,⟨Z3424,(R (R Z7466 u52 52) u116 116),Z3424,Z3424⟩⟩,⟨⟨Z683,(R Z4774 u106 106),Z683,Z683⟩,⟨Z1484,Z5405,Z1484,Z1484⟩,⟨(R u107 Z2275 107),(R (R Z6777 u52 52) u116 116),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3651,(R (R Z7849 u52 52) u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z163,Z4038,Z163,Z163⟩,⟨Z882,(R Z4933 u53 53),Z882,Z882⟩,⟨Z1751,Z5606,Z1751,Z1751⟩,⟨Z2556,Z7012,Z2556,Z2556⟩⟩,⟨⟨(R u71 Z362 71),(R Z4299 u53 53),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1097 u30 30),Z5042,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1937,Z5750,Z1937,Z1937⟩,⟨(R u121 Z2961 121),(R (R Z7270 u52 52) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z559,(R Z4583 u106 106),Z559,Z559⟩,⟨(R u121 Z1268 121),(R Z5329 u29 29),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2070,(R u61 Z6331 61),Z2070,Z2070⟩,⟨Z3456,Z7571,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z707 7),Z4796,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1545 126),(R Z5460 u53 53),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2336,Z6814,Z2336,Z2336⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3828,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z758,(R Z4834 u53 53),Z758,Z758⟩,⟨(R u127 Z1598 127),(R (R Z5524 u29 29) u45 45),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u127 (R u107 Z2433 107) 127),Z6865,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩⟩,⟨⟨Z272,Z4102,Z272,Z272⟩,⟨Z909,(R (R Z4971 u29 29) u45 45),Z909,Z909⟩,⟨Z1819,(R Z5648 u53 53),Z1819,Z1819⟩,⟨(R (R Z2661 u116 116) u123 123),Z7074,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4429 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1132 7),(R (R Z5225 u29 29) u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1976 u118 118),(R (R Z5824 u45 45) u53 53),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3319,Z7325,Z3319,Z3319⟩⟩,⟨⟨(R (R Z624 u29 29) u45 45),(R Z4679 u53 53),(R (R Z624 u29 29) u45 45),(R (R Z624 u29 29) u45 45)⟩,⟨Z1341,Z5357,Z1341,Z1341⟩,⟨(R (R (R Z2159 u41 41) u46 46) u58 58),Z6716,(R (R (R Z2159 u41 41) u46 46) u58 58),(R (R (R Z2159 u41 41) u46 46) u58 58)⟩,⟨Z3534,Z7682,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3895,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z797,(R Z4861 u106 106),Z797,Z797⟩,⟨(R Z1656 u128 128),(R (R (R Z5547 u29 29) u53 53) u106 106),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6913,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4221 u45 45),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R Z4994 u45 45),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z1855,(R Z5685 u45 45),Z1855,Z1855⟩,⟨(R (R Z2851 u53 53) u63 63),Z7154,(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩⟩,⟨⟨Z480,(R Z4483 u45 45),Z480,Z480⟩,⟨(R u71 Z1172 71),(R Z5258 u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2018 71),(R u61 Z5967 61),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3359,Z7384,Z3359,Z3359⟩⟩,⟨⟨Z653,(R Z4741 u106 106),Z653,Z653⟩,⟨(R u92 (R u84 Z1434 84) 92),(R Z5380 u106 106),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨Z2253,Z6744,Z2253,Z2253⟩,⟨Z3613,(R (R Z7813 u52 52) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z88,Z4006,Z88,Z88⟩,⟨(R u65 Z840 65),Z4891,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1718,(R (R Z5582 u29 29) u53 53),Z1718,Z1718⟩,⟨(R Z2504 u128 128),Z6943,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨Z334,(R Z4274 u106 106),Z334,Z334⟩,⟨Z1064,(R (R Z5017 u53 53) u106 106),Z1064,Z1064⟩,⟨Z1908,(R Z5725 u45 45),Z1908,Z1908⟩,⟨Z2878,(R (R Z7200 u52 52) u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u107 Z529 107),Z4547,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1217,(R Z5290 u45 45),Z1217,Z1217⟩,⟨Z2050,(R u61 Z6115 61),Z2050,Z2050⟩,⟨Z3430,(R (R Z7481 u52 52) u116 116),Z3430,Z3430⟩⟩,⟨⟨Z687,(R Z4780 u53 53),Z687,Z687⟩,⟨(R Z1495 u125 125),(R Z5413 u53 53),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2285,Z6788,Z2285,Z2285⟩,Z3668⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4058,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z887 u20 20),Z4939,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1760 u106 106),(R Z5612 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),Z7023,(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4354 u53 53),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5051 u53 53),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5765 u45 45) u106 106),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3071,(R (R Z7276 u52 52) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R Z571 u28 28),(R Z4627 u45 45),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u121 Z1276 121),(R Z5334 u29 29),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2074,(R (R u61 (R Z6443 u52 52) 61) u116 116),Z2074,Z2074⟩,⟨Z3471,(R (R Z7610 u52 52) u116 116),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z716 7),(R Z4809 u53 53),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1558,(R Z5482 u45 45),Z1558,Z1558⟩,⟨(R Z2345 u125 125),Z6823,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z774,(R Z4841 u45 45),Z774,Z774⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5529 u29 29),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2438 107),(R (R Z6872 u52 52) u116 116),(R u107 Z2438 107),(R u107 Z2438 107)⟩⟩,⟨⟨Z288,Z4114,Z288,Z288⟩,⟨Z935,(R Z4976 u29 29),Z935,Z935⟩,⟨Z1825,Z5656,Z1825,Z1825⟩,⟨Z2757,Z7079,Z2757,Z2757⟩⟩,⟨⟨Z450,(R Z4439 u45 45),Z450,Z450⟩,⟨(R u7 Z1141 7),(R (R Z5231 u29 29) u53 53),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1987 7),(R (R Z5833 u45 45) u53 53),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3325,Z7336,Z3325,Z3325⟩⟩,⟨⟨Z631,(R Z4695 u53 53),Z631,Z631⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R Z5363 u106 106),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨(R u107 Z2217 107),Z6723,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3550,Z7719,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3955,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z801,(R Z4866 u106 106),Z801,Z801⟩,⟨(R u1 Z1672 1),(R (R Z5560 u29 29) u45 45),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2481,Z6924,Z2481,Z2481⟩⟩,⟨⟨(R u7 Z317 7),Z4231,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u92 (R u84 Z1010 84) 92),Z4999,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R Z1868 u116 116),Z5691,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2855,(R (R Z7165 u52 52) u116 116),Z2855,Z2855⟩⟩,⟨⟨(R Z489 u106 106),(R Z4498 u53 53),(R Z489 u106 106),(R Z489 u106 106)⟩,⟨Z1186,Z5265,Z1186,Z1186⟩,⟨(R u71 Z2023 71),(R u61 Z6003 61),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3382,Z7404,Z3382,Z3382⟩⟩,⟨⟨(R Z673 u30 30),(R Z4747 u53 53),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u92 Z1439 92),(R Z5394 u45 45),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨Z2257,Z6757,Z2257,Z2257⟩,⟨Z3618,Z7823,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4021,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z854 65),Z4921,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1726,(R Z5594 u53 53),Z1726,Z1726⟩,⟨(R u121 Z2538 121),Z6964,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4285,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1073 u69 69),(R Z5030 u45 45),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R Z1919 u69 69),(R Z5730 u45 45),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7231,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z546,(R Z4563 u106 106),Z546,Z546⟩,⟨Z1222,(R Z5299 u53 53),Z1222,Z1222⟩,⟨Z2058,(R u61 Z6215 61),Z2058,Z2058⟩,⟨Z3439,Z7494,Z3439,Z3439⟩⟩,⟨⟨Z695,Z4786,Z695,Z695⟩,⟨(R Z1499 u125 125),(R Z5424 u29 29),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2294 u106 106),Z6800,(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3677⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4071,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z894 84),Z4945,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1764 u106 106),(R Z5625 u45 45),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z7033,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩⟩,⟨⟨Z386,(R Z4377 u29 29),Z386,Z386⟩,⟨Z1107,Z5197,Z1107,Z1107⟩,⟨Z1954,(R Z5771 u106 106),Z1954,Z1954⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z7288 u52 52) u116 116),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z577,(R Z4638 u45 45),Z577,Z577⟩,⟨Z1282,Z5340,Z1282,Z1282⟩,⟨Z2078,(R u61 Z6611 61),Z2078,Z2078⟩,⟨Z3491,Z7617,Z3491,Z3491⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4816 u29 29) u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1579 u29 29) u63 63),(R Z5503 u53 53),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨(R u126 Z2382 126),Z6835,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3861,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z780,Z4847,Z780,Z780⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5535 u29 29),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2443 127),Z6880,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨Z292,(R Z4197 u29 29),Z292,Z292⟩,⟨(R u84 Z945 84),(R Z4981 u106 106),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1833,(R Z5665 u106 106),Z1833,Z1833⟩,⟨(R (R Z2766 u118 118) u125 125),(R (R Z7105 u52 52) u116 116),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z459,Z4451,Z459,Z459⟩,⟨(R u7 Z1148 7),Z5240,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1995 7),Z5841,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3335,Z7349,Z3335,Z3335⟩⟩,⟨⟨Z641,(R Z4714 u53 53),Z641,Z641⟩,⟨Z1379,(R Z5369 u53 53),Z1379,Z1379⟩,⟨(R u107 Z2226 107),Z6728,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3568,Z7777,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3983,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z806,(R Z4880 u45 45),Z806,Z806⟩,⟨(R u65 Z1695 65),(R Z5566 u29 29),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2487,Z6928,Z2487,Z2487⟩⟩,⟨⟨(R u71 Z322 71),Z4247,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1044 u29 29),Z5005,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z1893 u45 45),(R Z5703 u53 53),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u127 Z2862 127),Z7176,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z493,(R Z4515 u106 106),Z493,Z493⟩,⟨(R Z1203 u20 20),(R (R Z5273 u53 53) u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2036,(R (R u61 (R Z6023 u52 52) 61) u116 116),Z2036,Z2036⟩,⟨Z3388,(R (R Z7432 u52 52) u116 116),Z3388,Z3388⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4770 u29 29),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1475,(R Z5399 u53 53),Z1475,Z1475⟩,⟨Z2261,Z6767,Z2261,Z2261⟩,⟨Z3642,(R (R Z7830 u52 52) u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4027,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z869,(R Z4927 u106 106),Z869,Z869⟩,⟨Z1739,Z5601,Z1739,Z1739⟩,⟨(R u121 Z2547 121),Z6976,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4294,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1077,Z5036,Z1077,Z1077⟩,⟨(R Z1923 u69 69),Z5741,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R Z7246 u52 52) u116 116),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z551,(R (R Z4575 u53 53) u106 106),Z551,Z551⟩,⟨(R u84 Z1226 84),(R Z5317 u106 106),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2064,(R u61 Z6299 61),Z2064,Z2064⟩,⟨Z3446,(R (R Z7550 u52 52) u116 116),Z3446,Z3446⟩⟩,⟨⟨Z701,(R Z4791 u45 45),Z701,Z701⟩,⟨(R u126 Z1536 126),(R Z5433 u106 106),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2328,Z6809,Z2328,Z2328⟩,Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4082 u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z901 84),Z4950,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1787 u43 43),(R Z5630 u45 45),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2632,(R (R Z7051 u52 52) u116 116),Z2632,Z2632⟩⟩,⟨⟨(R u65 Z415 65),(R Z4399 u29 29),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1114,Z5202,Z1114,Z1114⟩,⟨Z1961,(R Z5777 u106 106),Z1961,Z1961⟩,⟨(R u127 Z3257 127),Z7300,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u92 Z586 92),Z4651,(R u92 Z586 92),(R u92 Z586 92)⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),Z5345,(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨Z2082,(R (R u61 (R Z6667 u52 52) 61) u116 116),Z2082,Z2082⟩,⟨Z3505,(R (R Z7628 u52 52) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4822 u29 29) u53 53),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u127 Z1586 127),(R (R Z5511 u29 29) u106 106),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u126 Z2394 126),(R (R Z6854 u52 52) u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3824,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z748 71),(R Z4830 u45 45),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u127 Z1594 127),(R Z5519 u29 29),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u107 Z2428 107),(R (R Z6861 u52 52) u116 116),(R u107 Z2428 107),(R u107 Z2428 107)⟩⟩,⟨⟨Z268,Z4095,Z268,Z268⟩,⟨(R u84 Z906 84),(R Z4967 u29 29),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u107 Z1799 107),(R Z5639 u53 53),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2652,Z7064,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z427 65),(R Z4414 u29 29),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1126 u118 118),(R Z5218 u53 53),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z1973 u118 118),(R (R Z5819 u45 45) u53 53),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z7313,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨Z599,Z4666,Z599,Z599⟩,⟨(R u92 Z1326 92),(R Z5353 u106 106),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R u121 Z2128 121),(R (R u61 (R Z6703 u52 52) 61) u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3530,Z7672,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3868,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z791,(R Z4855 u53 53),Z791,Z791⟩,⟨(R u92 Z1644 92),(R (R (R Z5543 u29 29) u45 45) u106 106),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨Z2463,(R (R Z6899 u52 52) u116 116),Z2463,Z2463⟩⟩,⟨⟨(R Z297 u69 69),(R Z4213 u106 106),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z958,Z4989,Z958,Z958⟩,⟨Z1849,(R Z5681 u45 45),Z1849,Z1849⟩,⟨Z2831,Z7145,Z2831,Z2831⟩⟩,⟨⟨Z472,(R Z4474 u106 106),Z472,Z472⟩,⟨(R u71 Z1167 71),Z5251,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2012 71),Z5860,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3353,Z7377,Z3353,Z3353⟩⟩,⟨⟨(R Z650 u69 69),Z4735,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z5376 u106 106),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R (R u107 Z2240 107) u123 123),Z6740,(R (R u107 Z2240 107) u123 123),(R (R u107 Z2240 107) u123 123)⟩,⟨Z3579,Z7797,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3998,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u1 Z814 1),Z4886,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1704 65),(R Z5574 u29 29),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2498,Z6940,Z2498,Z2498⟩⟩,⟨⟨(R u71 Z331 71),Z4267,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1054,(R (R Z5013 u45 45) u106 106),Z1054,Z1054⟩,⟨Z1902,(R (R Z5713 u53 53) u106 106),Z1902,Z1902⟩,⟨(R u127 Z2868 127),Z7189,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4537 u53 53),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1212,(R Z5287 u45 45),Z1212,Z1212⟩,⟨Z2046,(R u61 Z6083 61),Z2046,Z2046⟩,⟨Z3425,Z7469,Z3425,Z3425⟩⟩,⟨⟨Z684,(R Z4776 u45 45),Z684,Z684⟩,⟨Z1485,Z5406,Z1485,Z1485⟩,⟨(R u107 Z2276 107),Z6785,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3656,(R (R Z7851 u52 52) u116 116),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4042,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z883,Z4934,Z883,Z883⟩,⟨Z1754,(R (R Z5609 u45 45) u106 106),Z1754,Z1754⟩,⟨Z2560,(R (R Z7014 u52 52) u116 116),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z363 71),Z4303,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5043 u53 53),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5761 u45 45) u106 106),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2962 121),Z7273,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z561,(R Z4622 u45 45),Z561,Z561⟩,⟨(R u121 Z1270 121),(R (R Z5330 u29 29) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2071,(R u61 Z6335 61),Z2071,Z2071⟩,⟨Z3458,Z7580,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z710 7),Z4797,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1546 126),(R Z5466 u106 106),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2339,(R (R Z6816 u52 52) u116 116),Z2339,Z2339⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3829,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z768,Z4835,Z768,Z768⟩,⟨Z1600,(R Z5525 u29 29),Z1600,Z1600⟩,⟨(R u107 Z2434 107),Z6866,(R u107 Z2434 107),(R u107 Z2434 107)⟩⟩,⟨⟨Z285,Z4103,Z285,Z285⟩,⟨Z910,(R Z4972 u29 29),Z910,Z910⟩,⟨Z1820,Z5650,Z1820,Z1820⟩,⟨(R (R Z2663 u116 116) u123 123),Z7075,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩⟩,⟨⟨Z436,(R Z4430 u106 106),Z436,Z436⟩,⟨(R u7 Z1135 7),(R (R Z5227 u29 29) u45 45),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1981 7),(R Z5825 u45 45),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3321,Z7328,Z3321,Z3321⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),Z4682,(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨Z1358,(R Z5359 u53 53),Z1358,Z1358⟩,⟨(R (R Z2160 u41 41) u58 58),Z6718,(R (R Z2160 u41 41) u58 58),(R (R Z2160 u41 41) u58 58)⟩,⟨Z3545,Z7708,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3899,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z798,(R Z4862 u106 106),Z798,Z798⟩,⟨Z1659,(R (R Z5548 u29 29) u106 106),Z1659,Z1659⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z6915 u52 52) u116 116),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4223 u45 45),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u92 (R u84 Z1004 84) 92),Z4995,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨Z1862,Z5687,Z1862,Z1862⟩,⟨Z2852,(R (R Z7156 u52 52) u116 116),Z2852,Z2852⟩⟩,⟨⟨Z483,Z4486,Z483,Z483⟩,⟨(R u71 Z1174 71),(R Z5260 u45 45),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2019 71),(R u61 Z5971 61),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3372,(R (R Z7386 u52 52) u116 116),Z3372,Z3372⟩⟩,⟨⟨Z654,(R Z4743 u45 45),Z654,Z654⟩,⟨(R u92 (R u84 Z1435 84) 92),(R Z5390 u45 45),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2254,(R (R Z6746 u52 52) u116 116),Z2254,Z2254⟩,⟨Z3615,(R (R Z7815 u52 52) u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4010 u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z843 65),Z4892,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1720,(R Z5584 u29 29),Z1720,Z1720⟩,⟨(R Z2505 u128 128),(R (R Z6944 u52 52) u116 116),(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4275 u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1067,(R Z5018 u106 106),Z1067,Z1067⟩,⟨Z1909,(R Z5726 u45 45),Z1909,Z1909⟩,⟨Z2888,Z7208,Z2888,Z2888⟩⟩,⟨⟨(R u107 Z532 107),(R (R Z4558 u45 45) u106 106),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u84 Z1219 84),(R Z5294 u53 53),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2052,(R u61 Z6151 61),Z2052,Z2052⟩,⟨Z3433,(R (R Z7484 u52 52) u116 116),Z3433,Z3433⟩⟩,⟨⟨Z691,Z4781,Z691,Z691⟩,⟨(R Z1496 u125 125),Z5415,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2286,Z6789,Z2286,Z2286⟩,Z3672⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4059,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z888 u20 20),Z4941,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1761,(R (R Z5613 u53 53) u106 106),Z1761,Z1761⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z7025 u52 52) u116 116),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z368 71),Z4363,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1103,(R Z5052 u53 53),Z1103,Z1103⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5766 u45 45) u106 106),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),Z7279,(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4630 u45 45),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u121 Z1277 121),(R (R Z5336 u29 29) u53 53),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2075,(R u61 Z6475 61),Z2075,Z2075⟩,⟨Z3472,Z7612,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z719 7),(R Z4813 u29 29),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1559,(R (R Z5484 u45 45) u53 53),Z1559,Z1559⟩,⟨(R Z2346 u125 125),Z6831,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3858,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z777,Z4842,Z777,Z777⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5530 u29 29),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u127 (R u107 Z2439 107) 127),(R (R Z6876 u52 52) u116 116),(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩⟩,⟨⟨Z289,Z4115,Z289,Z289⟩,⟨(R Z938 u20 20),(R Z4977 u29 29),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1827,Z5657,Z1827,Z1827⟩,⟨Z2758,(R (R Z7080 u52 52) u116 116),Z2758,Z2758⟩⟩,⟨⟨Z452,Z4443,Z452,Z452⟩,⟨(R u7 Z1143 7),(R Z5233 u29 29),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1990 7),(R Z5835 u45 45),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3326,Z7338,Z3326,Z3326⟩⟩,⟨⟨Z632,Z4699,Z632,Z632⟩,⟨(R u92 Z1368 92),(R Z5365 u45 45),(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨(R u107 Z2219 107),Z6724,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3563,(R (R Z7725 u52 52) u116 116),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3974,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z802,(R Z4876 u45 45),Z802,Z802⟩,⟨(R u65 Z1689 65),(R (R (R Z5562 u29 29) u45 45) u53 53),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2482,Z6925,Z2482,Z2482⟩⟩,⟨⟨(R u71 Z319 71),Z4235,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u92 (R u84 Z1013 84) 92),Z5000,(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R Z1869 u116 116),(R Z5694 u53 53),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u127 Z2856 127),(R (R Z7168 u52 52) u116 116),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R Z490 u106 106),Z4502,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1191,(R (R Z5269 u45 45) u106 106),Z1191,Z1191⟩,⟨Z2030,(R u61 Z6007 61),Z2030,Z2030⟩,⟨Z3384,Z7406,Z3384,Z3384⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4748,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u92 (R u84 Z1440 84) 92),(R Z5395 u45 45),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2258,Z6760,Z2258,Z2258⟩,⟨Z3619,Z7824,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4022,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z856 65),(R Z4923 u29 29),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1729,Z5596,Z1729,Z1729⟩,⟨(R u121 Z2541 121),Z6966,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4286,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1074 u69 69),(R (R Z5032 u45 45) u53 53),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R Z1920 u69 69),(R Z5734 u53 53),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7234,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z547,(R Z4566 u106 106),Z547,Z547⟩,⟨Z1223,Z5301,Z1223,Z1223⟩,⟨Z2059,(R u61 Z6247 61),Z2059,Z2059⟩,⟨Z3441,(R (R Z7510 u52 52) u116 116),Z3441,Z3441⟩⟩,⟨⟨Z696,Z4787,Z696,Z696⟩,⟨(R u126 Z1530 126),(R Z5425 u29 29),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2323,Z6802,Z2323,Z2323⟩,Z3691⟩⟩,⟨⟨⟨Z189,Z4074,Z189,Z189⟩,⟨Z895,Z4946,Z895,Z895⟩,⟨Z1765,(R Z5626 u45 45),Z1765,Z1765⟩,⟨(R (R Z2611 u118 118) u122 122),Z7038,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4379 u29 29),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1108,(R Z5198 u106 106),Z1108,Z1108⟩,⟨Z1955,(R Z5772 u106 106),Z1955,Z1955⟩,⟨(R (R (R (R Z3118 u116 116) u122 122) u123 123) u128 128),(R (R Z7290 u52 52) u116 116),(R (R (R (R Z3118 u116 116) u122 122) u123 123) u128 128),(R (R (R (R Z3118 u116 116) u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u92 Z578 92),(R Z4639 u45 45),(R u92 Z578 92),(R u92 Z578 92)⟩,⟨Z1288,Z5341,Z1288,Z1288⟩,⟨Z2079,(R (R u61 (R Z6623 u52 52) 61) u116 116),Z2079,Z2079⟩,⟨Z3498,Z7619,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4818 u29 29) u45 45),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u127 Z1583 127),(R Z5504 u53 53),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u126 Z2384 126),(R (R Z6837 u52 52) u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3862,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z783,(R Z4849 u106 106),Z783,Z783⟩,⟨(R u92 Z1633 92),(R Z5536 u29 29),(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨(R u127 (R u107 Z2444 107) 127),(R (R Z6881 u52 52) u116 116),(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩⟩,⟨⟨Z293,(R Z4199 u29 29),Z293,Z293⟩,⟨(R u84 Z947 84),(R Z4983 u45 45),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1836,(R (R Z5668 u53 53) u106 106),Z1836,Z1836⟩,⟨(R (R Z2767 u118 118) u125 125),Z7124,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z461,(R Z4455 u53 53),Z461,Z461⟩,⟨(R u7 Z1149 7),Z5244,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1996 7),(R Z5848 u53 53),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3337,Z7366,Z3337,Z3337⟩⟩,⟨⟨Z644,(R Z4715 u53 53),Z644,Z644⟩,⟨(R Z1393 u123 123),Z5370,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u107 Z2233 107),(R (R Z6729 u52 52) u116 116),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3569,(R (R Z7780 u52 52) u116 116),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3985,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z807,(R Z4881 u45 45),Z807,Z807⟩,⟨(R u65 Z1698 65),(R (R Z5568 u29 29) u53 53),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2489,Z6931,Z2489,Z2489⟩⟩,⟨⟨(R u71 Z327 71),(R Z4259 u29 29),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1048 u29 29) u53 53),Z5006,(R (R Z1048 u29 29) u53 53),(R (R Z1048 u29 29) u53 53)⟩,⟨(R (R Z1896 u45 45) u53 53),Z5705,(R (R Z1896 u45 45) u53 53),(R (R Z1896 u45 45) u53 53)⟩,⟨Z2863,Z7179,Z2863,Z2863⟩⟩,⟨⟨Z496,(R Z4523 u45 45),Z496,Z496⟩,⟨(R Z1205 u20 20),(R Z5274 u106 106),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2038,(R u61 Z6031 61),Z2038,Z2038⟩,⟨Z3390,(R (R Z7442 u52 52) u116 116),Z3390,Z3390⟩⟩,⟨⟨Z680,Z4771,Z680,Z680⟩,⟨Z1476,Z5400,Z1476,Z1476⟩,⟨Z2262,Z6772,Z2262,Z2262⟩,⟨Z3644,(R (R Z7832 u52 52) u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z141,Z4030,Z141,Z141⟩,⟨Z871,(R Z4929 u45 45),Z871,Z871⟩,⟨Z1741,Z5602,Z1741,Z1741⟩,⟨(R u121 Z2548 121),(R (R Z6980 u52 52) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4295,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1079,(R Z5038 u53 53),Z1079,Z1079⟩,⟨Z1924,(R Z5743 u53 53),Z1924,Z1924⟩,⟨(R (R Z2927 u116 116) u118 118),Z7261,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨Z553,(R Z4578 u106 106),Z553,Z553⟩,⟨(R u84 Z1227 84),Z5320,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2067,(R u61 Z6307 61),Z2067,Z2067⟩,⟨Z3452,Z7553,Z3452,Z3452⟩⟩,⟨⟨Z702,Z4792,Z702,Z702⟩,⟨(R u126 Z1541 126),(R Z5439 u53 53),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2330,Z6810,Z2330,Z2330⟩,Z3712⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4083 u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z902 84),(R Z4956 u106 106),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1788,Z5632,Z1788,Z1788⟩,⟨(R (R (R Z2634 u49 49) u52 52) u59 59),Z7056,(R (R (R Z2634 u49 49) u52 52) u59 59),(R (R (R Z2634 u49 49) u52 52) u59 59)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4402 u29 29),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1116,(R Z5204 u53 53),Z1116,Z1116⟩,⟨Z1963,(R (R Z5783 u53 53) u106 106),Z1963,Z1963⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),Z7301,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u92 Z588 92),Z4654,(R u92 Z588 92),(R u92 Z588 92)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5346,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R u61 Z6675 61),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3519,(R (R Z7641 u52 52) u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z740 71),(R Z4823 u29 29),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u127 Z1588 127),(R (R Z5513 u29 29) u45 45),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2396 u106 106),Z6856,(R Z2396 u106 106),(R Z2396 u106 106)⟩,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3825,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z749 71),Z4831,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u127 Z1595 127),(R Z5521 u29 29),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u127 Z2430 127),Z6863,(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨Z269,Z4097,Z269,Z269⟩,⟨Z907,(R Z4968 u29 29),Z907,Z907⟩,⟨Z1814,Z5640,Z1814,Z1814⟩,⟨Z2658,(R (R Z7066 u52 52) u116 116),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z428 65),(R Z4415 u29 29),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1127 u118 118),(R Z5223 u29 29),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z1974 u118 118),(R Z5820 u45 45),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3317,Z7316,Z3317,Z3317⟩⟩,⟨⟨(R Z620 u29 29),Z4667,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u92 Z1328 92),(R Z5355 u45 45),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2151,Z6713,Z2151,Z2151⟩,⟨Z3531,Z7674,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3875,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z794,Z4857,Z794,Z794⟩,⟨Z1646,(R (R Z5544 u29 29) u106 106),Z1646,Z1646⟩,⟨Z2472,Z6910,Z2472,Z2472⟩⟩,⟨⟨(R Z298 u69 69),(R Z4214 u106 106),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z969,Z4991,Z969,Z969⟩,⟨Z1851,(R (R Z5683 u45 45) u53 53),Z1851,Z1851⟩,⟨Z2832,Z7148,Z2832,Z2832⟩⟩,⟨⟨Z477,(R Z4481 u45 45),Z477,Z477⟩,⟨(R u71 Z1169 71),(R Z5254 u53 53),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2013 71),(R Z5869 u53 53),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3355,Z7378,Z3355,Z3355⟩⟩,⟨⟨(R Z651 u69 69),(R Z4737 u29 29),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R (R Z5378 u53 53) u106 106),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R (R u107 Z2241 107) u123 123),Z6741,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3606,(R (R Z7801 u52 52) u116 116),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3999,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u1 Z817 1),Z4887,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1706,(R Z5575 u29 29),Z1706,Z1706⟩,⟨(R Z2501 u128 128),Z6941,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u71 Z332 71),Z4271,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1056,(R Z5014 u106 106),Z1056,Z1056⟩,⟨Z1903,(R Z5714 u106 106),Z1903,Z1903⟩,⟨(R u127 Z2869 127),Z7195,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4539 u53 53),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u84 Z1213 84),(R (R Z5288 u45 45) u53 53),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2047,(R (R u61 (R Z6095 u52 52) 61) u116 116),Z2047,Z2047⟩,⟨Z3427,Z7470,Z3427,Z3427⟩⟩,⟨⟨Z685,Z4777,Z685,Z685⟩,⟨Z1487,(R Z5408 u53 53),Z1487,Z1487⟩,⟨(R u107 Z2277 107),Z6786,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3663⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4054,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z884,Z4935,Z884,Z884⟩,⟨Z1757,(R Z5610 u106 106),Z1757,Z1757⟩,⟨(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),Z7017,(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z364 71),Z4306,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5044,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1947 u54 54),(R (R Z5762 u45 45) u106 106),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u121 Z2963 121),Z7274,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z564,(R Z4623 u45 45),Z564,Z564⟩,⟨(R u121 Z1271 121),(R (R Z5332 u29 29) u45 45),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2072,(R (R u61 (R Z6343 u52 52) 61) u116 116),Z2072,Z2072⟩,⟨Z3469,Z7581,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z713 7),Z4800,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1547,(R Z5468 u106 106),Z1547,Z1547⟩,⟨(R Z2342 u125 125),Z6818,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3830,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z770,Z4836,Z770,Z770⟩,⟨Z1606,(R Z5526 u29 29),Z1606,Z1606⟩,⟨(R u127 Z2435 127),(R (R Z6867 u52 52) u116 116),(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨Z286,(R Z4107 u53 53),Z286,Z286⟩,⟨Z915,(R Z4973 u29 29),Z915,Z915⟩,⟨Z1822,(R Z5653 u106 106),Z1822,Z1822⟩,⟨(R (R Z2664 u116 116) u123 123),Z7077,(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩⟩,⟨⟨Z440,(R Z4431 u106 106),Z440,Z440⟩,⟨(R u7 Z1137 7),(R Z5228 u29 29),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1984 7),(R Z5826 u45 45),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3322,Z7332,Z3322,Z3322⟩⟩,⟨⟨Z628,Z4683,Z628,Z628⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),Z5360,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),Z6719,(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,⟨Z3546,(R (R Z7710 u52 52) u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3935 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z799,(R (R Z4864 u53 53) u106 106),Z799,Z799⟩,⟨(R u1 Z1663 1),(R (R Z5549 u29 29) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2479 u64 64),Z6919,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u7 Z315 7),Z4226,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u92 (R u84 Z1007 84) 92),Z4996,(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨Z1866,(R Z5689 u53 53),Z1866,Z1866⟩,⟨(R u127 Z2853 127),(R (R Z7161 u52 52) u116 116),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z487,Z4490,Z487,Z487⟩,⟨(R u71 Z1175 71),Z5261,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2021 71),(R u61 Z5983 61),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3373,Z7392,Z3373,Z3373⟩⟩,⟨⟨Z657,Z4744,Z657,Z657⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z5391 u45 45),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z2255,Z6749,Z2255,Z2255⟩,⟨Z3616,(R (R Z7817 u52 52) u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4018 u45 45),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z845 65),(R Z4898 u53 53),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1723,(R Z5588 u106 106),Z1723,Z1723⟩,⟨(R Z2506 u128 128),Z6951,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4282 u45 45),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1070 u69 69),(R Z5019 u106 106),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1911,(R (R Z5728 u45 45) u53 53),Z1911,Z1911⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7211,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4559 u45 45) u106 106),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u84 Z1220 84),Z5295,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2055,(R u61 Z6155 61),Z2055,Z2055⟩,⟨Z3434,(R (R Z7486 u52 52) u116 116),Z3434,Z3434⟩⟩,⟨⟨Z692,Z4782,Z692,Z692⟩,⟨(R Z1497 u125 125),(R Z5420 u29 29),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2287,(R (R Z6791 u52 52) u116 116),Z2287,Z2287⟩,Z3674⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4062,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z891 84),(R Z4942 u106 106),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1762 u106 106),(R Z5614 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2596,Z7031,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z369 71),(R Z4371 u29 29),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1104,Z5054,Z1104,Z1104⟩,⟨Z1951,(R Z5768 u106 106),Z1951,Z1951⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),(R (R Z7285 u52 52) u116 116),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z574,(R Z4631 u45 45),Z574,Z574⟩,⟨(R u121 Z1279 121),(R Z5337 u29 29),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2076,(R u61 Z6515 61),Z2076,Z2076⟩,⟨Z3488,Z7613,Z3488,Z3488⟩⟩,⟨⟨(R u7 Z720 7),(R Z4814 u29 29),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1574 u29 29),(R Z5490 u53 53),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R Z2347 u125 125),Z6832,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3859,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z778,Z4843,Z778,Z778⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5532 u29 29) u106 106),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u107 Z2440 107),Z6878,(R u107 Z2440 107),(R u107 Z2440 107)⟩⟩,⟨⟨Z290,Z4190,Z290,Z290⟩,⟨(R Z940 u20 20),Z4979,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1829,Z5661,Z1829,Z1829⟩,⟨Z2761,(R (R Z7093 u52 52) u116 116),Z2761,Z2761⟩⟩,⟨⟨Z453,Z4447,Z453,Z453⟩,⟨(R u7 Z1145 7),(R Z5237 u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1992 7),(R Z5839 u53 53),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3327,Z7339,Z3327,Z3327⟩⟩,⟨⟨Z635,Z4702,Z635,Z635⟩,⟨(R u92 Z1372 92),Z5366,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R u107 Z2220 107),Z6725,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3564,Z7727,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3975,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z804,(R Z4877 u45 45),Z804,Z804⟩,⟨(R u65 Z1692 65),(R (R Z5563 u29 29) u45 45),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2484,Z6926,Z2484,Z2484⟩⟩,⟨⟨(R u71 Z320 71),(R Z4239 u53 53),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5002 u106 106),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z1870 u116 116),Z5696,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u127 Z2859 127),(R (R Z7170 u52 52) u116 116),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R Z491 u106 106),Z4506,(R Z491 u106 106),(R Z491 u106 106)⟩,⟨Z1197,(R Z5270 u106 106),Z1197,Z1197⟩,⟨Z2033,(R u61 Z6011 61),Z2033,Z2033⟩,⟨Z3385,(R (R Z7409 u52 52) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4749,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u92 Z1443 92),Z5397,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2259,(R (R Z6762 u52 52) u116 116),Z2259,Z2259⟩,⟨Z3620,(R (R Z7825 u52 52) u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4023,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z859,Z4924,Z859,Z859⟩,⟨Z1731,(R Z5598 u106 106),Z1731,Z1731⟩,⟨(R u121 Z2542 121),Z6967,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4287,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1075 u69 69),(R Z5033 u45 45),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R Z1921 u69 69),Z5736,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2914,Z7241,Z2914,Z2914⟩⟩,⟨⟨Z548,(R Z4567 u106 106),Z548,Z548⟩,⟨Z1224,(R Z5308 u53 53),Z1224,Z1224⟩,⟨Z2061,(R u61 Z6267 61),Z2061,Z2061⟩,⟨Z3443,(R (R Z7520 u52 52) u116 116),Z3443,Z3443⟩⟩,⟨⟨Z699,Z4788,Z699,Z699⟩,⟨(R u126 Z1533 126),(R (R Z5427 u29 29) u53 53),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2325,(R (R Z6804 u52 52) u116 116),Z2325,Z2325⟩,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4078,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z897,(R Z4948 u53 53),Z897,Z897⟩,⟨Z1768,(R (R Z5628 u45 45) u53 53),Z1768,Z1768⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z7048,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4383 u29 29) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1110,(R Z5200 u45 45),Z1110,Z1110⟩,⟨Z1957,(R (R Z5775 u53 53) u106 106),Z1957,Z1957⟩,⟨(R u126 Z3209 126),Z7295,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u92 Z582 92),(R Z4642 u45 45),(R u92 Z582 92),(R u92 Z582 92)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R Z5342 u106 106),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2080,(R u61 Z6639 61),Z2080,Z2080⟩,⟨Z3500,(R (R Z7625 u52 52) u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z733 71),(R Z4819 u29 29),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1584,(R Z5509 u29 29),Z1584,Z1584⟩,⟨(R u126 Z2388 126),Z6849,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3863,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z785,(R Z4851 u45 45),Z785,Z785⟩,⟨Z1635,(R (R Z5538 u29 29) u53 53),Z1635,Z1635⟩,⟨(R u127 (R u107 Z2446 107) 127),(R (R Z6883 u52 52) u116 116),(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩⟩,⟨⟨(R Z294 u69 69),Z4203,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u84 Z948 84),Z4985,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1844 u52 52),(R Z5669 u106 106),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R (R Z2769 u118 118) u125 125),(R (R Z7126 u52 52) u116 116),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z462,Z4462,Z462,Z462⟩,⟨(R u71 Z1158 71),Z5245,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1997 7),Z5850,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3339,Z7367,Z3339,Z3339⟩⟩,⟨⟨(R Z646 u69 69),Z4722,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u92 (R u84 Z1422 84) 92),Z5371,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R (R u107 Z2236 107) u123 123),Z6731,(R (R u107 Z2236 107) u123 123),(R (R u107 Z2236 107) u123 123)⟩,⟨Z3570,Z7783,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3986,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z808,Z4883,Z808,Z808⟩,⟨(R u65 Z1700 65),(R Z5569 u29 29),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2491,Z6935,Z2491,Z2491⟩⟩,⟨⟨(R u71 Z328 71),Z4262,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1049 u29 29) u53 53),(R Z5008 u53 53),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨Z1898,(R (R Z5709 u45 45) u106 106),Z1898,Z1898⟩,⟨Z2864,Z7181,Z2864,Z2864⟩⟩,⟨⟨Z499,Z4530,Z499,Z499⟩,⟨Z1206,(R Z5275 u106 106),Z1206,Z1206⟩,⟨Z2041,(R u61 Z6043 61),Z2041,Z2041⟩,⟨Z3413,(R (R Z7459 u52 52) u116 116),Z3413,Z3413⟩⟩,⟨⟨Z681,Z4772,Z681,Z681⟩,⟨Z1478,Z5401,Z1478,Z1478⟩,⟨(R u107 Z2273 107),Z6773,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3645,(R (R Z7838 u52 52) u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z156,(R Z4034 u53 53),Z156,Z156⟩,⟨Z873,Z4930,Z873,Z873⟩,⟨Z1744,(R Z5604 u53 53),Z1744,Z1744⟩,⟨(R u121 Z2550 121),(R (R Z6990 u52 52) u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4297 u53 53),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1082,Z5039,Z1082,Z1082⟩,⟨Z1925,(R Z5747 u53 53),Z1925,Z1925⟩,⟨(R (R Z2928 u118 118) u128 128),Z7262,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z555,(R Z4579 u106 106),Z555,Z555⟩,⟨Z1228,(R Z5327 u29 29),Z1228,Z1228⟩,⟨Z2068,(R u61 Z6319 61),Z2068,Z2068⟩,⟨Z3454,Z7561,Z3454,Z3454⟩⟩,⟨⟨Z703,Z4793,Z703,Z703⟩,⟨(R u126 Z1542 126),(R Z5450 u53 53),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2332,Z6811,Z2332,Z2332⟩,Z3713⟩⟩,⟨⟨⟨Z247,(R Z4090 u45 45),Z247,Z247⟩,⟨(R u84 Z903 84),(R Z4962 u53 53),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1791 u43 43),(R Z5634 u53 53),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R (R Z2635 u49 49) u52 52) u59 59),Z7060,(R (R (R Z2635 u49 49) u52 52) u59 59),(R (R (R Z2635 u49 49) u52 52) u59 59)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4403 u29 29),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1119,Z5205,Z1119,Z1119⟩,⟨Z1965,(R (R Z5784 u53 53) u106 106),Z1965,Z1965⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),Z7302,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u92 Z589 92),Z4655,(R u92 Z589 92),(R u92 Z589 92)⟩,⟨(R u92 Z1316 92),(R Z5348 u53 53),(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R u61 Z6679 61),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3521,Z7656,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z742 71),(R Z4824 u29 29),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u127 Z1589 127),(R Z5514 u29 29),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2401,Z6857,Z2401,Z2401⟩,Z3784⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32077 ok32077)
