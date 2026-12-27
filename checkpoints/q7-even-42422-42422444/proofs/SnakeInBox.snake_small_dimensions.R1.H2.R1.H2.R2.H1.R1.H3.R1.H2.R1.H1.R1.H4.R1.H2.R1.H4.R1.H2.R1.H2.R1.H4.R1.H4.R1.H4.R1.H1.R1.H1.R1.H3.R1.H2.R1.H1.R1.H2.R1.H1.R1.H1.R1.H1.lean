import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s23152 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 105562176831552) (lf 90117) (lf 90117)) (node (lf 12013838499) (lf 119858981978166) (lf 12013838499) (lf 12013838499)) (node (lf 44535120437257) (lf 114359142055956) (lf 44535120437257) (lf 44535120437257)) (lf 16040706222)) (node (node (lf 1400971) (lf 94568200896536) (lf 1400971) (lf 1400971)) (node (lf 90068884478223274941366282) (lf 116561118134336) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 123709085556937) (lf 127554758180906) (lf 123709085556937) (lf 123709085556937)) (lf 3514795)) (node (node (lf 7748434236364146507923) (lf 7379517379178834346028) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388643) (lf 981896876067078220) (lf 12282388643) (lf 12282388643)) (lf 1810651) (lf 3522881)) (node (node (lf 14698111123) (lf 864790092957876276) (lf 14698111123) (lf 14698111123)) (node (lf 106115557105825) (lf 126458870415456) (lf 106115557105825) (lf 106115557105825)) (lf 7047258211) (lf 1026904286984699928))) (node (node (node (lf 1335431) (lf 1035940073541779532) (lf 1335431) (lf 1335431)) (node (lf 99517413499043) (lf 954868679756480570) (lf 99517413499043) (lf 99517413499043)) (node (lf 120410416455883) (lf 122055857782806) (lf 120410416455883) (lf 120410416455883)) (lf 8523817079)) (node (node (lf 1187975) (lf 8486367048604578218008) (lf 1187975) (lf 1187975)) (node (lf 3020201997) (lf 125357211287616) (lf 3020201997) (lf 3020201997)) (node (lf 14430150867) (lf 1605700) (lf 14430150867) (lf 14430150867)) (lf 3277077)) (node (node (lf 14295441557) (lf 105564659515436) (lf 14295441557) (lf 14295441557)) (node (lf 11437512780695877238806) (lf 963886875604074580) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 69825364418639) (lf 3490133)) (node (node (lf 990895282853200012) (lf 8265123228703135580212) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 14161633475) (lf 1032298) (lf 14161633475) (lf 14161633475)) (lf 125909249589412) (lf 864790093830291508))) (node (node (node (lf 2483200005) (lf 1026938371845161046) (lf 2483200005) (lf 2483200005)) (node (lf 1324087980348203042) (lf 14227767354) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 114912724033677) (lf 104464342564896) (lf 114912724033677) (lf 114912724033677)) (lf 1117028512710705334)) (node (node (lf 3288473613) (lf 8265105198911463276568) (lf 3288473613) (lf 3288473613)) (node (lf 4228243495) (lf 954873080621727816) (lf 4228243495) (lf 4228243495)) (node (lf 117112149942421) (lf 114361960628286) (lf 117112149942421) (lf 117112149942421)) (lf 3162407)) (node (node (lf 118207768879251) (lf 9150539918246993887276) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953559213) (lf 14227947604) (lf 12953559213) (lf 12953559213)) (lf 1843297) (lf 3244399)) (node (node (lf 12819112095) (lf 1008906378532044854) (lf 12819112095) (lf 12819112095)) (node (lf 125908377182403) (lf 107761266884616) (lf 125908377182403) (lf 125908377182403)) (lf 66527500755017) (lf 100064618299446))) (node (node (node (lf 1122313) (lf 15436144742) (lf 1122313) (lf 1122313)) (node (lf 15637815463) (lf 126450951569466) (lf 15637815463) (lf 15637815463)) (node (lf 7449862223) (lf 122056931524646) (lf 7449862223) (lf 7449862223)) (lf 1720444884563640414)) (node (node (lf 14027071633) (lf 9150611964845915668504) (lf 14027071633) (lf 14027071633)) (node (lf 106114751783085) (lf 125357748158536) (lf 106114751783085) (lf 106114751783085)) (node (lf 135254830145686) (lf 8781695136252470034526) (lf 135254830145686) (lf 135254830145686)) (lf 3522869)) (node (node (lf 1261025489527685128) (lf 126455380754476) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 105565935550638) (lf 136353804124246) (lf 105565935550638) (lf 105565935550638)) (lf 9445746397716005126304) (lf 3219847)) (node (node (lf 12953329823) (lf 9150485880549023481910) (lf 12953329823) (lf 12953329823)) (node (lf 5839069251) (lf 7010555458514021908492) (lf 5839069251) (lf 5839069251)) (lf 876645) (lf 105562176487482)))) (node (node (node (node (lf 286731) (lf 1116998270033264704) (lf 286731) (lf 286731)) (node (lf 15235080355) (lf 9150593966940080570422) (lf 15235080355) (lf 15235080355)) (node (lf 128107132035269) (lf 87970996813846) (lf 128107132035269) (lf 128107132035269)) (lf 974899)) (node (node (lf 81000834017446539126980612) (lf 9150395792063801491480) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 95669055742090) (lf 8486466149786613104704) (lf 95669055742090) (lf 95669055742090)) (node (lf 1008921229322191048) (lf 122057602613296) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3211529)) (node (node (lf 29138736029701) (lf 819749698637578284) (lf 29138736029701) (lf 29138736029701)) (node (lf 169328347856932) (lf 1008918475173527628) (lf 169328347856932) (lf 169328347856932)) (lf 14832804045) (lf 3211591)) (node (node (lf 12684894363) (lf 9150485879449511854132) (lf 12684894363) (lf 12684894363)) (node (lf 1153027620231151776) (lf 1117015861346893920) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 55531981545509) (lf 83571944439832))) (node (node (node (lf 1597579) (lf 13691347020) (lf 1597579) (lf 1597579)) (node (lf 11611185285) (lf 1035933474257109050) (lf 11611185285) (lf 11611185285)) (node (lf 927853687049044106) (lf 90170288537626) (lf 927853687049044106) (lf 927853687049044106)) (lf 8523800679)) (node (node (lf 1302667) (lf 7822320290746845429784) (lf 1302667) (lf 1302667)) (node (lf 792728653582860428) (lf 1035933475868033088) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698602707) (lf 1654858) (lf 14698602707) (lf 14698602707)) (lf 3293463)) (node (node (lf 12147925125) (lf 8412616112101741101100) (lf 12147925125) (lf 12147925125)) (node (lf 855784546461073558) (lf 8265123246295321624660) (lf 855784546461073558) (lf 855784546461073558)) (lf 123710025195735) (lf 3391835)) (node (node (lf 2214846491) (lf 1008905281033994292) (lf 2214846491) (lf 2214846491)) (node (lf 46734143692867) (lf 81372987424776) (lf 46734143692867) (lf 46734143692867)) (lf 7449944167) (lf 954862086109429812))) (node (node (node (lf 11074084997) (lf 117656804900950) (lf 11074084997) (lf 11074084997)) (node (lf 11745419427) (lf 14362001466) (lf 11745419427) (lf 11745419427)) (node (lf 990904631520952460) (lf 91270471270436) (lf 990904631520952460) (lf 990904631520952460)) (lf 25233924214)) (node (node (lf 5435957257) (lf 963853891597418520) (lf 5435957257) (lf 5435957257)) (node (lf 12819243183) (lf 117661166649416) (lf 12819243183) (lf 12819243183)) (node (lf 117112082825364) (lf 8781695118660283990078) (lf 117112082825364) (lf 117112082825364)) (lf 3309863)) (node (node (lf 118209782210711) (lf 117659287601196) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548461) (lf 8265123247394833252438) (lf 1548461) (lf 1548461)) (lf 1585320401457250336) (lf 3391859)) (node (node (lf 14966579355) (lf 1116992771199549494) (lf 14966579355) (lf 14966579355)) (node (lf 117111478853765) (lf 122054918258696) (lf 117111478853765) (lf 117111478853765)) (lf 128108608659657) (lf 918834388602028086))) (node (node (node (lf 1188989885655154697) (lf 1117019160754192486) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 15637717129) (lf 1032250) (lf 15637717129) (lf 15637717129)) (node (lf 14966972619) (lf 8781505954281794551846) (lf 14966972619) (lf 14966972619)) (lf 17249018049)) (node (node (lf 1812127763) (lf 9150620972045170425880) (lf 1812127763) (lf 1812127763)) (node (lf 106114751766673) (lf 13422641224) (lf 106114751766673) (lf 106114751766673)) (lf 52232909840411) (lf 3522871)) (node (node (lf 88520954912905) (lf 11543756844) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015575691422) (lf 9150593986731289870426) (lf 105015575691422) (lf 105015575691422)) (lf 6913040483) (lf 3408255)) (node (node (lf 12953329809) (lf 8043735279319965663286) (lf 12953329809) (lf 12953329809)) (node (lf 1468220762757857346) (lf 1146892) (lf 1468220762757857346) (lf 1468220762757857346)) (lf 827437) (lf 116557561364538)))) (node (node (node (node (lf 9518817198302440800260) (lf 1035937874518523976) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 1351717) (lf 9150611981338590085174) (lf 1351717) (lf 1351717)) (node (lf 127557309112516) (lf 104463671476246) (lf 127557309112516) (lf 127557309112516)) (lf 2023651)) (node (node (lf 13758472325) (lf 100065759117336) (lf 13758472325) (lf 13758472325)) (node (lf 26941055131685) (lf 8265123235300205346880) (lf 26941055131685) (lf 26941055131685)) (node (lf 1008921229322158224) (lf 8781695110963702595632) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3195149)) (node (node (lf 10268876947) (lf 11543199788) (lf 10268876947) (lf 10268876947)) (node (lf 103366241173652) (lf 1026932873683042380) (lf 103366241173652) (lf 103366241173652)) (lf 53332690034775) (lf 3457353)) (node (node (lf 12684894357) (lf 112162266251316) (lf 12684894357) (lf 12684894357)) (node (lf 1597507) (lf 125352782151780) (lf 1597507) (lf 1597507)) (lf 6778560549) (lf 94567328989228))) (node (node (node (lf 7158066364012550996100) (lf 963886877550231636) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15369281669) (lf 109958276907066) (lf 15369281669) (lf 15369281669)) (node (lf 1679437) (lf 91270202834976) (lf 1679437) (lf 1679437)) (lf 7986798647)) (node (node (lf 1433735) (lf 900803496814116888) (lf 1433735) (lf 1433735)) (node (lf 1433647) (lf 7822338331533634011208) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 127557308317776) (lf 14698569875) (lf 14698569875)) (lf 3244315)) (node (node (lf 7822230218758660702340) (lf 8412634126500250615852) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1107989974220062870) (lf 123159530176596) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 123710025162911) (lf 3342687)) (node (node (lf 2080595991) (lf 126455917625396) (lf 2080595991) (lf 2080595991)) (node (lf 55531042086981) (lf 87970057289736) (lf 55531042086981) (lf 55531042086981)) (lf 9076870068535266394278) (lf 1026919680415924276))) (node (node (node (lf 13221601413) (lf 123154363039840) (lf 13221601413) (lf 13221601413)) (node (lf 15503581351) (lf 14630469690) (lf 15503581351) (lf 15503581351)) (node (lf 663631) (lf 7010555471708161441828) (lf 663631) (lf 663631)) (lf 140754200477928)) (node (node (lf 9731940489) (lf 981868288764755992) (lf 9731940489) (lf 9731940489)) (node (lf 16040452267) (lf 119860189937736) (lf 16040452267) (lf 16040452267)) (node (lf 52232641470487) (lf 127556503011396) (lf 52232641470487) (lf 52232641470487)) (lf 3178801)) (node (node (lf 7896026205551489900678) (lf 119858310889516) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 35738356211759) (lf 123159664394326) (lf 35738356211759) (lf 35738356211759)) (lf 141302345490641) (lf 3375481)) (node (node (lf 1318945) (lf 8265006136212335362102) (lf 1318945) (lf 1318945)) (node (lf 125907840311429) (lf 107761266884616) (lf 125907840311429) (lf 125907840311429)) (lf 136904835899593) (lf 981884783385329718))) (node (node (node (lf 13490135177) (lf 136348770959466) (lf 13490135177) (lf 13490135177)) (node (lf 1044931881714614408) (lf 900825487046672448) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1712209) (lf 8560289140584953397286) (lf 1712209) (lf 1712209)) (lf 3195139)) (node (node (lf 10403094675) (lf 7822230229749414133804) (lf 10403094675) (lf 10403094675)) (node (lf 3691421747) (lf 116561923440716) (lf 3691421747) (lf 3691421747)) (lf 120410684874907) (lf 3244351)) (node (node (lf 84122707067016) (lf 12080070708) (lf 84122707067016) (lf 84122707067016)) (node (lf 175926223028256) (lf 126458467762266) (lf 175926223028256) (lf 175926223028256)) (lf 7181459523) (lf 83571943604235)) (node (node (lf 8265006124671624741008) (lf 954863185017077814) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1646665) (lf 8781695091172493295628) (lf 1646665) (lf 1646665)) (lf 69826438324303) (lf 125353654517818)))) (node (node (node (node (lf 1335429) (lf 1117002667811340360) (lf 1335429) (lf 1335429)) (node (lf 10773348923200854310916) (lf 12214681654) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 127557309112456) (lf 127553416003606) (lf 127557309112456) (lf 127557309112456)) (lf 1859763)) (node (node (lf 253969) (lf 7379562404179991855128) (lf 253969) (lf 253969)) (node (lf 3020251149) (lf 123158187999296) (lf 3020251149) (lf 3020251149)) (node (lf 6107603027) (lf 127556100358206) (lf 6107603027) (lf 6107603027)) (lf 3244303)) (node (node (lf 14295408787) (lf 7896071249239915102252) (lf 14295408787) (lf 14295408787)) (node (lf 1499191) (lf 136353133035596) (lf 1499191) (lf 1499191)) (lf 53332690001951) (lf 3375445)) (node (node (lf 14832279693) (lf 8265105214304626065460) (lf 14832279693) (lf 14832279693)) (node (lf 811075) (lf 136354877866086) (lf 811075) (lf 811075)) (lf 128108474179749) (lf 1116987274916986924))) (node (node (node (lf 2483101701) (lf 1117009264881107028) (lf 2483101701) (lf 2483101701)) (node (lf 125906229436549) (lf 112157300195386) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535388872717) (lf 1310752) (lf 44535388872717) (lf 44535388872717)) (lf 16712130743)) (node (node (lf 1695919) (lf 8043735262827291246616) (lf 1695919) (lf 1695919)) (node (lf 7449485359) (lf 8265096218100487585864) (lf 7449485359) (lf 7449485359)) (node (lf 186922681647124) (lf 127558247841886) (lf 186922681647124) (lf 186922681647124)) (lf 3195173)) (node (node (lf 10256777031044749778962) (lf 918828890439909420) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 1414164371814629402) (lf 9150611997831264501844) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1008928926708973726) (lf 3514795)) (node (node (lf 6375596055) (lf 12080627764) (lf 6375596055) (lf 6375596055)) (node (lf 117111478853827) (lf 90169080578056) (lf 117111478853827) (lf 117111478853827)) (lf 1108016365720846502) (lf 12080021515))) (node (node (node (lf 7231862348606289805445) (lf 15301959780) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11879637157) (lf 125351439925306) (lf 11879637157) (lf 11879637157)) (node (lf 6375989323) (lf 114360215797796) (lf 6375989323) (lf 6375989323)) (lf 2105565)) (node (node (lf 10805715081) (lf 1008889887871205400) (lf 10805715081) (lf 10805715081)) (node (lf 11215908654132681342992) (lf 123158724870216) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 135254830145746) (lf 127557308317776) (lf 135254830145746) (lf 135254830145746)) (lf 3375413)) (node (node (lf 13745439023113) (lf 1026915280154820652) (lf 13745439023113) (lf 13745439023113)) (node (lf 96114251522628260181950494) (lf 1035945569153761366) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 141302345375905) (lf 3473785)) (node (node (lf 53330676293649) (lf 9150449851752004452406) (lf 53330676293649) (lf 53330676293649)) (node (lf 8412634141899923931268) (lf 7010501415318493364236) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1117020816129425608) (lf 12214919222))) (node (node (node (lf 352267) (lf 136348502573176) (lf 352267) (lf 352267)) (node (lf 1400875) (lf 7896161332227578953792) (lf 1400875) (lf 1400875)) (node (lf 12396644407632502292496) (lf 96768432144426) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3260675)) (node (node (lf 12013723795) (lf 9150395803058917769260) (lf 12013723795) (lf 12013723795)) (node (lf 3959873587) (lf 8412679180088710447180) (lf 3959873587) (lf 3959873587)) (lf 990912328639266970) (lf 3375425)) (node (node (lf 10404224882845061103626) (lf 8265006135112823734324) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 106115691421857) (lf 1117012562812010586) (lf 106115691421857) (lf 106115691421857)) (lf 15504007363) (lf 83571943882776)) (node (node (lf 2886000675) (lf 9150548930943806783542) (lf 2886000675) (lf 2886000675)) (node (lf 7047094345) (lf 87970862596116) (lf 7047094345) (lf 7047094345)) (lf 13503584176538181550126) (lf 9060728890))))) (node (node (node (node (node (lf 155653) (lf 105562445267008) (lf 155653) (lf 155653)) (node (lf 15235063971) (lf 9150566945342316298294) (lf 15235063971) (lf 15235063971)) (node (lf 57729259970569) (lf 122055723565076) (lf 57729259970569) (lf 57729259970569)) (lf 131407076245678)) (node (node (lf 1663115) (lf 9150359763266782461976) (lf 1663115) (lf 1663115)) (node (lf 96218878664867) (lf 954868682575216704) (lf 96218878664867) (lf 96218878664867)) (node (lf 114912724066449) (lf 114360618450986) (lf 114912724066449) (lf 114912724066449)) (lf 3547567)) (node (node (lf 1220629) (lf 8043600165833586163756) (lf 1220629) (lf 1220629)) (node (lf 12282388627) (lf 119860458373196) (lf 12282388627) (lf 12282388627)) (lf 15101305045) (lf 3547567)) (node (node (lf 981871590588432522) (lf 8265042163909842763828) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 141300197630113) (lf 15033253984) (lf 141300197630113) (lf 141300197630113)) (lf 57731139264549) (lf 1035911486239457304))) (node (node (node (lf 1597575) (lf 112159515033676) (lf 1597575) (lf 1597575)) (node (lf 125905692565667) (lf 963875879145439290) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410282221763) (lf 127553416003606) (lf 120410282221763) (lf 120410282221763)) (lf 8121147495)) (node (node (lf 1302673) (lf 864774698452910104) (lf 1302673) (lf 1302673)) (node (lf 97318390292621) (lf 1026926276613275712) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698586323) (lf 122058944790596) (lf 14698586323) (lf 14698586323)) (lf 3162391)) (node (node (lf 99516071190661) (lf 864785694911365164) (lf 99516071190661) (lf 99516071190661)) (node (lf 100617327796375) (lf 117661971955796) (lf 100617327796375) (lf 100617327796375)) (lf 69825364418591) (lf 3539285)) (node (node (lf 990895282450497676) (lf 119858847760436) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 15235375299) (lf 16644030584) (lf 15235375299) (lf 15235375299)) (lf 127558718357668) (lf 900818890580885556))) (node (node (node (lf 4630814725) (lf 1035945571099918422) (lf 4630814725) (lf 4630814725)) (node (lf 1324114368627269666) (lf 1117009263874179130) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 990906280989769924) (lf 114359947362336) (lf 990906280989769924) (lf 990906280989769924)) (lf 2039929)) (node (node (lf 5435957261) (lf 8412679151501408124952) (lf 5435957261) (lf 5435957261)) (node (lf 7449468967) (lf 8043744296414825070664) (lf 7449468967) (lf 7449468967)) (node (lf 121510330671253) (lf 122058542137406) (lf 121510330671253) (lf 121510330671253)) (lf 3211559)) (node (node (lf 100615985504407) (lf 954857687458938924) (lf 100615985504407) (lf 100615985504407)) (node (lf 1581245) (lf 1117009263874359380) (lf 1581245) (lf 1581245)) (lf 53332689952801) (lf 3285391)) (node (node (lf 14966595743) (lf 1026920777309962294) (lf 14966595743) (lf 14966595743)) (node (lf 117111747322053) (lf 111059801817096) (lf 117111747322053) (lf 117111747322053)) (lf 66527500738633) (lf 100064886734902))) (node (node (node (lf 1188963496839159812) (lf 15435874315) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 15637733513) (lf 15435874362) (lf 15637733513) (lf 15637733513)) (node (lf 14027448523) (lf 127554489745446) (lf 14027448523) (lf 14027448523)) (lf 1720444884563640382)) (node (node (lf 14027202705) (lf 1026904286380720152) (lf 14027202705) (lf 14027202705)) (node (lf 12953460911) (lf 9150611991234194735176) (lf 12953460911) (lf 12953460911)) (lf 1108007568553951382) (lf 3359031)) (node (node (lf 88520954929301) (lf 11543593004) (lf 88520954929301) (lf 88520954929301)) (node (lf 105565935550622) (lf 14362329174) (lf 105565935550622) (lf 105565935550622)) (lf 1153045214564843680) (lf 3416479)) (node (node (lf 15100813471) (lf 900819989488533558) (lf 15100813471) (lf 15100813471)) (node (lf 5839118409) (lf 96766418878476) (lf 5839118409) (lf 5839118409)) (lf 876621) (lf 105562444922938)))) (node (node (node (node (lf 548875) (lf 105562176995392) (lf 548875) (lf 548875)) (node (lf 12013887651) (lf 1008906380545622070) (lf 12013887651) (lf 12013887651)) (node (lf 114912455598217) (lf 87970996813846) (lf 114912455598217) (lf 114912455598217)) (lf 811091)) (node (node (lf 11611021453) (lf 819738698957897752) (lf 11611021453) (lf 11611021453)) (node (lf 94569476931722) (lf 963875880487796800) (lf 94569476931722) (lf 94569476931722)) (node (lf 8265082710607389065360) (lf 127555160834096) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3227913)) (node (node (lf 46732801155093) (lf 864785690750566444) (lf 46732801155093) (lf 46732801155093)) (node (lf 169328347856916) (lf 1026932872340865100) (lf 169328347856916) (lf 169328347856916)) (lf 1810645) (lf 3227975)) (node (node (lf 10403094669) (lf 900818889976905780) (lf 10403094669) (lf 10403094669)) (node (lf 9445602264933595480224) (lf 126459138850916) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 7047258181) (lf 94567328596012))) (node (node (node (lf 1335443) (lf 1117004866834595916) (lf 1335443) (lf 1335443)) (node (lf 15369347237) (lf 105560230330426) (lf 15369347237) (lf 15369347237)) (node (lf 981897982156300426) (lf 107762474844186) (lf 981897982156300426) (lf 981897982156300426)) (lf 8523800663)) (node (node (lf 1433739) (lf 7896107267041817853976) (lf 1433739) (lf 1433739)) (node (lf 846773498580123788) (lf 12885770304) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14430134467) (lf 127556905664586) (lf 14430134467) (lf 14430134467)) (lf 3408153)) (node (node (lf 14295408773) (lf 900814490588217388) (lf 14295408773) (lf 14295408773)) (node (lf 1107989974220161190) (lf 119860995244116) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 123710025195727) (lf 3211615)) (node (node (lf 2214846487) (lf 8486529193584326639668) (lf 2214846487) (lf 2214846487)) (node (lf 46734412161093) (lf 82472499068936) (lf 46734412161093) (lf 46734412161093)) (lf 7047274535) (lf 963869285364187188))) (node (node (node (lf 13221568645) (lf 1117012563684425818) (lf 13221568645) (lf 13221568645)) (node (lf 12282290339) (lf 117656200593466) (lf 12282290339) (lf 12282290339)) (node (lf 990906280989720716) (lf 93469494558756) (lf 990906280989720716) (lf 990906280989720716)) (lf 25233924200)) (node (node (lf 3288604689) (lf 8265123213309972791320) (lf 3288604689) (lf 3288604689)) (node (lf 16040468655) (lf 963880279876485192) (lf 16040468655) (lf 16040468655)) (node (lf 990909030104334484) (lf 8560199085085080240196) (lf 990909030104334484) (lf 990909030104334484)) (lf 3326247)) (node (node (lf 6715326495144419672198) (lf 9150548925446248644652) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564735) (lf 8412697199984778100822) (lf 1564735) (lf 1564735)) (lf 1585320401457250336) (lf 3424627)) (node (node (lf 12819095703) (lf 7379562420672666271798) (lf 12819095703) (lf 12819095703)) (node (lf 125907571875973) (lf 127552476479496) (lf 125907571875973) (lf 125907571875973)) (lf 15638257893) (lf 918834388870463542))) (node (node (node (lf 10268778629) (lf 126452897923174) (lf 10268778629) (lf 10268778629)) (node (lf 15637815433) (lf 136347898544186) (lf 15637815433) (lf 15637815433)) (node (lf 16040714443) (lf 8560172046994641551398) (lf 16040714443) (lf 16040714443)) (lf 17248821441)) (node (node (lf 5570224147) (lf 10201415704) (lf 5570224147) (lf 5570224147)) (node (lf 12953460881) (lf 136352864600136) (lf 12953460881) (lf 12953460881)) (lf 1558297154224275530) (lf 3359035)) (node (node (lf 720660063086346376) (lf 7084369478396991160372) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1581121) (lf 1008926171754922074) (lf 1581121) (lf 1581121)) (lf 7181475939) (lf 3441023)) (node (node (lf 15100813457) (lf 954863183674900534) (lf 15100813457) (lf 15100813457)) (node (lf 1468229558850879554) (lf 127552744914956) (lf 1468229558850879554) (lf 1468229558850879554)) (lf 630829) (lf 117656804573242)))) (node (node (node (node (lf 1106053) (lf 13422878792) (lf 1106053) (lf 1106053)) (node (lf 55528894275619) (lf 1026920779055136822) (lf 55528894275619) (lf 55528894275619)) (node (lf 114362699776136) (lf 114359276273686) (lf 114362699776136) (lf 114362699776136)) (lf 2023635)) (node (node (lf 112711552835717) (lf 819738703521300504) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055131661) (lf 119859653066816) (lf 26941055131661) (lf 26941055131661)) (node (lf 1008921229187940496) (lf 107764890763326) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3244301)) (node (node (lf 99516071190675) (lf 1116987273641410604) (lf 99516071190675) (lf 99516071190675)) (node (lf 99517749035156) (lf 126457528238156) (lf 99517749035156) (lf 99517749035156)) (lf 53332690034767) (lf 3178833)) (node (node (lf 14832378005) (lf 116560312827956) (lf 14832378005) (lf 14832378005)) (node (lf 565315) (lf 136354743648356) (lf 565315) (lf 565315)) (lf 13134550210374361710628) (lf 11543085067))) (node (node (node (lf 1089541) (lf 1026937272333533268) (lf 1089541) (lf 1089541)) (node (lf 99517413499013) (lf 13422362682) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535388921869) (lf 8191102054232423186464) (lf 44535388921869) (lf 44535388921869)) (lf 7986667575)) (node (node (lf 1695879) (lf 7896125281440327368728) (lf 1695879) (lf 1695879)) (node (lf 3288719403) (lf 918844282260521032) (lf 3288719403) (lf 3288719403)) (node (lf 1744981) (lf 1818718) (lf 1744981) (lf 1744981)) (lf 3178785)) (node (node (lf 1237015) (lf 918828889097732140) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 1008922873220038740) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 122610245099727) (lf 3408225)) (node (node (lf 4228112411) (lf 9150620987438333214772) (lf 4228112411) (lf 4228112411)) (node (lf 46734412128261) (lf 87970057289736) (lf 46734412128261) (lf 46734412128261)) (lf 1071984270166999206) (lf 1035926879402246196))) (node (node (node (lf 11074183301) (lf 1035953267681312868) (lf 11074183301) (lf 11074183301)) (node (lf 15503646887) (lf 15033172026) (lf 15503646887) (lf 15503646887)) (node (lf 6376005711) (lf 96768029491236) (lf 6376005711) (lf 6376005711)) (lf 17181909238)) (node (node (lf 10805715085) (lf 119856968712216) (lf 10805715085) (lf 10805715085)) (node (lf 12819226791) (lf 9150566955237920948296) (lf 12819226791) (lf 12819226791)) (node (lf 5839151127) (lf 8781695121958818873412) (lf 5839151127) (lf 5839151127)) (lf 3211569)) (node (node (lf 7896026205551422750854) (lf 123156845821996) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 69823350956087) (lf 9150593984532266614870) (lf 69823350956087) (lf 69823350956087)) (lf 123710025113761) (lf 3408249)) (node (node (lf 35736342749209) (lf 8412580088802280210486) (lf 35736342749209) (lf 35736342749209)) (node (lf 125908377182341) (lf 114358336749576) (lf 125908377182341) (lf 125908377182341)) (lf 16712016101) (lf 1026920779659116598))) (node (node (node (lf 7379382255801213173892) (lf 16644104312) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127554490237064) (lf 8265060184905422045248) (lf 127554490237064) (lf 127554490237064)) (node (lf 53331750395977) (lf 8781650069469870669862) (lf 53331750395977) (lf 53331750395977)) (lf 3219847)) (node (node (lf 12013707411) (lf 7896017206044386557996) (lf 12013707411) (lf 12013707411)) (node (lf 3959857203) (lf 9150539935839179931724) (lf 3959857203) (lf 3959857203)) (lf 999920078253867210) (lf 3277119)) (node (node (lf 87971199107208) (lf 7379562419573154644020) (lf 87971199107208) (lf 87971199107208)) (node (lf 1441187619047604256) (lf 14630600794) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 15504023779) (lf 9060171787)) (node (node (lf 2617548835) (lf 8043744286519220420662) (lf 2617548835) (lf 2617548835)) (node (lf 5436416069) (lf 82473304375316) (lf 5436416069) (lf 5436416069)) (lf 69826438324271) (lf 1105978)))) (node (node (node (node (lf 1597573) (lf 109960223506504) (lf 1597573) (lf 1597573)) (node (lf 11611185315) (lf 12214845494) (lf 11611185315) (lf 11611185315)) (node (lf 1663051) (lf 130851950936086) (lf 1663051) (lf 1663051)) (lf 1728691)) (node (node (lf 385055) (lf 7822284261949826400280) (lf 385055) (lf 385055)) (node (lf 26941055082509) (lf 1008911878103760960) (lf 26941055082509) (lf 26941055082509)) (node (lf 5704933443) (lf 130854635290686) (lf 5704933443) (lf 5704933443)) (lf 3260687)) (node (node (lf 117110136283283) (lf 8265006130714777223212) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638307581975) (lf 13691240524) (lf 34638307581975) (lf 34638307581975)) (lf 69825498701903) (lf 3391829)) (node (node (lf 846764701211852940) (lf 117659824472116) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 13624713411) (lf 15436071014) (lf 13624713411) (lf 13624713411)) (lf 127558718603460) (lf 819754097288069172))) (node (node (node (lf 4630585349) (lf 1117009265149542484) (lf 4630585349) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 13690830906) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912724082885) (lf 122056528871456) (lf 114912724082885) (lf 114912724082885)) (lf 16577781975)) (node (node (lf 7600842271574581133446) (lf 954846691000483864) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3154468903) (lf 8412670170690432434248) (lf 3154468903) (lf 3154468903)) (node (lf 1531270608053633044) (lf 130857453863016) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3227941)) (node (node (lf 10256777044239291973655) (lf 7896161321232462676012) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 1414164371814563866) (lf 1026937271729553492) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 1008928926708908190) (lf 3391845)) (node (node (lf 6375858207) (lf 900819985864540214) (lf 6375858207) (lf 6375858207)) (node (lf 125907571876035) (lf 91268592222216) (lf 125907571876035) (lf 125907571876035)) (lf 1908841) (lf 1116991672695062580))) (node (node (node (lf 1122439) (lf 1117018060974129252) (lf 1122439) (lf 1122439)) (node (lf 11208532105) (lf 15301640250) (lf 11208532105) (lf 11208532105)) (node (lf 7449731147) (lf 104464745218086) (lf 7449731147) (lf 7449731147)) (lf 2105533)) (node (node (lf 11879456905) (lf 8486529178191163850776) (lf 11879456905) (lf 11879456905)) (node (lf 1369121227842879504) (lf 1008916276150272072) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 122060220809366) (lf 8781695128555888640080) (lf 122060220809366) (lf 122060220809366)) (lf 3391797)) (node (node (lf 18143619768329) (lf 125355869110316) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115691372719) (lf 126458199326806) (lf 106115691372719) (lf 106115691372719)) (lf 1153045214564942032) (lf 3506553)) (node (node (lf 10625612834976808763408) (lf 7896107283534492270646) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 8412670170696942895236) (lf 90169349013516) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7449960491) (lf 1116992772206690358))) (node (node (node (lf 614411) (lf 7379472332187444281368) (lf 614411) (lf 614411)) (node (lf 58827831877675) (lf 8265096213702441074752) (lf 58827831877675) (lf 58827831877675)) (node (lf 12396644407632502259728) (lf 104465013653546) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3293443)) (node (node (lf 14161207443) (lf 810742499382820908) (lf 14161207443) (lf 14161207443)) (node (lf 12282405043) (lf 117661435084876) (lf 12282405043) (lf 12282405043)) (lf 15101305051) (lf 3408193)) (node (node (lf 10404368998033136959498) (lf 8412580087702768582708) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115691323553) (lf 1026943867457142880) (lf 106115691323553) (lf 106115691323553)) (lf 15504007331) (lf 900803497418096664)) (node (node (lf 3422871587) (lf 963870384271835190) (lf 3422871587) (lf 3422871587)) (node (lf 5436416009) (lf 7010510426915794632724) (lf 5436416009) (lf 5436416009)) (lf 16040902862) (lf 9329164346))))) (node (node (node (node (node (lf 286725) (lf 12886007872) (lf 286725) (lf 286725)) (node (lf 11476983971) (lf 8486511180285328752694) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874249) (lf 127553281785876) (lf 57729796874249) (lf 57729796874249)) (lf 974947)) (node (node (lf 9887652990688889487364) (lf 7084360455804573614104) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 783720904639398026) (lf 8265105220901695832128) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 123709085556881) (lf 8781695107665167712298) (lf 123709085556881) (lf 123709085556881)) (lf 3383707)) (node (node (lf 29138736029715) (lf 819749697295401004) (lf 29138736029715) (lf 29138736029715)) (node (lf 819754100241744018) (lf 8412724216084984234060) (lf 819754100241744018) (lf 819754100241744018)) (lf 15101305037) (lf 3195205)) (node (node (lf 10805797013) (lf 8412616116499787612212) (lf 10805797013) (lf 10805797013)) (node (lf 869299194305052832) (lf 136354475212896) (lf 869299194305052832) (lf 869299194305052832)) (lf 6778806341) (lf 10201653272))) (node (node (node (lf 1204363) (lf 13691314252) (lf 1204363) (lf 1204363)) (node (lf 125906229436579) (lf 1008911876090232890) (lf 125906229436579) (lf 125906229436579)) (node (lf 120410416439491) (lf 130851950936086) (lf 120410416439491) (lf 120410416439491)) (lf 8121147479)) (node (node (lf 1433745) (lf 105563317338136) (lf 1433745) (lf 1433745)) (node (lf 97318390243469) (lf 1035933474525855808) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916739) (lf 127556503011396) (lf 14295916739) (lf 14295916739)) (lf 3227927)) (node (node (lf 117108257235077) (lf 7527172396562072010796) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015642742935) (lf 9150548947436481200212) (lf 105015642742935) (lf 105015642742935)) (lf 105784551419033653416149022) (lf 3359063)) (node (node (lf 990895282853150860) (lf 981883683269722164) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 1017928978064244931) (lf 76974940848136) (lf 1017928978064244931) (lf 1017928978064244931)) (lf 1892455) (lf 918833289090400308))) (node (node (node (lf 9463472261) (lf 14362402902) (lf 9463472261) (lf 9463472261)) (node (lf 1324114369164140578) (lf 116556688949306) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 936861435992506508) (lf 122056528871456) (lf 936861435992506508) (lf 936861435992506508)) (lf 206716307161192)) (node (node (lf 2214731785) (lf 117657945423896) (lf 2214731785) (lf 2214731785)) (node (lf 7449600047) (lf 8265105225299742343240) (lf 7449600047) (lf 7449600047)) (node (lf 120960574963908) (lf 127556100358206) (lf 120960574963908) (lf 120960574963908)) (lf 3227943)) (node (node (lf 118209782161559) (lf 8043744281021662281772) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685058221) (lf 136353669906516) (lf 12685058221) (lf 12685058221)) (lf 193520556818512) (lf 3482023)) (node (node (lf 10671579287) (lf 1035927976698921014) (lf 10671579287) (lf 10671579287)) (node (lf 125907840344261) (lf 114358336749576) (lf 125907840344261) (lf 125907840344261)) (lf 1621361843598311496) (lf 864791193073483830))) (node (node (node (lf 9740205143287027277828) (lf 15436177510) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 11879620745) (lf 126452293746746) (lf 11879620745) (lf 11879620745)) (node (lf 14966989007) (lf 104464745218086) (lf 14966989007) (lf 14966989007)) (lf 1720444884563509310)) (node (node (lf 7674638256168252833928) (lf 1035911484293300248) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12953460909) (lf 1026930674659786824) (lf 12953460909) (lf 12953460909)) (lf 1794139) (lf 3408183)) (node (node (lf 84122774184073) (lf 1116987273641803820) (lf 84122774184073) (lf 84122774184073)) (node (lf 105565935485086) (lf 1117010363788755030) (lf 105565935485086) (lf 105565935485086)) (lf 1153045214430625952) (lf 3359103)) (node (node (lf 12953329817) (lf 8412634131997808754742) (lf 12953329817) (lf 12953329817)) (node (lf 6912925769) (lf 104463000387596) (lf 6912925769) (lf 6912925769)) (lf 876589) (lf 112159514787898)))) (node (node (node (node (lf 286739) (lf 963880280480464968) (lf 286739) (lf 286739)) (node (lf 15235113123) (lf 1026920777712959542) (lf 15235113123) (lf 15235113123)) (node (lf 128106595131529) (lf 90170020102166) (lf 128106595131529) (lf 128106595131529)) (lf 679987)) (node (node (lf 13758505101) (lf 7084369463003828371480) (lf 13758505101) (lf 13758505101)) (node (lf 95668988559498) (lf 117660629778496) (lf 95668988559498) (lf 95668988559498)) (node (lf 941365585509941392) (lf 130853695766576) (lf 941365585509941392) (lf 941365585509941392)) (lf 3293449)) (node (node (lf 46732801122309) (lf 954857684640153644) (lf 46732801122309) (lf 46732801122309)) (node (lf 169328347742228) (lf 125358016593996) (lf 169328347742228) (lf 169328347742228)) (lf 1810637) (lf 3293511)) (node (node (lf 14832328845) (lf 8412634130898297126964) (lf 14832328845) (lf 14832328845)) (node (lf 1153027620231053472) (lf 15301689444) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 7047258149) (lf 918828891312324652))) (node (node (node (lf 1597587) (lf 1117004867103031372) (lf 1597587) (lf 1597587)) (node (lf 12148056197) (lf 12885426234) (lf 12148056197) (lf 12148056197)) (node (lf 981896882577490058) (lf 1261594) (lf 981896882577490058) (lf 981896882577490058)) (lf 8523800631)) (node (node (lf 1695883) (lf 109961363914776) (lf 1695883) (lf 1695883)) (node (lf 846771849111306380) (lf 12885934144) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14430134419) (lf 1704016) (lf 14430134419) (lf 14430134419)) (lf 3490073)) (node (node (lf 14295670933) (lf 109962706092076) (lf 14295670933) (lf 14295670933)) (node (lf 1107989974220161174) (lf 981901275455766612) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 123710025195679) (lf 3277151)) (node (node (lf 4228128799) (lf 125356405981236) (lf 4228128799) (lf 4228128799)) (node (lf 55530505183301) (lf 82472499068936) (lf 55530505183301) (lf 55530505183301)) (lf 7449927719) (lf 1026919680147488820))) (node (node (node (lf 10000375941) (lf 119855828156506) (lf 10000375941) (lf 10000375941)) (node (lf 15503515811) (lf 1026940568519524410) (lf 15503515811) (lf 15503515811)) (node (lf 1695823) (lf 7010528450110397169700) (lf 1695823) (lf 1695823)) (lf 141303956300009)) (node (node (lf 5436088337) (lf 8412697165899917639704) (lf 5436088337) (lf 5436088337)) (node (lf 11745452199) (lf 8265123239698251857992) (lf 11745452199) (lf 11745452199)) (node (lf 120960574849172) (lf 114362363281476) (lf 120960574849172) (lf 120960574849172)) (lf 3195179)) (node (node (lf 7895918115861830975622) (lf 963864886713696300) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35738356244535) (lf 119861129461846) (lf 35738356244535) (lf 35738356244535)) (lf 193520556703776) (lf 3506547)) (node (node (lf 14966579351) (lf 7822284278442500816950) (lf 14966579351) (lf 14966579351)) (node (lf 125908377247941) (lf 130851011411976) (lf 125908377247941) (lf 125908377247941)) (lf 16712016103) (lf 954863185621057590))) (node (node (node (lf 13490004101) (lf 868363) (lf 13490004101) (lf 13490004101)) (node (lf 96768164659336) (lf 900825485704495168) (lf 96768164659336) (lf 96768164659336)) (node (lf 16040845519) (lf 8560226090190170095654) (lf 16040845519) (lf 16040845519)) (lf 141303889002688)) (node (node (lf 5570256915) (lf 136349643374616) (lf 5570256915) (lf 5570256915)) (node (lf 864788446912544912) (lf 13422805064) (lf 864788446912544912) (lf 864788446912544912)) (lf 1558295504352788506) (lf 3391803)) (node (node (lf 720660063086346376) (lf 100067638165556) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 35738356162593) (lf 1026940568922259546) (lf 35738356162593) (lf 35738356162593)) (lf 7181492323) (lf 3506559)) (node (node (lf 15101075617) (lf 116560447045686) (lf 15101075617) (lf 15101075617)) (node (lf 1468229559387799624) (lf 104463000387596) (lf 1468229559387799624) (lf 1468229559387799624)) (lf 1957999) (lf 119856096297018)))) (node (node (node (node (lf 1138821) (lf 13422362635) (lf 1138821) (lf 1138821)) (node (lf 55528894341157) (lf 126456051843126) (lf 55528894341157) (lf 55528894341157)) (node (lf 1044949476249731208) (lf 1228822) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 2023603)) (node (node (lf 13758734477) (lf 864774695634288664) (lf 13758734477) (lf 13758734477)) (node (lf 24741897609229) (lf 8412724209487914467392) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 111063425695806) (lf 1728595) (lf 1728595)) (lf 3162383)) (node (node (lf 117108257235091) (lf 94566456180780) (lf 117108257235091) (lf 117108257235091)) (node (lf 846776247694688404) (lf 13691076684) (lf 846776247694688404) (lf 846776247694688404)) (lf 69825498701915) (lf 3244369)) (node (node (lf 12684894349) (lf 954862085505450036) (lf 12684894349) (lf 12684894349)) (node (lf 614467) (lf 15301853284) (lf 614467) (lf 614467)) (lf 128108474425541) (lf 11543863340))) (node (node (node (lf 872488965) (lf 14228185172) (lf 872488965) (lf 872488965)) (node (lf 125906229502117) (lf 109959619084346) (lf 125906229502117) (lf 125906229502117)) (node (lf 5167996941) (lf 104464342564896) (lf 5167996941) (lf 5167996941)) (lf 16712130791)) (node (node (lf 1433759) (lf 8043699234030272217112) (lf 1433759) (lf 1433759)) (node (lf 3288719399) (lf 112163608428616) (lf 3288719399) (lf 3288719399)) (node (lf 46734814781461) (lf 1900648) (lf 46734814781461) (lf 46734814781461)) (lf 3244321)) (node (node (lf 47832447000599) (lf 112161729380396) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638576050203) (lf 1026937270387376212) (lf 34638576050203) (lf 34638576050203)) (lf 122610245099679) (lf 3440993)) (node (node (lf 6375596059) (lf 12080463924) (lf 6375596059) (lf 6375596059)) (node (lf 97926681079912863791333380) (lf 8191075019440519381000) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1108013067185963174) (lf 98965375500340))) (node (node (node (lf 13221666949) (lf 15301927012) (lf 13221666949) (lf 13221666949)) (node (lf 127005875298467) (lf 123153758814266) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449747535) (lf 104464611000356) (lf 7449747535) (lf 7449747535)) (lf 16712122600)) (node (node (lf 11879456909) (lf 981868290106933272) (lf 11879456909) (lf 11879456909)) (node (lf 16040583343) (lf 981894678385999944) (lf 16040583343) (lf 16040583343)) (node (lf 6376054807) (lf 8560226109981379395658) (lf 6376054807) (lf 6376054807)) (lf 3244337)) (node (node (lf 1253401) (lf 1008900882987483180) (lf 1253401) (lf 1253401)) (node (lf 69823216705591) (lf 8486529212276024311894) (lf 69823216705591) (lf 69823216705591)) (lf 141302345490593) (lf 3424633)) (node (node (lf 53330676293663) (lf 8486367065097252634678) (lf 53330676293663) (lf 53330676293663)) (node (lf 8412670172896167502018) (lf 122054918258696) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15638241481) (lf 1035927978913873974))) (node (node (node (lf 106507) (lf 16644137080) (lf 106507) (lf 106507)) (node (lf 127555161342088) (lf 8412634137495366893632) (lf 127555161342088) (lf 127555161342088)) (node (lf 53331750363153) (lf 8781695105466144456742) (lf 53331750363153) (lf 53331750363153)) (lf 3227907)) (node (node (lf 14161191059) (lf 810742498040643628) (lf 14161191059) (lf 14161191059)) (node (lf 3557187619) (lf 954875279644983372) (lf 3557187619) (lf 3557187619)) (lf 999920078253867162) (lf 3309887)) (node (node (lf 87971199090824) (lf 7896071253637961613364) (lf 87971199090824) (lf 87971199090824)) (node (lf 175926222913568) (lf 136354072559706) (lf 175926222913568) (lf 175926222913568)) (lf 15369789635) (lf 810731504870522904)) (node (node (lf 2885984291) (lf 8486466144289054965814) (lf 2885984291) (lf 2885984291)) (node (lf 7047028805) (lf 82473304375316) (lf 7047028805) (lf 7047028805)) (lf 69826438291535) (lf 136348502523962)))) (node (node (node (node (lf 1138823) (lf 963882479503720524) (lf 1138823) (lf 1138823)) (node (lf 12148056227) (lf 1116992771602710582) (lf 12148056227) (lf 12148056227)) (node (lf 58829979623499) (lf 104463671476246) (lf 58829979623499) (lf 58829979623499)) (lf 135255098540210)) (node (node (lf 9961593105864873607178) (lf 7896071238244798824472) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 3288703013) (lf 8486529200181396406336) (lf 3288703013) (lf 3288703013)) (node (lf 6107619411) (lf 111063828348996) (lf 6107619411) (lf 6107619411)) (lf 3293455)) (node (node (lf 10268876933) (lf 8412580083304722071596) (lf 10268876933) (lf 10268876933)) (node (lf 11437512784544503578662) (lf 8043744303011894837332) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 69825498701855) (lf 3424597)) (node (node (lf 990879889287708812) (lf 9150548929844295155764) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 14161584323) (lf 1117019159881777254) (lf 14161584323) (lf 14161584323)) (lf 127558718603428) (lf 98965106671668))) (node (node (node (lf 2483134469) (lf 116557293273172) (lf 2483134469) (lf 2483134469)) (node (lf 1368103) (lf 1026937269984591930) (lf 1368103) (lf 1368103)) (node (lf 114912724082829) (lf 127554087092256) (lf 114912724082829) (lf 114912724082829)) (lf 16577781943)) (node (node (lf 1187857) (lf 116558433779736) (lf 1187857) (lf 1187857)) (node (lf 4228243499) (lf 116561655005256) (lf 4228243499) (lf 4228243499)) (node (lf 1531270608053633044) (lf 107764890763326) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3260709)) (node (node (lf 10256777044239291965458) (lf 8043735273822407524396) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1414162721943142426) (lf 126458065109076) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1008928926440472734) (lf 3457381)) (node (node (lf 10805829787) (lf 954863182198292534) (lf 10805829787) (lf 10805829787)) (node (lf 117111747289283) (lf 96766150443016) (lf 117111747289283) (lf 117111747289283)) (lf 66527500755045) (lf 1116991672963498036))) (node (node (node (lf 1237127) (lf 125353386295396) (lf 1237127) (lf 1237127)) (node (lf 15637733541) (lf 1117018059967332410) (lf 15637733541) (lf 15637733541)) (node (lf 778319) (lf 114360350015526) (lf 778319) (lf 778319)) (lf 1810621)) (node (node (lf 14026940553) (lf 1026904285038542872) (lf 14026940553) (lf 14026940553)) (node (lf 1369129474381430800) (lf 8486529204579442917448) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1108007568553951382) (lf 127558247841886) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3424565)) (node (node (lf 18143619751945) (lf 9150611975841031946284) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115691372703) (lf 1035945570495938646) (lf 106115691372703) (lf 106115691372703)) (lf 1013431976714698912) (lf 3539321)) (node (node (lf 10625756950164884619280) (lf 8412616117599299239990) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 8412670172895966150788) (lf 7010528436916257636364) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7181459499) (lf 1116992772475125814))) (node (node (node (lf 1155211) (lf 7895981166252251250712) (lf 1155211) (lf 1155211)) (node (lf 58827831894059) (lf 8412670166292385923136) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912858317001) (lf 111062083518506) (lf 114912858317001) (lf 114912858317001)) (lf 3318163)) (node (node (lf 12013756563) (lf 819749694074175532) (lf 12013756563) (lf 12013756563)) (node (lf 12148170915) (lf 8265123241897275113548) (lf 12148170915) (lf 12148170915)) (lf 14832853205) (lf 3440961)) (node (node (lf 10671579283) (lf 8486367063997741006900) (lf 10671579283) (lf 10671579283)) (node (lf 141300197744817) (lf 125359358771296) (lf 141300197744817) (lf 141300197744817)) (lf 1035953273856082082) (lf 963853892201398296)) (node (node (lf 11208532131) (lf 8265123229802647207990) (lf 11208532131) (lf 11208532131)) (node (lf 7047028745) (lf 1212436) (lf 7047028745) (lf 7047028745)) (lf 16040902830) (lf 963875882433953856))))) (node (node (node (node (node (lf 548869) (lf 1116998269764829248) (lf 548869) (lf 548869)) (node (lf 12013854883) (lf 123157516910646) (lf 12013854883) (lf 12013854883)) (node (lf 12101532530700077006856) (lf 130851816718356) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 974931)) (node (node (lf 9887797105876965343236) (lf 98966247473176) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 783720904639398026) (lf 8412679173491640680512) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 123709085524113) (lf 1441840) (lf 123709085524113) (lf 123709085524113)) (lf 3178761)) (node (node (lf 46732801122323) (lf 100067101294636) (lf 46732801122323) (lf 46732801122323)) (node (lf 1482805) (lf 1008918473831350348) (lf 1482805) (lf 1482805)) (lf 1843421) (lf 3162439)) (node (node (lf 10805797005) (lf 109963242962996) (lf 10805797005) (lf 10805797005)) (node (lf 1153027620231151792) (lf 15033417824) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 6778806309) (lf 1116976279532273688))) (node (node (node (lf 1335435) (lf 13690830859) (lf 1335435) (lf 1335435)) (node (lf 12148121765) (lf 1026926274868150330) (lf 12148121765) (lf 12148121765)) (node (lf 8043708269824413548682) (lf 8560289131788860375062) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 8121147447)) (node (node (lf 1695889) (lf 864774699795087384) (lf 1695889) (lf 1695889)) (node (lf 846773498580123812) (lf 126456722931776) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14295916691) (lf 130855037943876) (lf 14295916691) (lf 14295916691)) (lf 3277079)) (node (node (lf 117110136316053) (lf 7896107278036934131756) (lf 117110136316053) (lf 117110136316053)) (node (lf 135802505322647) (lf 963886876946251860) (lf 135802505322647) (lf 135802505322647)) (lf 105785658223678075989245982) (lf 3490135)) (node (node (lf 1302559) (lf 123157382692916) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 81372987424776) (lf 1613893) (lf 1613893)) (lf 61029942616163) (lf 918833289358835764))) (node (node (node (lf 10000343173) (lf 1117010364392734806) (lf 10000343173) (lf 10000343173)) (node (lf 1324114369164197927) (lf 1026938369496236090) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 990906280989769868) (lf 127554087092256) (lf 990906280989769868) (lf 990906280989769868)) (lf 206716307161192)) (node (node (lf 3288473609) (lf 9150548914451132366872) (lf 3288473609) (lf 3288473609)) (node (lf 11879702699) (lf 963880278534307912) (lf 11879702699) (lf 11879702699)) (node (lf 120960574963860) (lf 130854635290686) (lf 120960574963860) (lf 120960574963860)) (lf 3260711)) (node (node (lf 118209782145171) (lf 8265105209906579554348) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548469) (lf 14228111444) (lf 1548469) (lf 1548469)) (lf 193520556818464) (lf 3359091)) (node (node (lf 12819095707) (lf 100062672142390) (lf 12819095707) (lf 12819095707)) (node (lf 125908377215173) (lf 1114120) (lf 125908377215173) (lf 125908377215173)) (lf 136904835916005) (lf 900819990092513334))) (node (node (node (lf 1188989885118226436) (lf 1117019160485757030) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 15637815461) (lf 868410) (lf 15637815461) (lf 15637815461)) (node (lf 16040730831) (lf 8560145025396877279270) (lf 16040730831) (lf 16040730831)) (lf 17249018081)) (node (node (lf 1543675923) (lf 126454038577176) (lf 1543675923) (lf 1543675923)) (node (lf 11879686289) (lf 126457259802696) (lf 11879686289) (lf 11879686289)) (lf 52232909905947) (lf 3424567)) (node (node (lf 88520954929289) (lf 136350985551916) (lf 88520954929289) (lf 88520954929289)) (node (lf 864796144030826654) (lf 123159932829786) (lf 864796144030826654) (lf 864796144030826654)) (lf 1859683) (lf 3383707)) (node (node (lf 15100813465) (lf 112162400469046) (lf 15100813465) (lf 15100813465)) (node (lf 6912925763) (lf 111060070252556) (lf 6912925763) (lf 6912925763)) (lf 827469) (lf 116557292929082)))) (node (node (node (node (lf 548899) (lf 981894678989979720) (lf 548899) (lf 548899)) (node (lf 8338730055520019054755) (lf 125356540198966) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128107132035209) (lf 91269531746326) (lf 128107132035209) (lf 128107132035209)) (lf 1666396739890462770)) (node (node (lf 11610988677) (lf 819738702179123224) (lf 11610988677) (lf 11610988677)) (node (lf 1417261) (lf 963875881829974080) (lf 1417261) (lf 1417261)) (node (lf 1008921229322190992) (lf 114361021104176) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3178765)) (node (node (lf 10182981044251920580612) (lf 963864884029112364) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 103366241173668) (lf 9150611993433217990732) (lf 103366241173668) (lf 103366241173668)) (lf 1826911) (lf 3342663)) (node (node (lf 10805747853) (lf 918833287144243252) (lf 10805747853) (lf 10805747853)) (node (lf 1153027620096835744) (lf 1117018059967381604) (lf 1153027620096835744) (lf 1153027620096835744)) (lf 57731139018789) (lf 954857688062918700))) (node (node (node (lf 1597603) (lf 112159246762060) (lf 1597603) (lf 1597603)) (node (lf 15369412773) (lf 1116998268757737530) (lf 15369412773) (lf 15369412773)) (node (lf 981897982089117834) (lf 90170691190816) (lf 981897982089117834) (lf 981897982089117834)) (lf 7986798679)) (node (node (lf 1302663) (lf 9150485864056349065240) (lf 1302663) (lf 1302663)) (node (lf 846773498580074636) (lf 1116998269160849472) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14698569923) (lf 122059750096976) (lf 14698569923) (lf 14698569923)) (lf 3195163)) (node (node (lf 117110136283269) (lf 900814491930394668) (lf 117110136283269) (lf 117110136283269)) (node (lf 1107986125593821334) (lf 8412724220483030745172) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 123710025162959) (lf 3318163)) (node (node (lf 6375612447) (lf 1026919679543509044) (lf 6375612447) (lf 6375612447)) (node (lf 55531042054213) (lf 84671522357256) (lf 55531042054213) (lf 55531042054213)) (lf 1108016365787996386) (lf 1026919677798285323))) (node (node (node (lf 11074117765) (lf 15033491552) (lf 11074117765) (lf 11074117765)) (node (lf 12282355879) (lf 119853881704506) (lf 12282355879) (lf 12282355879)) (node (lf 5436465227) (lf 93469494558756) (lf 5436465227) (lf 5436465227)) (lf 140754200477928)) (node (node (lf 5436219409) (lf 8486484142194890063896) (lf 5436219409) (lf 5436219409)) (node (lf 12819226795) (lf 8412697192288196706376) (lf 12819226795) (lf 12819226795)) (node (lf 1761367) (lf 122058944790596) (lf 1761367) (lf 1761367)) (lf 3244331)) (node (node (lf 7896026202252887867526) (lf 8265123224305089069100) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 69823350956091) (lf 9150566962934502342742) (lf 69823350956091) (lf 69823350956091)) (lf 123710025212113) (lf 3252619)) (node (node (lf 14966841503) (lf 7896071254737473241142) (lf 14966841503) (lf 14966841503)) (node (lf 117111747289221) (lf 104462731952136) (lf 117111747289221) (lf 117111747289221)) (lf 15638257865) (lf 963870384875814966))) (node (node (node (lf 13490069641) (lf 1138794) (lf 13490069641) (lf 13490069641)) (node (lf 127555161342116) (lf 109964048269376) (lf 127555161342116) (lf 127555161342116)) (node (lf 1071978771065200842) (lf 122056931524646) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 3187075)) (node (node (lf 10134659219) (lf 7527082324569524437036) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 8265096220299510841420) (lf 1466419) (lf 1466419)) (lf 122610245066907) (lf 3440955)) (node (node (lf 87971199107220) (lf 864790088797077556) (lf 87971199107220) (lf 87971199107220)) (node (lf 175926223028272) (lf 125358956118106) (lf 175926223028272) (lf 175926223028272)) (lf 6913024067) (lf 3539327)) (node (node (lf 123708011454617) (lf 9150539923744552026166) (lf 123708011454617) (lf 123708011454617)) (node (lf 1468229559387799618) (lf 114358605185036) (lf 1468229559387799618) (lf 1468229559387799618)) (lf 69826438324327) (lf 123154362794042)))) (node (node (node (node (lf 1204357) (lf 13422911560) (lf 1204357) (lf 1204357)) (node (lf 10773132750418740527108) (lf 1035927978309894198) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 127556839309448) (lf 122055857782806) (lf 127556839309448) (lf 127556839309448)) (lf 1859795)) (node (node (lf 7527046280383705464964) (lf 83571339903000) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3020251173) (lf 8486511185782886891584) (lf 3020251173) (lf 3020251173)) (node (lf 5839167571) (lf 1556542) (lf 5839167571) (lf 5839167571)) (lf 3211535)) (node (node (lf 12147925139) (lf 7822284272944942678060) (lf 12147925139) (lf 12147925139)) (node (lf 103366241058964) (lf 1117004865827848268) (lf 103366241058964) (lf 103366241058964)) (lf 69825498701911) (lf 3342673)) (node (node (lf 12684796045) (lf 8043744285419708792884) (lf 12684796045) (lf 12684796045)) (node (lf 680003) (lf 15435907174) (lf 680003) (lf 680003)) (lf 125909316706469) (lf 1116987274648551468))) (node (node (node (lf 1409359877) (lf 14227767307) (lf 1409359877) (lf 1409359877)) (node (lf 125905692565637) (lf 1026932871938015290) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436448837) (lf 114359947362336) (lf 5436448837) (lf 5436448837)) (lf 16712130775)) (node (node (lf 1695903) (lf 112160387203096) (lf 1695903) (lf 1695903)) (node (lf 4228259887) (lf 9150503904843137646664) (lf 4228259887) (lf 4228259887)) (node (lf 186922681647172) (lf 1949806) (lf 186922681647172) (lf 186922681647172)) (lf 3178789)) (node (node (lf 10256632915856673923090) (lf 9150503889449974857772) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 1414164371814629418) (lf 125358553464916) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1008928926708973774) (lf 3490145)) (node (node (lf 4228112407) (lf 136351522422836) (lf 4228112407) (lf 4228112407)) (node (lf 112713432342723) (lf 90169080578056) (lf 112713432342723) (lf 112713432342723)) (lf 1108016365787996326) (lf 12080701492))) (node (node (node (lf 13221798021) (lf 15301640203) (lf 13221798021) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 1035953265466703930) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 647243) (lf 1343524) (lf 647243) (lf 647243)) (lf 17181909224)) (node (node (lf 14026940557) (lf 123155503644696) (lf 14026940557) (lf 14026940557)) (node (lf 1450033) (lf 8412724213885960978504) (lf 1450033) (lf 1450033)) (node (lf 12618104422856248672278) (lf 122059750096976) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3309873)) (node (node (lf 18143619768341) (lf 8486529189186280128556) (lf 18143619768341) (lf 18143619768341)) (node (lf 96111964126363120197550110) (lf 125358687682646) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 123709890896033) (lf 3449251)) (node (node (lf 53330676293657) (lf 105565330604086) (lf 53330676293657) (lf 53330676293657)) (node (lf 7822338331541218279556) (lf 127552476479496) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16712016073) (lf 100064887128118))) (node (node (node (lf 221195) (lf 1106046) (lf 221195) (lf 221195)) (node (lf 127555161325704) (lf 112163071557696) (lf 127555161325704) (lf 127555161325704)) (node (lf 12396576851988690042896) (lf 7010555475006696325162) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3252619)) (node (node (lf 10403111059) (lf 98967589650476) (lf 10403111059) (lf 10403111059)) (node (lf 3557187603) (lf 8043744298613848326220) (lf 3557187603) (lf 3557187603)) (lf 999920078253801626) (lf 3350935)) (node (node (lf 1269787) (lf 8043645206227906461748) (lf 1269787) (lf 1269787)) (node (lf 106115691421873) (lf 14630764634) (lf 106115691421873) (lf 106115691421873)) (lf 15369789603) (lf 819738704125280280)) (node (node (lf 6644080675) (lf 117659958689846) (lf 6644080675) (lf 6644080675)) (node (lf 4899512329) (lf 87970862596116) (lf 4899512329) (lf 4899512329)) (lf 13503516619794991923246) (lf 136348770959418)))) (node (node (node (node (lf 1204359) (lf 1026932874287022156) (lf 1204359) (lf 1204359)) (node (lf 15369281699) (lf 900825483422728250) (lf 15369281699) (lf 15369281699)) (node (lf 113813212455107) (lf 114359276273686) (lf 113813212455107) (lf 113813212455107)) (lf 2023543)) (node (node (lf 1187979) (lf 8412580072309605793816) (lf 1187979) (lf 1187979)) (node (lf 3288702989) (lf 1026926275271098432) (lf 3288702989) (lf 3288702989)) (node (lf 5839151171) (lf 114362363281476) (lf 5839151171) (lf 5839151171)) (lf 3326223)) (node (node (lf 12147957909) (lf 864785693569187884) (lf 12147957909) (lf 12147957909)) (node (lf 11437512784544503578646) (lf 8265105231896812109908) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 69825364451415) (lf 3473749)) (node (node (lf 990895282853200020) (lf 963869284760207412) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 15235326147) (lf 16643981418) (lf 15235326147) (lf 15235326147)) (lf 1044961022799544484) (lf 98965375107124))) (node (node (node (lf 4630618117) (lf 981902375571374166) (lf 4630618117) (lf 4630618117)) (node (lf 30239724199971) (lf 116555346772026) (lf 30239724199971) (lf 30239724199971)) (node (lf 112713566560397) (lf 130852622024736) (lf 112713566560397) (lf 112713566560397)) (lf 16577650871)) (node (node (lf 1140957193) (lf 8043744270026546003992) (lf 1140957193) (lf 1140957193)) (node (lf 7449468971) (lf 9150539933640156676168) (lf 7449468971) (lf 7449468971)) (node (lf 186922681532436) (lf 111063425695806) (lf 186922681532436) (lf 186922681532436)) (lf 3309861)) (node (node (lf 100615582834835) (lf 116559775957036) (lf 100615582834835) (lf 100615582834835)) (node (lf 12953559221) (lf 9150621005030519259220) (lf 12953559221) (lf 12953559221)) (lf 1004422578034032798) (lf 3342697)) (node (node (lf 10805829783) (lf 963870381587251254) (lf 10805829783) (lf 10805829783)) (node (lf 125907840311491) (lf 104462731952136) (lf 125907840311491) (lf 125907840311491)) (lf 57731273498697) (lf 98965107228724))) (node (node (node (lf 1368199) (lf 125353654730852) (lf 1368199) (lf 1368199)) (node (lf 11879637129) (lf 125352782102586) (lf 11879637129) (lf 11879637129)) (node (lf 909391) (lf 1359910) (lf 909391) (lf 909391)) (lf 17181671612)) (node (node (lf 11879587985) (lf 125354526933016) (lf 11879587985) (lf 11879587985)) (node (lf 11879702701) (lf 1026930673317609544) (lf 11879702701) (lf 11879702701)) (node (lf 135254360342678) (lf 130857453863016) (lf 135254360342678) (lf 135254360342678)) (lf 3506485)) (node (node (lf 1261025489527685140) (lf 1026915281496997932) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 864796144030826654) (lf 14362165334) (lf 864796144030826654) (lf 864796144030826654)) (lf 1153045214564941984) (lf 3187075)) (node (node (lf 10805829785) (lf 109963377180726) (lf 10805829785) (lf 10805829785)) (node (lf 8412670172896167501956) (lf 93467883945996) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 61030076604459) (lf 100064618856502))) (node (node (node (lf 1269899) (lf 8043555118842196099096) (lf 1269899) (lf 1269899)) (node (lf 90067113590792198824411146) (lf 954868681233039424) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 123709085573321) (lf 1392682) (lf 123709085573321) (lf 123709085573321)) (lf 3449251)) (node (node (lf 14161240211) (lf 7084369473998944649260) (lf 14161240211) (lf 14161240211)) (node (lf 12148170899) (lf 8412697194487219961932) (lf 12148170899) (lf 12148170899)) (lf 14832853197) (lf 3506497)) (node (node (lf 14698143899) (lf 105565196386356) (lf 14698143899) (lf 14698143899)) (node (lf 141300197744801) (lf 1026943868799320160) (lf 141300197744801) (lf 141300197744801)) (lf 1876069) (lf 981868290710913048)) (node (node (lf 11476967587) (lf 8412697182392592056374) (lf 11476967587) (lf 11476967587)) (node (lf 57729796874309) (lf 107762072190996) (lf 57729796874309) (lf 57729796874309)) (lf 131407076245678) (lf 1035933476472012864))))))
set_option maxRecDepth 524288 in
private def p23152 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10a60418428885b020c216425780be095a146c08105190a1e040828685130204144428b81020a2a0a5c05d0295054602e815082a701740a9407380b601ca0a7c05d029d053602e814c99cb017c6724e019c02018a6cfc1bf00ba058c6cf419d8cda197a0cdc19d0cba066a6d6c345054d1b366d686cc9c0f14ec29e8d95895213e237ac0e109191bc639786f4871b0b040d98e07071a3652362c6590cba0e1a1c6c6c50e9e1bc21c2c38d0cb60e12006c1b7001934966ca827b1a4938960738157026d388e01683dc9c4301fc0e48e1c9c3f06fc05d4dff827e040267cc08119f1340e0258d028d3737fc531409d8d36027270ec0e308ca02ea347c68f01111c4e17180ba8d431d0c3504695813a1a543af87128e0f1c1c3434e1b8576365270cc081058e02ea215c0830855369e05d807d03411c2e04e8da702711a6604e86950d321d7c3a786870e16019400383e8864b0c941b4442f810610ba70bc31b0019385604a844a9c2700d4044444f889e0e54708c3fb07d51c4e38984769c1f0b44300469f8d3e0272706c09d0d2a1d7c34380669c17056c09c4e098d2a02726cbc28f05b51d8e6cb82428e931d8c3a4860e9beb056c6fa4e07866a0d5a6d8c68b0da9367606280688d9300e403146a982b6031415a800d8d521cbc3648241001a00146ce46a98d1a1aa46d846f38e861bca358c6a50d6138160ff82aa8e1f1bdc387468f8d1e0272166c0810599380e6f983749c0337440ed4dff942a0d545cd4dfd817e02140328dfb8d161a4a6fcc1c705920d9213fc07904fd37de1a7836e8ddb1d8c3764df5818a06ac0ed81370d4a1ad26f9c7550df90b3610282cd0519361624c8d848d031a043904df18926151a6f7c6210c8d1ca63b187289bdb17b42d847558eae1d5234ec69d013937ae39387390ed91c6e3b1871a9bd3055c1854de785e60c2a6f2c2590655378e6ba83089bc318ac28b86649bbf0bcc1844ddd838e0da26edc6e10e061d743244dd985f20d5419c47658ece1d946bc46eb85e60ce437587670ea2191a6ebc46d0c01375623380ba9a970bcc6a546978502027434b86cc9ba71d3c3624dd18d6a1a2e3a7868a9b9f02746d3813c9a970c246a583389b9b1d9c3754dcb816e0da26e4c3091b8f35d43234dc585721b426e1c6cd1b5a0b6a68fc0471a3d37061798dbf9aee191a6dec0cb0da11a463b086909b7701e40fc8db305021b0c6d1c7610d991b060f6838e8d1f1a543af868e8cfb030414d82da8cdf1b04364866f0cfa1a1c3868da29b731a6404e4da39b46019a6dbc74f0e1536d6364872f0e1936ce0fc82428da3027434a866f0da20b6a6d8c063000604da6d7c08505b21a446d6c7610da536ae0418da988c602ea6d2cda501391a963a786a49b4f1a943a786989b4b1a6c68e81368daf19f436b4da3800e0faa351c75f0d453646031809d1b221a1a692cd2505b136863af86c08d5f1d8435747078ebe1c1a34bc7610d2d1ace0e082c906f60d9233bc6b303b919ce074809d0d2a1a5c34c866f0ce619dc35986af0d4a07740bd85110271367e077814a8d4f1a9c3a186c69b3b04dc0318d9b8d461d7c3434d178106345a6ccc67d0d91365e364809d0cfa1a720c1c07f030536560fc8240830703dc0c14d9385b202743688d918ebe1a526c7c0a31b1b02941b44d8b99e619126c4c22f1a5933de03f818286c7188467b436186c602d41b04d8787861ba628484c48d071a0c3744d4b9a961baa103c2070412187269dc3430a1a34ea6c2c4b91b071c8432486818d021d6a6c0cd590d0b1a143b24d7f828a0cba6bec08d089535ee1d3844a9af318843324d439a861baa6bbc30b1aeb1d4c36dc7630db535ce3a986488cff1d5433f86fd06dd1a1634287510c9135c617d83109adf073c1b28d6d817214f26b5c103061535a631c8d678cd2194a6b2c60d0615358e31086489ac334640184d5f8a8e125c39a871d0971357639b86811ab71bfc1b84d598c5a19926abc1d706e135561b8831f1aa71be4371c7670dc5354638d87630e65353e2508d4d8a16048426346dd8dba0dc433f86fc9a971d9c36c4d4985e20c2a6a3c0710831351609a831e8e971d2c307471d8eae1c72356c6810d59350e3b387509a8307b42b24d3f8cfe1b9c18f47258ece1c9269ec7570db934ee0f4808d034134e61a1865e850b0b3c1424d37859a0a1a69ac54509271d543ab87348913122405384929a6718b41a9831c9a63125c25b4d2f802e00b41eb4d2d867e0c3a695cb190b7a2c4a694c3f917a5349e33386569a4b1b043af86d09a47028c053853a9a430d0432f4d1f80b603640b480729a3b1d0c3534d1b815a02cc0184d198402080c30e4d1788d210ba68ac46d0175344e33486569a2318d432a4d0f8a2a1522686c5050895342e2a98d0988ca1242683c0df05d91386165860289b7138430984da8aaf15642ab865e9a0b15442a7865e8a7308bc2d1442781060e6c21345378a7202dc29b4d0380b603742058072884f10ec23184269a0308e4112803099ff143467ec3490cbd33ee286865e99f30b44144473b8ec61cea243c5050cbd11fe23f8487017533de3238cf58cc633ce3a88cf18ece1d92677c6250c9133b6313864899d71294253803099d333a42f2822f136933a6115822f11ed339e17c834d066d339610282cd04ad338e288849d09d5) (q (ReplayFast.packedGroup 6 0x1fee28381ed03411fb62dd859c8fd3179441147e5893212e2319c6331a891f8e25c87d786161b8439147cb80fa009400a807f1c8a066a3e1c07d01020aaa3dec07d01020ab23ccc3450f311e5643785e50f291ed617282aa8f4f21642f0886e8f33089c156473f8c4e1cfa3c5cd3f0ed51b3e367831e8e7f0c7c32486cf8d061d7219ac491088d0a66041807f1b29059601a80651bf61cfa00ec299066a059401280a902960a6409980ad0156007403e807f06960d7c0f28d3b0336040c08f86cf0f96178c3eb46cf8d9e1e9c2f187b48d9f189c17c830b0d9e0c7a21ac1e50711107603e807f0a0e079c0d04335810201fc6168c7f066a325a1d9c62705f20d346aa4165804a02a414c81530156059432d834906860d7c0408e270fba20243cc834d18f609ec4384165804a02a40a58153053202ac041807d00fe05940f28d9f06be068c32c850d1c4e20b43ee8809069a2f9421a8c9482cb0094054814b02a6353c0aa807d00fe066c0d08103023e059432c850d0a02389c416884b10761ef424c808300fa02046f386df0e4212f41d583b310e210745f38bc318fa09ec3a54299804a02a40a9807d00fe0a646cf878b0fee389c32c865b03411e2e01280a902960a646cf810302a6353c3f487c300fa01fc313878b034214046c287ec8f3f1a0425c478b804a02a40a58299023e1e7c3e1862705e2040c099834306161f8c36c86e30ff60c7a14cc07d01021f941a4878b17d20a6463f47e580fa01fc0d1850d0fca020c03e8be9086a32a2773c7390ed53aa61a08ea88ff70d4c3fd41379b3604da772c051012d0a8636d82a10619082e105820d0c393b8e1a48e949dc314f4051848e9dbf038c247445b88b60e542d683ee9dbb035415180969db718a43314ed9994210046564ed7809201ca76ac5c315cd3b4e2e085bd15c11d963b287509da3017426d4d998a0e12846cc4ecf80ae3452729ce5d19d90fa672983e89d9b014c0984ecb8cce197a0bcc1b101d205e2348c691010d3b26063806281fb03f467b4ec78ce21a22042c063010a1a22762c29303f209fa761c05700613b062bc863d0c391b3615982d90d9a09fa75fc45f0b520faa75ec1c501ee054a75dc2fb068e0c4269ecd3d0df93ae61c481930cbd36061aa8d809d6f143404a81a48d771aec1c74eb588da138235dc6bb0ac93ace24b84b88e3b125c38e4eb18a2e3784757c5471d5b1cdc3b6471d9bc212e438e876a9d57141c2af4ea985ca0e3a753c227061d3a96334865e9d47140c2624ea1895213d274fc4c51d3b185c2cd4e9b8946361a74cc4a309893a5e236860287bf025415743d587aa006c1ef4e9581ae025a749c6190b413a4628a85469d1f13f425184c69d1b128c2654e8b846a0c52744c63f09c53a1e31f832c9d0b145c2a34e83867e08bc18b4e8180e205d273fc2f106a60c7a73ec4a1098d39ee19f83109cf30f342d04e778a1e13d273ac1ed071139ce38d85170e671ccc2a24e718c7e051426e4e6f878e166a736c577006139ae28584c49cd30b3c1b247358e661cd438d87550972181c3244e678256132a732c5770aea00c2731c4b9096e040c1d381a508960744238854c9cc3189472fc6491cbb37cc1b84e5b83d6078c05d4e59825a0c5272bc2f3067937760ff82869b6f0b941c34da78eaa19226ccc12d098d1c361678ddc80131c346db8d991b7200241214d3b8a1a34ec1a18da69a1b13fc27c442b885610bc1cd8d0c8e0f0fac38380669cab141c0d24e538e0e0192299c533095213ca2b1c0a7014a18022aec5630cb21572728c36d035a3802727c4a909f614a42794dc3852207d46e14e4d838207c2725c57d0c393926285865e9c8f0d1c187438187060e0432f4e458262142c0d04e43894213121abc6f306ad390630886509c7f0bec1874e3d8aa607c271dc1cd0295387e02e8e1e9c73142432f42a581aa0a941764e3786920ab235dc2c9039e3872140c1f505021aec10c4e358942361a719c39307d138c607781529a2b0e7c1ed42d585aa345268ec2f3066d19e609c8d1d0cf138be05280a306c938b60e8816c9c5700bc1ec4e29822e087401846778e0619da712c1390d6205ea70dcd190475384e16a86029c2300ac0a64e0b87260faa6e1c2b31b860a02393c7270c1d38260d480371c010e7e1cf839d0c3937f62aa865e8d9f1b8c36c46bb8d761b3a6ddc2b51b5f030401e829b0e991d9e198814c810b1a4404247619ba6386a198c63f06550ca6194861506611d7e1478431012d1d5e123874f9b6a0faa339c1b50ce51d3603a8dae8d1f01d434746eb8c4e1baa3a5c0751bf91d1e0d58e248e8b06ac70546a983561aa23a1c4511c211cfe03a8e128e7b0aec6dd417980ee05e2044c07501110a0603c828082f701dc0bd408580ea0212043c075010d1ce63ab874a8dcf1d5c37346758e9e19d235dc74f0d751c0e3af8e088e031c0c38046e18e061b8239bc7390e6d1c9e39c87268e431ce439047118e8a1c42398c7450e7919ee3b3867a8def1bdc39f472f8dee1cc238bc6f70e2d1afe39786be8e5b1d0c39646718ec219c2382c7610e091ae63b086b88c1f1d34307467b8e8e183a008c67b002119e633c80108ceb19d400846718ce20042700c0c51c010d5e19a81b3057a0d5a713c6370ca534de0408d36850b02041424d0b81c2342a04bc07d012d) (ReplayFast.packedGroup 6 0x39127afc6671c4d3d7608f8eba809f013c11d4f5b80ee01e472b4f5988da0b4405d4ef5805e095a34cc1ed1de90fa62eb8d1280031a64000800b07d13d5e30c85b49ea30c2430684b6800b031c0024f1f8c360cba655c1511c6205d2337c2d10bfd0016002866e990332ac65d85df19012c566948b8d0bce2c52694c5e30bc22c325cec503098d18be31786250c562e720fcc1f91a512b760fc8bd689df2b8c7698adc810b00d404240ff81fe13ba16ac05b01a20b5209dc6a702753c460f982c104813b2625184f48d1f030c22a868e9b1715ec0184d378c42362c330440f81ba103c0394205840a34da042c0bf0109317607f84f119ed30de1a28f1e982700dc76445fd83fa095a2fdc5fb017217f25d5c04b081a01ca3a3c5ad1e211c0e28681a48d4714242654685893212da2a9c6850cc115460d580cb0e15115e3258499175508fe02e84db016602bc747853a8113022402d823f07c605645e343e380ba305211fc05b178e08fc05f83f707e202cc0508551091a2fa42208ca087c31afc10c423f811200dc03185511eae08fc02e8c1500b6022408183f100ba05c478c85531da232cc26a877c847f1a1c3518689011200dc08183f100be017402d816b0ee20f8461c8c1518be3d443a381ab01ce32a422b8395047d0f8602d8089020601740b587710d0e1a8c34483fb006e017c61b8c1318ba1d1c0d580e702720f841f1823f8ce208fc3814f5787ee32827a8c023002610ec2138e8f07ad385e0db8e169e9706ac7004f419da2211a79ec50b1cf9366e2cd8ccf8c2e132a5fbc71b0975122e13d8ce681130224283848a97571a0425b448b8aa202241f880b3014214342454783818e0ad4381870b0d0e000c031408997fa02243c185510cb6143c1f880b3014212440c8855e8f07022402d8bc70aa20fc405980a1092215442878ed100ba016c60a84d50aae05cc7a5877c8aa32eac2a7c3fb1959130e1fb83fd19a107e61fd83fd19b102261f887831e822eac1fd83f703f202241f883fb07ee07e42a880b10142197c1a4834305d907e62618ccf0a9e3332044cbab0f063d042a88f3d011206442b2408997560fdc0448ca0832f07e43b140899e822eac79e8c870f0606445d58d9b0f06065c0448bf70bd221525fbc78300ba016c1e6817317ed02261f880b3014212342188be9018e017401a80890d261a2c7a580629e7b154432f4db3857636ca2a8c3fb196615446564ddb8eca37ba261c0230026130c28283d68da71ae43694d9b87e23cf2602c7791807376c6f34c018ea61b6c6a44bff8ea62fd638d84be8f073d441fe8c051ea20fc43c18f1907f630023c1c3f11ea20fdc1fd8d9b1806300405980af00ba016c2a98bff17ea2fe40b6815b0f063d5c747853e9eaf008c00985cb07b53cf605980a10919366e60188590a523cf460047459b361d1279ec0230026154c5ff83d708823cf40cd4f558c8a3d4e33d87509ea3016c5d44f4f80b601747164f4d8ae616727a4c6170c22137a70bc2c11c2d16de36d830c8b6716dc30885b29b2300d46c84f419e820fc405980a11e913d2e60a815b18713d262488cac9e8f1a046984f4582b62fd27a1c6210cc13d061fd8baa9e7f37c43254d79869e35e279ec0af003e33da3c8c7910c951c1e05780a102aa07c45d347058bae204a002c00f000a1c1a1dac3b50e0a1a225d3c05d00b62e9a774c6391dd13cee09a8c209e73042c25f4bf3816602bc02e853d17e614ea79bc34b06653cd602e8f338942137a798c05b17a93cbe0eb8c4499c333846594f2d8bae1952670c0b3015e017429e853b0c6e2fce25484de9757016c5e34ba797e633845d3805d00b6055c5d54ce180ba2fcc02d8bb097ef007c009834702612fce5fb815b02ba2fca5fbcbf702b23022639c15b187531c66708c710b5231ca670c5ab0b5a3382795c0b1015e017c02e83290c723ba41b24f2986de3c9e380876e9d6f0d2475b4f258db60c2a791c34719f53c86280865e8f071e0c3bd83e50ef93c7e11a8e939d260c3a78ec05f00ba0bec1974f1b80be15cc2da4f19816602842484f1782163aca337c66f04853c5628081a49e2707cc788c2c304853c3e7358130864b0114068807285a70b4c19244ef89de33da09ec1b101d204f2786c4ab07470e8c30e4f0b8142027c1cd80550061058e0b1814c8a6713fc21085329e1306c407481571c493c1e0eb8f059cba192a781c5e313cd3c0658a85eb12c53bfe2f18b1295e3178c5784e558692068472a80f119ed3bf62f188b69df711ac1d184289df3188c3224ef78942348631f861c8fc719ac69046098c72194a303c6070c121f8a77ac5070ac134fe2b98d3e9de718fc26c4ef185fe046c18a4eef8692025415543bb87760f2c0184e23802e388a776c35306e13bae31a8ee98cd219426fdcdfb0f29391603e8081046a0ab26fdc07d01020b9411382a89b2b089c18b4d558e4a135a6a2c6130ca534fe2e4859a9a771114056809f09210cd6056809f010601f419a4c9583de0e3a63ec4810ac931ee038817298a3183c39084b697cf1c843074be58a1a111a3f4c5eb0fd11e463a986db1bcd1e363c8878c97c3042c5eccddb06151cd639a85468f23178c3c8487184560aa23fdc34300fa01fc3fd48598a0639f2425c35506c520ee14a829117c120b63a986db1bbd208e5ec829318a1))) (q (ReplayFast.packedGroup 6 0xec61d88ab6802b0054098903e92cf259c10a89b6a12318ac6d38660a11f029c29f4ab7875e2ada3cbc5e90f2d423628584c6a11716443424df183a237c249cc5e71271422631d861d1b1715e46c5424d8af6093279bd019006137ae3928cf1093a147c26b866502663cda6d3cdeb09ad1d9631087648ed737846d3876a9aab35543a85087843a08b401850858c7a094c841c5790b691ce6178862d0e71420631f8d7ea0ff12ac760507d92ba17945c749638bd217844b1507b8bd225962f089649b8b033c6e24d738c4e35ca83cc09d0e5a149283bc71b1d652dae4fe835316d541d6178810b061541ce0bb819e9d5f3abc332501f8a16390a4add01f0bca17844ad50718a2a145c5a648bf8a2a145c45f506f9aae34f669e830aa0db006401581309f7711f47dd506b820612fa3ebc10b0fad41a60cf81a120cf01340984cf599ea1922832c0fb029d418e07081f120c302dc247505f845e167a82ec4ab0c39416e0948239062939ce7398d30a0b311cc55e505780a2068a82ac3bb0b350f2e1e5859e9fdf042c7f7446988d210a2829c3ab1a61093612685b49a6b18f42da48f59a6a1922477c8ef11e9414608588aea09f006401783d6a09b143c7ff504b8462168a7c0c3bf0b412ffe5a085e5127d26964d28bff0c89024628680911f01412617886270639411e234853c8ef702243bd504580b605ca2a1ccd9188e150c66e4d7d81c235f2006cc1518be2f1c6438bfd192e0b0418d8159018e00324d2c6210c4e188c50b46018aee087c2d042518b6a16bc1288600932f265c4d28511133d265e28b8515132d410e28584cca083027c05481f10f9531066208cc10a86330a81fc07f00fa068a81ec577041d40ee3138625139d40e60f881a0a06f067c0d180d303e13f6e7ed8448a06b112406b8490a0670b1c14350318462167a817c3cd1e030e6c2144ce3974217944b447338a221ccc67149359e02178c2f28934a05b11cc568502b96e617944a8498f973e17944b349339266263a814c5e5120d4076285901c9ad712543068d6a85df0bbc18450278b763a7a794cfb306a63ca26b5cd6b0995254e2f2895289db05dc27650258b9a1942775c5cd1dd534462e68d10a0471bec1ba4e9989fa3a62810cb8d0b862ba280fcb8d0bd2258a80ec1210999406e1a98de0a03318f42bd861c96a7147c28a8b52a02f075c80842558c2e184c12a501585e22f62809c4730a8916e60818fe084ab09542dc50119be21922807c39b201b01541ec500b82063522804c577043e1672803c63b0c3940162f18af8a007015c02984ca8cff19fc32350019a6a37ba7f4c2d71fd135f62868d7c9fff17bc31486609ae70bc43a48d7295ff178c57f4ffd8216181a7fdc7d7097d3fe628b86609fe317847f8463185e218c433d4e6d8b4616741e88e6c9f331cdc39084970a2e3e627fbc63d065d3fd62548ef29fe708546f1cde319d93fc62f2891c9fdf1f5c78b4fe983a20dd2585c6231fd124de178830887470e841d149338bc6179449b48ef8bca178c477493192622c2c2f485e712652c2e4ac85eb16152c5e0818606931f25942f58b169263178c2f085e5126123d647a85eb131d3fb616b82a69acb094c2da46078c0e3592583cfed16f6179c5834fed8bc617845824a758bc6178453a4feb88c610a27f4c5bd0c8d357e28b8d5e9fcf08ac1534de385e2378a7f2c5e110ad3f8e23184909f1f0d047c74fe19f3619227efc08319d61314263839b023200c27eec5c3130d3f6e217846308953f6605b83669faf151c249c4930c893f5628483cf1ccd1bbe3778da78c42369a752c3411d493e267c48b9e9fa70d347294fd1811220627e7c3531ca53f365768b9b0b7e2e527e5c02b005a0a3405c842e9f5302d405b8fa89f93071c1b247338e521cca7e3c1771cad3f16016801b02613f0e24c8fc1812a0d24731864a9f7f17845b74fbd8bc22e527ddc48301753ee61a480951eed3ede0e883709c07380c3244fb582063ada7d9c62d06a6198a7d8c10302ee068a731c50d0ea61d6c38d87371cc53ebe2488fad81c206827aac56d0c463d527d5c34f1bde350c68e4d759bce35d46f7420d841a07fc2ce4fa9851a00bc2174fa78c2e184426c4d3f878a34fa6b2c6490ea61b6c38d8d649f4b03842484fa39bc6192a7bbc2e51eed3e8631a85ae9f3f17bc5734f9d8bde2cf258ec5150a2e2c727cdc5b70ea53e6625b83f30a892b76256861c83f307e456e4f979db22f1a060c2b70181360e6c184be995732ac0b94f95804202c41464f93816a07c23b2c7650c913e461a78a489f1f0b941574f8d8266135a7c5c5cb0b393e262f08b92980317845ab4723980233b2370c7230dc235227c3c3d11f0b08dc2d04f83837a02ea7c0c3d108953dfe2d58d369efb08ac2d04d4b869e352a3d1c0890f453dee11585a29ef308ac2ce4f7784560aba7bac5cf0b653dce038816c9ee317542d14f6f95563db62f08aa09ed717845be4f698bc22cda7b3c9b10bde26e26b2cd65097139564d68e298bc226d26c0c5071ca920ee3168d808e9b08b471440c181821d32411c83b10453d962548e709ec7033c16e4ee188ca3b8216ac07d05a93aae0f38eaa9dab16f476a4e0982ba38223a5c0350e9508fe42c823e9c2b143470a4163837e058a169c1cb05a53d861a98d5881ff072407f4e45868a) (q (ReplayFast.packedGroup 6 0x198624b805f00ba016c6378c210cc21da43b6871b0e6e3e6425b85451032207e1d3881388e2104a330c61f0cca198418d85ad0fb618f443347f5909e213428b8515107d1f4e3c485170ef91eb611f884f01121eb467083e90f93203428b881a8f5b08fc42780b3015e14f4659868b90f2145c423453b8f9e145c3ef423f8d1608fc31b80b3015e3f4471a8ed1105614ec74c83c70f3b179c42d423f8d1618ec05980af011208fc4088e351da2208429d8e99078e179c429423f8d161e74044823f10251e960448812847f18fc05980af1c6a3b4411f853b02063a641e387a505e21eb440f8d7716151eb62f388548f4b1f242f387d28f3b02cc0578ed10a763a643d18e35078e1e942f387ac8d1718fc31b8ed10a1e1a2c3cd87bb0f7e1d941aa879c8d17213c3fa8df11da2143c267836b0c3e017402d901101122f1c3458c149be3213c3fa8ed10a1e187c02e805b003e004c0aa81310c9237c45d447f58c7618fc31b886710723b6c890878702161fd2890c05d00b6447e0f2816c9db7017402d801f002604c45fdc1e502e51a2e06281ab03b61ad434586a500ca000c09c47f58fb621e405880af00be1fd41b48de706aa1b645fd8cf10b5a3b6a88ec50f1da1446e02f805d21731864308832ea10b0bcc33d505b818e03141b94ec79d8e019a3cfc4970f3e1912811cccf0b413dde1a08f769ec70ae47b142a182ae0a8275cc09521712ca61a38b289d57173c8424db5868e416a34cc66b0d310b560e782d49a4b199c7554c5389f6314a298c5010a61058e07781628e9f0d0c75c427d84fa3492339c0770ce5116e2d6845b1b6a091a174c5ad0e9e1d1a150c1ab176501260248d60853f0a7c150902285c30ba417080ba8faf3c5c17987d6a23308ac7a65117808e01ca753c3451d4d44562cd90090775444e1a2865ea22301541eb4dd581c2375272ece5d0c8d34f669e90e4a06301c40a281709e370c0c180863d1e3615cc84283bb20623222887cb9f0bc62c620accbfd178e056460a510d8a2a35626ddcc8718ae2fa46dd8c5e97b701fc03e8bdaa21701f4041844897a301fc04184f88987130c5e883f517ad44260a38f48a20f051c26f5105828e0cba1feccdd07fa2f5256ecc8915b93a1e09f832e9ce30514738861b1d0d440e1e6859aa20315cc6b2c63d1ac943fe0688096a1fb168c2ce857507ad43ee30c8611065912f624c84bca1f3143c2af488b869e222a87bc1cf06c930ee1e98c3aa1eb128c2538cf6a1b7142c81f8121208141762bb82230b390836106828ca07302947c94b69837a33da5a9c1a5034203c47664b1d80aa04c2557cb53163a2da2535ca6b155d1a3e25583a4807f00fc3474b5d8c7e4172317c62f16b93b0609081e70abe066c07f84c698f308e486d4c7785f63b02629c5291d41313e0908e8e989b0a441b74be3878212942654bdf83822f7671781f09047196c0d2429398fe321c1498be88537208c63b8bdd053631325edc09f015240e25d6c08317590a565ed8c7917c60a546294bdb97b60a4414d8bde97b72f6c1498c4e91fb0d4c1a788fca1e7119429e50f18c2616d2298c1810a6134862548d20a1df315c5f4829b190d3d160e2814c9817071407b814a97f3071c67b4bad873600c25d4cbad17f23d145d44bb381ce04e25d6cbb3175a05746054bb382ae05645d950ed859e0a32875c32f065643a60e5814c8dbb1b74184508f8146423a273c6ed0e92139c19c50e7823e05c286dc34721b5411e82384f882fb05f40cf81bf020139fe3168e7e94d729ac1a68a1ca1cb0d3c1b850e385f634823b3c7670651437e28084b10302437c870c46909f1437e28090b709ea10a40c08d1aa1bb05fc27a46a9982a2f1c6438c5f0d5230e2367c6210d9e358a86dcd012162436a4ecc63d191218724e4c9c913b1436e08b831093770d3c4dd50d9865e435e07d861ca1ab321c62b829118fd2b7631f8adca1a7167430c85750aee0c5485dc117006142c617e82ff006130ee1a383c1187532261808c8899eb017c05890b099130c0c0184c618c4233d22a9c6210aa530ee0968850969f42ec81b4a2f98c22f246448c170d5230ea4ecca2f06aa276258ec517169d230658e88c09de3144459348519de20c5417e8030909b214442685111091434631f84ad06061872867c50b19d600c408c84c6a19b02545f24085978e02145f44b29823e0c5a58fc61b065526fe1a78353137d28860f3855c86db325c643836d187123561a78336912f0d3444b48c1963e147c59448bf917e232c28f88c09193235428888c8939b28841aa89cc93930d4c1a789c8a19705fc27c50c982923a22863caed08e62c6a862c5071d95357e0858d5ea187029c05b81f0a1830c0c19550bf838614f285ec1c106c942ee0e1819ea173143422450b78a0213ca3f7c7ef0a2e1faa85ac82d1bdd42ce07881a0a16301740578365065142be04581a08a6312c427a44e38a6205242714b5d8c462d72856c349012a08ac15650ab83ce31ee0a28c7a802b009400a50a39d36428a71dc4df1c761362854c6210c4a2d8a853c6210c4e286a852c5bd1361428e28383c30902361c26684a50896110c0c78d170ab9428614d8084a13f199c304509d814a028c1b3509b842209b284cc5bf173137ae3158deaa12f126424b8b4ca12b04d460a5093a10e0c3a55bc35306dd) (ReplayFast.packedGroup 6 0x54a43bc4631e01219e00b886686730be419c486b839a0542366c1f505221b32433c02d07b12176017802d060a0e7a426c07905660a446c9484588761232421c6391e5921062eb8324907f03640df81f0907b199c2b245c78ae6171c2ce482fa06e06fc0cf40f781ee3d12415c0470261208606c81f0801f05440a780a3002e01ca004c00907d6002c0078762903f118422a8544903b15cc7c54819864a09b2407c0ef029d20360e581509017042c7924807828a05ca400c58d1bc51ffe24b87fd9ae6160c6f147f5a106322484047ef80ae08ea3f3c6370ca91f8611787e1061e196c720859c8fc318642ce47d1a16200c408983108e57040c5ce46af825a3aea292cee70cc905ee292817b0d5e1caa3e4cceb09891efe1ae83848f670cfc71f47a3867e1e761178e3e8f1707941c2477f80ae2eb23b9cf471ac51d16316878b1ab11c1e0de807f01c236a21bcc37f06f2197a345c7730df5198627e8ec88c830d0c724458998be0c6c64b44d3818e019a268c62b0f1637820edc0b3015e14f442781db00ba016c0b881590fa632ca0edc877016602bc29e884f03b608fe28b8cb283b7007c00981db0262213c08180b3015e14f400287ab1062134411f86070d16359c28080b1015e017c02e805b02e6061427a861b065e0d9c4068c9689a31fd411fcce10c0e211a0edc1db0fea02cc057853d1965076e05980af0a7a128c27e84f503b62114798823f00ba30846a6818518e61dd211fc4a31d3208fc6708fd11b0e0f1c3ce882a847f3cc431584a309fa13d46a6805d1842040c0c28c4502b630120edc84f0a2e128c74c80890f92361c2c4416d9e4e4392002c4d103b6001411f80b3099e02bc29e8ce110f2213c0b686130142198441c8d4d0f0e07c479744d183b600140b6823f19c202cc05880af00be211c31f863b0fb6219c43c836706a631942d68603198d08fe0ed800502da213c05880af0a1e08fc7a086390c6e0d9c29d884906a6325a11fc005109e133c345884f0a2e133c02f863510d602243e485d7196a16ac62f416d909e201c6708637047d00160ed816d000a143c4278ed1047f1ff428b880a82db0014287884f0c3e1844309823f0c921d4c36d871b09a6190488e816d0a221ecc49b84d1042220c434283a70b221684420416d89a60014427823f01121c1c3a2911d0c82187c324875d0e021d6c39b87530e36184c02e805b107e1f4440782f117b2040c0b6884f00b607441b88d4d0f4634c440f854c8e8b1dfc28a87888e0f187c427823f0c921d7438081db00be016c0eb837505ae1c1c081909b1fc1190631f87f489a7140430f823f0c921d4c37680050a1e076c309805d09ea05dc3a284d30c82136c3f54641869a0f8a269c1db000a08fc309850f09ea05dc269884f03ae1d1418c80b1015e1efc1af8779069a19023dfc005047e187c0ed86130a1e13d40bb84d30e8a0bc45ec81031e9d1d16427850f0c3e19243a986ed0e8a145c67a87de8e8b1ecc31f874507c61faa3d9c05d09b61f3a269c00509a608fa3a2c63f0f660d3c3f544d38c3e213c324875d0e020dd43ad87370a9a033c1b882b70376114c309850f0ea61bb426984f3011202cc0118695086210a211fc005047e1efa320c05d09aa304211fc50f109e017428b84db0f5500160ed861f016602bc324875119e208fc26780050c7a14f432087ff10163ffc40046418632187c324875d0e02017c02e805b0c820dc41b781d105ae28ba320c05f00ba0d2c19440058e8a00143ef87ef0ec900163a28641109e187c324875b0e6e08fc3a88cf10ea61c6c04480050c26016c7b0881b1a9a20f46988545074e11c42e784148f8b033c1ba46418c8608fc26786408f470d343f3474583b6201211fc1db047e1d143e2880b0eca0d543f04745847e02c405781db000a0d9c30f86490ea233c43a287a30fbe1fbe1a787c08f473d841a687f88e8b19243ae87010ea21b8c044815500b61d943ef87bf05e20c7c5e78bd901ce0dc482d874500d108fe05980af0c7e1ecc29e87a2800b213c0ed861f016602bc050805f00b607c411f878501121fbc40c863f0ffa14f400248198fde213c11f81db0f0a1d9405080af03e2017c406863b1872075c3ff881918bd20363fe83530f9d1fbe0ed8785014202bc0f880b300ba016c267853d182e31cc5e440058eca154c16281d718662ed4701845f103200123d9c63f10911eb62d68c9a85d3117c0f982e8847f076c427861f1016405c3c441db816608fc057853d03b632ca3d1c05f18de2064421863d0f9e1d9402f805d18de0c6c61047738dda0f8a269cf5b0ee503ae07580e709711346044880d1b0e2074268900b09911346044880d078e134a1f1c2f30671076e0ed884f0f5a08fc30f86130fea0f8c42480890f921fbc17984d10fa62f64081810b0a0220c426583c30b130f1c40e84d38bce2102268c2f30c3e017402d8bd90206447a1f1c3e309a2213c28b87ad047e1fd40ed861f0c22184c0448cef0f921d4c36d871b0ff20bcc6ef8de70e920844081850109a620f469883a70b12168442e44d389960f0c1e3882f0bce21720edc84f047e1eac3df8517016602bc29e87ad00be31bc30f805f10321ecc31e879b03b6134c3d185bb0b6617b42a947a380ba309c2e787a2903316b47bf41db8eca0c6c6aa8cee80cb03140ed8dd100c9)))) (q (q (ReplayFast.packedGroup 6 0x10cc28c8391195211a4659437786ee0df432f475785861d5a35ec3f50d793c7e3098f1ea24f140c333855aa24b04ac08c8d8aa0b719a482d44eba1ca37cc6b144438a8a13ac238841b0885398e24b8e62a2470d347184f8d892a3e3477651218792132288fc5d30ca9151e0eb8546a23b199c3294e3185f218ca43cc8791c62131a35dc66b0a0e0d0c35d8e749e9f17547a74d559aaa1912839c10320e544661e28f7b8baa3dea88ac5d51ffd41ae1d3906aa1ff39e430b8d76a1eb094c19450dd894213624d9c50713653d5e10f8f569fcf0d041728fe697332e642f78b9e901320245df4c1b987e306c0ad8bcca1af13fc21183bf0891364603a80bf1b2119f66e986d50cf91d5e22f85ad0ead370e0d781ad1bb514d629a8dc28d2f01e434b509b81be07c284cc4df01de38ea607c5d31dd12eee6188c0f02b62eea82dc33f061e18543294d539aa60c72825c2f90e9120b64168d62a07f297c2d84d459a8a353280bc34f1bc1402e87a819aa00f312462a831b18193d2e0ad8f4a9fff0f142d14dc98b7a188c6e44fed80aa3f141ed4f95805600bc8278e6d07b53e461a6835514e13e2e0d0804d033d14be29784da9e6f01ac0b94d0f8a06049c263861b094a129c6874c7785f631dc79b4b918bce178c5c84f859cca08d42d04f7f8bc62c6a6bfc63b04a635fc0a2861b09bd273e4df89ce97132abc5c444ef89de3dfc2e185c117153dfe84c8b928a5b14b46e14f7580e2173c13b4f5b805e0a2a7abce650b3d2c062f385e116013d3e88a90091cca0eec82546a3868a42c418a45c9879e1a8a1e5c5730b920f2a7a3c659089535c619f87b300a635c27a2c349033d3d061298f748b5f15e42d74f3185f64202745c3451d153cbe1a282271c7d379619f82fb0f6637941c34f278a222d8a792cb6720e22dda780c1c919ed3bb6309861b065939d633583431ce9065e15d81969dcf301461c4ed5894235da737c6111cdd39661a38e589d870d5417c81350d9d3afe1d387729d5b15ac6b94e3385e2202c3a98cee9c17073c29e4e01814235f4070877f088d297e30c861106552256115881c9127032c52f488b9116224c1a9835511290e2e1a1838a904719644114db9867e35c2277c4ef1daa2baa535c43f1dc929964e987e30921019e1fd80668d7f086435f868c94bf0ae46dc4a278e1a0e124eac45107e6382a4e9c48d0a0a1242120c31b048110a6217842909fe13d212ac30104aa4062001c15b0356000c70049c587e638ca43bc20b0519072e0e581528ebf03e486b46b1873e3b0a033c0c900cd065e03c819688f310ec43b4179819e115423c875f05b504f609e86b102f1270e1a4808b034924e62f48938922b29f41a78a3c92172754532834d142d24265098aa3069a297a47ec8fd13a60d5451348fd86a60d3c4e148a793aa0d4c1a789c4912f225c47f890b06aa248a44bc8fd12120d3448a48939116225c45345fd8bfa09da445c88b112527264e48a6a93a327441aa8a249b87140486e44438a1a110a541c0cb1b8522360df814c8d7b0e4c75f42bd80f20af2350c6a10d79059605f81649117222c44649c1869e0d4c4e04a4581ba445a4ddc353137527c64f88a45069a2a0a547ca4b13f60d345474d0fa10e0c4a437c019005e0f6a432c4a1200d1e9e7568d0e8f2b04b477340ab8f4e02ac3ca482984a609d2055c5bb015608ac2d183c510de178c41440ab902e02ac2dd85c122322192773c3470a1640fa76dc11f207d3b26117881c9a8733b46a18ce68f3301f404087989b4b14241e6910a9a7b084440e4c35878e390a610cc211ec12c7e041807d088d21d632c865b17b521c603e80810cb60ab215ec2bd1b4921a630a86190b5d202661a815b18211fde1798d3c8fbb18e432a40ab815621c2328c335078a442a055c6510b7602ac774887481571e9c055809f00fa0204176822b1c6d19463d385bb0ca215cc7bc87948ca31e9c03e80810b761e547bb8f7904561844156865b0ca202ac054835f004e095c3ee88090fee21a41a68b1e90e31e9c3ca807d010221c272ec6151ead392631c85bb0ca91ed603e80810f2a0d043da4db7868236da2dac2530b6a18641954e41844e2ca2667c509079a333c73c4e19855a0abc7ca8e189c57108429584f29be30f4c7c24dd58aee088c73c4dd184c605aa6e3c0d91dad07ee0f981fb061132660f982449617189c6e38936887b10f406b8b0a936707b42af499d84d60e3a470c6271cb92226444821511c123a6153895a91b307940ba48c7933a042c46348c991d2042c4d948bf917e232446c433d85e609ec19e4c6398c6306418d8c989b530d34673836f04f23fb26d3c3491c91364e00c8e2a9aef14241e684c495bb2b740184b9d8c72194257ec50d0a0e140457e4035806a3832185c2f506151b4e06382b303ea00e414882d90da6085a364cb9d0d91359e250863f028a137a6a8c62b1b4e1992639c4970c56378428b8da68f93142c3e44045808a43fa637c8590a06319602a84c498b70d5417c8336988b1f946a88d0e85a302041688dd4963f16ac62d4aa98582091a514c613163d27565548a2906aa2752619c25304dd309e28484cc98433c9c7764c17951a3e445b14c05978e056c60a413981d204e25dac34303412e766d882d89617118c24649db8c4e18944ed4a2f814602dc246487981f6) (q (ReplayFast.packedGroup 6 0x1c6c69883a70eb61cdc044805b1026153214fc15f0d560a7a340c6490ea233c434087888d57040c355474b818a031c701468180be01743b28f6106961a02355cd530f091a061948776853f181c14f458980ba016c2c4429f900a14ec044815f07e2017402d878702e605c40e8818f178e2fa414f874a8b13079c0b9415f80ba016c77380b1015e017c02e815f06320d9c1d9c5891829057e02e805b02b2040c0e8880502be33d43cd87df0fee1f020afc05d00b63b9c0aa853b015e02840f883470a0e0ecc0af8811108d057e29d877b076620e43fc810303a2201402f805d02be04d43ed83290696356c3908eb282bf07440af90770d550ece40d8681063202bc0e8880501620d9c1d98135109213ac3f5481b815e02840aa81f10a0e0d1c4084681815e02840aa81f10a0e0d1c34088119bfa3b42340c7f9020607443bd880500be017434083291e3a0d2c30f8e5e8d0335843e787cd0d0219223fcc05d00b605621d9c05d076630441a987f88ef7017402d812d02b11a063408eb2811302243bd47c780ba4112044c53b1fa202244024755825a0d1c264861b062102260e880890eaa206c3e3475580be0174194911b0696022402f83711e0a1bf42dd87551a6a19243118810903702247e7881a99c3040c7594bbb8242354a3bdc05d00b605cc773877a8e0b325c02f831b18bd14ee29d8f2b01121c1229dc7a50bae201405880af0142017c02e805b06ce349c3f3884f19c214ec6a587d303e2075c5dd8809063630226a5cd4b1b2f017402d90e69a97349c3f381da984b13546124c1d9a9630726cac1e9215d216e02a90568f2f1e5c42d4d618c4a189c3e74d5380b601740b8492995be179449442cf859e10ca66cc3cd0a12366a327c5d1078e193c32c8e9e99a318dc88f41fd8aee07f42ce4b9f805a007c75d874d1c7d26868108b9e933301fc7c14997932e26644d04b5d99a20fcc66c42bd81ce0af256ec63f09be3d2430d8adc945b0d545164add96ba2b726a5c4d5198533ce16682aa99531874257c4b1095e00c215ec1b70579156e2b281c30ab52e762e98b9c98df31bc5374c7d94b62a846bc8b9498df2bac57689871f5628ca5fccb7d16ae145c5ca4b99868a3652120c4b1020104ee0db831b027609025bcc0811eb126a605180b7092126664d4851f13312b2e28a851115952bc66768cf31f652b56088819a89bb12a426e4acd89de176465a496592ca2572535ca6b03352b0e0cd81a50a022fe2031c037018a05740314a6b9e2a060a51dc0e30921001e65b8c57195a001c62f4a3597322e8a4eac61b094a129c8438e58938b185430c85b0936702547ed4665a0f641f20abc17702ad18a631485150cc91ad66a983708d1726ec51a4513869e2422150caf1168107762758b4682af1a2c1b84079869a0be46768e530e7e1d4c3ae8157035e039c15086ed0e021a94673833906de1ad403c82b31e12032c2a8851303b925ae004831c855301f4154490986e237cc6f748fd8bc62642422ca67107f178c51d47e184223d323b1c21b045200c23a3c4a11d451d0e0e890f88e8325bc6ec896a8e2f0d3419c47159fba26da387c61906064152377c6ef0bed1bde48a8b3a8d973ef45d046bd941e178450c46a791be17844754687800a3cd233ec61509bd18be1088d4a8c570acc14045fd91fa24222fcc1771ced17de1a783e28867185430d887680130ce419b80090d4e36ca0b2c43302c9177e1aa8de08b8b3efc5b945b3955e2de22d7c115024a00c228cc1d709d513ee15a8ec484830b0412044e38c563fe223dc1c31c7905e6015817888ef1e5486d44698c2e43c222fc66b1365116e28287e2889f11444e2443f8c7616ba1f6c4fb1c550fae0b3883e873318ec841439788d6383a061c64301850e562508c6e830707140c143918ba61f82024c05b00910ba61a390d284ff0c0c86c421788aa37120d8c2c308b505e600b90de8273141c76040d58a163f7a061c6210c5d026631f84e280f7141463e407586024062033cac315aa145c566403d8bfa09d2005c0531ac100260d88138800f07cc3a38da10d0e374c36a86cb0dee1c3c36186b91b4616b4161845f042208f44ea8ca100162fa4028800907e20fac1f68007072a0e641cb806719522f1c21f840d00f6011465a8edd051e171463f821704fe189467782f31ea5002e00581f30e8e368434386cb0e1e374c2d682c308be00f406180670ec62f1c04c8cb50cfa09ac643400983e61d1c365870f0b5a27546508dd30daa1b0c35c82c3042208f403a8ca9087e11dc2bf807b01aa11a40048007051e086203dcc8704da033c6cb804480eb07cc3a386cb0e1e16b44ea8ca100a2002c6e986d50e2e1b0c161845f072a113c2348bc7190e034419280cf1ec605e41c8876303aa30e2005c1f30e8e1b2c38785ad0bda08f403a807b0016218c5f48ca905d216cc2e583f1087a32b44ea8ca108ef01441cd843f07b10e4668f816717fa305402080e70ce100262d68f131b421a1c365870f1ba60b0c22f89d5194211a4003839500ce32a45e38a6b04d62fa465a80c307220fe400444698b5a3c4c365870f05d21d0c1fc8bc704d632d21f7c46310890e463a08099195a026c0d386bd194202ac2fb85f908f232a41ca85df07d60fbc63f80890a460b1c70e8cb28133026438a83f908ee11ec1f583ed0862) (ReplayFast.packedGroup 6 0x2aec56784990fca1a140578103074e0ec41c1445f83da1fec35d845e876314341d84581957e2b8c4f08ad305f218b424c85809027185471d48118c8e37bc31389e28d171a2c4e5868b1f22287a345c68b069a26ec4f1472b892a1caa402d12319ce249c13d8ac68ff3075c7e947f589421e3a3f9c60b098d14ee1a284cb0a76129c2528233044200c2173c2df05ce02ea3f5c1bf02a11f7e28587db9d1e131c253805b80b6068a3ecc2110fa11f5649b8d4904221f4e08187d0827304e46a647d19d6e3fa40dc417182ea05c40ef815284770d2411d47cf81b601ca3e6c0f7105d1f26605882e8f6f142c18dc12d0f6e131a09cc6171ac903fe28581391a9a04840f390430aca157c028844101fe0c6a389c2eb0e2500060008b788f8f00044cc47c180022b723ddc001195112be00084ae8017000400547b7800227523b1c0010ec516be00085ae8e1f000438747ab8002449235dc0010d751ea60008d0e8d47000435147a580023e123cdc0011f291e5e0008d8a8f1f0004844478980021fd23c3c00118ed1e160008daa8d630004358477f80021dfa3c1c00113b11e060008e648e270004389477d80021f22168c00105a10b8600082e08e0f0004383477b80021f423bcc0011e9d0ba600082e88eef00045d64775800231e23b8c001219d1d7e00090b08e9f000461d474d8002214239ac00119111cc60008fba8e430004843471f800239b206ac00101a90eee00083ba8e0b000472d46df80021d32360c0011c411a1e0008d008177000405d447f800211fa018c0010061182e0008cea8c0b178457445818b02162c62844ed892a2ba42b5904a892708447c7445d83ce20f21d8c349012a3ae40d1841b09d90e0e494829f8bd224b2143c2e5037102c619f82e5044e02c211dc0950559076e1b7827905ae3bba059d059157102c65cc82771a3e0e3a057cab50bce2b82050cabf07622b8a044c0012125017e6ae854c80bb00047ab405b96d20692011c3bd0dd1008600081292175007e0158b68802703bc0a640058ebe0532000c7a5000a0fa400040058042004c0448023003e0f742868001000a017402d829f07023b9a00fc013015e022400f80a102621e9402f805b045e175413940a1814202bc5d38784814300040f6800500421e94059805b014217541e28edf08310286000800500420224011801307ba14341c040218f4a001402d80a103b60a7c0108267082d00860008343000a0b941b580b100be017402d8021062e30346248bb7050e056c6258c2f06f6061462a9007071a30a20edc0010142084414f805b06860c5c002805d1dce0dec1c1874e8143004c0578089003e04c402e805b02b21e12044c7a500020d0c02d850b0112390c3aa81db0826341422f40898f4a0f0c1e3850b000a0004172805f00b6004c0108089047609cc204868708b90226002800105ca004c05080970a160d0c02f812d1b720c5c73d81a504ce39741bd87d910e60014133805f00ba0224631429f8f0a02be000805d00b62fea044c0890b7a2182044c22f10a9001604480010d020012044c0af0112000419f866b0aae0e3a044c05b00be09b41178089015e1e5c42787050b76016c238805d1e321b7c24985450a9a143c0e88c051da205cc3e940af8d8221cc3d2805f00b6104c20c83a70baa09b410886df053e173c2ea80890b761814057805d00b619143a9873b0e3612dc25f860b0206164c0ac87808dbf187c78e86de8c0b16ec02e805b02e2040c41a84bf0e3e1c84398875b0c8a3be4302859310a51c1602f805b04e91b7e31386230b9e1f52360c7b710e61e9402f805b04ea09b42ea85cf042221543f9886105e63722355cc5f0b5a32da343c66b1a8119f630d867c8d0319ac1a186c08b57042c601453b8a760c522c4c12d1cb2186c264454b825a396430d84c68113000402f805b05ca02222a4c4fd1d1914ee30d84ca8973025c0cd445d8d0e076a1efc2f11fdd0dce66485ab18d10d7e1a68c4d19cd0c6e0cf8ee303350a7e1e188550bce20920dcc34907bd0016002805d03b62fcc26d415f86a63ac2064c5cf082d02be3c785e910650226113826c8003057c3c280af0b12213c0008bbb011220c4677875d0e021d6c39b880502be017c02e805b02e630545e38c5f03a213542a580c91c2e0dc2044c5891776213c05780010112017c02e805b09b61f1c6a9850f03a2040c08f87a9000a137c78f87cd0c4e0bc46a48dbf0dbe16ec39b841908e21522057c0010a762eec41c40018a76000414f87bb02be365c3c3400182be1e140008589109d000614f815f000202bc0e887c700ba017c194834b22363c7c3ba90e30efa1dac3c440af8a8202bc05081b903e230e20dcc05d00be0004194834b053e201418d8f5d1cc21eaa000c80506be00040dc831b1ac21f3c324875d0e021fac1a683708637017426d8d530a1e040c39a41b980020d7c2a0880502be02bc050805f00ba016c3b881f10eee30246188bb10c4e33b418d90110eba11740dc87010f060dca000c35f100a057c0e881d903aa1f1c3bb862719da1d4c3a8871b19e21b8c000877900f21a02000c15f0eee02241f88805016202bc02d84b90c1a1e241b38f611f66146c1a98d33177e0b0c000435f82be02c4057805d00b633bc24b87530e3612e408186ab03a205ac3bb8c1506be1c12355ccef0ea6))) (q (q (ReplayFast.packedGroup 6 0x40c0968eb316790fb617a85bd19de1d4c36d83ed14c514962f38d2a88ff429479783e78bd22582139c2f50b8609cc56c825315922bb42dd8762854b162c698427384e611fc1f382a489c7142c30d87350792399a1f3c343015618f41298eab0dd616ec271850b07ce17b4630834b21ea28a452f80f70f0600140f08f8a89c718842718763134e2cc446b85ab14a5138e591899b118a16ac52442a588fe09cc3078d630ea233c415283e70bda149454c84e315190f9e28582530c7a02ac2dd85b10c2e1eac26342a59ac61d6c39b82a512fe269c4cd88870a2e151a152cd630ea61c6c15288a5151a3c5c54042a587ce0a94598452b8b1e12ea1f3c3e7117a1464520452598c2154c1a78a530a2e292226bc2110b7111fe17a860f215226e453486490ea61b6c1f6c58d1bbd0f9e72a82a59ffa1a9a139c2730c7a16ec15285b484e718f412982f701563aac2dd807104e61c842bd42f585ea135c32183e709de2e2c0558b952156237c1f68b371c6a2c521f6c6230c7e1acc4d682fb068e3aec08b81030dbe02221f3c25305ea135c30782cb135a2cdc6bf88df172a188435942cb8b760e6405584a110b20e543d5878284e318fc05585bb04a63aac6b28f41049a44247d380311bae01b4165841700ae09c2171c5291fe907be08d8030828702ac2dd81ef00e205cc0a182e308fe351a171c35b05c619ca17bc3031d0d0bd61f6864309de135c0618b571716117c5ca84d705ea2dbc28f85a90aa50bd655082f511be33bc3a9871b05ee26b475d86af02063acc59b42f799de1d4467885071ffa2cdc251852a85eb215c1f88f5d03ce01c44d6817502063f845ec8bc705ee0bd43a5803907ce3b1a03ac07507723a621f6cb9516ae189426b80ab0b76094c30789ad0b4e0d0c33581ed07120e3c52d834b06b60d7417582f301760fb45b7849d0a3e14942b38d648b4f2d5c677875119e217e42d38b6e8bf333c45ca851f18f9169e30789ad04a6135c28385bb08d214ae5508b9514b631f42fc86ee80eb128c2d38075084b04ac3b843ed8a0e11a429584f307da1a642128fea8e33079c129863d01563aac0388175023a1cd4152832a89af2df426b8f2f12b51b7e25586230c9236143a88b6f19e23c345c6904d216d09060c082408c1f18f47ae834705f602ac2dd8ebb173e38fc12986df06560cbc1cc90e88b4f128c03a84c907920f0c1dc81790061135e4d686430c1e13bc5c5862309ae237c2d386b3166e142c73e81031806296a359c5ab14b5169e5c586230c8613bc26b88df0c921d4439287530e362d5c78b8a5b166e300c2858103172a2fe43b5834b1f1a131a26bc0710d662a840f28b950f1e169c59b84d7100e2d5a26bc1e509ae296a2d3c0710242236226bc2f30c46125c26b813302d6040c759871919e242142d38f4289af424426b85a70e4d1ace31186490ea61b6c03885bb14b6300c6ef8103042209dc16b8e0303a205d2307c253135a16ec3c48b9514b6188430788df0b561d8c59b87fb16ad183e4d68a5b05e62e54129863d0b7607942bd86b315c22d5c3078139166d183e24b8f990eda183c27185671bd91e26550878911be1ff45ca47fb8a1602ac2dd87fa8ffb146452d478984a616ec3c48b571cba42023c4c2530b762e543b1c63d0a2e154c3b285ed069640fa2bdc2530c7a0d0c0f285bb00e220a413982e50ec6185c30c857b14be0cbc70d804f027e047456147638b763592359c2530c7a02ac2dd81451e6e1e22152c253015616ec7558071105209cc71782c90d6637e417682a515aa1d8a3fdcd650f5639f2375c2fb1b721bac077832e84ff09fc87547b783a20d2c757478f972a143c28a8bf91eca2dba39ec5170aa51bae39087b28d7712ac3c740b381662ac2302c60515c119ce0f7838489a3019c28a851f15890ce61a48337812a14340d0400980122baa057c35519e237340578d58857704d426840af8a1e0ce40bb866080131aec00489df15c2200438a40098012142c35d82bb068628cc19b89df15da0d544c386eb1aea17a40bb8103125a068c04a80ae866f0d0c2858ae513ba26141aa8def0dd635d46ed875b02ee040c2878737033e19840e881ed159e3a4456b42bb8012142c35d868b15c220443a987510db61bb43718a3313be189c17c8339066e0c7c18e817705761cf44258ddb08c2261c53788e10cfe37a406586728e7b189c4c58a711b7e17a44708103125e07447a246bb801216163ca87b689db0b9440c8f8e871719ac0f6838a8013002457544e78cd63252004cabd146613b45768ae113be139c2c287151da60d5417c86210c922f6436787530ea2042c37686e30ffe002482445858a022bb41aa86211bde376c3a987510a1e1bb43718dd918b605dc27a8495209615a42b589b51fe61cf482444e789da277c57084e70e2a2b4424c87fc89db2bac51984ed15da277c35d84ee8b030d5417c862115e233b47e987530ea21d7441d81af0dda1b8c380846118b60c746fb80cb032d13b651985810a022b8457689df214e37bc1aa87531bb61bb42878dd902ee13b427a45818b0a13bc5198aed13be160435dc5bb0c5a0d5417c864918c21d442f686e3063a08f44e28ea70705161657584e793be189c32286bb1466139c1aa8aec89cf2af417c862715da20ec56886450ea61c6c342858509cd1aee3a987290e36) (ReplayFast.packedGroup 6 0x16c403a8101082a0f1c7bd85bb215224d47ff84d719b116c608080750b620f342dc86758b821aca2dcc5b102021bac5cb85b900e916c62d88415820201d420a86748d333dec49a46758cea170434c8ae88d671c3c5744699820201d476a870e8ceb1bac0808075172e16e43758b9b0c42040425084c90206300c5314673894e1a622d8c5b10b822bb457485ef1592040403a80ab0cc608c410f860b0e7a3a8c56c45b18dd6040403a8b970b6216e61e68efe8b631bac03a86630456183a20ac50b1869040603a867302010e667ff8934820301d408086b3136217044c389b5065a0f1447e432d936a3dec120c5e511ed050e0888240820304043758399168e2d047ce8b230e7a2cc4630834b1cea2a041a78a4082033ff4375839900ea16ec0808143167a170455e84150541050e2fd8143173616a465b41438cea16e42dd8075082a170485480ab126a1de41158f790e4e16c40388143027e0b5c87d8173069607441968e031555105688c83c50902105403887148b73170456485b915d11c3e2f18ab48b7301d42dd85e50b7224b233acb5b00ea16ec30785b984563afc2d1452b8cd634e2080c6eb073204045988b4716823e7433a41018dd601d42dd852b0e3e04042e0871504561c9a295cb9b174217045768ce30bc6446458d410187321bac8548075015616ec38f872500e2040449a8779027e14ac7bc834b21f514ae1968b5f0a562e0a196c5ef18c1071e25784f2820301c48548075015616ec7ff83c520121c3c3bc82110b3604fc30b8611065a0cbc12784150e62071c2dc81008e4b170456c8ac915d217bc39e471f873201d42dd8b9716b62e0430785e304562c4c2d18fff074e2b9c1fc8e728dd701d4359c5bb220119d639e8b228ce70bec1178e46873301d4375867507321c7c2e086b30ce624d479785828d672ba44c38f2f0d651c7e4d88f2f0c1d19ce2dd86728ceb01d433a822b0e3d19d603a8675073216ec2d183a70e4a170431187270c921d4c38d8f39157a1cae7ff82a08e4f23ac45685e31ffe22da392cb3d1ffa239a38fc6750e311bae03a86eb19d201d433a86eb04561c665ff8ffd0e2b23ac2f288808dd701d42dd86eb1ffe1c5479789348e2b01d42dd86eb1ffe1c542c1c58313211c5637580750b763ffc33a86ef8542181c08588b70bc623aa375c0750cea0e6405585bb0dd6185c2ba858d0f021a6438f85a7091216ec2d185fb00aa012c37788ad157a261c5768ae902163e7c60346ef8b7607e2375c0750b763de43754675828a01d405586750462087c3e046eb8732183c2e086df95d21ace2f2892c8ceb051403a85bb1e9216721ccc5bb0ae6094c1cc90d10ce91a66118821f006119d605585bb103a402411880308ce70f1424084108cc716ec2d1460f972e17944b045f9814a02e424745bd9efe2e822dac5730fd916c603882768b5f0f1c80e45a78b76402405582fb045e14e42ce83130aea04bc888458f9ffa260a2c6c63f220d160e2f189b482bb2f1c5fe815d187115ee1e68e9d1aed159e1df859a8aa7168c1df871e8a8f257c2f58b108a6b17944ab452b8a2e125c6a8871d1d5e040c0998e2c8a4b0ee43b8452182c60ca228cc4a90a6907be0f7832e89c70b2c018449d808e132a23fc3a71a610fb65c88b1083df0bec0a680ef062104be09781ee85eb142417784c7098a0ef42d742ef8a12129430585af079e1332165cc65098d0a96310851511e90a7e2e18aec84e7262c2e189ae84e32b042e18b3a83bb238c2e188b08273358c7cc875a80eb04e417a80750c8613bc2de864303ba2cf471a852483bb16f40ee88e71ffa11fa0eed0311eba040c30390a4827301d417a85c303ba35fc129827115da22b409c82cb157904e631085c30c8604e414f41dd83ba01d431f82f50b86190c05585bb04a60e64375827115da28cc38a858d1059077632182f50b86094c30781dd15b229bc38a82f50b862bb431080751ac61d4c36d8273157a353c4568519146509ce2e18139115a1634177908083bb09c403ac27308be0bd42de807508fe0bd403a85bd04e642a45ad82a511ce077459e83ed14c50a9617a80750b7a2a9c32184ef04e602ac1528b3d0f52429453185bd16b642a432184e316e21274295876903a62e6a271ce9b0a490fb61f68cee854b01d417a85bd054a2d6a1f6c7530ea21b6c290429f8e2a3cbc14f41d38a3e35e203ac07508be09ca03ac27305ea170c03a8ac90e322314307899b215219243a987510db604e45918521149104e6085864902133f845ec87530b1e18345fb40758272094c31e82f50c8602ac30781090e2a3aac677875103a601d427189a31bd626e20e9c2f50c1e26e41f68992821309cc17a85c303a62bb440a8a6f115a28cc08484ea8a571b6c1798ddf0b061d220e9ceab04a602ac0e984e3015601d4312863d19de1d4c3a886db0a4229446f58a688a43300c395854683a7074c4528a8103bb125c085862519de1d4c38d852a83a70a940e981dd1481074e1528837117a2d1c520810983a633bc3ae87010ea233c43a986db0c4a300c6ef8d79069e37dc2a38109020a084c29086631126127c33a452b8a563f82152ccef0ea61c6c152413984e616ec38c813905ea170c57683ed1579151e6ef858321090fb62c5877284e70bd42de827316b60bd42de8cef0ea61c6c1f690a51d76)) (q (ReplayFast.packedGroup 6 0x162e3ca874e859f3a9c5cc822705ca36b416682cf04da05a41c242fd8b16167c1138ea705fa192216fc2af05be0ab2324c23b03720b7e16f828c87bb01541ee459f8d4a162e764895a8ae30bec31e8253065e051c83f8720845b08b402a831686371e5418d412f85fa04bc2e4875e89031d7c240449f867e186c25384a501110ec638789ac86430e9c1d842438242142c7a24109971a2a840a189ac820b04140844141830a1572084c6e3026a18cc19081f30582090c36186710ae2127c33d404980ea042435e80750212286402485e30bca279c88c8906821304240a0895b1c8239542c4c95b162a025431386491bc640543ae821102061c047c787d11edd050602481090c4e16ec0a08fff0422378c6744141809202ac3bc802d0b5e16ec49a8699054205e43248f79074e1d4c30b86110e361bac0a084de8a770b9449a44818ef600ac04443138bc629da143c22f07760c4c0898778821301d414386bd050e042428584811caa2c544ad87230692025408187da89030a1c084850b009202ac0968b1512b60f0c29d43b78e46378c08182110992185c2cf4239825a162426482390cc50a1e02481090a160f1c81341098cea1cf433a807502121af439386a6821319d403a86bd0cea1a9c3138675021233b43a9875d0e361c041db8b1512b6089c14343b7962a256c7b782270fa206e408182d7097e380c2c581d716f9042633a873d0cea1a9c1db8075214e19d4240896d141e286c08581091ac512061db86750e4d0ede05580490cea16ec58a848108220edc2564763971a2e2c5ca872b8bde2bc2393c4d71ca91c96393897e8ceb1cac02480750b7619d43928fff04221d8c4488de3110d1d8e7fe8ce88e57012403a85bb13da1d8c4c98de304221caa3b1c0490b7608bc39547258cea1c923a5c18118a51d267b389b48e7f135c2c147279c662a3233ac049015616ec1dd8db50ce90eee30c82fd05fe0eec82f472580ea160c392804907e216ec6f184d704221c9a39ecf6916811ace0b986b303951c967fe88908e3f2c0c2f18b72879708c41e5470f941e2cdc46f8e3316ad1a6634c80488dd7425c25b46d1878e3dea367cafb0bc62d7a359c17501de05ca352c89516290ee6285812d0a760f241dc82270e991a1e67282a68d03229c48544158c46105233ac0ab0b7608bc17445c39a9e17060908d4d094e05c2295cde312f112b6057822d043a008210ac9b5042a378c6ef89c68273186c17f8e3a815f0d1c723831702521d7a010c34700421d7c18840498c8602ac2dd8049027213bc25680af0c4e1a0482e8f790a7218642ba83a71d16040c0978d83157912b6024864309de04e403a80ab0b76170450a867520ba3de429c86190aea0e9c7458ced020604bc3a98bf516791056312862713e904e602485bb027212b4302852b045610542d1452b8dbe12b602485c10b862e2c09c85bb0cea08ac2d183cd065904e602485bb0d0204e430280af045612b416b82e515d229bc5768f9f1e5112b61a4868683bb12646b941398d020a3c02480750b76170c2e08863171626c450a8b970456168c1d381dd0a0e14ac55381391735077603a8a150c4e2cf45c086490ea61c6c79c84ad03ba2e6a343c1b9055e023c87e46818dbe19d62e080490c1d02be03a89de8093012444a80af0c09198e112860a8bdb142c0968be30a96131c25386868bbf177c49285e31255177e2f285eb156502be0248895009202bc2e18075171a177c5508a0f10ae0a3c09c8b948bbf0b9434045b9936a23dc4bf823d12e1012649a85bb0092256c2dac573220502be05788950b7602bc02485b18ae6440c49a45a7845e2ca2057c5c3015e2df2273c937063b352410881030fa22c52057c5c300922e542e18075141e33b43a88a5b19e20d5488680af16dd077631386490ea21b8c67887530dda0bc41aa85df12d61cfa024c049112a077216dc6490ea61c6c36d85730b363d341d382111ea107760ee8211009201d467482739bc640a450c41dd8b6a0122058c6d90dc634ca024c04900ea190c2dd86051342170c5ca8b57166e283c42b895b051e02c4550813986a62bc40ee87648163283c302834105ca04e45be866b016226b471984e711bd09c624b8eac847b09ec6a1414385e2189c6768de317b21d7410881030e021f446944049828616c4024895b00ea283c1138ced0ea21b8c11e41dd8be6077211ec075141e18842d285bb14b60be41aa8c61063a17b411e89c51a5a160455041dd99da1d743808af108c23f3c55b81af1b79012602482db04e209cc0ee85a700ea135c50945a780ea170c4f184d78c4e135a16dc621009201d42d885a6853f0eac58640498092050e14f8b94809305544ad828f099e16c402481431ac61d4c3a8875d0db633c4371870115423d8457884611f9e2adc0d780cb05720b6c36a86a50b721ebc36845b99a922ecc73f414380ea283a024c3490c7601d405585bb05ca139c5be89ad141e0bc46b1875119e21b8c0f283850696318482486cf221a17b411e813316de10fc4e2827504de050c25480488b63170c30245a7935a283c59b88df09af0bc45f044ad94c617045194415879a19d4196ceff172d0406256858c80eb01d408085a7078e135c20a83c70659169e20a810100ea16ec2d391010b61169e11790ff0b4d16c64c385c11361135e1178662882b) (ReplayFast.packedGroup 6 0x19143ae87010ea61b6c115828f0afe05f44da810505e21a6449b8d4900820d2416d876d196a0b5c135826106ea2f1c62f806303e61afa18ec6b9043108560be8105042a16d44da80490c4e19143a986db12c62cd483a88dc842b05f44da8105042a09c64f58ffd111d0856024817d0c961d7438087530db626d408282f10d320c747d1417d84e240a40be8049042a0bf420a86450ea61c6c13881050a6a27b20bec27102f908561388215009232d41d885cb13ee277c1f28a14877333941364271842a09c417e83b90dbe179430783e512910ee613883cb077233b43a9871b0a6b0d14117831720d630da1e5c3cb04e308541dc8ced0ea61b6c138853520ea1c5229ac887001e266a138c271009232d41d88ced0eba1c04147822b0a6a02540dc87d105ae09ac4078375180a021229ac3b90e7e3bf21d8c1050bc20ec225cc14f02a200ac05a828c8773041410a88bd001e2c8a174c5d5045e3ffa10ac04905b6085435e42db8baa32d210ac21505b6178c2f085e51166230c88c887c85b7085416d8c010baa08bc7ff8935045e175472282e885b7085467687530db60b6c83a899a85b708540828b22842b33b43a9871b020a0b6c10a88bd0d4e17541dc42e987760ba223bcce106290f2e13882fd0e450ee623f853885b70ee424b82150796173c31388871ae615ac16d88de87970124473888705e23d5210ac2710092198c09a8049042a11dc60c4215a12a08540a8880d037e09ac1b643b984e2041445e8ced0ea21b8c09a89931cfe2d1a138c9d7009209c41dc8cb50b960f2c00787828797178444f43b9951a09c41dc88a107ca22621dcc271001f0854007909484e309c44eb42e99b6a0ba2138c10507720bf42c481050772173c02482fd207609c469f83cb112a0edc60c813511360b6c44243b782a23af440780a3037e12e2138c3b711362214138889e87730ee47b685d5045e3ffc18943b9809204141dc8477183214d42c4ca79113a135c4ba4535826a229223bc14f02a23af4435802b005a03ec05a80b7051a10a42ff8c808773175454688a50bc229f4719897a876f1c945404215a12a054440781bf02b9041610a81050baa19ea10ac6bd020a08542ea83c70bda3dec1db857b11dd08560828589009214d42c582151fe210541a484770772177c1e18a748bbf142c32285e112f61d7c54e42158b1614d40828589082a012432287530db62a7c2ef891f0ef61d5410a45df9516228c28583490ce242522c5c1050b12105402486450bbe162c31887890ef615b428586748c631dec3aa458b8bbe14d40828589082a0d2423b83b90ed6012432287530bc2142c36d87510b1615b43188e548ebf15b43af476b8ed60f0c2f090048ed70124322850b0ed615b433ac75f1ca9177e0828589082a0124322875d0e021d4c37686db0bbe1dec3aa89b512c624dc33a89588ef70f0c4984775869a3c1a2efc535020a162420a80490c8a1d7438087530db60d2423b83b909ce26d21dcc349077114d608290a31629041608289df020a14d41f289f68a6b04142c48a14884b08ac1c1c50b0b42408c3008575084905f62f08a0e820b05f45378589020a05f41c184150092191429a8a330ea21b8c3a986ed047a201443d4535882a012432287530db624ac4da85e91bc6352456f82110206333c2ef43838bda0e0a0bec1050b12105402486450ea205f43ba85350ef60f942f289188a6b17b47b6417d8f1e05f429a856d020a142c2c48415009219143a887530db618c4120448b9292122c524478f82fa16242f687238bc21d8a29ac17d020a162420a853510c60124322875116b626c439188e68f13012432287510ed617842c5c86311b61c8c4d545358bda178429a417d820a16240be860e820b041453781050b12105402486450ea21b8c302822b0b1622b45648987026a39fc57647838bc22a1a3bdc8630f0625f2082c1050ef60f94546477b8b1210540248645020a1dd43bd897f0ea2218c3c1c8a10e462a223bdc2270b163db23baca8b07ca2a923b5c5e116a904160248589082a19143a987510dc61dac3ba850b0db604142b6877b110e18c66a4863102061254263477b820a01242c484150c8a1d44371876b0eea142c20a80490c8a1dec1f2856d133617843af83cd16ad1dee02486450ea21b8c3679123107d04162c488e70ef616244318049082a19143a886e30ed61dd44d887530db61d4449b81051a911dee2c48b5a8eeb089c2c585e10eea1de61f28b568eeb236c5aa912314ad1db615382af19ca20623b5c589082a0124322875d0e021d4c36d876b136a24dc6a4821102061f44196817d87ca2d7a07cc14f02a203e40be476b825a2e623b2cb5911ca448c530475f8ea61b6c3a88d6b0c611c8e6f181050e4504be30d812e850f175414343bb8baa0eea3a7c3411b291c8601387208b17162c11cc795047117b63ca85ec88bb141c22e454b8a16152a2e8c5d11cdd11ee070847a82f300b40bc45678aea159a393c08d1c0105ee0da817a8e4300643cd46c9818e1b22387c5cf1e351bae72287a48d4b1dd4057469994fe202c451467b809232d233ac35f14b119c640787c88b6b28342f489048b13162435e85cb112a16c22c4c2fd0b6a19c42c445b59caa26d447e85cb0b6919c62e587e11bc5041602082f10209198e2e78cb48b3f203c0a782ff1cf5))))) (q (q (q (ReplayFast.packedGroup 6 0x3adc08189930fca268a11ac6270c8e1d7438087530db61f5411a8992847b1f943428103064108d64d38fc31345066e0878105001e390402486270c8e1d7438087530db61f5472a40ed8dda0d3438b8fd303521bb431382f90e2e066c18f80ed09323892082c17d001e043c08283491eda07d672281dd0246044c37583bf0901077611a831503ba18647c041dd846a391418a86a30c323e1a082c17d001e043c02481dd012a14341a481e7034205dc38181030c4e191c3a986ed020a36fc3a0898083bb190c087819d8a1a0d240ce410f8c4e0c4c02486470eba1c043a88cf1021e150400781550bc62c6c1a98fb31ec22adc48485f30be2209c06582da821f24d40078e4111fa012403d800f1a9e043c15085e316160844321823d03ea0774581410f86920c4c676875d0e021d4c37680490bc617844c68b0b042236a4087423d869214040ce4127824e0f34613410f8bc2043a0cdc627033501ee03d800f0b4e003c03d8e4112b5066e6a185dd2095043e2f18a3680f7043c03d800f02aa066c2a086270092191c3ae87010ea233c44cd87b913722bc47b085f10be63f3c55b8523019619da0a1c6270092191c3a88cf105d1043e0a1810f0092066c2dc89a71336264c24b8fc08337050c087862700f60124323875d0e021d4c36d87d50c4e012432387530dda17945ff848b1222125c6a185dd1ae5050e49a83490286189c03d80490c8e1d7438087530dda08ac6d4883e821f050c007810f033623f20fac56d103a0cb2087c62700f6012432387530db6352408181431616084466784b30afe003c0aa883f1616189c32387530db6352402082f10ea21b8c376823d069a1c5c6a1831f01d207d410c86a1021d050e4ad8e55028601ea11ccda51baa0bbc6bb419b9b4a0f346bb860105dd01ee0078f6d0b4e08e40078f6d0092066c03d839902fa079c75b83128733189c32287530e361b6c081811d022235244ba87a112e6125c3c084bb074e0f942cd85cb12f901ee0cd862700f6191c08187530db61c6c6a4839883372a041f3865b01fd01ee28381e71ee63af40cf819b0cb601ec2af8565039a3b8c00b815287cf141c0f381210797067c75e816e847308e4313800f009219143a986db1eda0f2c53d8a85092e2894825856d152e11dc2d389788797012411c8a8106262a3424b8fc102f90ec62d3800e87333acc4ba4351825e0c4211cc00f1eda04841a88313079a333c11c82110a550d4602486270c8a1d6c39b87530e52048418983cd199e39ac11c8549042212546f1897712ea1444221430f8946438433042db835e19da140c2230b410416178810482f7333c73c8109825604643c040799c2a1ddc8664063912a08ac1538ce50eda1754137400f801e286400790290092003c0318349051e1af42bf822b112a0b6c3b682d7196a315c1358261178e317c01c81f304321adc6d082451e22188c33f406393ae003e18780630092189c32287530e76003c140835105fa04241cc8b410a82012431386450ea21b8c67887530e361bb42678b9714ce2e8417c834d0e2e3d84578831f00f217d407487e502f50e664758a670ff22e0a1a8c0630092189c32287530db6003c4da8d4902063cf41cc8b4085030c3c03180490c4e19143ae87010ea61bb41a48281044e0a8e6d48a6685030d24147830f00c6012431386450eba1c043a986db136a24dc6a482110082040c1d8857f112a0b6c3b682d706ea0dbc0e8835105020a3c65a8c7f04d60a8c0ae80848763012431380630c8a1d4c36d830f136a1d7438084e6861f018c5554109809212842f68d99021223745bd877514b104263aa83a70f2a04b42f6834712623f541de874d0422164c2b483e680c7018c0248109061e0bf41d883cb0e56160453143cb94d208f44b443b1845e0d1c31386450eba1c043a88cf10ea61bb46d4828f14d23d84578872b1f9e2adc2f885f3035e218c6de430f8212012431386450ea61b6c031800f061e0ec42e58415079511de69e8936882b16c41d8c0490c4e19143a986db07620f2e2f28bff0e2a41d447b43b18092189c322875119e21d4c36d83b110b2040c6a482e88763012431386450eba1c042f2871512a6225c6ab430f8212012431386450eba1c043a88cf10ea61b6c031822b112a0d2416d876d05ae0ba43ea8ab71efd0ba63a48fb313710426031800f021208bc1a3830f04e3185409c42158bf632da084c10902fb1794490410982122a0445284d712fd0426031822b1b4e21c421283cd0625018e031895a820b0be44b740639eda178403182fd0ec5018e2f08108801f05f450c817d16be003c031821500920bf420a817d0c8a1d4c38d810517fe09c44758049082a19143a886e322460ba451883e50ec90ba6174893484e308bc17e8aa510060f945368347077611da007c17d16be04140be806305fa012420a8645042a2d043a9871b04e2003c475427188fe3dea10ac95b02fa2d7c0be88eb020a05f403182fd0092105432282150ea21b8c8918135044e09c411d84b9182909c652c85e7147108563a9841514fe2a945458a9f0ad2125c8258a2a80c705f408289b504e205f44da81050092189c32287530db6018c10a8399a0ea23aa10ac8bb001e2c82031c17d136a018c02486270c8a1d4c36d8937042208542ea839880c705f44da810504e2012410a8895082a) (q (ReplayFast.packedGroup 6 0x96c68f8385063e3cc4197832500e609a452281470f3a3cbc10e809f014e02f404486b1050a15c47098f0d09de045c08f844f07e61c240ff8ae91b46321463a8c9117e209f427d411f98d6332c0d88cd2822f336c63681b119a902b619f80ad0a0e19ac32f40ad815e1e8c057811b0d5e0bec6b881170c7e345404f80ad09223e5c40b4117815e35c417d811b0c7e1abc68a8db9022e1ecc2b8811f0cd23ba46f28267063e08860c98378823f17ec11684ef09860e62057cdfb023e3904138811e804302bc1108233004109c608d84ad1d4e00b42558812823f256c741895b0236047c1388d88845b176435d84ac844b0a7c59b41ef965e0eac58241cf875a0ebc57741cb80fa020c69d414f839e0da2094c02d07b5046e08d8299025104be6e383148253046c0e5811f022e04b40948d1f148a053c19280730a1a029405182eb070a112c2238225025d072e08d833f1b720c5c188826505fe07bc1c783851046072c0b7832483df07946e3414f8236047c0948d1f148a01cc05280a305d60e140978269045e0c6c0a781ef09de2d741d8414f8236363c039412f8f660da208dc11b0cd2194c689905b04ce0c7c19f86150622064c1bc83868237100c0a7850d08be046c1df86510d49046e19f8403029e04bc116805707b600a4016839d02361e1c566411b880a167c08d82b102b1046e201822d00ae0cfc0a7812f07b60e6c1ce840508be046c30281f913520a8a158c22d08060cfc0a7812f080a117c2cf805707b60e6c1ce811b1dce061468680090a6e050c1fe42a3a1e60ff485b88be825f1e54096812e845b053c286811b067e117c18b8117045a19442a9422d867e100c116854b02361c8418b81170eee391c30d87b308be053c286800903f211044d490f3216e33dc0d0838104ed053e08d845f05de19ec575411b8806117c0a7850d023616641df8651015d046e0a784050bb207bc2cf82b1044e046c16d82a311d5046e2018405029e17640f7859f1bf6046c256839d07360ac412e8c051dce05640c2818f0206343416d850d08be0de45f283b308e2287450189ef188a2822158c2b11dce101416d88ec85630cfc18b8dfb095a14340c783811f1e3d6c16d829512c9053e202845f067e100c2dd8489063617b42cc8d2f0f660c5c0a781030b960ac418988af11520be4455431386d60c4c1af8bd3183e00e47a58c430326063c1c08bef2142107a158c403067e17b420287b31a5e053c18b904f08be12241b583071dce064c0c783811eee09b412b8ce505620a5420a8927212a240220ac313083e10546d783fb17490c6e1ff831b07a9107e5de83fb191d10565e986d31905100e201833f045e3a4a201c40309861812201c403080b047c46c4403880a100c2ec81ef1bf612b42bc859f0eaa19ac238841504ba0b6c17483b313de28245088a1d13f200241d78e72882b19ac32c833f1a5a186c1d289a9091200b4211843d083e33dc7d744059e4610121d8c4ef0761101619f865f0a0e1224201cf970c090ffe285850d07a90f9e52d8b9511be283c7618b5686bf0d7c46b41ef84a607ba1d8c5fb0733337c0ffc1ff15d10d7e23988b686a31424224434584d6097c72e432d9962329421c8bea8643153c5e3431f867e19a41c743159a3e0c5a0adcc4717ae056c611431397720fec62c42998532344a17ec39112b50be64ed879e85df12240fc42e9828226a46c6849085b7190c17e85d883df0cfc17d863d06560d7417d863d03dd0a8e2f28882844b1dfc1cd822507b5019e268806715962b6a14cc26920b508e6232855e8247048c11c840507fe2f0211ccbcb08023292097c3bd06a1046e284833f093e1ba426383bd023604bc0444235879a12220cdc4891f2d050e0a1819a824b049465041ff9f3e2bb20fac27b128107762398b1883372d445c3851f1e49050e8388f271e49050605c8dca824f28d410a412587ee2f1a091ccb1178a100c64f411d8bae349a08ac6352049044e3c087351ded04167728e95211e1572076c8590e8e393c629852908f2050203dc4a3061e0e6c27c400f83723bbc70a90cd03fe1dfc2988fca8017002c50c800b20520d240768105001e05540f3841d00f63adc088811d0f0202541478f7d077e00c482e8223037209ac042410f9b4a333c73c8115024a1e02082c00b0092003c03d810501da40a4093834503ba040c08981230dd60e9c32587530e3612fc4f641058016281c0a18049001601ec08289d70c961d7438087530db627b4087896c8287002c814410f9f82181c30681030fb20c22082c00b01da40a4007823900f503b600586bc80f73c0c005c00b076201ea005c00b136a012403d857f1556299c31386470ea61b6c49b875d0e021bb41af80ec80f701ec4ad40ed8c4e191c3ae87010ea61bb458582f11b7e01041a68ce70c560dba03dc00f1c82002c03d86270092191c3a9875d0e021bb41a489b516160844151407b9556002e087800f00f6050c76a800b020a05542678bff0c4e012432387510dc61d4c2f280ed1221050e4ad800b83360d24087800f03ea041408786270092191c3ae87010ea61b6c3ea80950a1a003c03d819b1daa0d2411a85190a6612a414c90d705b6079c3a585291d6e050c510863b090a002c70c42db8692143432f86430cd908d631380490c8e1d7438087530db61f5438d823503ce) (ReplayFast.packedGroup 6 0x176013805c831b179c58d41798bce264209fc1cf03dd044600a8895126904163bb81c6802b005410686430cda04146d38934820b008408286ef0b0504163218015041a0124010866d126a0d24790864b0ea61c6c3de83110b060a8430382ff02060e9c2d083690c2e18642bb8dff19fa063416f4015802a08bc1888015041a012449a83490f7a0e0c08880c30c8e1d44678810505c60bf417c85e316be2dcc0e98aaa820b08341888015020a24d41a487bd07060f4c1e0873502f2128c2968031049640f41418e69051904461e984a10b1a0a2a082c5fb03ce16bc6a78c4f0242353414a84a7208610b41e9811100fa041409f82428223141c8058823145e156a00ac049196a175402480150042044406186470ea61c6c2c182a10d9e3c5c45b9053115904fe67b80b5145e07241774111926a0d2418881e7083a0d142d085a306d218643088111027e3744197436986920de21a2c0150186012432387530e360e9c1b442e395f62ad41f28b12802b0c442838021126a0d2417185a10c2e15dc2ba834505be0054047858d00610b8e17183490c7e141c8278d2f070e2c7402d808f07ae0e7404c8cf71e8a141c26c855519f90e1e1a48145083a0b7c04787c086f316842bb8781011e0b7a11cc2390ac90d7e2518549030a08b2084c61702121322106c20d0622175449a835f1fcd0da61508d310d9d0a361668433051a00ac3b3433b87a60a2e1e08112841b14ec188820d0b9630ca12ac28b19f20952106c049041a0d0c2858935054e0abc13c82cd04da0c946a781210f1607940cf834b02ee030c32287530dda0cec17c435f859a167482e90ed14bd08361888343126a0a9c157820d0f160c941a3c2cd04d908361ad820c868b05147a4433f870a059c19440678a6e32cc6568bc707f6019a0e6c1cd0cc10c7e0f087be86370d247f382e500c60794513824286230c447818a188623012449a800b1fce09e431386470ea61bb44228c5b0b790836106828d0baa413c30042ff85421a1438f42fd8bc62e8217dc0bd0d160f9434042f99492298c1f28a3285df1574237870485b7028c830408b81163eb2151c39f05450b3e3128d548053009c014857c855b111421080ba854734647254299891232b214ac50317c50a1e28689b280a3014416f42858a1a12bc2118d0d216e432c0c590f317c909ee5928b3f07ca2afa117c3c71ee1028616d80a0822b04545c74021845e3cbc010427786be22b2117c95b045e008417d8e4684a324e42a342279f9243dc27a41f581ba09b20d8c40d098902b605689c113a1066e5b58a90832711a42634165809601ca010c347004104e64358151037e157a08aca5d04f62572057cfe30891008601090c5015e17ec0c940af815e008408a812f80160d844e48c96822b199c08a408381723f62010c0af004212b4041850d025d03265a181f5148500860b2802f004204e406482fd032506665a38f9d168104e6113864881930084064843f015e002c09c89c910d20c44081812d059d04e62bc8138819302bc0b285cd0191064e057800b06c20a8a0b2c16507222c520b2c0af0016443a09cc5cd1f4104be3cc82f881073b6c5ed4021810602bc01080c98cda3c8a056ca5515360d3450540218042020e68885fa808f02940538602804304e405789351d4e186c17f86151c762e6411380830cda008402380ad019204bc15740c98c360d1475a90b7036102b620c80ad04ed008649a8ea70c32186c113808301920a1c206826b074a1f0c01040c98b7602bc33685851d4e186c17f86151c762e644078103051e0d84064819b07e21024889819303323b9c445816483370e9c1b08489050a0f5414c889505dd032661b80c90335011e0578489050a011c0fc40c98826119c06440478ac6011a041c083027339042d389308107020c753861502723cb4041822708d60944270876c84a3020c7538615027211ac77d85cd04a104e604181391731066e0cd80088273089c05783970cda0ab4097c199222502f618d8a8e8107020c05e8e468107020c256839b08d604bc09c80c9891e17e403780c90c0504e604184ad073610442e785fa825f020c256801b0c2a04e41db802f05160e6c0578361050a1224097428586c20a12097c0af1f2e0c54192812f04d6098c134836d07660a5447f431b939e0d544df8a22862f2ccc593873316590c565ae83f507f23332177c9c9134a0c4a0b2cbed198232fc0b28bce85b70b6c1778b38862727c44e6834f06a626f217cc7e90f190bbe1d583af161d0b6e1d683af15e50b3e5a28b8516c21c745d142b18a0a3b2a151c9c9146a326a14fc5e713cd0a6666083fb179d0a1e023832501b60aba142c68b192d09f605a80a305d902be05782cf011202bc6fd828712b5047e29b811e84e314841c2426784ba32d2132c5d71dd108ce03a8664845b411c27a411f823e32ca10ec5370363050c65941179632179c5c940bd845e24c2057c0af044e08bc4ad40af815e0cfc08b80bd04de0b34153411f955e2e242d9851116c9045e0448d2d1bf6045a05ec089017a01b42e78263081e046e2fd8006822f0eec4ad40bd811234b43d98dfb07760cfc057827704da173c67288e8815f02246968dfb07760b944ad40ad88ce3b7a023ced700e6011c18b4089815a046c267833f06d602bc18c87b31b7235c417d863f04ca))) (q (ReplayFast.packedGroup 6 0x98c12d825f04a6303c1928f77040a004c65a90d500ea23e44a5891311061f5c4a040139eee303c03b898e800b0014129800306d60d0c5e3803500ea32d4130825d063e321c00a8c57002633ec01c8c151e9630e41bf818f192e2fa487780c080ef0054037c3cd0b4501b60ee8298800b094c00180050baa01b403a8cb480db303c093400584a6000c1b58005178e00d403a8cb504c20974643801518ae031c0dc80c3040a31fc86a82b30da61b342fd86c90b56066465b4035981e094c093400584a6092c00180050a0600d402282310fe501166678014806b000c00283bb077100161298c0f075a3a3c08f807504ce0052001c45f018a099418c8003006a0014081882b060603d407780f1182a30b40368329065e0d7430f80450a6e047c6598075132e370426a813c80db097c131831f196a01d408f80458a0208b2002c0c504ca00d45fe800300da011400282e504d608cc65a404580ca18f47558253011e0bfc39a835d0f7614041424005818a099401a8bfd00060184022809b000a09941ae806500de0d6c05d806d06d6049c03a8cb504d2103c6dd800705aa11ac85b40658a6e32cc45f8997021623045968ef11665001604d86c5070a0ca452f81d1026603dc0df822d000a14dc08f861f196601d432288bf0eb61ab40b04045818a09940018263196a01d40934035818a000c285803500ca0b9412f809b008a0ddc194404581ee058c5da8d870089019606280030a16019404d81b100da01dc10d82fc80ef0194062800304ca142c04d81b104de084401a827106ba004c08182ad0c3e01dc29b866500ea191c07d8cb880cb0314032800280ef03944984065849601b417e403580da1fcc125809b098d000e06283f106d60c6401a82e500ee025c5e3806503520d741bd80131872000c60a41a986860ca41c480f702c603bc32c906880cb2f1c1b58bfd006e064c1bd8c3902ba06a4032419398be0c641948c9701ee30b41c68e0918fe30e481981bf1c21025e03b8035018a026c846809706fa190204bc2eb05ca0ca407b8163068604ac28581a11b0e025a03bc03505ca0314132826104b232d462b807512ce2e4a034c889110500d606283f1063200d41ae807700d2004c11086a880d32f1c643835b06d601a45fe8327006e0bfc2698db1052503ee7cd89968137184c1884077806a03141f8836b06320b4c5e38c1500d208840018c3880d32f1c64380c7026e056404d80690d1a1b5c16e4035870a1b1401a8a29065203dc0df822d043900d61c280c507e2093c07d8c97190e2f1c60a80c7056e06dc09b81e9030a30b418f80bb031e01dc226803517d104de60a8bc7063205645fe8c1301ce04da07dc6c5070a0fc407b8163037e053407d822d0a6e064c6598c97190e2f1c6168bfd037622fc4cb80c7056e01dc01b810b1c1a230422c8453062d064e3628385037e053407d8163098d03166b4836b06860d8c1ae8acd0b4a18f412982ff048e031419283971fee0c0c561882b0256142c039819305d6065e1348dba818b30e40d48c5f178e0b6406282e520661c4c63f844d032d06a60d581a9182a03dc61642d986860c641c786a90cb20e72123cc5f06b60dac18c837b190e0ad41238dd30daa0a4c1928dc71b750a4e62f8c87056a2f1c13680c705b20a3c6ee804f05250d8e0478acc86af01d41b1408f84a6317c31e82ff0b4a0dac18c8c9721ea023c55480f705ca40cc3638c2d06ae31fa1fec073175612721fac5d30fb90f6e12c82aa873b03dc1ce4003800637d21ebd05d006208dc2a942818aee0a021e7c4ff1d490f260de909a870f18fc1c343bb84563f9c16684ec877319ac5ce898e858b2bb41d880c300ea24b456485171bb634dc7eb90010bd60b146e180cd08aa205434a427f8c7a1c3c129857304fd043e0878110876f0eb449a43b18b9644021d6c02321fe19cc6bb41098b2a04220bec17d15550e962398b0c873b004c0cf4399877e0f4439a43898652058c1c440af815e12221cbc01314d50e468288988870f0c0c88243838292070c7768e88855b0ab417f82fc86bf142c095885b09910ab60959120850b185c85c80f7045903961e18e3509460a14125832906b60d74398822d06be062c07282ac86f318e4188c6170c3609fa0e6c0f7039a0c42142c54909463f5408c828500610da62eb87e6868f008c3b883cf025613320c9c63d04a6064c1878e5d21d50c3e18180ef061d0d1600b82cb0c3643aa188c4fd062107765c281dd15d50c46251822c861f094c7fb421b8496086c13742f785ee00c2154c26b04d206e2047c2530c7a0e1487a90c11119020604082a880b3023c114806d079204ac02c42ff80560c0412590ea85fb14943be42f9868e0a9a177c6db0dda0a2a14ac0950692143475b829503410b8e00582a180420a82167c517059d0a86024864b0ea60b8c2f086ed050614344b18095068626d415081a302ee0e0477782791cae299a150c10305410b8e14189630c961d4c75b81030bc20a8604a89b5092616da072c06f01c90a560788b1c851b3f1458e8fda81cb0234175848301c90a2e6f3907307c50a0e2bf8b14848717a4486422f8b5a319a106c07105ca0d041538f75077105e60bc89ac83df01c406e848c80f713f403d41d389fa0c3a02ec01900b9008e2528022839f174432741c98042386a0e3c50d0e4d) (q (ReplayFast.packedGroup 6 0x184c081908c820b0d0c33486571c4e35a408281e5133a1aca0b7c5bf010d05b6250909882c3377c52940258056009417a8016800b190c42187dd0ba600120afce7d02bb196471341578a0e33f2033c1d700cd025e1a9815f0e3a025c63940fd8cce03f209ec1c10705022e1a4808a802b207400a41379b4a0eb202ec02b00b904c607289b6825312645f384bc824f042c3fb411f8222443a022cddf1bce0844081881d0089031e38d8729018d04562758a52820b19a421a40fd8cd202b207dc5d50af503e673c811081ef3e3c33640f58aea1682079c02309c503c6407906501f103be0ec87c50a99016e00d805a81cb03944778e29135a016c072c9b51caa006c12040c986820794286809503420b945138eee818f126411e40bf8a1a0d2404a80bf047503161a783568187139421740c183763642058c2f10162352205fc1a304f23f1a048c2f30c961e447d180c10eb902161a680be80b708ac088402d8e6a0cc200dd0ad005a006c75b8349066e03c403f809500b6015c1df90d71d720e8c7d480fc80b706e41a4801b066e01fc75b80f10aa605ec04a828f04d600840628155010900b600d8349066e01fc30990ad045606e4163802d02fe016c21082e680b7143486686c109e500b61a4801b066e01fc75b80f1045606e42a9826b02f6060c01081730189006e04a8349003608ac154905d05bd006e00d8155012a0a3c042401f84560b7a00dc0950a1a0d24010801f005a006c1df90d71d720e8402d401f8042030c1a485570456007c0158648803f02545f280c30122143458f80c7084238541e683491a360a3400f81a2818f07ac0f1834908563c842aa853100ae3862061cfb90186067202dcf0f00b5030e7dc90c30186174c2b380c68187433407080c2818f143432880c91f72430c063842e8193174c1eb40c79f72430c04a850d069206042588531034642fc23d81c301e618dc70a909b0c3a165c0dc40c58692025414a828105bd030e8668eb9078a1242060c2110e021f4a05fc0bf0206379c36c86db1b9a1bec0ed8d1c817f143404a83491d6e068c0e8815681670d3c04a80b30df61b6c3768de71f620f8a059d0e51bee074416b8337037205dc31740a18876109c1f78d9307aa219c7858e8e8137139429b409782060744099816e810f025c043804915d5025e5768605012e29bc0448987010e2bac6f787530db60284108809a8143025c5378089130e0d0c0438aeb1bde1d4c3768621022214345198d750206333c55e85ab115a079475b819f125a05dc19e8ae8812f021c5758def0ea61b6c3028021130e025c04dcddf1465025e1b5808715d637bc3ae8701042204445198c6f1bee09e4148823b1259023e09a86330e8a1b9c28786fd1f6e157a043c60507ea28cc043836115da277c1aa8c96810f174c689407b85e20d4c837406d83ae357a034c4a10c6e4264846406782da405a032c4d51845015e11b82230061014626f84db0952348a027c05700a100ee5e18bc909d22eba01bcd4d0c26195201ad0c3008e3e4c3014033834a0f240d14017802e04a2002c035000a0c6401d85a50c7a344417f8c5f023e026c01b830f009e3fb40988ecd20ce32840198c5717d20284218806510562f1a032cc99017e1a44361404f8a020b2c0338e6a806f344408f8bfd1d1e00dc19280b31a2218f417f806d19fe013c650825518fe045406483af0721013e02587ef1a0601cc2b18006806f18f417f8bfd178e00dc6888c5f063201b4336843119fe01940278be9017e021c12a86930ec231fa032c26d18ae09f4034909b02b900ee01a800500762b3401a80050c720de43ee865305fe196432d806500f60c944158d1f216501ee3ee863905fe01947f68ca10726317c18c81250eae0852032c6390ca6196c32c8345098a0d1c08c90eb00ce01941928d1f07fa068405180fc80cf07340828d6f0651019624480668077019401d811e80cb18e41bc86530cb2196c0328325016501962638bfd00ca1f3404b8329190e0b24113403b9d1e2ff413d839111920f944634035806a094c56687dd018212241298acd000a098c130825d0692030c01d8cad04ee0abc833818f01de3b9a01dc005049e094c56680c104c6098412e80c306921224125850b0256182c04781cd044e0abc0c7818b0bf601ec7cb81ff179a323464d8c3f1836329c01d8e50811f092c0028253159a0304131826104ba030c08c812b0062023c062877d0c720e7c1918ee6818b0d240c782ae81870d2431c8653190e196404b40c184a62b343ee826104ba06e201ac253159a00d43ee40b38cb6196441181a3037a208201ac253159a18e4002826304c2097401a8653190e196432d80971fda0494496820521a9025e3e68c15026e069c0d581b718722f7464b408f8a6e122413b88bf195d01de2338602806b24c412580138a120d1a002c0030026001200ad1150029004e60785d5196a01d413f8126800b117c0098075000a0dac65a8035064a09ac0cb4035800600140098075006a32d42e58bc700ee0054244822b0b3232b476c827701660b142c7407780ee08ac276407788622f1c03a8cb50afe01dc1368c870b32328401d812507260ed4269407786d60d0c67d837d0352064c5fe4035996a172c1d6801504560eda009c003181e0ec409340058006094c002825b0026445400a80348027) (ReplayFast.packedGroup 6 0x234c2bf81b716ee017c481894f007e0bc41a9807b0576142c0818e7d1289017e469857f03622ddc00d804105e20d4c0188009039e2d9c0eb82bb15ee40b402f4041836e2802018c2f106a602c406588b900621b9437d87691cfe34cc1b783711ec2406c15a851b01e603ac07386e080630d4c36d89371a9200c4081810703a201041b7829d10fe3adc45a85e311a101060ec81d505e21bf437c86ff0dce33c439b8e7f1a663ecc80d881f058603b2018cd49020e24dc020821106a618b417881b118421ad475883710a3a07ec37e86e71cfe00c424d87390b0e15bc46685c7119d032e03d810b165502c61a98b3111960f7c83a810b0db21b6c0588cf10df63ecc7b0836f06e20b0c0d784610196043a01fc903127a21fc01f894e81672db45bb8aff0692141c0598a4c836f06c45b785d30fba06c20dac349149e02cc4da41b196ea40ac02d85c4835737bc3ae87010ea233c43a986ed0bee3eac2898d791bee03140da82bf0196118434b41a986a61b6436d8cf10df63d843a18370834f0ebc04341a58042268a0d0c75d0e021d4c37690e51bee2a0c46a419d8bc22dca0cbcb8d0bde2e520c7c51303a20d3c145418b804203920c1c50d011a35f40d04179927e17a459b411982322442008c3e1002105863218719026105767b58b7a825305e46f1812913c9052632182730261051e2808b52827b1e9c3144123983a2d6c0918372825f430c70f412d82c2269a095c5d31a4d048e2d4822e81ab033c22980d4823f0d2c14541198bca299a089c243147900c60188678821f00c483c40f78062085a079c0310aa103b6018870a81c700c434f409d8062027206ac0310d3900460188010813300c46e74093945a2ab203fc0831c1501f6115801480c708ac0874055820602fa026c0750c9500fe085807a806300c43c985e510d900c6018886d00363f92018c8270bc621b2011c321010d0026250908d009a007c09784a11cd60d24014850b1a9e00fc1af8055025a0464026801f0e9e00c4011885d078218ec00485d903f228bc5328489029614ba018c50b0fc612841a4803f06be046400f87b5006239ac014807d1b3e018a03ec4a1069200fc1af8119003e1ed40188e6b005201f40f080638672018a03ec4a1069200fc1af81190f6a00c403e81d30a660254170802c80fb136c2508349007e0d7c08c801f0f6a00c4285874f1cd600a468b8d09219a018e18d8d9280af02540578e1480ab347c03980d1034101366a7850b003e128431b90991cf900fe6a7801f0942302c01f863709bd00fe79e812d03160464095807f003e128401f863b0f2e21941828201009900fe79e8185031604ac6a7801f181601fc0148349051e17ec02a807d00ae024c3e7806309de32ec60c8beb191630f4652832d196206ac15c803e8127015402b80290126021a02bc7471e7a06140c5850b0052007c1a4848900ae3bbc71c870d034d024e014807f00aa048c03ec4250bb1015e07180ae80ab00a45668f3d023201fc76a83c100ae047a016ce05055d00a680f8e35078e2c5200fc09300aa00b4250850b200618fc00f8d1900fa0a8c77b80290ef901f602a822900fa094c1c3407d869201f471c8509003e353c3fa8b1f066a156401087ca80ab0154049ce3500fb00b458a40558a16128426380550c7e3cca02ac3490f7a00b400f863f0942051c80f8055073e0f64018820b047501361058e36805b00b41a484a1045601f41e983950126197c265804d01ed024e016850900b6443a03ec34904561ef400f8ef70aea0404089402d9ace142c00f863f02ba0e7c77b8e7d09420b2c1a48021023204147af819717b6080c1058209005a0a9c85c82c902920d9200fc619003e3df458a801f01aa0c0c180861909421424885809300621a3c19c84230339007e09e83010606007c03e8031077a0cec58a401f81aa128400f809901da360200fc301060603cc58a83010692007a079c4a11c6a142419a80f2827b0c041a4804e81ab0c0406a813d01270d2425080930b92014c16f413d81aa18646f88b1481ab369c25080d50aaa3bca06ac6590942131c32c813d07020c7c180863f069212840c78185055621dc05c90dd01aa381a09ecd67069206a409e818f030602d40a481c108660f6c194413d8cb2359c1a484a1034a04f40c3818383e2426c0528182835319641808d670692128416f818f030e06920d3c3850cd906965a790c9206d06761818f01219233da0cbd041006105760ae8e42830710cc15541819f12443c00d898e82f738c417786e48253179c5074105830204143348e270042266a082c6691c4e194c082817b0306065c0c086570bae021c59185d316ae0ebc2b482f10c3e04a42f48b4d0bce25241e78afa830306040bd41978cd2195c6b485d30d79060e0c186690ca6184c7138ea31d3208720c1c18302f619a432b8e270bae174c3bc8ae0830715fc33486570bae256c1ff8ea4804b0094433417b8cd2195c2e98eeb173619a47138eeb0ca6187c22f817b17022d6c4b085171d521edc6db417b8bd22e2a082c1830cd2194c30a81031cf63bac4d8810502f6060c77588e702162cf20c1c6691c4e06040c186530206184c8468b228327179c57a41838cd2194c30a81031cf606040c186691c4e266a0c1c1810cd2389c0858105118906061f4817f87ca021a0bdc6690ca6)))) (q (q (ReplayFast.packedGroup 6 0x440e8807900863284829813f1d0a2c42008c06b0012002c043803900fa040c02687590e221d4403a809702ea018404e83ab00221884588409d810e025c04e8b7c8023025c1d58011146d027604b83a5080d00460c5810d020e00541478097075212d484281f70021010e1ea8087012e2be41d58ca0807301343a9871b0db6062c04b83091bbe183425b83ab146d002e004804d0ea61b6c00a818b03ce002c18681031d6e2c52005c009009a1d4c36d800b00ea0c6400a828f0316025c3218cb50bb216941298c5f03f6091436186b9043200e40218bc719420aa41ea400b83ce055400a828f0316025c1f88071013a30e45e381031b3a0c34185868900720c72004c0090015031604b83ec8013002400a8021012e03241068211025101ae00a805b0093025c59b40158092031c0268753002a084436d818b1bbe046200ac0cb12b604442d08611002a03140e580f50b461804043802102c20494035826305ed032e5ff895b103a338c1d3877301962d6c2fd8cb70bde2d7a065c95b02222ffc1d38457006213fc02687530e3612dc24a8bd107320f4469091090f01031e4ad8033806608440108148818b338c024895b031603140198211216a0462062c119018a338c0248def0ea6062c28386ed0db60d0c0f6811f1ce9031667180491bde1d4c36d818b02fa04640628fab05e6377c2ed81a080670054019407d8c0e062a01fc07d007d011608c8045026102fe26180868167010400d40b19d0a2be204ec1e71d01025e14182e3009a1d4c4b1818b0dda1b6c02a85e114cd023e279803081131984018407b98f601e60f2800b00f63d740f389a714a6353c5988079009a1d4c38d86ed0db601d40f281d1011e17a42f3809701121a1402a8afd14e6063c58440978db61644096408f83ce01ec0e881e500dd01ee0e881e71a9e07947ae807b009a1d74380875b0e6e1d4c38d86ed0db601d418c84cf0a9a3cfc229808f012e26bc551860706ea0dc408180cf056e06ec071809d0e5e1bcc29383590d0a377c21b8211053a2c4405f895e812f0744026875b0e6e01d479f850f028a18fc04b408f809a1d6c39b81d100ea3cfc28781450c7e023c04bce9109ba00c2047c1e500ea3d74026875303a23cfc2f4875b0e6e1534229875d0e021c6c36d8319099e023c47d892306ea03bc1b882b703760274379872d06b2149c8458dde811f01d40e88f3f0a1e051431f84dd009a1d4c01880c7031901ee03a8a81166205e403d80751e7e01343ad87370a9a1d74380831906e20dd415b81bb011e265406a86f106b202440c9408f89d6178451f407b95022cec48a890880f33d7403a81e503ce353c0e8865d069206540c480790bd21784044807b122e23c40898943105a084c0d5408992aa045448d407b809a1d6c39b87530e3601d403d4079809a1d743808079009a1d6c39b87530e3601d4037807b8a9a3cfc238850f1d4200c428a86851af6094203cca810dee0dc2037ca95022a2dfa036cca3193a13a461540699f2e104c04340559bbe379c108805480bf3ae44ad405986c2048c05e80ad0d021444638404181f6010474d8030808314241e1910b09ca256c1438059005e0bf201fc22b0065006e004805b126a002401982110042006c0a440338012044401980f900de3694084403380120444286801b00920084321864b0ea62ffc0198b17026100ce376800b0686190c098814919c6046438c81e5033e0bbc0bb83551cae40a414b89048013002c4ad8033007e0a841a082e50082025406481b90f8600b4108822900be20b400482a102b9002604a8341011200242388e15219a01e41cd8771002d00266b1875b0e6e188415288f50a9a00c428b81d1028e0024523405f8542378c509404185420fb4024803f0912021c1508def0eb61cdc5be8b0d202611cc5fc800907aa089464f403f809200fc22d850703da19ac020810313860b941c5834b0282376c287848d0ac10106024803f00660a846ba8a5a807f0a845ca4033854202244d64031836200c40828a92806306940ce81b714022ddc01880331a9e06c401f804103a2050c6104041836200c401981b70082196c6a240418242353c28583ca807f199c07f403396de06c40188cd100822ddc0198b2b012e2d32019cb67025606c2018c0330bd2234c01f854116ee01041788353006201ec15d850b020639f45a6403f807e06dc500805f0a162ddc46981b105e20d4c5b386670352023c6a4810310b22d3202fc06900be2caa034c03f036e2ddc01889fc80bf00fc0db8a010362199c28388d300d22dda01fc5e900672ddc01f805f12a200cc0048031033a06dc4ff403380be0dac1838951069241040d8800500be00cc5a4895106922ddc469836b13fa066c1788031026a18cc28587450dca1a0c37380f10a461b6c3b786fd1a923ecc1b78371020603dc0e884cd1752340c60f403396ee017c1b58951069200fc46981d7016201b428580b313e62d2c178835300f61b7408182110bce2bdc04a8033037102ce0eb851718422802036cb7711a600c44f4806d13e502c602f836b060e25441a49041000a06c202fc951007e141c5bb83070166017c2f081b480bf2c04059403f836200fc3338157036200fc333850711a615fc0db8b7712060bc402f893d00d306a483a405f92060d4c0d886670a0e023c0348944807f) (q (ReplayFast.packedGroup 6 0x364070850b03d642fc0768cad0c26131c0c2808280bf038406c805d10de01a2000c05d10de0064283804f020a041c08480d502f201940008149025207ac03940018032013c08480d500ba21bc082810702f2019402f802b01ba01cc00081ee80bf141c08680a70472079c03940018296027402e8049021a045c286886f0c2a18440838cff000202d40f1855f029e05e4032826904c60a24107400182960174024848500be009c05d8249020e184430a809d00ba043408b886f003203540bc806500e609a408a820f0002324c0198cc68093052c04e805d00be21bc4d48491014a0374024811701ee0194036810702f101b602e805f10de052c07680498922035c4d48a3b0a1a196c085806d005a060c024813718ba081a024c02f0032072406180488297017402f886f0222124406e80be80bb02cc10f805c80bf05f423280b7014e02e400c886f00be12240868115022e052c03980f709b606060bc806480bf118c437805e82fb041404e824c826f124451d81f4816304dc0d3814280cf02c403340978162025a00fc0b1003d01f6058807c80130fd40044059816201620bcc0b105f5010e0588042812702c4049407f816201fa0bbc0b120710016002800881fb03f40044175856200220b9c0b117bd05b6058906282d71f9c0044035816200d20b0d09f0011057e1b48008815b02c405640bd816202f208ec11d001105760588d0682b702c43e44157816242f20a4c45d0011051e8938008828702c42fe413f8162222a09bc0b1062504d63ee8008826702c443a413190820022097c0b1182d04b605883ea825702c44104129907a0022092c0b11c5d047e05890c282333d7c00441178c12002208acd250011044e71380088223349c004410f8cae0022086c6670011042e3268008821318e400441078c6e0022082c6350011040e0588a8c81ff02c454040fb81622a8207cc0b105d903de058836681eb02c40f840f381622a9a078c0b113ad03be32a800881db194c00440eb81622482073c0b11559039605880df0085038e0588e4c81ab02c41b0407b8a1600a403d8080819700242eb8d468193210c00440338066069c0cc40c79a220022027d11d001100ee01d804e818b175c00440b38ba6002202ec72100b901b681a8488807700ec03640b1820a0022033cb9b154e2d6c0338a6281572d6c5028517142d019665e8065179d00ee032803a813b1734004409782b6222c66240798012199c41e8a2f00f100de0148036812302d46b64087838a06f40b94083806210a4041403f807e3452041c063007501ee80684c4800700240af86370006353c0b6401f8bfa00cc663400380f60fd40018ed500f5000e00f800280f7007c4ad40798abe08e402d404599ae018c5ea4037808a023a005c03700f2024400584ee806f041403c8037091214244d48091010e0c642dd809700f61f9c8798879183a020a04bc079012200dc04b808706a63f3204bcaa702de2a82041cb5b02de2d5a03dd09d0106124201bc0790122021c18c85bb0816010416d85f9020a0d9c04b87e7006e0544831807a812f04142dd831905b617e41b387e7006e43cc0a89063012e027454c8aad151a229428b8f3a813b0d4c0c64097983a2024462408780f239240488087141d02461e38234810f3924043816f00820a7a043ce49142902060148045098d01e603c83c70102002e020800a80f301e4040c5bb1a4d01f65568b6314d2286c1a68c1c80f7237c5ca8aa1141e0d4c40440798b7613bc1e083d3015640243b8407587e6021a037c3f9010d01ae23a808680cb0fdc043406387f6021a030c401010d016e272853e80ab139467b403189ea00c2027c4f70061013627c8030809313c4018404589fa00c2021d039025d00fe00c804e807330942d480648037104418a8086802b07e4043401187aa3282001c0031265002e001811680130604001c0390bca002400a800b003601343a986ed0db6000c0108097002200fc4bd8055123900fe004801112b6002c00a801b00ea008404880e48023002400840398012025c5c64033832e2e2a014c4a30061002600a81370011005658a805b1269002e004804100161b4458a400b802a0022001c00b0006256a005c00b009a1d4c36d8003001200843218044802b010449a400b8016000c019400b8006002405989308007002404b8003003600fc01483e70006002400d802900e21702001c34105ca01343a986ed00060054108818b054e0be413c82cd067e0d2c68e800a802b01343a986db0042002c6ef80e48017002c008c09714b5000e0058009003e01d401080970022084400187f10f6242d442f40038012007c010800280230b9401080810005002e00486d100c60eea004c00900b60052004c009012e237c0c58ffd0091002600a805b00d600540c580970692002402687530db61bb4005807d0206004404a8eb700aa07440f2807900de398c523401180d6002402687530e36025c008807b007234c45ab4039818a0024005801100d601f4081803900e205ac04b8b07026612d403d8075008610dc1678af8808700240058011160e01ec0058009009a1d6c39b809717f2151201cc009002201ec005804d0eb61cdc0e88039009a1d6c39b80970bc610dc2a68b7a8073025c58880b116090046005806b001201343ad87370ea61c6c04b808707aa) (ReplayFast.packedGroup 6 0x3400580c5001212241ea8cad001f32840308bc6801b098c09680128003031c2fd8001000a05040058015018a002406380330162331a000c0050002047c0aa8141001602e400a80c50012031c6508c9710de095c62f82c1001a003c0b38bc700460054062800b00120f54002844d1a16110465980c117d1003e08384cf001600540628009182a04ec0f98c570cfa3b3a006c0050282325c0638015018a05e2000c0050282002c05b80a7017200540628009018e0084086811903ce05440008257001e32847f683d502ca33fc0ae800c801f001400a80c50016050400480b1192d002e0028015018a002c08b81610cb6047c0078d4d203a0064656801104c604b478f4019891211043ef400f8242047a005c0050282005406280c7000605e464b4005800a0054062800b03ce3e92005c00502aa00540628cad0022059c0b4826b04d2098c6438bfd019e305465680c7000e384c3378451192e0ecc15e8c7e800b00540628005000604640898fa5026632b400781010016098c008c063178d002e0bb8015018a004c096804300160042009c1570651004600a80c500120394096804304da2f1c0e380610021003e00a80c5000a04647d28cad0226196c32c8177018e00d400184cf0032095c0078d9f02b5003e02083b3001e009c448400f98be325c6168cb7182a0ecc16081b301d2115404c806b0159001600a80c5018e008400e800f002600d40bb90bf003602a40e081bf000a006412b83b319661aac055401b802a031401080f50256027c00287eb0055004e007801d018e00540628009004205843f581eb01aa007c7f681650052056409f400f8a16007400a80c50012003c0868147009e156c02d8613010213140c28191009a121c807400f8042003c08b81330009003e0b990bf02ee142c00e80c7002a031400487eb0092003c06f80d904ae09b4034801b008a014c260808f013e004c4338776809305cc85f81770a161f1c044804502ca445c26640458052011403680bc8083363c0714027837a06140958158803b005406280e11f4a1bd44e9810d01da184c00e84c7032205d200ec01d002a031407089d31f4a058408681391a16031c0e8802101aa078c0158269026209ac131802702f20b4460e829b020621f4487893b11e6049c4a6402b81aa0024063802100363fb40c0402782c2035406280c702f230745ad87ad18bd007600a80c51f4a043467f86f48037056409f8c96802b031c010810f01de04440b581350cb2196c3098039003a00d43f58177023e42fc013801501c23e940b687c7008202540d1906d04ae016200ac01d0056005406c8165003500ae063811102d6043c32c80ef0c26007408f90bf004e04d43f580350cb600e420c805904b6097c343402782ee023c01881bd0e0e04ac20c8014803b00e40778613021e196409a816b02220024063802b0092032c07085c3003a009c23e90bf011e10ec20b40278bf20b6c7708785011d00760b58111013604d40638009021e19640778613007200ac02480cb082e00742fc82db1c4601dc0a98171004e3bd41ee401d826a031c004811102d6043c32c80ef0c2600e401580490196105c070847d0882077c063810f0bf6196c70c801d04b233ca00ec16b0222026c09a80c704ea016400e82e68093005424489a921e603847d2805f00ae02e42338d4d004a21bc12b80488057044409a80d502d6002406380d900e20174015809b00da330c66e814302de1a6a015c0ef0c26043c32c813502d60444063805f195a05e4015405d822204d408780ef01aa184c32c816b017a2d4402e805f005632b202fc9a921e61244231808e80bb05ac09a80bd018e2d6c0818111007203540e88021005632b409e848913f6267c0428a4a807300244ad402b80de3312004c0b30012031c2fd802b006f035464b402f8056325a016c06711cd00ae34d8cb70b5232d2013c0d50071006600c8026805333040318bce804f01a400d826900d2006c131811a803f05e466080751979003e01680810242009c001800b01ba017c28581290042001401780a702fa028c015814d0052131406880db014a14f43018d8f006e40bc03d800f0512007c02e826902f2307414d8c41128d017601c805d183a31044a3825b0535017634d80ad02de150a01cc1230d3602f401c8c70805b00b40599008805b00b46c980a700160374285802f01a2030c223404982a60162016c00b01ba142c06880db098a184c076865b1e8e00b4498401980ba21ba005c04900ca017c051800b026a32aa005c17d0092019400a8021017e049402f80a30056009c0a6801910de364c0058485000a025a00cc015017e006402e800b012d006601780270032042439a81fd0665019602480bf00061c8410f886e8093012400c802f004e1cd4084824b024a0caa024c02f00be006405980490006142c03283d900f601a403c848880cb017c05980490a160194242812880cb02cc024802b0106008c05980a100c9020e046850b088e028c001850b21e600dc02a808b12b50196238808d0166012428580030146029407b8065098a00a41a880ad017a106c3994049805621bc034800100921222036c5110a3e2e1a02fc0e101b200bc053805f000601a400c801501660f6428580d300da043422390bf014e142c01780c3010200a40c2803080db00bc02f80a70006))) (q (q (ReplayFast.packedGroup 4 0x17a42f3894919fe2bea003c0c701e6001c08c817f0205001e0788005195a0ba40498c96800b00140038119001a02b4002800702be000c00080090042003c8638b9514362d1c4dc82f1034e17a47fd8fb512d1003e002800d001e024c078400f800a003400483530d79003664b800501a9001e0028007018a11c4065800d023a003c087865b0cb2281c01089a711ae00045a8817b14a5003e0028471001a003c00080d51881003e0028007023a01fc64b800d801a001c002811d013604bc0568511196500361a58007018a03bc309810f0cb2001423880cb001a00c460580fd025e08fc03e400d800e0314087811d000a11c406580c7001603f465a8cb70b5200b2005c0911d2d001e00080c7001630e4066800508e200240378451002232d4135804b04d2098c6438c57000e317c0f9804700e60554012800d1c2619bc64b836d18fe06b4426400d816e11b40a081531966325c60a84d50275002e03a8ca0800b04d406380c90022098c13484710235000600a80c5000a02e40008161001a00440048015018a002c0008109022e196432d800502c202e40068013001e32b46858463007200642208017023e02dc0ab80551ce2068c0b1832904c233ca00cc08f0c3600fa007c0a7001e32b46858463015e061c01d4013802a001405c800102c2) (ReplayFast.packedGroup 3 0x2d406480c50002031c0388087007a0ce407c4003800a32b400381611352000c87980c7001200346598bf9001e2e6c0bf8b62801f145c2f08b5e801b031c001800702c22e040bf8b508007003c00381610006002439e800d16fa17845c1400d8012001c08b8161000a32b400080211872075c0088ca1001a069c0a288de802304040018489088200340a28b1d1045003e00381610006001465684890012000401080ff01f6069c2f48ca101d600340a28294801b041c0288d0909b5001e0038005195a0034174800f0012325c1a986ca801f002435e400d818e003450a800717360d4c01b400d821a0464004817f16ae)) (q (ReplayFast.packedGroup 1 0x4740af8c97017a02b409f851703ae039a003c003018a032408e815f018e01fc005802e800b000c064815f000201c46558005195a000c08e82db0146) (ReplayFast.packedGroup 0 0x3019203540038cb30006000461c80050192))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23152 : (runProg 6 (evenMask 217) (s23152,get4 s23152 0) p23152).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h56 h64 h78 h84 h92 h93 h99 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u122 := (R (R (R (R Z6554 u28 28) u44 44) u92 92) u108 108)
  have u125 := (R (R (R (R Z6556 u28 28) u44 44) u92 92) u108 108)
  have u35 := (R (R (R (R (R Z7750 u28 28) u44 44) u92 92) u99 99) u108 108)
  have u3 := (R u35 (R u7 (R u1 Z101 1) 7) 35)
  have good : Claims4 f s23152 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4454 u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z845 65),(R (R Z5485 u56 56) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1831,(R (R Z7163 u44 44) u108 108),Z1831,Z1831⟩,(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4781 u56 56) u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1046,(R (R Z5614 u56 56) u120 120),Z1046,Z1046⟩,⟨Z2067,(R (R Z7650 u28 28) u92 92),Z2067,Z2067⟩,Z3337⟩,⟨⟨Z436,Z5210,Z436,Z436⟩,⟨(R u121 Z1276 121),(R Z5728 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u126 (R u78 Z2384 78) 126),Z3619⟩,⟨⟨(R u78 Z632 78),(R Z5351 u127 127),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1646,(R (R Z5844 u56 56) u120 120),Z1646,Z1646⟩,(R u54 Z2561 54),Z4026⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4534,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z895,(R Z5511 u93 93),Z895,Z895⟩,⟨Z1899,(R (R Z7287 u44 44) u108 108),Z1899,Z1899⟩,(R u57 Z3019 57)⟩,⟨⟨(R u71 Z319 71),Z4833,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u54 Z1095 54),(R (R Z5640 u56 56) u120 120),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u121 Z2112 121),(R (R (R (R Z7744 u28 28) u44 44) u92 92) u108 108),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3417⟩,⟨⟨(R u78 Z479 78),(R (R Z5244 u56 56) u120 120),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R Z1365 u28 28),(R Z5757 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2418,Z3713⟩,⟨⟨(R u78 Z702 78),Z5390,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u65 Z1703 65),(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2611 u118 118) u122 122),Z4264⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4598,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z938 u3 3) u20 20),(R (R (R Z5548 u56 56) u93 93) u120 120),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨Z1963,(R (R Z7457 u44 44) u108 108),Z1963,Z1963⟩,(R Z3069 u127 127)⟩,⟨⟨(R u7 Z337 7),Z4869,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1146 7),(R Z5671 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2171,(R (R Z7787 u44 44) u108 108),Z2171,Z2171⟩,Z3498⟩,⟨⟨Z523,Z5275,Z523,Z523⟩,⟨(R u126 Z1541 126),(R (R (R Z5783 u56 56) u117 117) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2454,Z3821⟩,⟨⟨(R u71 Z739 71),(R Z5424 u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1746,(R (R Z6840 u28 28) u92 92),Z1746,Z1746⟩,Z2674,(R Z4314 u93 93)⟩⟩,⟨⟨⟨Z141,(R (R Z4698 u56 56) u120 120),Z141,Z141⟩,⟨(R u84 Z1003 84),(R (R Z5577 u93 93) u117 117),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u7 Z1997 7),(R (R Z7594 u28 28) u92 92),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u71 Z369 71),Z4892,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1210,(R (R Z5695 u56 56) u120 120),Z1210,Z1210⟩,⟨(R (R Z2240 u99 99) u108 108),Z7852,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,Z3570⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R Z5304 u56 56) u120 120),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5814 u56 56) u120 120),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,Z2504,Z3868⟩,⟨⟨(R u78 Z787 78),Z5452,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u35 Z1767 35),Z6983,(R u35 Z1767 35),(R u35 Z1767 35)⟩,(R u62 (R u54 Z2777 54) 62),(R Z4370 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4464,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z853 65),Z5492,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1856,(R (R Z7192 u28 28) u92 92),Z1856,Z1856⟩,(R u57 Z2941 57)⟩,⟨⟨Z270,Z4797,Z270,Z270⟩,⟨(R (R Z1073 u93 93) u117 117),Z5620,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z2077 u120 120),(R (R Z7694 u28 28) u92 92),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3352⟩,⟨⟨Z454,(R Z5221 u127 127),Z454,Z454⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5737 u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R u126 Z2391 126),Z3644⟩,⟨⟨(R u78 Z681 78),Z5361,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R Z1655 u92 92),(R Z5852 u127 127),(R Z1655 u92 92),(R Z1655 u92 92)⟩,Z2570,(R Z4046 u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4544 u56 56) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z902 84),(R Z5516 u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1920 u117 117),(R (R Z7310 u28 28) u92 92),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z324 71),Z4839,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1125 u118 118),(R Z5646 u127 127),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2121 121),(R (R (R (R Z7755 u28 28) u44 44) u92 92) u108 108),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3428⟩,⟨⟨(R u78 Z483 78),Z5252,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R Z1388 u92 92),Z5761,(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2428,Z3735⟩,⟨⟨(R u7 Z707 7),(R Z5402 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1714,(R (R Z6744 u44 44) u108 108),Z1714,Z1714⟩,(R u35 Z2619 35),Z4274⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4618 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z944 84),(R (R (R Z5556 u56 56) u93 93) u120 120),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1975 u118 118),(R (R Z7491 u28 28) u92 92),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u7 Z341 7),(R Z4875 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1163 71),(R (R Z5677 u56 56) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2186 u108 108) u122 122),Z7796,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3505⟩,⟨⟨Z538,(R (R Z5282 u56 56) u120 120),Z538,Z538⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5789,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,(R (R Z2478 u46 46) u64 64),Z3835⟩,⟨⟨(R u71 Z746 71),(R Z5429 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1753,(R (R Z6845 u28 28) u92 92),Z1753,Z1753⟩,Z2695,Z4326⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u20 20),Z4704,(R (R Z166 u3 3) u20 20),(R (R Z166 u3 3) u20 20)⟩,⟨(R u84 Z1012 84),(R (R (R (R Z5585 u56 56) u93 93) u120 120) u127 127),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u71 Z2018 71),Z7604,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u1 Z398 1),Z4896,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1222,(R (R (R Z5702 u56 56) u117 117) u120 120),Z1222,Z1222⟩,Z2310,Z3579⟩,⟨⟨Z583,(R (R (R Z5311 u56 56) u120 120) u127 127),Z583,Z583⟩,⟨(R (R Z1605 u93 93) u127 127),Z5821,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,(R u57 Z2509 57),Z3882⟩,⟨⟨(R u78 Z798 78),Z5465,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u35 (R Z1787 u3 3) 35),(R (R (R (R Z6997 u28 28) u44 44) u92 92) u108 108),(R u35 (R Z1787 u3 3) 35),(R u35 (R Z1787 u3 3) 35)⟩,(R u62 (R u54 Z2790 54) 62),(R Z4384 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z4494,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z864,Z5497,Z864,Z864⟩,⟨(R (R Z1865 u99 99) u108 108),(R (R Z7248 u28 28) u92 92),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u78 Z291 78),(R (R Z4810 u56 56) u120 120),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1077,Z5625,Z1077,Z1077⟩,⟨(R Z2081 u120 120),Z7732,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3373⟩,⟨⟨(R u78 Z467 78),(R (R (R Z5232 u56 56) u93 93) u120 120),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R (R Z1337 u92 92) u122 122),(R Z5742 u127 127),(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,Z2402,Z3656⟩,⟨⟨(R u78 Z690 78),(R (R Z5370 u56 56) u120 120),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1659,(R (R Z5859 u117 117) u127 127),Z1659,Z1659⟩,(R u54 Z2579 54),(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4554,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z906 84),(R (R Z5528 u93 93) u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1924,(R (R Z7413 u28 28) u92 92),Z1924,Z1924⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z328 71),(R Z4848 u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1129,Z5653,Z1129,Z1129⟩,⟨(R u121 Z2128 121),(R (R Z7761 u28 28) u92 92),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3445⟩,⟨⟨Z490,Z5262,Z490,Z490⟩,⟨(R Z1392 u92 92),(R (R Z5771 u56 56) u120 120),(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2434,Z3757⟩,⟨⟨(R u7 Z716 7),(R (R Z5409 u56 56) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1729,(R (R Z6783 u28 28) u92 92),Z1729,Z1729⟩,Z2661,Z4292⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4670 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z950 84),(R (R (R Z5563 u56 56) u93 93) u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u35 (R u7 Z1984 7) 35),Z7513,(R u35 (R u7 Z1984 7) 35),(R u35 (R u7 Z1984 7) 35)⟩,(R (R Z3119 u92 92) u122 122)⟩,⟨⟨(R u71 Z361 71),(R Z4879 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1171 71),(R (R Z5684 u56 56) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2202,(R (R Z7813 u44 44) u108 108),Z2202,Z2202⟩,Z3545⟩,⟨⟨Z544,(R (R Z5289 u56 56) u120 120),Z544,Z544⟩,⟨Z1558,(R (R Z5799 u56 56) u120 120),Z1558,Z1558⟩,Z2488,Z3858⟩,⟨⟨Z758,Z5436,Z758,Z758⟩,⟨Z1757,(R (R Z6859 u44 44) u108 108),Z1757,Z1757⟩,Z2706,Z4338⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4716 u117 117),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1019 84),(R Z5597 u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2030,Z7630,Z2030,Z2030⟩,Z3319⟩,⟨⟨(R u65 Z418 65),Z5198,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1239 57),(R (R Z5714 u56 56) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2339,Z3609⟩,⟨⟨(R (R Z596 u92 92) u108 108),(R (R (R Z5337 u56 56) u93 93) u120 120),(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5829 u56 56) u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u57 Z2524 57),Z3895⟩,⟨⟨Z809,(R Z5472 u127 127),Z809,Z809⟩,⟨Z1818,Z7036,Z1818,Z1818⟩,Z2839,(R Z4400 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4506,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z887 u20 20),(R (R (R Z5503 u56 56) u117 117) u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1869 u99 99) u108 108),(R (R Z7255 u28 28) u92 92),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z304 7),Z4826,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u54 Z1086 54),(R (R Z5635 u56 56) u120 120),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u57 Z2089 57),(R (R Z7739 u28 28) u92 92),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3385⟩,⟨⟨(R u78 Z473 78),Z5238,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1341,(R (R Z5750 u56 56) u120 120),Z1341,Z1341⟩,Z2408,Z3707⟩,⟨⟨(R u78 Z696 78),Z5383,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u35 (R u1 Z1675 1) 35),(R (R Z5866 u56 56) u120 120),(R u35 (R u1 Z1675 1) 35),(R u35 (R u1 Z1675 1) 35)⟩,Z2602,Z4248⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4582,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z910,(R (R Z5538 u93 93) u117 117),Z910,Z910⟩,⟨Z1937,(R (R (R (R Z7449 u28 28) u44 44) u92 92) u108 108),Z1937,Z1937⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z332 71),Z4860,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1139 7),Z5665,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z7766 u28 28) u92 92),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3489⟩,⟨⟨(R Z515 u3 3),(R Z5267 u127 127),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5777,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R Z2450 u127 127),Z3763⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5416 u56 56) u120 120) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1740,(R (R Z6802 u44 44) u108 108),Z1740,Z1740⟩,(R Z2665 u99 99),(R (R Z4303 u56 56) u120 120)⟩⟩,⟨⟨⟨Z87,(R (R Z4684 u56 56) u120 120),Z87,Z87⟩,⟨(R u84 Z997 84),(R (R Z5573 u93 93) u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1992 7),(R (R Z7557 u44 44) u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u71 Z365 71),(R Z4888 u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1203 u20 20),(R (R Z5690 u56 56) u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2236 u99 99) u108 108),(R (R Z7844 u44 44) u108 108),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,Z3563⟩,⟨⟨Z548,(R Z5299 u117 117),Z548,Z548⟩,⟨Z1579,(R Z5807 u117 117),Z1579,Z1579⟩,Z2500,Z3862⟩,⟨⟨Z778,Z5441,Z778,Z778⟩,⟨Z1761,Z6950,Z1761,Z1761⟩,(R Z2713 u120 120),(R (R Z4358 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4730 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,Z5608,Z1023,Z1023⟩,⟨(R Z2054 u56 56),(R (R Z7639 u44 44) u108 108),(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3323⟩,⟨⟨(R u65 Z427 65),Z5206,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1248 57),Z5719,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2346 u125 125),Z3614⟩,⟨⟨(R Z620 u14 14),Z5345,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1635,(R Z5837 u127 127),Z1635,Z1635⟩,(R u121 Z2547 121),(R Z3994 u93 93)⟩,⟨⟨(R u1 Z823 1),Z5479,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u35 Z1824 35),(R (R Z7078 u44 44) u108 108),(R u35 Z1824 35),(R u35 Z1824 35)⟩,(R Z2850 u56 56),(R (R Z4418 u93 93) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4456 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z847 65),Z5486,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1834,(R (R Z7167 u44 44) u108 108),Z1834,Z1834⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4782,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1050,(R Z5616 u127 127),Z1050,Z1050⟩,⟨Z2069,(R (R Z7678 u44 44) u108 108),Z2069,Z2069⟩,Z3339⟩,⟨⟨Z440,Z5214,Z440,Z440⟩,⟨(R u121 Z1277 121),(R (R Z5729 u56 56) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u126 Z2386 126),Z3620⟩,⟨⟨(R Z651 u93 93),Z5356,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1652,(R (R (R Z5847 u56 56) u117 117) u120 120),Z1652,Z1652⟩,Z2564,Z4030⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4540 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z897,(R Z5512 u93 93),Z897,Z897⟩,⟨Z1902,(R (R Z7288 u44 44) u108 108),Z1902,Z1902⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z320 71),(R Z4834 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1105,(R Z5642 u127 127),Z1105,Z1105⟩,⟨(R u121 Z2115 121),(R (R Z7745 u28 28) u92 92),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3422⟩,⟨⟨Z480,(R Z5246 u127 127),Z480,Z480⟩,⟨Z1381,(R (R Z5758 u56 56) u120 120),Z1381,Z1381⟩,Z2420,Z3715⟩,⟨⟨(R u78 Z703 78),(R (R Z5394 u56 56) u120 120),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u65 Z1704 65),(R (R (R Z5872 u56 56) u120 120) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2612 u118 118) u122 122),Z4266⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4602,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z940 u3 3) u20 20),(R Z5549 u93 93),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨(R Z1971 u118 118),(R (R Z7479 u44 44) u108 108),(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z3071⟩,⟨⟨(R u7 Z338 7),Z4870,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1148 7),Z5672,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2180,(R (R Z7791 u44 44) u108 108),Z2180,Z2180⟩,Z3500⟩,⟨⟨Z525,(R Z5276 u127 127),Z525,Z525⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5784 u117 117),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,Z2463,Z3823⟩,⟨⟨(R u71 Z740 71),(R Z5425 u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1749,(R (R Z6842 u28 28) u92 92),Z1749,Z1749⟩,Z2680,(R Z4316 u93 93)⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),(R (R Z4699 u56 56) u120 120),(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,⟨(R u84 Z1006 84),(R (R (R Z5578 u56 56) u93 93) u120 120),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u71 Z2007 71),(R (R Z7595 u28 28) u92 92),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u71 Z370 71),(R Z4893 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1213 84),Z5696,(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R Z2241 u99 99),Z3572⟩,⟨⟨Z573,(R (R (R Z5307 u56 56) u117 117) u120 120),Z573,Z573⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R (R Z5815 u56 56) u120 120) u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,(R Z2505 u108 108),Z3875⟩,⟨⟨(R u78 Z788 78),(R Z5453 u127 127),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u35 Z1770 35),(R (R Z6988 u44 44) u108 108),(R u35 Z1770 35),(R u35 Z1770 35)⟩,(R u62 (R u54 Z2780 54) 62),(R Z4372 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4466 u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z854 65),(R Z5493 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1857,(R (R Z7198 u44 44) u108 108),Z1857,Z1857⟩,(R u57 Z2945 57)⟩,⟨⟨(R u78 Z287 78),(R Z4799 u93 93),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5621 u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2078,(R (R Z7695 u28 28) u92 92),Z2078,Z2078⟩,Z3353⟩,⟨⟨Z456,(R Z5222 u93 93),Z456,Z456⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5739 u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R u126 (R u78 Z2393 78) 126),Z3645⟩,⟨⟨(R u78 Z683 78),(R Z5362 u127 127),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1656,(R (R Z5854 u56 56) u120 120),Z1656,Z1656⟩,(R u54 Z2572 54),(R Z4200 u93 93)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4546,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z903 84),(R (R Z5517 u93 93) u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1921 u117 117),(R (R Z7354 u28 28) u92 92),(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u71 Z325 71),Z4840,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1126 u118 118),(R (R (R Z5647 u56 56) u117 117) u120 120),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 Z2123 121),(R (R Z7757 u28 28) u92 92),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3433⟩,⟨⟨(R u78 Z484 78),(R Z5254 u117 117),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R Z1389 u92 92),(R (R Z5765 u56 56) u120 120),(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2429,Z3752⟩,⟨⟨(R u7 Z710 7),Z5403,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1723,(R (R Z6754 u28 28) u92 92),Z1723,Z1723⟩,(R u35 Z2623 35),Z4278⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4644,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z945 84),(R (R Z5558 u93 93) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1976 u118 118),(R (R Z7502 u28 28) u92 92),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u7 Z342 7),Z4876,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1165 71),(R Z5679 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2187 u122 122),Z7806,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3506⟩,⟨⟨Z540,Z5283,Z540,Z540⟩,⟨Z1553,Z5790,Z1553,Z1553⟩,(R (R Z2479 u44 44) u64 64),Z3837⟩,⟨⟨(R u71 Z748 71),Z5431,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1754,(R (R Z6846 u28 28) u92 92),Z1754,Z1754⟩,(R u84 Z2696 84),Z4328⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4706 u127 127),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1015 84),(R (R Z5586 u93 93) u127 127),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u71 Z2019 71),Z7610,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4898 u56 56) u117 117) u120 120),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1225 84),(R (R Z5705 u56 56) u120 120),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R (R Z2316 u46 46) u61 61),Z3589⟩,⟨⟨(R Z593 u92 92),Z5314,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1606,(R Z5822 u127 127),Z1606,Z1606⟩,(R u57 Z2512 57),Z3883⟩,⟨⟨(R u78 Z799 78),(R Z5469 u117 117),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u35 (R Z1788 u3 3) 35),(R (R Z6999 u28 28) u92 92),(R u35 (R Z1788 u3 3) 35),(R u35 (R Z1788 u3 3) 35)⟩,(R u62 (R u54 Z2792 54) 62),(R Z4386 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4502 u56 56) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z873,(R Z5498 u127 127),Z873,Z873⟩,⟨(R (R Z1866 u99 99) u108 108),(R (R Z7252 u28 28) u92 92),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,(R u121 Z2956 121)⟩,⟨⟨Z292,(R Z4812 u127 127),Z292,Z292⟩,⟨Z1079,(R (R Z5629 u56 56) u120 120),Z1079,Z1079⟩,⟨(R Z2082 u120 120),(R (R Z7733 u28 28) u92 92),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3375⟩,⟨⟨Z469,(R Z5233 u93 93),Z469,Z469⟩,⟨(R (R Z1338 u92 92) u122 122),(R (R Z5744 u56 56) u120 120),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,Z2403,Z3689⟩,⟨⟨(R u78 Z691 78),(R (R Z5379 u56 56) u120 120),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u35 (R u1 Z1663 1) 35),(R (R Z5860 u56 56) u120 120),(R u35 (R u1 Z1663 1) 35),(R u35 (R u1 Z1663 1) 35)⟩,(R Z2584 u58 58),(R (R Z4243 u56 56) u120 120)⟩⟩,⟨⟨⟨Z35,Z4566,Z35,Z35⟩,⟨Z907,(R (R (R Z5529 u56 56) u93 93) u120 120),Z907,Z907⟩,⟨Z1928,Z7420,Z1928,Z1928⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z329 71),Z4850,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1132 7),(R Z5659 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2136,(R (R (R (R Z7763 u28 28) u44 44) u92 92) u108 108),Z2136,Z2136⟩,Z3469⟩,⟨⟨Z493,(R Z5264 u117 117),Z493,Z493⟩,⟨Z1393,(R Z5773 u127 127),Z1393,Z1393⟩,Z2438,Z3759⟩,⟨⟨(R u7 Z719 7),Z5410,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1730,(R (R Z6789 u44 44) u108 108),Z1730,Z1730⟩,(R Z2662 u99 99),Z4294⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4674,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z952 84),(R (R (R Z5569 u56 56) u93 93) u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1986 7),(R (R Z7518 u44 44) u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R (R Z3120 u92 92) u108 108) u122 122)⟩,⟨⟨(R u71 Z362 71),(R (R Z4880 u56 56) u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1172 71),Z5685,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u35 Z2204 35),Z7817,(R u35 Z2204 35),(R u35 Z2204 35)⟩,Z3546⟩,⟨⟨Z545,(R (R Z5295 u56 56) u120 120),Z545,Z545⟩,⟨Z1560,Z5800,Z1560,Z1560⟩,Z2489,Z3859⟩,⟨⟨Z764,Z5437,Z764,Z764⟩,⟨Z1758,(R (R Z6874 u44 44) u108 108),Z1758,Z1758⟩,(R u84 Z2707 84),Z4346⟩⟩,⟨⟨⟨Z189,(R (R Z4722 u56 56) u120 120),Z189,Z189⟩,⟨(R (R u84 Z1020 84) u92 92),Z5601,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z2041,Z7631,Z2041,Z2041⟩,Z3320⟩,⟨⟨(R u65 Z421 65),Z5199,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),Z5715,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2342 u125 125),Z3610⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z5340,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R (R Z5832 u56 56) u117 117) u120 120),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R u121 Z2535 121),(R Z3919 u93 93)⟩,⟨⟨(R u1 Z814 1),Z5473,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u35 Z1819 35),(R (R Z7043 u28 28) u92 92),(R u35 Z1819 35),(R u35 Z1819 35)⟩,Z2840,(R (R (R Z4410 u56 56) u93 93) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4510 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z891 84),(R (R (R Z5507 u56 56) u120 120) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1871,(R (R Z7256 u28 28) u92 92),Z1871,Z1871⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z314 7),Z4828,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1088,(R Z5637 u127 127),Z1088,Z1088⟩,⟨(R u57 Z2091 57),(R (R Z7740 u28 28) u92 92),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3386⟩,⟨⟨Z476,Z5240,Z476,Z476⟩,⟨Z1358,(R (R (R Z5751 u56 56) u120 120) u127 127),Z1358,Z1358⟩,Z2409,Z3708⟩,⟨⟨(R u78 Z699 78),(R (R Z5387 u56 56) u120 120),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u65 Z1692 65),(R (R (R Z5867 u56 56) u120 120) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2607 u118 118) u122 122),Z4254⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4584,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z915,(R (R (R Z5539 u56 56) u93 93) u120 120),Z915,Z915⟩,⟨Z1951,(R (R Z7450 u28 28) u92 92),Z1951,Z1951⟩,(R u121 Z3058 121)⟩,⟨⟨(R u71 Z333 71),(R Z4864 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1141 7),Z5666,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2160 u44 44) u58 58),(R (R Z7768 u28 28) u92 92),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3491⟩,⟨⟨(R Z518 u3 3),Z5268,(R Z518 u3 3),(R Z518 u3 3)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5778 u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R Z2451 u127 127),Z3776⟩,⟨⟨(R u7 Z725 7),(R Z5419 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1741,(R (R Z6808 u28 28) u92 92),Z1741,Z1741⟩,Z2666,Z4306⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4686,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z999 84),(R (R (R Z5574 u56 56) u93 93) u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1993 7),(R (R Z7588 u28 28) u92 92),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u71 Z366 71),Z4889,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5692 u127 127),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R (R Z2237 u99 99) u108 108),Z7848,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,Z3564⟩,⟨⟨Z551,(R (R Z5300 u56 56) u120 120),Z551,Z551⟩,⟨Z1584,(R (R Z5808 u56 56) u120 120),Z1584,Z1584⟩,(R Z2501 u108 108),Z3863⟩,⟨⟨(R Z779 u14 14),Z5445,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1762,(R (R Z6955 u44 44) u108 108),Z1762,Z1762⟩,(R u54 Z2723 54),Z4362⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4772,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1032,Z5610,Z1032,Z1032⟩,⟨(R Z2055 u56 56),(R (R Z7643 u28 28) u92 92),(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3325⟩,⟨⟨(R u65 Z428 65),(R Z5207 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1265 121),(R (R Z5722 u56 56) u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u126 Z2377 126),Z3615⟩,⟨⟨(R Z621 u14 14),Z5346,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1640,(R Z5839 u117 117),Z1640,Z1640⟩,(R u121 Z2548 121),Z4002⟩,⟨⟨(R u1 Z825 1),(R Z5480 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u35 Z1825 35),Z7098,(R u35 Z1825 35),(R u35 Z1825 35)⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z4420 u93 93) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4458 u56 56) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z849 65),Z5489,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1837,(R (R Z7168 u44 44) u108 108),Z1837,Z1837⟩,(R u57 Z2939 57)⟩,⟨⟨(R Z268 u14 14),Z4786,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1070 u93 93),Z5618,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2071,Z7687,Z2071,Z2071⟩,Z3341⟩,⟨⟨Z443,(R Z5218 u117 117),Z443,Z443⟩,⟨(R Z1282 u93 93),Z5732,(R Z1282 u93 93),(R Z1282 u93 93)⟩,(R u126 Z2388 126),Z3633⟩,⟨⟨(R u78 Z679 78),Z5357,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1653 u92 92),(R (R Z5850 u56 56) u120 120),(R Z1653 u92 92),(R Z1653 u92 92)⟩,(R u54 Z2566 54),(R (R Z4038 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4542 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z899,(R Z5514 u93 93),Z899,Z899⟩,⟨Z1908,(R (R Z7289 u44 44) u108 108),Z1908,Z1908⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z321 71),(R (R Z4835 u56 56) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1114,(R Z5643 u117 117),Z1114,Z1114⟩,⟨(R u121 Z2117 121),(R (R Z7746 u28 28) u92 92),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3425⟩,⟨⟨Z481,Z5247,Z481,Z481⟩,⟨Z1384,Z5759,Z1384,Z1384⟩,Z2423,Z3716⟩,⟨⟨(R u78 Z704 78),(R Z5396 u127 127),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R Z1706 u99 99),(R (R Z6727 u44 44) u108 108),(R Z1706 u99 99),(R Z1706 u99 99)⟩,Z2613,Z4270⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4610 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z941 u3 3) u20 20),(R (R Z5550 u93 93) u127 127),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨(R Z1973 u118 118),(R (R Z7483 u44 44) u108 108),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨⟨(R u7 Z339 7),(R (R Z4873 u56 56) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1149 7),Z5673,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2183 u108 108) u122 122),(R (R Z7792 u44 44) u108 108),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,Z3501⟩,⟨⟨Z529,Z5277,Z529,Z529⟩,⟨(R u126 Z1544 126),(R (R Z5786 u56 56) u120 120),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3830⟩,⟨⟨(R u71 Z742 71),(R Z5426 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1750,(R (R Z6843 u28 28) u92 92),Z1750,Z1750⟩,(R (R Z2691 u20 20) u56 56),Z4318⟩⟩,⟨⟨⟨(R Z163 u3 3),(R (R Z4700 u56 56) u120 120),(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R u84 Z1008 84),(R (R Z5580 u93 93) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2012 71),(R (R Z7601 u44 44) u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z386,(R Z4894 u117 117),Z386,Z386⟩,⟨(R u84 Z1219 84),(R Z5697 u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2295,Z3574⟩,⟨⟨Z574,(R Z5308 u117 117),Z574,Z574⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5816 u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,(R Z2506 u108 108),Z3880⟩,⟨⟨(R u78 Z796 78),Z5458,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R u35 Z1773 35),(R (R Z6992 u28 28) u92 92),(R u35 Z1773 35),(R u35 Z1773 35)⟩,(R u62 (R u54 Z2781 54) 62),(R Z4380 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4478,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z856 65),(R Z5495 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1860,(R (R Z7205 u28 28) u92 92),Z1860,Z1860⟩,(R u57 Z2947 57)⟩,⟨⟨(R u78 Z288 78),Z4800,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5622 u56 56) u120 120),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z2079 u120 120),(R (R Z7696 u28 28) u92 92),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3357⟩,⟨⟨Z460,(R Z5225 u93 93),Z460,Z460⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5740 u56 56) u120 120),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R u126 (R u78 Z2394 78) 126),Z3649⟩,⟨⟨(R u78 Z687 78),Z5367,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1657 u92 92),(R (R (R Z5857 u56 56) u117 117) u120 120),(R Z1657 u92 92),(R Z1657 u92 92)⟩,(R u54 Z2573 54),Z4212⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4548,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z904 84),(R (R (R Z5518 u56 56) u93 93) u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1922 u117 117),(R (R (R (R Z7358 u28 28) u44 44) u92 92) u108 108),(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u71 Z326 71),(R (R Z4846 u56 56) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1127 u118 118),(R (R (R Z5651 u56 56) u120 120) u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 Z2125 121),(R (R (R (R Z7759 u28 28) u44 44) u92 92) u108 108),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3437⟩,⟨⟨(R u78 Z485 78),(R (R Z5255 u56 56) u120 120),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R Z1390 u92 92),(R Z5767 u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2431,Z3754⟩,⟨⟨(R u7 Z713 7),(R (R Z5405 u56 56) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1724,(R (R Z6760 u44 44) u108 108),Z1724,Z1724⟩,(R u35 Z2632 35),Z4290⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4646 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z947 84),(R Z5560 u93 93),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1977,Z7503,Z1977,Z1977⟩,Z3102⟩,⟨⟨(R u7 Z343 7),Z4877,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1167 71),Z5680,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2188 u108 108) u122 122),(R (R Z7808 u44 44) u108 108),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,Z3519⟩,⟨⟨Z541,(R Z5284 u127 127),Z541,Z541⟩,⟨Z1554,(R (R Z5793 u56 56) u120 120),Z1554,Z1554⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3840⟩,⟨⟨(R u71 Z749 71),Z5433,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1755,(R (R Z6847 u28 28) u92 92),Z1755,Z1755⟩,(R u84 Z2701 84),Z4330⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5594 u117 117),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u71 Z2023 71),Z7625,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u1 Z405 1),(R (R Z4901 u56 56) u120 120),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1232 u120 120),(R (R (R Z5706 u56 56) u120 120) u127 127),(R Z1232 u120 120),(R Z1232 u120 120)⟩,(R (R Z2320 u46 46) u61 61),Z3591⟩,⟨⟨(R Z594 u108 108),(R (R Z5324 u56 56) u120 120),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1614,(R Z5824 u117 117),Z1614,Z1614⟩,(R u57 Z2518 57),Z3885⟩,⟨⟨(R u78 Z800 78),(R (R Z5470 u56 56) u120 120),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u35 (R Z1790 u3 3) 35),(R (R Z7005 u44 44) u108 108),(R u35 (R Z1790 u3 3) 35),(R u35 (R Z1790 u3 3) 35)⟩,Z2825,(R Z4392 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4503 u56 56) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z882,(R (R Z5500 u56 56) u120 120),Z882,Z882⟩,⟨(R Z1867 u99 99),(R (R (R (R Z7253 u28 28) u44 44) u92 92) u108 108),(R Z1867 u99 99),(R Z1867 u99 99)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u78 Z293 78),(R Z4813 u93 93),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1082,Z5632,Z1082,Z1082⟩,⟨Z2083,(R (R Z7735 u28 28) u92 92),Z2083,Z2083⟩,Z3382⟩,⟨⟨Z470,(R (R Z5234 u93 93) u127 127),Z470,Z470⟩,⟨(R Z1339 u122 122),(R (R (R Z5747 u56 56) u117 117) u120 120),(R Z1339 u122 122),(R Z1339 u122 122)⟩,Z2404,Z3691⟩,⟨⟨(R u78 Z692 78),(R Z5381 u127 127),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u35 (R u1 Z1672 1) 35),(R (R (R Z5861 u56 56) u120 120) u127 127),(R u35 (R u1 Z1672 1) 35),(R u35 (R u1 Z1672 1) 35)⟩,Z2589,(R (R Z4244 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4578 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z908,(R (R Z5531 u93 93) u127 127),Z908,Z908⟩,⟨(R u54 Z1934 54),(R (R Z7444 u28 28) u92 92),(R u54 Z1934 54),(R u54 Z1934 54)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z330 71),Z4851,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1135 7),(R (R Z5660 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2145,(R (R (R (R Z7764 u28 28) u44 44) u92 92) u108 108),Z2145,Z2145⟩,Z3471⟩,⟨⟨Z503,(R (R Z5265 u56 56) u120 120),Z503,Z503⟩,⟨Z1461,(R Z5775 u117 117),Z1461,Z1461⟩,Z2440,Z3760⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5412 u56 56) u117 117) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1735,Z6790,Z1735,Z1735⟩,(R Z2663 u99 99),(R Z4300 u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4682 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z958,(R (R Z5571 u93 93) u127 127),Z958,Z958⟩,⟨(R u7 Z1987 7),(R (R Z7522 u28 28) u92 92),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R (R Z3121 u92 92) u108 108) u122 122)⟩,⟨⟨(R u71 Z363 71),(R Z4882 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1175 71),(R Z5686 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u35 Z2207 35),Z7835,(R u35 Z2207 35),(R u35 Z2207 35)⟩,Z3547⟩,⟨⟨Z546,(R Z5297 u127 127),Z546,Z546⟩,⟨Z1566,Z5802,Z1566,Z1566⟩,Z2490,Z3860⟩,⟨⟨Z768,Z5438,Z768,Z768⟩,⟨Z1759,(R (R Z6878 u44 44) u108 108),Z1759,Z1759⟩,(R u84 Z2708 84),Z4350⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4724 u56 56) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 Z1021 84) u92 92),Z5602,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z2048,Z7632,Z2048,Z2048⟩,Z3321⟩,⟨⟨(R u65 Z422 65),(R Z5204 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1244 57),(R Z5716 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R Z2344 u125 125),Z3611⟩,⟨⟨(R (R Z598 u92 92) u108 108),Z5343,(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5835 u56 56) u120 120),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u121 Z2541 121),Z3986⟩,⟨⟨(R u1 Z817 1),Z5476,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u35 Z1821 35),(R (R Z7049 u44 44) u108 108),(R u35 Z1821 35),(R u35 Z1821 35)⟩,Z2842,(R Z4414 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4518,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z892 84),(R Z5508 u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1879,(R (R Z7261 u44 44) u108 108),Z1879,Z1879⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z4829,(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u54 Z1089 54),Z5638,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u57 Z2095 57),(R (R Z7742 u28 28) u92 92),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3388⟩,⟨⟨(R u78 Z477 78),Z5241,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R Z1363 u28 28),Z5753,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2411,Z3710⟩,⟨⟨(R u78 Z700 78),Z5388,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u65 Z1694 65),(R Z5868 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2608 u118 118) u122 122),(R Z4258 u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4586 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z917,(R Z5545 u93 93),Z917,Z917⟩,⟨Z1954,(R (R Z7451 u28 28) u92 92),Z1954,Z1954⟩,(R u121 Z3059 121)⟩,⟨⟨Z334,(R (R Z4865 u56 56) u120 120),Z334,Z334⟩,⟨(R u7 Z1143 7),(R (R Z5669 u56 56) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z7772 u44 44) u108 108),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3493⟩,⟨⟨(R Z519 u3 3),Z5269,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5780 u56 56) u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R Z2452 u127 127),Z3780⟩,⟨⟨(R u71 Z733 71),(R Z5421 u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1743,(R (R Z6835 u44 44) u108 108),Z1743,Z1743⟩,Z2668,Z4308⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4690 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1000 84),(R Z5575 u93 93),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u35 (R u7 Z1995 7) 35),(R (R Z7592 u28 28) u92 92),(R u35 (R u7 Z1995 7) 35),(R u35 (R u7 Z1995 7) 35)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u71 Z367 71),(R Z4890 u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5693,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R Z2238 u108 108),(R (R Z7849 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3566⟩,⟨⟨Z557,Z5301,Z557,Z557⟩,⟨Z1585,(R Z5810 u127 127),Z1585,Z1585⟩,(R Z2502 u108 108),Z3864⟩,⟨⟨(R Z780 u14 14),Z5448,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1763,Z6973,Z1763,Z1763⟩,(R u54 Z2726 54),Z4364⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4775,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1038,Z5611,Z1038,Z1038⟩,⟨Z2057,(R (R Z7646 u28 28) u92 92),Z2057,Z2057⟩,Z3326⟩,⟨⟨(R u65 Z430 65),(R Z5208 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1270 121),Z5725,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u126 Z2380 126),Z3616⟩,⟨⟨(R u78 Z626 78),Z5347,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1641,(R (R Z5840 u56 56) u120 120),Z1641,Z1641⟩,(R Z2556 u117 117),Z4014⟩,⟨⟨(R u65 Z840 65),Z5481,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u35 Z1828 35),(R (R (R (R Z7133 u28 28) u44 44) u92 92) u108 108),(R u35 Z1828 35),(R u35 Z1828 35)⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),Z4434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4462,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z851 65),(R (R Z5491 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1844 u44 44),(R (R Z7169 u44 44) u108 108),(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R u57 Z2940 57)⟩,⟨⟨(R Z269 u14 14),(R (R Z4796 u56 56) u120 120),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1072 u117 117),Z5619,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2074,(R (R (R (R Z7693 u28 28) u44 44) u92 92) u108 108),Z2074,Z2074⟩,Z3351⟩,⟨⟨Z450,(R (R Z5219 u56 56) u120 120),Z450,Z450⟩,⟨Z1288,(R Z5734 u117 117),Z1288,Z1288⟩,(R u126 (R u78 Z2390 78) 126),Z3642⟩,⟨⟨(R u78 Z680 78),(R (R Z5360 u56 56) u120 120),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1654 u92 92),(R (R (R Z5851 u56 56) u120 120) u127 127),(R Z1654 u92 92),(R Z1654 u92 92)⟩,(R u54 Z2567 54),Z4042⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4543 u56 56) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z901 84),(R Z5515 u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1919,Z7290,Z1919,Z1919⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z322 71),(R Z4837 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1124 u118 118),(R (R Z5644 u56 56) u120 120),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 Z2119 121),(R (R Z7747 u28 28) u92 92),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3427⟩,⟨⟨Z482,Z5249,Z482,Z482⟩,⟨Z1386,(R Z5760 u127 127),Z1386,Z1386⟩,Z2427,Z3722⟩,⟨⟨Z705,(R (R Z5400 u56 56) u120 120),Z705,Z705⟩,⟨Z1712,(R (R Z6738 u28 28) u92 92),Z1712,Z1712⟩,Z2614,Z4272⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4614,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z942 u3 3) u20 20),(R Z5553 u93 93),(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨(R Z1974 u118 118),(R (R Z7484 u44 44) u108 108),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 Z340 7),Z4874,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1158 71),(R Z5676 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2185 u108 108) u122 122),(R (R Z7793 u44 44) u108 108),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,Z3503⟩,⟨⟨Z535,Z5278,Z535,Z535⟩,⟨(R u126 (R u78 Z1545 78) 126),(R (R (R Z5787 u56 56) u120 120) u127 127),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3833⟩,⟨⟨(R u71 Z745 71),(R (R Z5427 u93 93) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1752,(R (R (R (R Z6844 u28 28) u44 44) u92 92) u108 108),Z1752,Z1752⟩,Z2694,Z4322⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z4702,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨(R u84 Z1009 84),(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u71 Z2013 71),Z7603,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u1 Z389 1),(R (R Z4895 u56 56) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1220 84),(R (R Z5699 u56 56) u120 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2308,Z3575⟩,⟨⟨Z577,(R (R Z5310 u56 56) u120 120),Z577,Z577⟩,⟨(R Z1604 u127 127),(R (R Z5820 u56 56) u120 120),(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2507,Z3881⟩,⟨⟨(R u78 Z797 78),(R (R Z5461 u56 56) u120 120),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u35 Z1779 35),(R (R Z6995 u28 28) u92 92),(R u35 Z1779 35),(R u35 Z1779 35)⟩,(R u62 (R u54 Z2789 54) 62),(R Z4382 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4482,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z859,(R (R Z5496 u56 56) u120 120),Z859,Z859⟩,⟨Z1863,(R (R Z7217 u28 28) u92 92),Z1863,Z1863⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u78 Z290 78),(R Z4809 u117 117),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1076,(R Z5624 u127 127),Z1076,Z1076⟩,⟨(R Z2080 u120 120),(R (R Z7723 u44 44) u108 108),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3372⟩,⟨⟨(R Z462 u14 14),(R Z5226 u93 93),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R Z1336 u92 92) u122 122),Z5741,(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,Z2401,Z3651⟩,⟨⟨(R u78 Z689 78),(R Z5369 u117 117),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1658 u92 92),(R Z5858 u117 117),(R Z1658 u92 92),(R Z1658 u92 92)⟩,Z2576,Z4214⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4550 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z905 84),(R Z5519 u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1923 u117 117),(R (R Z7401 u28 28) u92 92),(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z327 71),Z4847,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1128 u118 118),(R Z5652 u127 127),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u121 Z2126 121),(R (R Z7760 u28 28) u92 92),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3443⟩,⟨⟨Z486,(R Z5257 u127 127),Z486,Z486⟩,⟨(R Z1391 u92 92),Z5768,(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2432,Z3756⟩,⟨⟨(R u7 Z714 7),(R Z5407 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1726,(R (R Z6769 u28 28) u92 92),Z1726,Z1726⟩,(R Z2660 u99 99),Z4291⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4662 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z948 84),(R (R Z5562 u93 93) u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1981 7),(R (R Z7508 u44 44) u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z3118 u108 108) u122 122)⟩,⟨⟨(R u7 Z344 7),Z4878,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1169 71),Z5681,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2189,(R (R Z7812 u44 44) u108 108),Z2189,Z2189⟩,Z3521⟩,⟨⟨Z543,Z5285,Z543,Z543⟩,⟨Z1557,Z5794,Z1557,Z1557⟩,Z2482,Z3854⟩,⟨⟨(R u71 Z751 71),Z5434,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1756,(R (R Z6852 u44 44) u108 108),Z1756,Z1756⟩,(R u84 Z2702 84),Z4334⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R u84 Z1018 84) u92 92),(R (R Z5595 u56 56) u120 120),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R Z2024 u99 99),(R (R Z7627 u44 44) u108 108),(R Z2024 u99 99),(R Z2024 u99 99)⟩,Z3318⟩,⟨⟨(R u65 Z415 65),Z5197,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1235,Z5710,Z1235,Z1235⟩,Z2334,Z3593⟩,⟨⟨(R (R Z595 u92 92) u108 108),(R Z5327 u93 93),(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5825 u56 56) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u57 Z2521 57),Z3886⟩,⟨⟨Z803,Z5471,Z803,Z803⟩,⟨(R u35 (R Z1791 u3 3) 35),(R (R Z7027 u44 44) u108 108),(R u35 (R Z1791 u3 3) 35),(R u35 (R Z1791 u3 3) 35)⟩,Z2836,(R Z4394 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4504 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z885 u20 20),(R Z5502 u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1868 u99 99) u108 108),(R (R Z7254 u28 28) u92 92),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,(R u121 Z2961 121)⟩,⟨⟨Z296,(R (R Z4825 u93 93) u127 127),Z296,Z296⟩,⟨(R u54 Z1083 54),Z5633,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u57 Z2086 57),(R (R (R (R Z7737 u28 28) u44 44) u92 92) u108 108),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3384⟩,⟨⟨(R u78 Z472 78),Z5237,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R (R Z1340 u92 92) u122 122),(R Z5748 u117 117),(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,Z2407,Z3696⟩,⟨⟨(R u78 Z695 78),Z5382,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u35 (R u1 Z1674 1) 35),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u35 (R u1 Z1674 1) 35),(R u35 (R u1 Z1674 1) 35)⟩,Z2596,Z4246⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4579 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z909,(R Z5536 u93 93),Z909,Z909⟩,⟨(R u54 Z1936 54),(R (R Z7448 u28 28) u92 92),(R u54 Z1936 54),(R u54 Z1936 54)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u71 Z331 71),(R (R Z4856 u56 56) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1137 7),Z5661,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R (R Z7765 u28 28) u44 44) u92 92) u108 108),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3488⟩,⟨⟨(R Z514 u3 3),Z5266,(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5776 u56 56) u120 120),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R Z2448 u127 127),Z3762⟩,⟨⟨(R u7 Z722 7),(R (R Z5415 u56 56) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1739,(R (R Z6796 u28 28) u92 92),Z1739,Z1739⟩,(R Z2664 u99 99),(R (R Z4302 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4683 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z969,(R Z5572 u93 93),Z969,Z969⟩,⟨(R u35 (R u7 Z1990 7) 35),(R (R (R (R Z7527 u28 28) u44 44) u92 92) u108 108),(R u35 (R u7 Z1990 7) 35),(R u35 (R u7 Z1990 7) 35)⟩,(R (R (R Z3123 u92 92) u108 108) u122 122)⟩,⟨⟨(R u71 Z364 71),(R (R Z4886 u56 56) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1182,Z5687,Z1182,Z1182⟩,⟨(R Z2212 u44 44),(R (R Z7843 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3550⟩,⟨⟨Z547,Z5298,Z547,Z547⟩,⟨Z1574,(R (R Z5804 u56 56) u120 120),Z1574,Z1574⟩,Z2495,Z3861⟩,⟨⟨Z777,(R (R Z5440 u56 56) u120 120),Z777,Z777⟩,⟨Z1760,(R (R Z6879 u44 44) u108 108),Z1760,Z1760⟩,(R u84 Z2712 84),(R Z4356 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4726 u56 56) u120 120) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 Z1022 84) u92 92),(R (R Z5605 u56 56) u120 120),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R Z2053 u56 56),Z7634,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3322⟩,⟨⟨(R u65 Z424 65),(R (R Z5205 u56 56) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1245 57),Z5717,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R Z2345 u125 125),Z3613⟩,⟨⟨Z599,Z5344,Z599,Z599⟩,⟨Z1634,(R (R (R Z5836 u56 56) u120 120) u127 127),Z1634,Z1634⟩,(R u121 Z2542 121),Z3990⟩,⟨⟨(R u1 Z821 1),(R (R Z5478 u56 56) u120 120),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u35 Z1822 35),(R (R Z7072 u28 28) u92 92),(R u35 Z1822 35),(R u35 Z1822 35)⟩,(R Z2848 u56 56),(R Z4416 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4530,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z894 84),(R Z5509 u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1898,(R (R Z7283 u44 44) u108 108),Z1898,Z1898⟩,Z3018⟩,⟨⟨(R u71 Z318 71),Z4832,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u54 Z1092 54),(R Z5639 u117 117),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u57 Z2097 57),(R (R Z7743 u28 28) u92 92),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3390⟩,⟨⟨(R u78 Z478 78),(R Z5243 u117 117),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1364 u28 28),Z5754,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2413,Z3712⟩,⟨⟨(R u78 Z701 78),(R Z5389 u127 127),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u65 Z1695 65),(R (R (R Z5869 u56 56) u117 117) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2610 u122 122),(R Z4260 u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4590,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z928,(R (R Z5547 u93 93) u117 117),Z928,Z928⟩,⟨Z1957,(R (R Z7452 u28 28) u92 92),Z1957,Z1957⟩,(R u121 Z3060 121)⟩,⟨⟨(R u7 Z335 7),Z4868,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1145 7),Z5670,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z7783 u44 44) u108 108),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3495⟩,⟨⟨Z522,(R (R Z5274 u56 56) u120 120),Z522,Z522⟩,⟨(R u126 Z1539 126),Z5781,(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R Z2453 u127 127),Z3800⟩,⟨⟨(R u71 Z736 71),(R Z5422 u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1744,(R (R Z6839 u28 28) u92 92),Z1744,Z1744⟩,Z2669,(R Z4310 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4692 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1002 84),(R (R Z5576 u93 93) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u35 (R u7 Z1996 7) 35),(R (R (R (R Z7593 u28 28) u44 44) u92 92) u108 108),(R u35 (R u7 Z1996 7) 35),(R u35 (R u7 Z1996 7) 35)⟩,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩,⟨⟨(R u71 Z368 71),(R (R Z4891 u56 56) u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1209 84),(R Z5694 u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2239 u99 99) u108 108),(R (R Z7851 u44 44) u108 108),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,Z3569⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z5302 u127 127),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R Z1600 u93 93),(R (R (R Z5811 u56 56) u117 117) u120 120),(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R Z2503 u108 108),Z3866⟩,⟨⟨(R u78 Z785 78),(R (R Z5451 u56 56) u120 120),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1764,(R (R Z6978 u44 44) u108 108),Z1764,Z1764⟩,Z2735,(R Z4366 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4776,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1044,(R Z5613 u117 117),Z1044,Z1044⟩,⟨Z2061,(R (R (R (R Z7648 u28 28) u44 44) u92 92) u108 108),Z2061,Z2061⟩,Z3333⟩,⟨⟨(R u65 Z431 65),Z5209,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1271 121),Z5726,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u126 Z2382 126),Z3618⟩,⟨⟨(R u78 Z629 78),(R (R Z5349 u56 56) u120 120),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1642,(R Z5842 u127 127),Z1642,Z1642⟩,Z2560,Z4018⟩,⟨⟨(R u65 Z843 65),Z5482,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1830,(R (R Z7148 u44 44) u108 108),Z1830,Z1830⟩,(R (R Z2874 u117 117) u120 120),Z4450⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23152 ok23152)
