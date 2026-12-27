import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s23459 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15435874315) (lf 57349) (lf 57349)) (node (lf 1008894837821472912) (lf 117661166649416) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 127008023044291) (lf 2023543)) (node (node (lf 13490004101) (lf 11543085084) (lf 13490004101) (lf 13490004101)) (node (lf 11745452195) (lf 1103464381204840456) (lf 11745452195) (lf 11745452195)) (lf 6107619411) (lf 3244303)) (node (node (lf 10403094675) (lf 1117015860944044060) (lf 10403094675) (lf 10403094675)) (node (lf 8855301943827497320592) (lf 108860778528776) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 794653) (lf 3178821)) (node (node (lf 119307817394313) (lf 1026920777309962294) (lf 119307817394313) (lf 119307817394313)) (node (lf 69823216705583) (lf 7010483408616565243930) (lf 69823216705583) (lf 69823216705583)) (lf 9076870067985174806694) (lf 3383707))) (node (node (node (lf 1335431) (lf 810731499300290584) (lf 1335431) (lf 1335431)) (node (lf 29140078338083) (lf 125358687682646) (lf 29140078338083) (lf 29140078338083)) (lf 48933166948361) (lf 16577650871)) (node (node (lf 9887652990688889487364) (lf 1080962874132037660) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103915460010125) (lf 134700241387542) (lf 103915460010125) (lf 103915460010125)) (lf 119311441748167) (lf 3277083)) (node (node (lf 810731505810817156) (lf 105564659515436) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 169328347742228) (lf 7010429357724455305228) (lf 169328347742228) (lf 169328347742228)) (lf 53332690018385) (lf 3260753)) (node (node (lf 119857170497674) (lf 131953610063926) (lf 119857170497674) (lf 119857170497674)) (node (lf 175926222913568) (lf 108862657576996) (lf 175926222913568) (lf 175926222913568)) (lf 15973761226) (lf 83571944439832))) (node (node (node (lf 4630618117) (lf 10201022488) (lf 4630618117) (lf 4630618117)) (node (lf 125906229502117) (lf 131956697071716) (lf 125906229502117) (lf 125906229502117)) (lf 1695947) (lf 1720444884563509310)) (node (node (lf 1302663) (lf 123151745237020) (lf 1302663) (lf 1302663)) (node (lf 7449600047) (lf 2007120) (lf 7449600047) (lf 7449600047)) (lf 48934106505241) (lf 3244331)) (node (node (lf 118208171548823) (lf 100067638165556) (lf 118208171548823) (lf 118208171548823)) (node (lf 11437512784544503578646) (lf 9395896332) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 6913024035) (lf 3342687)) (node (node (lf 4228112411) (lf 1116998268757737530) (lf 4228112411) (lf 4228112411)) (node (lf 5570617411) (lf 108863060230186) (lf 5570617411) (lf 5570617411)) (lf 16175194319) (lf 12080701492))) (node (node (node (lf 188423) (lf 131951596797976) (lf 188423) (lf 188423)) (node (lf 8486322024707295297670) (lf 9150666042126304673878) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 7449747535) (lf 3547567)) (node (node (lf 5436088337) (lf 109959619084316) (lf 5436088337) (lf 5436088337)) (node (lf 62126769446929) (lf 6272523563778688778248) (lf 62126769446929) (lf 62126769446929)) (lf 1117015867454570696) (lf 3424567)) (node (node (lf 48929945346057) (lf 117659824472116) (lf 48929945346057) (lf 48929945346057)) (node (lf 1414164371814563866) (lf 96766955749396) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 15369543845) (lf 3457393)) (node (node (lf 53328528777241) (lf 136347898544186) (lf 53328528777241) (lf 53328528777241)) (node (lf 13490495621) (lf 13288325190) (lf 13490495621) (lf 13490495621)) (lf 679987) (lf 13422878792)))) (node (node (node (node (lf 548871) (lf 16643981323) (lf 548871) (lf 548871)) (node (lf 1335331) (lf 126457259802696) (lf 1335331) (lf 1335331)) (lf 8486466154191170060422) (lf 8121147447)) (node (node (lf 7379382255801213173892) (lf 1080958476085461020) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26941055131661) (lf 16442785800) (lf 26941055131661) (lf 26941055131661)) (lf 14430134467) (lf 3195157)) (node (node (lf 12013723795) (lf 136347898544156) (lf 12013723795) (lf 12013723795)) (node (lf 3557187603) (lf 9127575560) (lf 3557187603) (lf 3557187603)) (lf 69825498701911) (lf 3211591)) (node (node (lf 972865490711134344) (lf 105565330604086) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 106115691372719) (lf 108861986488346) (lf 106115691372719) (lf 106115691372719)) (lf 2040039) (lf 3506559))) (node (node (node (lf 1597579) (lf 10200776728) (lf 1597579) (lf 1597579)) (node (lf 55528894275589) (lf 14362329174) (lf 55528894275589) (lf 55528894275589)) (lf 110514274869385) (lf 25233924214)) (node (node (lf 11610988677) (lf 864791188308672540) (lf 11610988677) (lf 11610988677)) (node (lf 846771849111306380) (lf 1103500666699710496) (lf 846771849111306380) (lf 846771849111306380)) (lf 118211661586583) (lf 3244321)) (node (node (lf 98966046916740) (lf 109962706092076) (lf 98966046916740) (lf 98966046916740)) (node (lf 103915996881045) (lf 7305604284502109274124) (lf 103915996881045) (lf 103915996881045)) (lf 53332287299617) (lf 3195219)) (node (node (lf 2214830107) (lf 8855419040162426601526) (lf 2214830107) (lf 2214830107)) (node (lf 106115557105825) (lf 93469628776486) (lf 106115557105825) (lf 106115557105825)) (lf 130857051963562) (lf 98959536390155))) (node (node (node (lf 10000343173) (lf 105563317338136) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 136354877866086) (lf 1368103) (lf 1368103)) (lf 14698537163) (lf 17248952545)) (node (node (lf 1695903) (lf 8456192028) (lf 1695903) (lf 1695903)) (node (lf 11745452199) (lf 134702925742142) (lf 11745452199) (lf 11745452199)) (lf 66526963769369) (lf 3457325)) (node (node (lf 118209782210711) (lf 819754096684089396) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802505322663) (lf 82473304375316) (lf 135802505322663) (lf 135802505322663)) (lf 15369789603) (lf 3424613)) (node (node (lf 6375858207) (lf 14630469690) (lf 6375858207) (lf 6375858207)) (node (lf 14161584323) (lf 108863462883376) (lf 14161584323) (lf 14161584323)) (lf 1080995317645164718) (lf 12214919222))) (node (node (node (lf 1237127) (lf 8265105198911463276568) (lf 1237127) (lf 1237127)) (node (lf 1450151) (lf 8486511200076538052698) (lf 1450151) (lf 1450151)) (lf 6375989319) (lf 3227913)) (node (node (lf 11879456909) (lf 15301640220) (lf 11879456909) (lf 11879456909)) (node (lf 11879702701) (lf 81372987424776) (lf 11879702701) (lf 11879702701)) (lf 9150593986187843141784) (lf 3440955)) (node (node (lf 48930482233353) (lf 126455917625396) (lf 48930482233353) (lf 48930482233353)) (node (lf 12685058221) (lf 9932767252) (lf 12685058221) (lf 12685058221)) (lf 61029808136231) (lf 3252619)) (node (node (lf 87045020344130017658339344) (lf 119859653066816) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 56629748359235) (lf 14496284760) (lf 56629748359235) (lf 56629748359235)) (lf 2007251) (lf 1035937874518523976)))) (node (node (node (node (lf 548883) (lf 1008923973335646294) (lf 548883) (lf 548883)) (node (lf 11476967587) (lf 8043744296414825070664) (lf 11476967587) (lf 11476967587)) (lf 44535120453701) (lf 7986798679)) (node (node (lf 614411) (lf 864790088797028380) (lf 614411) (lf 614411)) (node (lf 1351106279510458380) (lf 134699301863432) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 981902380672499858) (lf 3227927)) (node (node (lf 7748434236364146507923) (lf 819749694074175532) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170915) (lf 855758701360300040) (lf 12148170915) (lf 12148170915)) (lf 69825364418639) (lf 3342663)) (node (node (lf 32437539397651) (lf 9150449851752004452406) (lf 32437539397651) (lf 32437539397651)) (node (lf 105565935550622) (lf 104464342564896) (lf 105565935550622) (lf 105565935550622)) (lf 1876169) (lf 810731504870522904))) (node (node (node (lf 7158066364012550996100) (lf 810731499703140376) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148056227) (lf 131956025983066) (lf 12148056227) (lf 12148056227)) (lf 14564270277) (lf 1153058410315284696)) (node (node (lf 1187979) (lf 1035927976698888220) (lf 1187979) (lf 1187979)) (node (lf 3288719399) (lf 16443113520) (lf 3288719399) (lf 3288719399)) (lf 9076770979996205891734) (lf 3309861)) (node (node (lf 47832447049751) (lf 125355869110316) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857884217955877012) (lf 7305631306099873546252) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 140752589619360) (lf 3211609)) (node (node (lf 2214830101) (lf 1026920779055136822) (lf 2214830101) (lf 2214830101)) (node (lf 1153027620231151776) (lf 108862791794726) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 62129856897071) (lf 229383))) (node (node (node (lf 11074117765) (lf 864774699795087384) (lf 11074117765) (lf 11074117765)) (node (lf 10847144912193109417990) (lf 16644030584) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 13557596300) (lf 3195139)) (node (node (lf 1140957193) (lf 1026926274868150300) (lf 1140957193) (lf 1140957193)) (node (lf 16040452263) (lf 1103500669249847366) (lf 16040452263) (lf 16040452263)) (lf 123709622509769) (lf 3260721)) (node (node (lf 7896026205551489900678) (lf 1008905279020417076) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1107989974220161190) (lf 7305604288900155785236) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1859779) (lf 3424615)) (node (node (lf 10671579287) (lf 16107044922) (lf 10671579287) (lf 10671579287)) (node (lf 15235342531) (lf 972874282844225584) (lf 15235342531) (lf 15235342531)) (lf 202317723713584) (lf 1116992772206690358))) (node (node (node (lf 40133852274697) (lf 9150611964845915668504) (lf 40133852274697) (lf 40133852274697)) (node (lf 1351817) (lf 1080983765792981082) (lf 1351817) (lf 1351817)) (lf 16040714443) (lf 3178765)) (node (node (lf 792721505079361672) (lf 1032220) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12953460909) (lf 87970057289736) (lf 12953460909) (lf 12953460909)) (lf 6107586587) (lf 3277119)) (node (node (lf 84122774184073) (lf 8265123228703135580212) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738356244527) (lf 87970996813846) (lf 35738356244527) (lf 35738356244527)) (lf 16577847527) (lf 3449251)) (node (node (lf 106113677910169) (lf 131954281152576) (lf 106113677910169) (lf 106113677910169)) (node (lf 98531217821732469624815622) (lf 7969876249829001691198) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 2023603) (lf 14362435670)))) (node (node (node (node (lf 1204357) (lf 1026943867054456839) (lf 1204357) (lf 1204357)) (node (lf 12013887651) (lf 981894678385999944) (lf 12013887651) (lf 12013887651)) (lf 44535120453641) (lf 16712130775)) (node (node (lf 1663115) (lf 981883680853491740) (lf 1663115) (lf 1663115)) (node (lf 95119232770189) (lf 1103500665894404116) (lf 95119232770189) (lf 95119232770189)) (lf 48934106488855) (lf 3424537)) (node (node (lf 29139004465157) (lf 819749698637578284) (lf 29139004465157) (lf 29139004465157)) (node (lf 1482805) (lf 7969885227341442498568) (lf 1482805) (lf 1482805)) (lf 1843297) (lf 3342667)) (node (node (lf 85232590831888008332066826) (lf 119858981978166) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1581121) (lf 7969849211738563002400) (lf 1581121) (lf 1581121)) (lf 1117024664420122824) (lf 963853892201398296))) (node (node (node (lf 2483101701) (lf 100065759117336) (lf 2483101701) (lf 2483101701)) (node (lf 15369347237) (lf 126458870415456) (lf 15369347237) (lf 15369347237)) (lf 972888033719779464) (lf 17181868220)) (node (node (lf 1695889) (lf 105557411708956) (lf 1695889) (lf 1695889)) (node (lf 4228243499) (lf 16443228222) (lf 4228243499) (lf 4228243499)) (lf 53332287348809) (lf 3260711)) (node (node (lf 84023517546408279781031942) (lf 11543756844) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638307581975) (lf 96766418878476) (lf 34638307581975) (lf 34638307581975)) (lf 6913040483) (lf 3195229)) (node (node (lf 2214846491) (lf 12885426234) (lf 2214846491) (lf 2214846491)) (node (lf 4765294659) (lf 11140841510) (lf 4765294659) (lf 4765294659)) (lf 13503521126143398363182) (lf 123151744991239))) (node (node (node (lf 13221798021) (lf 119856968712216) (lf 13221798021) (lf 13221798021)) (node (lf 15503515811) (lf 8412724221582542372950) (lf 15503515811) (lf 15503515811)) (lf 1695823) (lf 3350935)) (node (node (lf 2214731785) (lf 105561572507676) (lf 2214731785) (lf 2214731785)) (node (lf 62125695688749) (lf 5460866824533992112136) (lf 62125695688749) (lf 62125695688749)) (lf 136903762043033) (lf 3424565)) (node (node (lf 13745439023113) (lf 105565196386356) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653868811560468630) (lf 7305631310497920057364) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 195719848542276) (lf 3309935)) (node (node (lf 1318945) (lf 119855223881786) (lf 1318945) (lf 1318945)) (node (lf 55530236715075) (lf 13153992772) (lf 55530236715075) (lf 55530236715075)) (lf 140753663541424) (lf 12885426187))) (node (node (node (lf 9740205143286557491204) (lf 1116976278928293912) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 10994466657705893576714) (lf 1117015861346893920) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 12396716465226540187664) (lf 3293453)) (node (node (lf 5570207763) (lf 1035947767908483100) (lf 5570207763) (lf 5570207763)) (node (lf 12953460881) (lf 91268592222216) (lf 12953460881) (lf 12953460881)) (lf 14698496154) (lf 3440961)) (node (node (lf 119307280507017) (lf 900819985864540214) (lf 119307280507017) (lf 119307280507017)) (node (lf 35738356211743) (lf 10066984982) (lf 35738356211743) (lf 35738356211743)) (lf 15503777959) (lf 3187075)) (node (node (lf 123705863905425) (lf 1008911878103760960) (lf 123705863905425) (lf 123705863905425)) (node (lf 118210990497987) (lf 972881979425620030) (lf 118210990497987) (lf 118210990497987)) (lf 1108019663920054450) (lf 15033491552))))) (node (node (node (node (node (lf 90117) (lf 16107233392) (lf 90117) (lf 90117)) (node (lf 1008911880453079192) (lf 119860189937736) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 127008023109831) (lf 8523817079)) (node (node (lf 10268844169) (lf 981879282806915100) (lf 10268844169) (lf 10268844169)) (node (lf 783720904639398026) (lf 1103472077786349576) (lf 783720904639398026) (lf 783720904639398026)) (lf 5839151171) (lf 3260687)) (node (node (lf 12013707411) (lf 1035953265466703900) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 111059801817096) (lf 1466419) (lf 1466419)) (lf 191321466421276) (lf 3195205)) (node (node (lf 720660063086346376) (lf 1035927976698921014) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 69823216705567) (lf 7231844337501482516506) (lf 69823216705567) (lf 69823216705567)) (lf 15504023753) (lf 3408255))) (node (node (node (lf 1597575) (lf 83566776254488) (lf 1597575) (lf 1597575)) (node (lf 55528894275619) (lf 126458199326806) (lf 55528894275619) (lf 55528894275619)) (lf 48933703852041) (lf 1117028512710705334)) (node (node (lf 9887652997286160605194) (lf 1116991671687872540) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 846773498580123812) (lf 1103500666028621846) (lf 846773498580123812) (lf 846773498580123812)) (lf 119311441748119) (lf 3326235)) (node (node (lf 83572884127876) (lf 8486367059599694495788) (lf 83572884127876) (lf 83572884127876)) (node (lf 103915996995749) (lf 7305577262904345001996) (lf 103915996995749) (lf 103915996995749)) (lf 53332689952801) (lf 3293521)) (node (node (lf 981871590588432522) (lf 136351656640566) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115691421873) (lf 11006509092) (lf 106115691421873) (lf 106115691421873)) (lf 15973761194) (lf 94560953008139))) (node (node (node (lf 2483200005) (lf 963853888912834584) (lf 2483200005) (lf 2483200005)) (node (lf 125905692565637) (lf 136354743648356) (lf 125905692565637) (lf 125905692565637)) (lf 1663171) (lf 17249018097)) (node (node (lf 1433735) (lf 125351036928028) (lf 1433735) (lf 1433735)) (node (lf 11879702699) (lf 16443441240) (lf 11879702699) (lf 11879702699)) (lf 66526426882073) (lf 3260715)) (node (node (lf 118209782161559) (lf 8043600170231632674868) (lf 118209782161559) (lf 118209782161559)) (node (lf 11437512784544503480342) (lf 118756651761676) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 15504023779) (lf 3514795)) (node (node (lf 6375596059) (lf 13422362682) (lf 6375596059) (lf 6375596059)) (node (lf 6644359235) (lf 118758665027626) (lf 6644359235) (lf 6644359235)) (lf 16175194287) (lf 12080021515))) (node (node (node (lf 319495) (lf 136349643374616) (lf 319495) (lf 319495)) (node (lf 11208532105) (lf 1080981566769725526) (lf 11208532105) (lf 11208532105)) (lf 5302214727) (lf 3383707)) (node (node (lf 5436219409) (lf 14362001436) (lf 5436219409) (lf 5436219409)) (node (lf 11215908654132681342992) (lf 76974940848136) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1008925627905540248) (lf 3522871)) (node (node (lf 18143619751945) (lf 119858847760436) (lf 18143619751945) (lf 18143619751945)) (node (lf 1414162721943142426) (lf 104463537258516) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1099004218327990436) (lf 3482023)) (node (node (lf 53330676293661) (lf 109964048269376) (lf 53330676293661) (lf 53330676293661)) (node (lf 15369543813) (lf 118760812511306) (lf 15369543813) (lf 15369543813)) (lf 1666396739890462770) (lf 963880277192015879)))) (node (node (node (node (lf 155659) (lf 1032199) (lf 155659) (lf 155659)) (node (lf 2617548835) (lf 131954818023496) (lf 2617548835) (lf 2617548835)) (lf 8486466157489772093574) (lf 8523800679)) (node (node (lf 106507) (lf 94566456066076) (lf 106507) (lf 106507)) (node (lf 24741897609229) (lf 1103489669972656136) (lf 24741897609229) (lf 24741897609229)) (lf 14430134419) (lf 3227925)) (node (node (lf 14161207443) (lf 6715425585324827770924) (lf 14161207443) (lf 14161207443)) (node (lf 3959873587) (lf 130851011411976) (lf 3959873587) (lf 3959873587)) (lf 69825498701855) (lf 3227975)) (node (node (lf 972865490711117960) (lf 8265006136212335362102) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 106115691372703) (lf 118757591285786) (lf 106115691372703) (lf 106115691372703)) (lf 1892553) (lf 3539327))) (node (node (node (lf 1335443) (lf 1026904284635299864) (lf 1335443) (lf 1335443)) (node (lf 10773348923200854310916) (lf 123159932829786) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 14564270279) (lf 206716307161176)) (node (node (lf 774698310208405636) (lf 12214255644) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 846773498580074636) (lf 16443015204) (lf 846773498580074636) (lf 846773498580074636)) (lf 1108004270019068102) (lf 3277089)) (node (node (lf 98966248267908) (lf 117659287601196) (lf 98966248267908) (lf 98966248267908)) (node (lf 1098981675319574692) (lf 87970325725196) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 141302345441441) (lf 3359063)) (node (node (lf 15944730714125) (lf 981884782781349942) (lf 15944730714125) (lf 15944730714125)) (node (lf 141300197630113) (lf 96768163708966) (lf 141300197630113) (lf 141300197630113)) (lf 1957999) (lf 98965375057948))) (node (node (node (lf 11074084997) (lf 7896071238244798824472) (lf 11074084997) (lf 11074084997)) (node (lf 56628540203047) (lf 15436071014) (lf 56628540203047) (lf 56628540203047)) (lf 14698504387) (lf 17248952513)) (node (node (lf 1695919) (lf 900825483422728220) (lf 1695919) (lf 1695919)) (node (lf 12819226795) (lf 1103490773510832196) (lf 12819226795) (lf 12819226795)) (lf 66526426767385) (lf 3178801)) (node (node (lf 6715326495144419672198) (lf 864790088797077556) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802505322647) (lf 84672327663636) (lf 135802505322647) (lf 135802505322647)) (lf 1892579) (lf 3457381)) (node (node (lf 10805829787) (lf 15033172026) (lf 10805829787) (lf 10805829787)) (node (lf 15235326147) (lf 11811815472) (lf 15235326147) (lf 15235326147)) (lf 1974385) (lf 963870384875814966))) (node (node (node (lf 1368199) (lf 8265123213309972791320) (lf 1368199) (lf 1368199)) (node (lf 1368201) (lf 8855446081551400173658) (lf 1368201) (lf 1368201)) (lf 7449731143) (lf 3260681)) (node (node (lf 10805715081) (lf 15435874332) (lf 10805715081) (lf 10805715081)) (node (lf 12953460911) (lf 82472499068936) (lf 12953460911) (lf 12953460911)) (lf 1117015867454455960) (lf 3522875)) (node (node (lf 10330573015638421454868) (lf 131953475846196) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 105565801316524) (lf 118757188632596) (lf 105565801316524) (lf 105565801316524)) (lf 13208400242012121219142) (lf 3375481)) (node (node (lf 87046200935750735069642768) (lf 123158187999296) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 56630687899719) (lf 130856380121176) (lf 56630687899719) (lf 56630687899719)) (lf 2007219) (lf 1080973870792310856)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080981567373705302) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 8265105225299742343240) (lf 12013838499) (lf 12013838499)) (lf 48933166964805) (lf 7986798647)) (node (node (lf 1155211) (lf 900818886352863260) (lf 1155211) (lf 1155211)) (node (lf 1351106279510409228) (lf 1103500665089097736) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 1761367) (lf 3277079)) (node (node (lf 1220629) (lf 7084369473998944649260) (lf 1220629) (lf 1220629)) (node (lf 12148170899) (lf 7969849198544423469064) (lf 12148170899) (lf 12148170899)) (lf 69825364418591) (lf 3162443)) (node (node (lf 50031738724379) (lf 109963377180726) (lf 50031738724379) (lf 50031738724379)) (node (lf 105565935485086) (lf 108862389141536) (lf 105565935485086) (lf 105565935485086)) (lf 2040049) (lf 819738704125280280))) (node (node (node (lf 1089541) (lf 98966247473176) (lf 1089541) (lf 1089541)) (node (lf 15369281699) (lf 136354072559706) (lf 15369281699) (lf 15369281699)) (lf 119310502109321) (lf 2105589)) (node (node (lf 1187975) (lf 1080963973643681820) (lf 1187975) (lf 1187975)) (node (lf 4228259887) (lf 1103486374122078256) (lf 4228259887) (lf 4228259887)) (lf 1108004270018969750) (lf 3162407)) (node (node (lf 84022336846697872777953286) (lf 126455380754476) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1098981675319459988) (lf 7010501415318493364236) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 17181712544) (lf 3227993)) (node (node (lf 2214830093) (lf 1035927978309894198) (lf 2214830093) (lf 2214830093)) (node (lf 1153027620231053472) (lf 111061815083046) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 69826572574799) (lf 1105948))) (node (node (node (lf 13221601413) (lf 109961363914776) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 8412697199984778100822) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1654924) (lf 3227907)) (node (node (lf 2214731789) (lf 1035933474257109020) (lf 2214731789) (lf 2214731789)) (node (lf 16040583343) (lf 134704670638160) (lf 16040583343) (lf 16040583343)) (lf 136904298930391) (lf 3309873)) (node (node (lf 7896026205551422750854) (lf 1035926877187293236) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1107989974220161174) (lf 87970862596116) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1859747) (lf 3457383)) (node (node (lf 12819095707) (lf 16643981370) (lf 12819095707) (lf 12819095707)) (node (lf 14161633475) (lf 108864402407486) (lf 14161633475) (lf 14161633475)) (lf 202317723467824) (lf 475147))) (node (node (node (lf 9739988966106397196292) (lf 1026904286380720152) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1450121) (lf 1117012562812010586) (lf 1450121) (lf 1450121)) (lf 16040714439) (lf 3195149)) (node (node (lf 1204243) (lf 981902372551442460) (lf 1204243) (lf 1204243)) (node (lf 11879686289) (lf 6272631650169745866760) (lf 11879686289) (lf 11879686289)) (lf 52232909840411) (lf 3350935)) (node (node (lf 119307280507029) (lf 8412697181293080428596) (lf 119307280507029) (lf 119307280507029)) (node (lf 35738356244511) (lf 91269531746326) (lf 35738356244511) (lf 35738356244511)) (lf 16040911047) (lf 3473785)) (node (node (lf 123705863954585) (lf 136352327729216) (lf 123705863954585) (lf 123705863954585)) (node (lf 98531217821735768226848774) (lf 891817185193279550) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1859795) (lf 14630469639)))) (node (node (node (node (lf 1335429) (lf 1080987063388209159) (lf 1335429) (lf 1335429)) (node (lf 15235113123) (lf 1008916276150272072) (lf 15235113123) (lf 15235113123)) (lf 48933166964745) (lf 16712130743)) (node (node (lf 1155085) (lf 1008905279020367900) (lf 1155085) (lf 1155085)) (node (lf 103915460059277) (lf 16442900502) (lf 103915460059277) (lf 103915460059277)) (lf 52232641372183) (lf 3490073)) (node (node (lf 10182728842672787832836) (lf 864785690750566444) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 29140480991253) (lf 972852292208951304) (lf 29140480991253) (lf 29140480991253)) (lf 6510338137) (lf 3178833)) (node (node (lf 120407194820755) (lf 123157516910646) (lf 120407194820755) (lf 120407194820755)) (node (lf 35738356162593) (lf 91270471270436) (lf 35738356162593) (lf 35738356162593)) (lf 16040878283) (lf 1035911486239457304))) (node (node (node (lf 4630585349) (lf 9150404799263056248856) (lf 4630585349) (lf 4630585349)) (node (lf 12148056197) (lf 131956428636256) (lf 12148056197) (lf 12148056197)) (lf 12175256455500754599946) (lf 69826438225983)) (node (node (lf 1302667) (lf 109955995090972) (lf 1302667) (lf 1302667)) (node (lf 7449468971) (lf 16443277380) (lf 7449468971) (lf 7449468971)) (lf 66526963769431) (lf 3309863)) (node (node (lf 100615582834835) (lf 1026915281496997932) (lf 100615582834835) (lf 100615582834835)) (node (lf 65424633159703) (lf 7010555458514021908492) (lf 65424633159703) (lf 65424633159703)) (lf 6778806339) (lf 3162463)) (node (node (lf 2214846487) (lf 1008911876090232890) (lf 2214846487) (lf 2214846487)) (node (lf 5033730115) (lf 130853024677926) (lf 5033730115) (lf 5033730115)) (lf 13503584177088541343790) (lf 123151744991243))) (node (node (node (lf 7231862348606289805445) (lf 123155503644696) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12282355879) (lf 8855446079352376918102) (lf 12282355879) (lf 12282355879)) (lf 5436465227) (lf 3449251)) (node (node (lf 3288473609) (lf 13422362652) (lf 3288473609) (lf 3288473609)) (node (lf 62126769446959) (lf 5682227753418909384712) (lf 62126769446959) (lf 62126769446959)) (lf 136904298930377) (lf 3473717)) (node (node (lf 48929945346069) (lf 8043645206227906461748) (lf 48929945346069) (lf 48929945346069)) (node (lf 34638576050203) (lf 90169885884436) (lf 34638576050203) (lf 34638576050203)) (lf 195719848542244) (lf 3375473)) (node (node (lf 35736342749209) (lf 123153758814266) (lf 35736342749209) (lf 35736342749209)) (node (lf 1459205866317692932) (lf 118760409858116) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 974947) (lf 12886040640))) (node (node (node (lf 9740205143287027277830) (lf 810742494416699420) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 96218878664867) (lf 1080989263351119972) (lf 96218878664867) (lf 96218878664867)) (lf 12396716473473078771728) (lf 3326221)) (node (node (lf 1812127763) (lf 1026943867054456860) (lf 1812127763) (lf 1812127763)) (node (lf 16174817457) (lf 96766150443016) (lf 16174817457) (lf 16174817457)) (lf 120410617757850) (lf 3473729)) (node (node (lf 88520954912905) (lf 12214288438) (lf 88520954912905) (lf 88520954912905)) (node (lf 69823350956087) (lf 118757322850326) (lf 69823350956087) (lf 69823350956087)) (lf 131407143526599) (lf 3219847)) (node (node (lf 123708011454617) (lf 1026926276613275712) (lf 123708011454617) (lf 123708011454617)) (node (lf 127007083520195) (lf 7969885260326791331908) (lf 127007083520195) (lf 127007083520195)) (lf 2040053) (lf 15301640199))))) (node (node (node (node (node (lf 286725) (lf 16107044875) (lf 286725) (lf 286725)) (node (lf 1008911880453079184) (lf 123158724870216) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 7896134315035445444742) (lf 8121147495)) (node (node (lf 13490069641) (lf 1008900880973791260) (lf 13490069641) (lf 13490069641)) (node (lf 1417261) (lf 1103473177297993736) (lf 1417261) (lf 1417261)) (lf 12470404365078690807826) (lf 3293455)) (node (node (lf 14161191059) (lf 1080989262411497500) (lf 14161191059) (lf 14161191059)) (node (lf 3691421747) (lf 9127460872) (lf 3691421747) (lf 3691421747)) (lf 53332690034775) (lf 3342661)) (node (node (lf 972865490711134356) (lf 1116992771199549494) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 96111964126363120197550110) (lf 7305631313796454940698) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1892581) (lf 3441023))) (node (node (node (lf 1204363) (lf 864774695634042904) (lf 1204363) (lf 1204363)) (node (lf 29140078338053) (lf 131955757547606) (lf 29140078338053) (lf 29140078338053)) (lf 119310502125765) (lf 2039929)) (node (node (lf 9731940485) (lf 98964502642716) (lf 9731940485) (lf 9731940485)) (node (lf 792728653582860428) (lf 16442933274) (lf 792728653582860428) (lf 792728653582860428)) (lf 135804250415303) (lf 3178785)) (node (node (lf 98966248267922) (lf 8855301941074556616748) (lf 98966248267922) (lf 98966248267922)) (node (lf 103915996995733) (lf 7010456379322219577356) (lf 103915996995733) (lf 103915996995733)) (lf 6510288929) (lf 3342673)) (node (node (lf 18143888236565) (lf 12214845494) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691323553) (lf 118758262374436) (lf 106115691323553) (lf 106115691323553)) (lf 15973564586) (lf 94567328481308))) (node (node (node (lf 4630683653) (lf 83571339903000) (lf 4630683653) (lf 4630683653)) (node (lf 125906229436549) (lf 15301853284) (lf 125906229436549) (lf 125906229436549)) (lf 1794251) (lf 17249018081)) (node (node (lf 1695879) (lf 131948912001052) (lf 1695879) (lf 1695879)) (node (lf 12819243183) (lf 2007134) (lf 12819243183) (lf 12819243183)) (lf 66526963769417) (lf 3391789)) (node (node (lf 100615985488019) (lf 8264961099116549947444) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015642841239) (lf 7969849200743446724620) (lf 105015642841239) (lf 105015642841239)) (lf 1876195) (lf 3375461)) (node (node (lf 4228112407) (lf 109959619084346) (lf 4228112407) (lf 4228112407)) (node (lf 13356277955) (lf 972870984309342250) (lf 13356277955) (lf 13356277955)) (lf 16040911055) (lf 1116991672695062580))) (node (node (node (lf 581639) (lf 10201579544) (lf 581639) (lf 581639)) (node (lf 1368229) (lf 1117010363788755030) (lf 1368229) (lf 1368229)) (lf 6375989323) (lf 3178761)) (node (node (lf 9731940489) (lf 14630469660) (lf 9731940489) (lf 9731940489)) (node (lf 11216124826914795126800) (lf 5682263782215928414216) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1117015867454570648) (lf 3359035)) (node (node (lf 48930482233365) (lf 123157382692916) (lf 48930482233365) (lf 48930482233365)) (node (lf 12953559221) (lf 107762072190996) (lf 12953559221) (lf 12953559221)) (lf 1892455) (lf 3359091)) (node (node (lf 35736342700049) (lf 900825487046672448) (lf 35736342700049) (lf 35736342700049)) (node (lf 1026930679425286276) (lf 14496235600) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 2023669) (lf 1008916274136809479)))) (node (node (node (node (lf 286731) (lf 1106046) (lf 286731) (lf 286731)) (node (lf 2885984291) (lf 136352864600136) (lf 2885984291) (lf 2885984291)) (lf 8486466157489704943750) (lf 8523800663)) (node (node (lf 221195) (lf 819754091852234780) (lf 221195) (lf 221195)) (node (lf 26941055082509) (lf 1103490769484300296) (lf 26941055082509) (lf 26941055082509)) (lf 14698569923) (lf 3162391)) (node (node (lf 12013756563) (lf 810742494819418156) (lf 12013756563) (lf 12013756563)) (node (lf 3691405347) (lf 7231979435594699227144) (lf 3691405347) (lf 3691405347)) (lf 69825364451415) (lf 3260743)) (node (node (lf 1269787) (lf 8412580088802280210486) (lf 1269787) (lf 1269787)) (node (lf 864796144030826654) (lf 972862188216320026) (lf 864796144030826654) (lf 864796144030826654)) (lf 1974501) (lf 100064618266635))) (node (node (node (lf 1597587) (lf 83571339657240) (lf 1597587) (lf 1597587)) (node (lf 10773348927598900822020) (lf 125358956118106) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 119310502125705) (lf 25233924184)) (node (node (lf 647215) (lf 981884780365135900) (lf 647215) (lf 647215)) (node (lf 1433647) (lf 16443031590) (lf 1433647) (lf 1433647)) (lf 972895731106496662) (lf 3195173)) (node (node (lf 1237015) (lf 119858310889516) (lf 1237015) (lf 1237015)) (node (lf 1098981675319574676) (lf 7010483400919983849484) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 17181712600) (lf 3490135)) (node (node (lf 1946378261) (lf 8855446061760190873654) (lf 1946378261) (lf 1946378261)) (node (lf 869299194305052832) (lf 104464745218086) (lf 869299194305052832) (lf 869299194305052832)) (lf 69826572574823) (lf 100059182235655))) (node (node (node (lf 13221568645) (lf 8412580072309605793816) (lf 13221568645) (lf 13221568645)) (node (lf 10846928735012479320070) (lf 136355548954736) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 13624713357) (lf 17248821441)) (node (node (lf 7600842271574581133446) (lf 12885426204) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040452267) (lf 134703328395332) (lf 16040452267) (lf 16040452267)) (lf 12691792317210438467608) (lf 3211569)) (node (node (lf 7895918115861830975622) (lf 12080070708) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135801968320663) (lf 7010456383720266088468) (lf 135801968320663) (lf 135801968320663)) (lf 15504007363) (lf 3539301)) (node (node (lf 10805829783) (lf 15301640250) (lf 10805829783) (lf 10805829783)) (node (lf 13624729795) (lf 118759067680816) (lf 13624729795) (lf 13624729795)) (lf 62129856716849) (lf 1008906378532012043))) (node (node (node (lf 1630343) (lf 8412724187497681911832) (lf 1630343) (lf 1630343)) (node (lf 11879620745) (lf 9150593986731289870426) (lf 11879620745) (lf 11879620745)) (lf 7449862223) (lf 3293449)) (node (node (lf 11879456905) (lf 16107044892) (lf 11879456905) (lf 11879456905)) (node (lf 16174686383) (lf 5903651732698609958920) (lf 16174686383) (lf 16174686383)) (lf 1794139) (lf 3162431)) (node (node (lf 10330573015638421454856) (lf 136351522422836) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1564735) (lf 9932881940) (lf 1564735) (lf 1564735)) (lf 13208400242012121219110) (lf 3408249)) (node (node (lf 87046201075363972919820304) (lf 125357211287616) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 98530627489893313900199942) (lf 7305793463174249873470) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 2023651) (lf 109960223506504)))) (node (node (node (node (lf 1106053) (lf 1117010364392734806) (lf 1106053) (lf 1106053)) (node (lf 15235063971) (lf 963880279876485192) (lf 15235063971) (lf 15235063971)) (lf 40136939708425) (lf 7986667575)) (node (node (lf 1269899) (lf 12080021532) (lf 1269899) (lf 1269899)) (node (lf 103915728511147) (lf 16442818572) (lf 103915728511147) (lf 103915728511147)) (lf 52232775721031) (lf 3326231)) (node (node (lf 29139004465171) (lf 100067101294636) (lf 29139004465171) (lf 29139004465171)) (node (lf 12282388643) (lf 7969876220142187741192) (lf 12282388643) (lf 12282388643)) (lf 105784551419033653416149022) (lf 3195211)) (node (node (lf 50031738740763) (lf 900819989488533558) (lf 50031738740763) (lf 50031738740763)) (node (lf 864796144030826654) (lf 10738073632) (lf 864796144030826654) (lf 864796144030826654)) (lf 1974473) (lf 10201653272))) (node (node (node (lf 872488965) (lf 819738698957897752) (lf 872488965) (lf 872488965)) (node (lf 125906229436579) (lf 14630764634) (lf 125906229436579) (lf 125906229436579)) (lf 13490495625) (lf 2105533)) (node (node (lf 1302673) (lf 1116992771199516700) (lf 1302673) (lf 1302673)) (node (lf 7449485359) (lf 134701986218032) (lf 7449485359) (lf 7449485359)) (lf 1108003719927611542) (lf 3211559)) (node (node (lf 84023517438318590189256710) (lf 131952938975276) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1499191) (lf 91268860657676) (lf 1499191) (lf 1499191)) (lf 140752589619360) (lf 3277145)) (node (node (lf 1946329101) (lf 1116992771602710582) (lf 1946329101) (lf 1946329101)) (node (lf 1153027620096835744) (lf 11140726822) (lf 1153027620096835744) (lf 1153027620096835744)) (lf 69826572574767) (lf 229387))) (node (node (node (lf 11074183301) (lf 7896107267041817853976) (lf 11074183301) (lf 11074183301)) (node (lf 11745419427) (lf 8855419057754612645974) (lf 11745419427) (lf 11745419427)) (lf 13557596300) (lf 3293443)) (node (node (lf 3288473613) (lf 1080969471201902620) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 134704670687320) (lf 1450033) (lf 1450033)) (lf 123709622509721) (lf 3375413)) (node (node (lf 1253401) (lf 1080962874132086836) (lf 1253401) (lf 1253401)) (node (lf 1107986125593821334) (lf 7010483405318030360596) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1876069) (lf 3539303)) (node (node (lf 12819095703) (lf 1032250) (lf 12819095703) (lf 12819095703)) (node (lf 8338874188302428700867) (lf 118760007204926) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16175194289) (lf 12885426183))) (node (node (node (lf 79791760533807327459983364) (lf 9150620972045170425880) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 96768164659336) (lf 1026943868799320160) (lf 96768164659336) (lf 96768164659336)) (lf 62128917192777) (lf 3244301)) (node (node (lf 1543675923) (lf 1008923970718318620) (lf 1543675923) (lf 1543675923)) (node (lf 16174686381) (lf 90169080578056) (lf 16174686381) (lf 16174686381)) (lf 14698561738) (lf 3375425)) (node (node (lf 88520954929289) (lf 9150593965840568942644) (lf 88520954929289) (lf 88520954929289)) (node (lf 69823350956091) (lf 104463671476246) (lf 69823350956091) (lf 69823350956091)) (lf 16040911015) (lf 3506553)) (node (node (lf 123708011454623) (lf 12885934144) (lf 123708011454623) (lf 123708011454623)) (node (lf 98531217821735768159698950) (lf 7969885257028256448574) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1859763) (lf 14630838362)))) (node (node (node (node (lf 1597573) (lf 1117015860944044039) (lf 1597573) (lf 1597573)) (node (lf 8338730055520019054755) (lf 119861129461846) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 48933703852101) (lf 16577781975)) (node (node (lf 80999653353768227677749252) (lf 1026919677798285340) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390243469) (lf 1103489670912180246) (lf 97318390243469) (lf 97318390243469)) (lf 103367511432038939215151174) (lf 3195163)) (node (node (lf 99516071190675) (lf 11543199788) (lf 99516071190675) (lf 99516071190675)) (node (lf 169328347856932) (lf 972852292611670024) (lf 169328347856932) (lf 169328347856932)) (lf 6510338129) (lf 3211601)) (node (node (lf 86871821664394) (lf 125356540198966) (lf 86871821664394) (lf 86871821664394)) (node (lf 175926223028272) (lf 7010555471708161441828) (lf 175926223028272) (lf 175926223028272)) (lf 16040878251) (lf 1080947482513244184))) (node (node (node (lf 1409392645) (lf 819738703521300504) (lf 1409392645) (lf 1409392645)) (node (lf 15369412773) (lf 136354475212896) (lf 15369412773) (lf 15369412773)) (lf 1486230763019452426) (lf 1720444884563640414)) (node (node (lf 1433739) (lf 475164) (lf 1433739) (lf 1433739)) (node (lf 4228243495) (lf 16443293766) (lf 4228243495) (lf 4228243495)) (lf 53332287348761) (lf 3326247)) (node (node (lf 118207768879251) (lf 819754092120686644) (lf 118207768879251) (lf 118207768879251)) (node (lf 11437260579116744491030) (lf 104463000387596) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 6778806307) (lf 3277151)) (node (node (lf 6375612447) (lf 1026926274868150330) (lf 6375612447) (lf 6375612447)) (node (lf 5570601027) (lf 972868785286086694) (lf 5570601027) (lf 5570601027)) (lf 110621361578709332299202606) (lf 123154631229468))) (node (node (node (lf 1105927) (lf 125354526933016) (lf 1105927) (lf 1105927)) (node (lf 15503581351) (lf 9150593984532266614870) (lf 15503581351) (lf 15503581351)) (lf 5436465223) (lf 3482023)) (node (node (lf 5435957257) (lf 1008916274136809500) (lf 5435957257) (lf 5435957257)) (node (lf 62126769446957) (lf 5903588682303826657288) (lf 62126769446957) (lf 62126769446957)) (lf 123709622395033) (lf 3522869)) (node (node (lf 18143619768329) (lf 864790092957876276) (lf 18143619768329) (lf 18143619768329)) (node (lf 1414164371814629418) (lf 91269397528596) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 195719848296484) (lf 3408241)) (node (node (lf 53330676293663) (lf 125352782102586) (lf 53330676293663) (lf 53330676293663)) (node (lf 13490495683) (lf 13288210502) (lf 13490495683) (lf 13490495683)) (lf 974899) (lf 963875882433953856))) (node (node (node (lf 9731907717) (lf 819749693805658140) (lf 9731907717) (lf 9731907717)) (node (lf 11745468587) (lf 1117019159881777254) (lf 11745468587) (lf 11745468587)) (lf 101553901350691461298454544) (lf 3162383)) (node (node (lf 5570224147) (lf 1035951066443415580) (lf 5570224147) (lf 5570224147)) (node (lf 16174686353) (lf 104462731952136) (lf 16174686353) (lf 16174686353)) (lf 794715) (lf 3522881)) (node (node (lf 119307817394325) (lf 981884780365168694) (lf 119307817394325) (lf 119307817394325)) (node (lf 69823350956079) (lf 7305766419586253045782) (lf 69823350956079) (lf 69823350956079)) (lf 127008828350631) (lf 3416479)) (node (node (lf 123708011454609) (lf 1035933475868033088) (lf 123708011454609) (lf 123708011454609)) (node (lf 127008023060679) (lf 972885277557784644) (lf 127008023060679) (lf 127008023060679)) (lf 2007269) (lf 15301927012))))) (node (node (node (node (node (lf 548869) (lf 16644104312) (lf 548869) (lf 548869)) (node (lf 1008911880453030032) (lf 125357748158536) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 8486430125394151096454) (lf 8121147479)) (node (node (lf 13490135177) (lf 1035922479140667420) (lf 13490135177) (lf 13490135177)) (node (lf 26941055131685) (lf 1103478674856214536) (lf 26941055131685) (lf 26941055131685)) (lf 14698602707) (lf 3326223)) (node (node (lf 10403111059) (lf 125352782102556) (lf 10403111059) (lf 10403111059)) (node (lf 3959857203) (lf 118756383326216) (lf 3959857203) (lf 3959857203)) (lf 69825498701915) (lf 3162439)) (node (node (lf 972861642219094152) (lf 7379562420672666271798) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 96114251527134608588390430) (lf 91269800181786) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 1974503) (lf 3473791))) (node (node (node (lf 1335435) (lf 900803493189877784) (lf 1335435) (lf 1335435)) (node (lf 55528894341157) (lf 136353804124246) (lf 55528894341157) (lf 55528894341157)) (lf 13490512069) (lf 206716307161176)) (node (node (lf 11611021453) (lf 100059450884124) (lf 11611021453) (lf 11611021453)) (node (lf 846773498580123788) (lf 16442982432) (lf 846773498580123788) (lf 846773498580123788)) (lf 119311441649815) (lf 3211553)) (node (node (lf 810731505810817156) (lf 864785694911365164) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 99517816152213) (lf 7231817308207136849932) (lf 99517816152213) (lf 99517816152213)) (lf 6510223393) (lf 3162451)) (node (node (lf 18143888236557) (lf 963870384271835190) (lf 18143888236557) (lf 18143888236557)) (node (lf 141300197744817) (lf 7969849213937586257956) (lf 141300197744817) (lf 141300197744817)) (lf 15168258218) (lf 98959536390151))) (node (node (node (lf 9463472261) (lf 7379562404179991855128) (lf 9463472261) (lf 9463472261)) (node (lf 8412526040113556504708) (lf 131956831289446) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 13893198019) (lf 17249018049)) (node (node (lf 1433759) (lf 136347495383068) (lf 1433759) (lf 1433759)) (node (lf 16040468655) (lf 16443621486) (lf 16040468655) (lf 16040468655)) (lf 53332287234073) (lf 3440941)) (node (node (lf 118209782145171) (lf 8855256909476329340980) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642742935) (lf 972854491634925580) (lf 105015642742935) (lf 105015642742935)) (lf 15369789635) (lf 3391845)) (node (node (lf 6375596055) (lf 14362001466) (lf 6375596055) (lf 6375596055)) (node (lf 13624713411) (lf 104465416306736) (lf 13624713411) (lf 13624713411)) (lf 16040911023) (lf 900819990092513334))) (node (node (node (lf 1122439) (lf 8043744270026546003992) (lf 1122439) (lf 1122439)) (node (lf 11879637129) (lf 8412724223781565628506) (lf 11879637129) (lf 11879637129)) (lf 7449731147) (lf 3211529)) (node (node (lf 10805715085) (lf 15033171996) (lf 10805715085) (lf 10805715085)) (node (lf 11216124835161333678096) (lf 5903624711100845686792) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 1117012018962432152) (lf 3391803)) (node (node (lf 48929945329673) (lf 125356405981236) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953559213) (lf 108861583835156) (lf 12953559213) (lf 12953559213)) (lf 56631493189671) (lf 3391859)) (node (node (lf 53330676293657) (lf 117660629778496) (lf 53330676293657) (lf 53330676293657)) (node (lf 1630279) (lf 770128) (lf 1630279) (lf 1630279)) (lf 2007267) (lf 1026930675263766600)))) (node (node (node (node (lf 286739) (lf 1032203) (lf 286739) (lf 286739)) (node (lf 2886000675) (lf 13422805064) (lf 2886000675) (lf 2886000675)) (lf 1646665) (lf 8523800631)) (node (node (lf 352267) (lf 98959939239964) (lf 352267) (lf 352267)) (node (lf 1351106279510458404) (lf 1103492968507588616) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 14698569875) (lf 3211543)) (node (node (lf 14161240211) (lf 98967589650476) (lf 14161240211) (lf 14161240211)) (node (lf 12282405043) (lf 7305766411889671651336) (lf 12282405043) (lf 12282405043)) (lf 69825364451407) (lf 3293511)) (node (node (lf 32437673631771) (lf 8486367065097252634678) (lf 32437673631771) (lf 32437673631771)) (node (lf 105565935550638) (lf 91270202834976) (lf 105565935550638) (lf 105565935550638)) (lf 2040037) (lf 83572212072472))) (node (node (node (lf 1597603) (lf 94568200896536) (lf 1597603) (lf 1597603)) (node (lf 11611185315) (lf 126458467762266) (lf 11611185315) (lf 11611185315)) (lf 13490512009) (lf 17249018073)) (node (node (lf 81605370723245044590002182) (lf 1008906378532012060) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 16443064362) (lf 3288719403) (lf 3288719403)) (lf 1108004270019068054) (lf 3227941)) (node (node (lf 47832447000599) (lf 123156845821996) (lf 47832447000599) (lf 47832447000599)) (node (lf 1098977826827436180) (lf 7231844329804901122060) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 15101264032) (lf 3178841)) (node (node (lf 18143888187405) (lf 1008906380545622070) (lf 18143888187405) (lf 18143888187405)) (node (lf 1153027620231151792) (lf 107763280150566) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 62129856897103) (lf 3892543499))) (node (node (node (lf 10000375941) (lf 9150449835259330035736) (lf 10000375941) (lf 10000375941)) (node (lf 10847144907794593103878) (lf 16107159664) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1654980) (lf 1157561459784024256)) (node (node (lf 1187857) (lf 1008911876090232860) (lf 1187857) (lf 1187857)) (node (lf 12819226791) (lf 1103500669115629636) (lf 12819226791) (lf 12819226791)) (lf 12691900407449987383320) (lf 3244337)) (node (node (lf 7896026202252887867526) (lf 981883680853540916) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 855784546461073558) (lf 7231817312605183361044) (lf 855784546461073558) (lf 855784546461073558)) (lf 15504007331) (lf 3359079)) (node (node (lf 12819112095) (lf 15435874362) (lf 12819112095) (lf 12819112095)) (node (lf 14161600707) (lf 7969849220534656024624) (lf 14161600707) (lf 14161600707)) (lf 202317723713616) (lf 1080963975187660854))) (node (node (node (lf 1122313) (lf 1008889887871205400) (lf 1122313) (lf 1122313)) (node (lf 1450149) (lf 1026940570264436826) (lf 1450149) (lf 1450149)) (lf 13893198023) (lf 3326217)) (node (node (lf 11879587985) (lf 16643981340) (lf 11879587985) (lf 11879587985)) (node (lf 132504104607919) (lf 84671522357256) (lf 132504104607919) (lf 132504104607919)) (lf 6376087579) (lf 3244351)) (node (node (lf 88520954929301) (lf 12080627764) (lf 88520954929301) (lf 88520954929301)) (node (lf 35738356244535) (lf 130851816718356) (lf 35738356244535) (lf 35738356244535)) (lf 15504007367) (lf 3424633)) (node (node (lf 87046201075363972919787536) (lf 126456722931776) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 98531217785703672605851654) (lf 882809985938522174) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2023635) (lf 14362402902)))) (node (node (node (node (lf 1138821) (lf 117656804900950) (lf 1138821) (lf 1138821)) (node (lf 11476983971) (lf 8265123239698251857992) (lf 11476983971) (lf 11476983971)) (lf 48933703852103) (lf 16712130791)) (node (node (lf 1400971) (lf 963869282075574300) (lf 1400971) (lf 1400971)) (node (lf 97318390292621) (lf 16442884116) (lf 97318390292621) (lf 97318390292621)) (lf 52232775720983) (lf 3408153)) (node (node (lf 29139004497941) (lf 8264961094718503436332) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282388627) (lf 882780300064096264) (lf 12282388627) (lf 12282388627)) (lf 105785658228184424395685918) (lf 3244363)) (node (node (lf 50031738707987) (lf 117659958689846) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015575691422) (lf 118757993938976) (lf 105015575691422) (lf 105015575691422)) (lf 2040009) (lf 10200743947))) (node (node (node (lf 1409359877) (lf 7084369463003828371480) (lf 1409359877) (lf 1409359877)) (node (lf 12148121765) (lf 125359358771296) (lf 12148121765) (lf 12148121765)) (lf 14564270217) (lf 2007229)) (node (node (lf 1433745) (lf 100064014286876) (lf 1433745) (lf 1433745)) (node (lf 3154468903) (lf 1103500667773452336) (lf 3154468903) (lf 3154468903)) (lf 1777753) (lf 3227943)) (node (node (lf 84023517546408279848181766) (lf 136350985551916) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 30239992635415) (lf 93467883945996) (lf 30239992635415) (lf 30239992635415)) (lf 1859683) (lf 3178845)) (node (node (lf 1302559) (lf 900825483422728250) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 118758396592166) (lf 1597507) (lf 1597507)) (lf 69826438291503) (lf 1138716))) (node (node (node (lf 13221666949) (lf 117657945423896) (lf 13221666949) (lf 13221666949)) (node (lf 12282290339) (lf 9150566962934502342742) (lf 12282290339) (lf 12282290339)) (lf 1605772) (lf 3318163)) (node (node (lf 5435957261) (lf 1116998268757737500) (lf 5435957261) (lf 5435957261)) (node (lf 35737416622125) (lf 1103512765085892696) (lf 35737416622125) (lf 35737416622125)) (lf 119311441666201) (lf 3391797)) (node (node (lf 18143619768341) (lf 98964502691892) (lf 18143619768341) (lf 18143619768341)) (node (lf 1107989974220062870) (lf 7231844334202947633172) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 55531981545509) (lf 3285391)) (node (node (lf 855771900802187414) (lf 1008926169741606970) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1613893) (lf 108864805060676) (lf 1613893) (lf 1613893)) (lf 17248952497) (lf 12886007872))) (node (node (node (lf 9740205138888510980100) (lf 9150666008041444212760) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1400875) (lf 1080987064327864416) (lf 1400875) (lf 1400875)) (lf 12396644407632502259728) (lf 3260685)) (node (node (lf 1812111379) (lf 1026940568519524380) (lf 1812111379) (lf 1812111379)) (node (lf 132504104607917) (lf 7231862342004387381256) (lf 132504104607917) (lf 132504104607917)) (lf 14698561690) (lf 3408193)) (node (node (lf 119307817394327) (lf 1008905281033994292) (lf 119307817394327) (lf 119307817394327)) (node (lf 35738356211759) (lf 108861718052886) (lf 35738356211759) (lf 35738356211759)) (lf 16577781959) (lf 3539321)) (node (node (lf 106113677861009) (lf 8412724209487914467392) (lf 106113677861009) (lf 106113677861009)) (node (lf 113812943986883) (lf 972881979022901310) (lf 113812943986883) (lf 113812943986883)) (lf 1728691) (lf 14630871130)))) (node (node (node (node (lf 1204359) (lf 1117015861950873696) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 123159664394326) (lf 1351717) (lf 1351717)) (lf 44535120437257) (lf 16577781943)) (node (node (lf 9887580933094851559428) (lf 1035926877187244060) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 103915728511117) (lf 1103490770423824406) (lf 103915728511117) (lf 103915728511117)) (lf 103367511432038939215151126) (lf 3244315)) (node (node (lf 99516071190661) (lf 94566456180780) (lf 99516071190661) (lf 99516071190661)) (node (lf 169328347856916) (lf 81373255860236) (lf 169328347856916) (lf 169328347856916)) (lf 6510338081) (lf 3244369)) (node (node (lf 119857371897994) (lf 126456051843126) (lf 119857371897994) (lf 119857371897994)) (node (lf 175926223028256) (lf 104464611000356) (lf 175926223028256) (lf 175926223028256)) (lf 16040681643) (lf 1116976279532273688))) (node (node (node (lf 2483134469) (lf 864774695634288664) (lf 2483134469) (lf 2483134469)) (node (lf 15369281669) (lf 15033417824) (lf 15369281669) (lf 15369281669)) (lf 14698537163) (lf 1720444884563640382)) (node (node (lf 1695883) (lf 119852807700508) (lf 1695883) (lf 1695883)) (node (lf 7449468967) (lf 16443326538) (lf 7449468967) (lf 7449468967)) (lf 66526426882121) (lf 3195179)) (node (node (lf 100615985504407) (lf 7084369478396991160372) (lf 100615985504407) (lf 100615985504407)) (node (lf 11437512784544503578662) (lf 108861046964236) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 6913024067) (lf 3318163)) (node (node (lf 2080595991) (lf 1035933474257109050) (lf 2080595991) (lf 2080595991)) (node (lf 5033746499) (lf 7010555475006696325162) (lf 5033746499) (lf 5033746499)) (lf 16175194343) (lf 136348502523932))) (node (node (node (lf 73735) (lf 126454038577176) (lf 73735) (lf 73735)) (node (lf 15503646887) (lf 1035945570495938646) (lf 15503646887) (lf 15503646887)) (lf 6376005711) (lf 3514795)) (node (node (lf 3288604689) (lf 1035937872303685660) (lf 3288604689) (lf 3288604689)) (node (lf 62125695672337) (lf 6051162634893771505672) (lf 62125695672337) (lf 62125695672337)) (lf 136904298930329) (lf 3359031)) (node (node (lf 48930482233367) (lf 109963242962996) (lf 48930482233367) (lf 48930482233367)) (node (lf 1414164371814629402) (lf 93468420816916) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 15369789637) (lf 3441009)) (node (node (lf 35736342732825) (lf 126452293746746) (lf 35736342732825) (lf 35736342732825)) (node (lf 15369543875) (lf 118760544075846) (lf 15369543875) (lf 15369543875)) (lf 811059) (lf 105561572507659))) (node (node (node (lf 10268778629) (lf 94561892663324) (lf 10268778629) (lf 10268778629)) (node (lf 11611234467) (lf 1103458883646619656) (lf 11611234467) (lf 11611234467)) (lf 1728595) (lf 3211535)) (node (node (lf 10134659219) (lf 1080987063388209180) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607889) (lf 107761266884616) (lf 132504104607889) (lf 132504104607889)) (lf 745501) (lf 3547567)) (node (node (lf 119307280490633) (lf 1008906378532044854) (lf 119307280490633) (lf 119307280490633)) (node (lf 69823216705591) (lf 972859989193064470) (lf 69823216705591) (lf 69823216705591)) (lf 135805189808295) (lf 3359103)) (node (node (lf 864779649745617040) (lf 1116998269160849472) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 118211393151171) (lf 972886377069412422) (lf 118211393151171) (lf 118211393151171)) (lf 2007221) (lf 15436144742))))))
set_option maxRecDepth 524288 in
private def p23459 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c1239ac73f0eb11ac639f86b08e531d5c39e47278eae1cd2355c7570d5519563bd86548ca71dec32943858ef60e12381c77b0e051ab63bd86ac8bc71d942f145038e6e140a32ac7390a05121639384848ca71ca424240138caa004a328c65300250e16328801286b7036402f8c8085730d6c0e082b90709330e0318cf2991b03ec0308c8c989b025c626432f8bfe0cba198c5ff0661098603582608507025c1414c15812e3052203c06d080d052e034814a82a301a40a8415380d2054a044c067011102ae04980aa829f01a40a7414d80d205322b1c5fd0ac50cb62ff832c866717fc199432b8bfe0caa0cec0950339068604a81a0881301b4204440b80da102a202c06d080930b61e68c2c984701346114c0180d63002640ccc300e531d60e6806902de3202377c55100611b2632786388d871d8c36446b7809e048a206c06d08191a8636186a087670af403181c119a231d435b87690ddd0eb61d9863507591c6637987189a1b022c06a828d007e0272685c1cd0199342609d81109a0f0f141f24d0587fa12c2681c28d01aa31ca680c6bb049f018c1274cff82ea162c044468380ce33fa057c683015d33fe26a84d1011133f626e853499f7229c1bd88b899f30bac06642ed85da033266bc41919cd19f60578cd70cf933de38386648d0f017c048868719b9338602f8ce099eb024c04c845299e70adc63a47158ef61c52678c0ef040133be28c8476992702bc649813499db0d1c1cb4ceb8e3611da674c41f08ed339e2e6847899cb00d40504ce38cd21b02670c2e7187e31d266ec45b00be0efc66e4cdf80be337620c83ee99b702bc33e87790cca01da66cc05f02ba04d2662c5231989335e3bc871b08f13356334871e99a719f40574c7798ee093a3b3c77d0ece178a4ecc36f06f62762665c05f199533461ad8384999f19a43674ccd81b201ee02f807a999700e40394c8f80be323a664c52308f90e1e31d83868de31d5c378469f8d221a7a644c013015e32243284cc783aa0d42388c6f30e21326e64d80ae8cff19fc05744ad815e12b423b4cc5815e11f4256c4ad0cf9330e65481e8998319a433a4cbf858a0e4a65ec37507391b9e3be86e68d871d5c3614c838e4a1bcc33d4c5d812603a414e8c828f131d0c37c46598cb21c923b7c4b502ee12aa372cc5d0dc91d0e3b8876e8d0b1a14057472d8e5a1d0c3c44cbb860e0c7a65ccc67063932de183831c996b180c3144cb38a72304a658c30b06fe0d7a657c0e719211dfe3c0877f18d532b6183835f0dca1e043b58628920703944814761816a02ec3b046bf84f202bc64486be99571da435b4ca98d5219a63b48668994f01840578c9302713296045828d0141328e064839699430c7464fcc670c511b3635f86cd05c930de0248c368ce71dec3394c7198e20b9264ecc090e8931ee2f18c7b0e8932660478063041e326413c86b50ef61afa64dc67d0ef219c2481c093008e02aa387c887113e089c48146878e22196605786590d0d1a0634080ae8e171da438546bb8d761cfc3874c99841e093a64bc09d05c619cc366c77b0d99325664980ae8da71b4c05746918ed21a42649c6910ed21a02369c683186a04ca32bc6570da5324604987608d1b1de43464c8f80e631be0578c6f0cc931f63ab86a08d6731f43594c8d837e04ca645c7790d651a763bd869c8e0f1de43834c898ef619fa643c1cf058a0e941c94c858d4a07aa641c0510155320607f814a8d271a4c3ab86b898ff1a3463ec7790cc91a263bd868898f71e043b24c798cae1aea63bc6bb015e195c342419f812a067a0d1c095034531d6107824c8347041c0d14c7385c631c605786cb18df1de433e4761809e02aa32ec65d0ec1198e30186630c7d302e11e8c448dc702540d143918c06302a1c7c391018e0e3a330c6610dc5198e331877e98db050c1aa4c6b8c061902629cc530dc931a6315831f18cf1db436bc77d0dad31962ff8c648cb71dbc32d86f90739198e331876b0c55127630883eb09393196187832c98c7186c34d4c618c0618aa10ac2150061317e307864098bb198c37a839e98b70e7c1a086f50dbf1e0436f46d98db20e7c32d86f898b31dfc3c086d498af0c1418f4c55825e0d0234dc6470c6317ec318465f8cbe1a6a629c7810ed5314632d86e106811cae3c0872a989f1dc436c42ef85fe0bbc0664c4d85960a0a170c2e103ca0e82625c445089d31263bf87810eb5311e307837b067d31162ff83650655310e0b78c4181fe048261fc6b30ef21b2a376c7790dd930f61b38638987702e40648200987301b4203861d080930de03380eb02f6022261ac7570d2530ce036846f1863101c617c56f0aee17e2062c0bf018a00c210ac213042a17e2616c06d08de1012615c0eb039a05d40ff4c29820a1242613c45b08f5309607581cd02ea0802611c0eb00ce06042198088984305f4275473b8ef21cea60fc16f183b03fc0914207816603041024203840e02d41014c1b818e081260cc3a9182f03bc18044b388ee1c1c256c7790e35091625985ef095908d6244848b0bee17a41958245046a00c260ac2170505304e314855b18231db43a3c77d0e8d303e2f48638981b17dc2f7825f06a9302e314863f0ed630263c0877e980f28ec25d8a24980b182431545d385ba174a601c30b06de0d72600c21705920982147c2dd051d) (q (ReplayFast.packedGroup 6 0x1b4034806716ee2c040ae8b92848309046c8cd9106553866034806716f22c140ae8b948e1b19ac386841907da001c03a4c5b85621dea0e0c1bf0382316a70bc5f30bee087270ac1d11c27129c0bc814c9c230ee420983ec9c1f082c706c2bf049d339623b8ce50e3d382e02380e501113826239840699db0b3c6764e0780c2071c3424e0581ce02aa0b7c16f0299380e15b82528d3f06fc07d81a502ae1a7a700cd670c5937fe268852c9acb35941cf4dfd946213fc4764dfb83fa14ca6fcc96711d2045c42e4df78c9214d26fac7b3022e1f026f9c76d0e8e156261ec64d187937c624384f51b2a12d26f7c1cf1b6137b622284549bd70dec1cf4d218132025c6904de9875e379e16a85d09bcb2be45d7841517611cfe39f875e9b27364c3a64de38126025c12082a89bc308dc1994ddf8b1209826eec4d31b39376e0fd83b49bb3302431f4dd78b5618fa682c76d0dae32ea36dc55b0e721b6a153c3670126025c17b82a698a30c1408b831e973b187468245bd8b7a1cd43424b3b86fe0e42145c28b050e2cea5aac76d0dae32da599cb3305122e72592c099012a13e230ac61518a92c8626c8d9c8fef2c8459247b78f6e1fda596c1fb0a611fde05d802502a637543fb4b2196422d540d58b2c970331443c24b25964a2e026bec5ff1af91ede27f87b69bab026404a8dd49b3b18643184b4d86ce367234dc61909b21a6a592cb4d035e2c92590c1a5034e2c826eac48709f531fe63f81329ba7086410d85f89ba3023c15786849a6b0f1469a4dcf812211943894dcd857a07243404dcb823e0cca6e4c1d30339371e305863e9b8b073c0664dc396d2107c5b24dc188e6102a6dfc21105052f265c98bc917a6073c1628dbd874a0e32608c04b01111dfe3bf876a8abb157460886289aaf01a46ab4dbb8ba219743b94db99ace30126abc06d04890d0e22e84191aae0fca19ec33d0bba0d0a6dbc4f3087536d6162838c9b67011408d4db1812e0b2c0664daf81b601ca6d6c10d0dc5324e0308c929b5703ac0c080889b53153430f85f8841b0abc106828704f1369e2e682e69b4b074408381529b2b11bc6ca4c958376325409b4da38c3618c26d0cc4f0df1367e29c855a8e8b1cdc3a24d9d85e20ed26cdc2370655366632386389b2f121c27b412b82020672092c12b00320492321c5fb0c8618e26cac3cd080d364e36e831c9b2317d42b14d8f888a35321b0c37506c136360a18d8b8c4212d26c4c62106a5361e1b2823d06653616326852c9b07192431c4d81810e062a6bfc30506f60d026bec3650c7135ee187832e9af3111427d4d778dd2313c65d4d758c42050c1a94d738a8a16826b8c44509e935be32582fb076935b616583929ad71c0c38e4d698bfa18e22a3c5490a8e00c26b3c789073d35960ec853285230b741484d63860e0d8a6b0c2f1075d357e3a1862a9abb024c07380cc9ab70f1421284049ab319cc3844d5799ee01da6aac68d0ce1354e2a585a09aa30744083819c8d4f1754180409d813a1a9c0f54d4f821a06726a6c48709e9352e0808d49839606726a3c0d700820282087c19d033e043c27a4d458ce60282366c287041a1b326a1c52b0c7135066948c2a9a7f00e403b46ef8aa61bba69ec3a9195e013c14e8d249a77031c0ff46f187a20f3c2fc43ab87560ea431c42b98de20ae269cc0ff02e2048a69bc30f065534d621384069a67117c3894c9181d23242698c035083e34be61980749a5b0a7c0554c858d1a3212695c16f03fd34a617889029a1701a46854d2781a200d40394c77841a09e463b822a9a4b048c09581030655348e2e48d218a96169a68fc52908ed34761dc83ec9a3717040664d1981fe054a353c6730d4d0f261e483e4868b0d2c1a285f89a2f15142d34d158d1619d2689ccd508ed344665481ea9a1f158466b4d03986601ca67fc30706b933ce3898c8499d30b4c2e4469f826a1a7c0cc45bb8e6a16ea672c66900ed338e23983c5080d3386015814c99bf0ee41f74cd981fe052a366c2af0d9a09e266bc3c5084e0f92669c05101ce0a840554cd1805604241968246999315841f24cad8cd201ea1adc1b9034a00dc1ad4c9998fe01ca64bcce300ed0f2e37e839e87930f2c1e485f8991b070c3894c8180e631fc6464c778d5e1b023c0c0d5007e0a343c04c338cce30c6339809e86af05343108350869f0d3c2f883568f03022c64b477d8116340a3bdc06318ed1de63048cac8ee301b4618476981c6335a343c4630d0d1d961588ce08ec70f34619475980d233fa3abc0dd19d11d4e22f8cc88ea306ec66c474f88ba337a3a5c08b19c91d2615b8c9880ef017c03b407380be01ca03cc05f00f101d602f8074849b018c12640a18116028213cc08f04f10666046819887e301941f843ef80ca0fba04ec08b013910f6048843c87db01941f643f580ca0fd21f9c06507e5094e031825284a3018c128413980c204e209ac061026904de030813682670184099443b812210ea04fc08b013d028e04580a28e831dc43a846e18ee21b8234cc7710d311cfe3b887488d8b1df436246518ed21942399c7690e651abe3b486ae8d171da434544858ef21212389c77919a51bfe3bc87128dfb1bfc37e46eb8dfe1baa36ec6ff0db91cf63b187528e731d8c3a545e38f02178a39bc7810e9d1bce37987408e4b1bcc39247058de6) (ReplayFast.packedGroup 6 0x3ac3ac435b82c60d6a3a9c0e10ea52f0622d8bc0961303a45844ba3807a2e8a6eec64b1c6905be0e6816e99db07546764daf820e38526b5c37b18bd1d2e068874a9a8b0da46f14d438c8a377260ac2c91829014602882469a73161c2ca84069a5b02340478d629a571d0c3144d1989ae0912359c6b300e533262fb835487e30ee41f84c9582a234640c54a7d841e380a308c6110c0e183453e4be790b213fc4144be18f42198c3cf4bcb809234e22a7c54f00612f2632585d897830eec21d4b958ae638225c9c1cd01ce34aa120c36904812e162a884430b412dde01b8dae967f16b431f87850dc21d0419f85df0ad92c2614b870980a602aa381c41d008211741dc8b091c221c0c3844b09883a010406b84bd16070f6c6b5847695eb12f42618a3c95df013421a808895c7080461e81fe95c30074202481f8c0a14e46f986288da715a470646af8cea1abc11545d78bd2179425a45d58d6a09321e1c6b5049d081e0d881ea80bb030405981fe8047008c02e80670da601a41038aeb08323882103c02300ba05645ca805d0046044c7128155018202cc0ff839900ce0174011815902aa044c7128a89160a081c369845d00d62be45848b85038e2b8c1d5881f15f5081e2078c9480bb1b4c011806900ce081c57580f5160a104422e8aff15c2071c24d8b3f15f60f0c5bb8067040e103c011806915d603d458286d308ba104457f8ae1038e126c59f8afb0bae1a3c3398aef00d62be454480c30166017464a8af504160e141df8b03089a0eac57180d70142324c14285d506012dde10380670da62c142088e3915fd2cfe033806915d601ac57c82b101c638e46494ae1840e38aa2ebc20700ce1b4c011806915d603d44018b088787010c1378af4840f2cfc06d86d308322f2c59f80d10da61064059801515822d0410385d71a5a18e2103cae100da1b4c20c8b3f01a22d0406c83c31582030c05983ab06020a7c6a182068d631ac41154b3f804600dc03986650d1a1b4c20c802300d22de407a880317cd2bbe0338023022601a40c187949007071c24d81348da7008c034806d16ee33240ac803717ba03745778cc9004601a40368b7702b203d44018bdd01ba2f840e3845f0da60db40ec868d02660cd45e4806d00d62ec4033805d00420b541588713011e022c5e08b3f04ea0a64626478d8b1e1382369c06900da2ddc0358bb100ba0d3c5e982bd06721e343694b8989de06625c2c0c1016600540ff8201187a02aa572c1c702652b7e16e83a0900701b45c98adf19920364011803700da01a45c2880315ca2dda56fc02315be06940368b8895cb06ec5724d11837603645724cc980da019c58048038a46200a5d1c1af17452f5e047820f07092e8e069809e95bf030400f819c903f022c02e82b101aa2b7c6394023903e008c5cac06d00ce2c0457f8b3188222c12572c15d1a2201ca40fcae5083e207a577c66500e52b96572802300da2f5a572c419103f008c0368cc89023145437986948ea3199c1468d448cb3196423d462f8416093219bc5ad0ad5092e2f684b4845b16b41bd8dc6826f2ba45b3841916d1008e0338ae1045a103c035806900ba008c234833716d22c145bc8bb5038e126c64a8e1b174638645ca803901b201cc33287070d1a04dc3a8800b0022092c1fa4337845a008c234840f002a019c570806d00d601a400f841915d22be45758e39192a386c0e3849b15e2038429183370a6618d43178811024e139c723832a902312dc02e815509aa2b9440a8e3f102d0cde0338e1b15e201a4575849b038e38e40358af908d212dc02e88111c462cc40aa84d915de2b9440f80fb066e04d433186950de6145a011cae100da2d9c5ee80231c3705f4711402380ce01b45808e1b00462e4a723c5f70be212d2722cb0108422f5a721c41b08262bfa71fc3370cc52b860368ae11c7e106c720c41917c938fe5ef8e3d88462f7271dc03519012bce3bf8cb495c301b40338b01160e105c5824adf8186019c010828505062bcc56f828715c12e863048c9f18ad2bce144828d15e50f0600f8015025108b61e08e2a8047008c00a840f07ca155406c806d00d6007c20c8bb1192a2e8401c820b1996199c356822d063204a21e1cb9508322e4a1e0c06d17c210645f3433b8b0a0f9219bc569057e1a0438583f500220f0c1e08ca706760cdc31385e30ed534162f985ed096133265ee8bd9882a2f6264ac023002a33225c2c06d17b92cc6060812a900701b44018be096532ca45c281ab16612ca60d781a5165131ae301863c98b711142d04ae586720af464a480388ea2b944014b178416316a576c37518d52b96208841900ce2b9458b4ae7877e10ea572c023002a103c2c683e495bb14e42ac4adb9a0a18b256ccadb15ce2b640d38ae495b72b6c56e81ab15d92b6e0d781a515b5345604f8d15023538e6033808b01222b8c2268b028bab0afc1588b0b0baa2bea71bce33160138d61b382f70769389603480671c4938ce20c841f17ad38c6332870707d9092e665866504961c4a717cd931b3d38b666782e48e071c0c1ed4e2b80ce2c22714cb0702be2baa712c6931c4a2ba403480671c4f055c5754e2580d21a4c0338af09c47007c00a81228d271a4c0ae816316911a4e5a9815916e104e61298693027138860ac8b789c3f0e7470ec6fd0f1537d66fa87949c37))) (q (ReplayFast.packedGroup 6 0x369a79dc1571e7535be1b28d6e994b0354652416f81fe05ba6c9c61b1b2507060dc81c08d4f0b1c3534f3b83762f4279cc41f007601d26cdc3691b353cde1b486389acf359c3144f35860e3cce08b8c689b4336845de4f31810e050c26b81869e5f2dac583815916f53cb62d18c150b011156049809908a93cae04a809909f5219e4338e869e5336542274f27828e12ba792c14706a93c1e7808f069e4704ec1aa4f218bde17c408845498a9208cc12b831504393ba62fa85ed06a529b612b821c906b0dd441a4a5d83961b8a52bc057024d27fe52e8a5714d926d64da89fe9d77188475d46118c223ba278fc30f1b51389e2e185a28d271a4c5788e2715d1391e2df85a2977f1874723428b85162efa78ecbc3179a0a245a14f1581323c5278dc37b06ea244278cc37506bd0b0e16182c70b452f1e161828283a307440a64b9f978e2cf41468b9e9bc701046f14f1783a2041c0a54f15878e00c26bfc0cb05052f4607a8134978b0d541a881d5029927863078d7e936b27841b789b4977b0dd41cf4765963a2f145e8876517790d5e1ab834e9323187c78085f8930b26144c8497986ea25e2789c03700e93c461e28f029e1f0d54786c10b0bf13c2e05b80b507253c265e68ba5050e2f0a783c6211c8d3c162d385c305053c0e188831300613c0618a8f009dd701ac0618eea9e030c5c01849c190a61324502499193820dfc4c84e4d86aa3c041a84a578a12295a434ce4d10d1131e43184c714793c0616581d507253b8e77189f29dff188424583170bf11276240850d09393abe7578a509dfb275465b896e9df713ac6c684e094572f545e6839b172d21161b7884490d72bf45b18163172121a650f850d1455219e433886b0a1a21a277cc9b906fe26224c2c37b06ea261277bc9a513aa300c4fa4ef5820604142fc4ef3862e0d42778c1cf07253bbe5aa8cb49ddb0dd47104eeb80d203041c9834e9dd3181452f4e2b9c5631aa773c26f06553b9626188609dc7279c26188489dc30dec1c84edf8996215a76ec92b098620ba513ca2710c613045064edb8b9a196276cc30104e93b5e1e284089dab3b2c1954ed386f60e72768c4d10a693b3e641847a9c3f0b7470f4e1d9c3a18fa766c7150e39364e32284df0c611cb61138d928bbb17742ad454f8c3a17e42a6c54d0a9d127e396849e8eff180c3bf4ecb846208ec0184c139826087c6224ec988061602636c62118d93b1e2448da89d8b320c23b4ec38dfe19c2760c0e30b9a0ad46384dd99bb21d6a394c0af0e52145252ac5070a12295275fc4fd1259377e6ef827490cf141c28488669d7b3af41ce4da19b420c7a34bc6d70d2d12f6378840c897312e450084bd10a5131e2638a0c9d7b197437d4ebb891217e275cc3d7089d12e625c84c710ad3ade16e85d09d6b1dcc39e856c9d670b7432d4eb18c1e18fa757ca3f098a283a755ca3f0992219259fc60f167d3aa61828609067d39267558e491d512156755885510c63ab657a8a269d57287c51e84bf14093aa651384b914193a9e30186090c0a26ca42ac4c90976131442a4ea58c0631a2738c61f1ce1387e70f863e9d4714346354dbb9b7632d2750c5ad0b9d3a7e23984049d3b0fac19b4e9b844e180c6c9ce7d196917762ee8d9294a7141c5294e998a02229274bc11703be1b6252ec50d0a0e29724b8ce97113613fc4b84e9789fa140444c4a599206115a4bac50d14b1228e4ba850111453a5606f8b168a370dec6dc85250a360e7c70e8c5e9b730dec6028db90ed6147c6048c5e9d2713fc4b1465b8cb618a2743ce8714693a464f484ff11993a3e51984ff11dd3a362d582d50bb13a2e51684ff11d13a2674484ff09fa239a744ca2b0a022392743c4fd147d3a163a0856a8e871d0c73747378e6e1daa36dc2270a721b6c7364e838a7218146094e81860a184c2f14e7f8a0228f273ec76d0dae0c742ef8c129cf714044b24e798a0228fa73bc25b069d39d630f8354997332e460242fd85f62f22176c2fd05d939ce30e83fd095539c612f83509cdf18143144e6d860a0c72735c0230f8d39a616a82a28db30dec36c4e6788e21762732cbf717ea10445f843cb87961e2a4ecc9d9133132e61828cb88fbf0e6c31d87de8c2f185c2c0486d99760c7c182898083c7078c0ef886c9c6b0d9c71a484d909a2342731c0c90729294e2848a529abf1ba43018d5e9cc30d9c6cc47ed80461fb26dcc37b1b71397e0c98d629cbb074c1c94e5b805a00740934e59891200c272bc60f06f618fa72ac6491c95394e1ba8cb518a633fa633ccbb18ce32d2728c63d1c5738ac3c24e4f8b5a198a0d1c1d103451b6636c8c569c2b0bc470a463d8c1616b431e4b6f96de17345b44e4d8a0e142450e4e4b85ea1762724c4bb098a2802723c48b0bf138fe071867c9c7319242994c95992a06226ccc5fb1b311dfe3bf862a9c6b0bc4155424387c6090c2b14e2b8e8632d2710c5ad1b8d386e0e580cc9c330bdc5e44e1584720aaa426c1e110991f8601187e09c2312ec42b4e0d83960812701c2f3055537ce2d68b3a99cb180c304894899a30374672409d81a60272599c0ff19a10cde30583368e1b0374386428b85162cca6d3c0e31b4d37360318dcc868703741a1476988c21da2343c0dd0d0d1d9606d8764994b00fc6524bd780c62f5a6f1c0d7013d34c606b8d308eb3) (q (ReplayFast.packedGroup 6 0x1db43938767099a13f407c83bd0ca50fc6158824e868712ac724403395123dbc7bd803302aa0fc41a146b388ba11da1a1c5fd0bf62aec2cc85650d662af41a18ac08d6715947b585730af2014c02c8ac7155a2a545558e0f01a21aca1f8c113096e062c0ec8a891ede3dec01981550bfa17ec2ff8421140228344af89e3140e01e471686650b32264c2ee8707191615947b8822307e20ddc55e824f0af22ab2019c5fd0bf600cc0028037007a01140218a8b14fe2a0c2cc8cd7089a09941378565151a2a3c5428a871522118c15884171a020fca7c1c7070e0112ce22e84b31ebd3e0673e892e9eff14e47404f7d84c209d27bdc087081e05545448ac5006e01e4560866b0a421c9c2664f79884e2aea79cc0dd1e713d267a487ee9edf3dbc7bbc4b71eeb18cc2964f7383e614c27b7c5951edd3dc63048d669edf161c7b78d950bd213d47444f6f896e17ec72485e50bd212aa7b6c04d1a0d3dae2fe8d069ed328e4264885e9ecf17ec2ff8f5d92da218c08b88ee9e9317942f4806900da12c278fc1f90a69301e0228f5c94c317ec6038a609e0f152c2d14e6986de300c1ce82771cd13a1677a80309cfb089c2ee4e4781d60802492cf070061248e49389231c4224920f6c52303d91e061cd82b30f01127e306849f0c810d761bf830b06b938b60a181869c53152c7234ce788c2339a6f4c6b50ce632925c1c101020a13da5a8c5bf1aa527f664e8878937f0af4128498f93fa26fc1bf898e965f034403b4b27964e06ac0d28b2e964f2c9c0d78b8296472d445914dd38c9a14c25a8cb59034e2d42357c03f051a1abc65246d18d561b4268fce2902d205745bd40fb81f604d2635cef50241304e6e9828297af074c0874b89806a344259bc289055e0b8a598c03500e92406085815291ff0c2c1af43c3856e0f0a467cbb106722f4a382c7050cf5074608381d0824f012409348af82a2053c05a80190111103623783cd0819226e20b8d1e87872f5c1e146519c1609d2241c6910ca2120c5e847bb81fe053a2eec7bb0bb617723ddce7d0c511ee606d8e2d00ed1d767818031023a0cb23adc5f70be212ba3accedd126d1d362ff8f1e8e7f173c39f85588e5b16b46cf8c9d0e8e0db43ae8de88d3b0e2c1d6453d8e7a1e1a1c1c3651a6d0b66467874d0eda1dcc3b587470cba302416c85890c8e23f42c788fb0706164c47f85ad1c42367c2e8836d05aa0ebc1b38b3687071d343b6858f11f6162447e87471e910b6646082d911f624041c183910b1a14f447f438385b223ec2c688ff070614f62d6858511f90e0e46782d911f61d343b686d706fe22bc29e889b196e163447f83071202319c1c083830ed630243b9865d0f761ee4635869d0b9e31cc6dd469d8dce173c6dd845f05be0a1c33f83630d3a03dc5c4453d86ca0cfe11e8d3685b3233c48086030e9a1dac60487730cba1db43a387bb0f721d6c47f833f110a1cb444d83650eb2173c635863f0ba2117c0e4836d05aa0b6416f83ad0cfe19cc4608b3b115e34dc632821f195e156c6cf855d0a7a23f43bd8de304be2cd247ac48d11bb112c27a47599202180c3ad88ff110a1cb444d87590e9a1db437385ab0b5a23f42a585a3118209dc60a835d06da0dfc457830f0f7b187c1a847598bbe0c0c609433f919e1d6c47f89010c061d343b586df18121db437386d70f7a1fe4142836705e2237471a82a304ee09fc46087590722388467f85ab11fa226c2a58d531b3634dc19983030be20c4c457804f067e00c412483cd0b011d6646787bb0f720db41bf8381070622bc1d688f50b5a23f412f8275069e011c3ac48f58ed630243b9865d0b9e31ac63985d091bb087c11b8f6a8eb724043ad888505f60d9c32583af06da0e442d58e188eb7240432586030e5a35f444d474d9ece23fc65a89010b12163c2cb88fd11f6237429c85ad0e9a0b5413985d10eba1d7c3a387410ab20cdc20a8b308e9b3d9c47f8cb51202162447e85ad0b1e23ec29c864711ea22147b4875b0ba22cdc742855b06ca1d34460889b0dba32da59bc885044e0a34143889b06ca311419983af076a0c446578c4d166d1d6e3ae875b0e8e30246cf8e21044e0db444d8365075d3da67b488ff1ecf164c7b34f699ed223f410f85ad196a2404323858f11f6367c64e874d0e8e0db436e875d0ba20b541d783651ed7230465b889a9ed316247b348f586ce0bc47b488fb11ea087c7b38e858b12191c47e83af06da32742c988fe993b388464e8d9e91eb3da447d82f106ce0aac65a89010b12191c47e83af076a182c29c836d01ce073c100869b11ea164c2cb88ff11ba38842d683eb1d0a1e127b4c58f1ecf32d44804225844a32da639c0e308be31ca62fc0591e292e063078b8118bd339e0718ce699b7017c66d4f65838e125c5e84f6381d614d27b0c097059203327afc463077e0fb210dc283043616827aec3b908260f6a7adc5450b453d467a886f69eb32edc19c8bd49eaf036c03b437186e20e7271dc0d11c753d561838ea49ea70dbc65447c780da01a43e587c71a321e4a3eec7dd06f61f2a7a8c6e719513d3e3fc8f4d8a021eca654c30706bd07a606c81e9195201d27a5c18d19613d2610f8d9e9e8f01ac03485f50bda0d527a2c3070bc53d0e01c8cd09e8300e479fc45d19a13cf6185836f067d38561b38e148e1b11743864da7856a) (ReplayFast.packedGroup 6 0x1bbc2d34fc9822e23327e3c64706ca0ec2650c60519413c460368f1095ef00d401f804115ed3f1637884049f87006c01581229a7702dc69d4fc180ae0f227dfc8eb10be045c4b44def81d637ba1c6c1d5059e0e324f2c36f06fe27926dbc4651b6d38c67ca845d1c613ef605880bb04093eee12b8c6c9cb3041472c400d801a0d3a52ec10114b91a5e08b816b0d2e315a154c5a7089a0aa253cc9ff14f13ee60178283059a2e127dbc5531cfd31667368c591cad346e2e18d1a9f6b0d941994fb386ca0e0c02a8c649f630c3c08f832e9aeb0c3c6ba4e0183be38027d7c30f18d93eb63018a349d7b3af42e84fab86d208dc69b4fa991da045c4b54ead91ca045c4b14b79885615e46ca4af595ea3ab42648a1e94e32de45b481591609298e2828a6294d729ac52a8a709e5f072c7234e119c22218a575cf2f1f522d240b38aea9f5305840ad8ae89c23384442d4fa78bde17dc1a942f785ee0eba58cc9c1083e2c6268fc54b0a8a166239fc5390e7d2dc668f8b709e670c147994f378bfe3cda7d2c5ab1eb51a8635081989bcf3c1c15185ab1bcd39fe22285a69b8b39fc477483f8bea17b41a8483d88be0724389483585a6371238cc155024a1a4a351c1010dc519de41a883d06f60dfc41f400788be035c27981990d4631f438c86770876001c04f4d3381c234ca7d1c36518c93e862e484710b4d145e29185169f3f15941f94f9d878a10127cdc71f08ed27ee01d841f13f53e662b98dc09f2f05dc0a64f95883227ea66fc45d0822337a7c9c5450ac527761e289dc8aff15d42e44339986a19ac03c424d867209322bec57d0afe17e27c8c66f0e4a1d5a58dc1bd16353c6e01d8cd09e1b118416086809137117444d4e3f81b205a403a4cc5803a0222133c4111a39094e24d83f28273037466d400f88b60eec21e400d84ce0eb2005c1c500c20ce40058681194e32ac00782528017002c0068138987f173471f4bfd82123c3258dc45f19890b962e682e4962b00646d549fb81ba01da128cc3f04a1277e07184610b9a11ea4eec427172927064e08b1508322ff24e0c411082a2c6a263c4c71382132c262885a937b0cac63289b380aa048a4d8c4c9146d263e4f68375139926364c789df06de26ca4c1c9b113f60dbc4ee4981930226341bf89bc93030dec1ba8980923f263c1bd83751305214625284a10bf12116422891312360dfc49348459e3624641b7891e907b20d44228850906b20d441e4b71972e2bc40b08b709f1f365c74449b5930a26d27c6cc05136126ee4c5837f13753e2e0a081869f13052431084ae921f20bc4408117121d1b3607186cc9f0f07340a64efb8c6617ec2f485331df51fc63f88ad29f0b015c0944f7b83a604427b5c0531ed53de61e383e49eef00441f64f6f83e614ba41ac835106d185e2a586169ecf0dd446a497f86ea0dec4bf4f518826214a4bcc37b12f13d264d289d506de27d2620c05718813cc60128017024538be04980970c6a0aa2716cd230b4938765c8815d16e936860ac8b6296530c1c6d04191831e06446444b2396522c8a6e9c64b1af9358604c80970b4d34060d381ea99ef0d9c6b04cd79b2a114a46ac8bd0a02272a469c8d511b238844694c7b93d614044664ab58a0223a24ebc9c909fe22f2460c8c113ae140445f48c189fe13f44604a91887e13d2547c0970132345a546c3751c3a2ef208ac309022a0c7a543c3751ea22ef2542ccc10e952a0e6cf856d043e092413a4a7f8b021662530c0f5038e04d23f8c41915a11cb606e80db15691aee3048653993e39b21dac5df0639093e67b8f5e806700cc25b85fd0bca17fc2f48df9049e194c0b38f6709960ed408b88db0b16165447588f111da14e473787730e7a0cdc1f384aa876b17fc1da4653806620a47bb85578a02216a201cc7b0ab10fd63198dfe876b257c2f285e9151210bc2554343844e38ba127c5ff10ae238c08b8960806712dc0898033049e021c0c3818b0686100c1fa85570c6e18cc2c58269075e0b3c1da82608aaf100c1fa8033022612dc1278087030e18dc319834704d20eba201c113096e093c04381870f6e3cc43f843f5849e12dc01980870226062c1a1858b03f63dbc2f285e907ea0bac13a821f095617f431b863314c2288c510872d14510fd612784b70066021c0898f490316061c0e681f703f603341fa843f1d110fd61278087022612dc0c385e907ea354427d43f5849e021c25b81130066062c0fd8e88876b07342f285e9005612ac0a94343849e021c20781551ef22a24560804500f219ac39384cd0a422b12127c0331ede12dc2fe86370c6617ec127806d0686020c03f8f6b07ea39242cc827104e6100c1da83af03e236c41518a5887eb07ec6e94343896e044c2fd8187031607340fd81f71c9238b43db85fb1c9201b42fe85e70c6e18cc2cc85730806033417583af1b62168a127c033096e044c2f285fb0bd2093c0c581fb0685093e31b8633049e09cc1da424f896e17942fd85e903f605d42588e48806700cc7bd807f0aae3dac2fe83e5078e0edc7b785fb0b3209c413582730aca2aac5568ab1157a2afc10582b108c6093c35d83f48aaf155c55d841d1581155e55d80331ef63dbc0aa85fd0bd617ec2ff8a01141a257c50385dd0446155c18d859904d609cc2b28aad18da2ac44c982b10c12093c31486b50d72)))) (q (q (ReplayFast.packedGroup 6 0x13bc1cf46d989de1b62416c94309fe2232412c0930549208e1ba8789873e1e2465a482190ca23c408b896e83cb079425b85248f5317d42f9814702210d662e38d5283cb07941ac47a780b2343a3bfc72919f51b4606f82e30da207ba394cf6511b20dfc454462b8c563914418462b822e25321acc63506b214b22bec56f1a6913be0ec853086b3076c1b484d306b21ca43d3889511de20a44eb86030c561db436b8cbb0afa1dfc2778eac8f4f1ca41ac84d306d2076c3d3883303be231c4b647a78f4e077c08b8b2913ad1e9e3d38f5d1c8a15f40c988588f4f218c7aa88408e53076c28fc8f109fe28d21acc4d306ce27d41b383690e5223320edc36906ce3d2c28f81db06b2149425b87a711b2235c45c8891104a0c1c7e48ea48f4f12dc4fa8729909225644dc8def13e5149631a852c86b3147c0f2c63509aa14b20edc51f0a4a135425b8d97031a1464276849306d2228c0f281db06b220cc432857d1c890d6608b890883b720840ed8e450afa23c20f2c8a30a3e149426a84d1096e0da46cb8d51031a1464276849306b2208441181db914a223c3d487a718c20dd43bf8bff0eee198c23681db03ca1bf439482b51979208e1b4851f1b2e063429284b709aa228c6a884d106b2208c56d88c8904715f445e4821905a20842be882286b3365c0c68359106621942be884086b30d64484c96f03be231e5ff894c86b3077c24388c718c22ffc36c8ea50eee25ec18186fd0c42362c1cf8df106da0d62463cadb13a9228e7a5851f0a4a13541b484d11b2e35441b3848714a2231c3108d8b1be235444518d4f03a63fa2463c125071e26144318b631aa22dd471b81591a922c5457e45258c6a14b428fcf4b06ce0da4292851e916b252c658893e8a4b39e445a85011b8a22f429288cc916b140444a451f86d225944e5851f0c420d9c7a58e7913d628f44cd897f1b2e06343bc469f83520e7a28fc48709ee121c6a884b5095e10ac28f848709ea354425a84af0c6e1a7a451c6371c851a7e1e6846f1aa22de43b88cc9069d147e2438d51095e12dc0c68f4b06d21a7c451851f12ee251476089508a3f0da474c836906ce147a34fc3671e9612dc34f8a3d116a276c4fc89af1ea6314c60248b591aa15f4760898a8d3f13b424985011b72231c45a88d712123c6434f4db98a023d9c304862b0eda1b9c6dc88c91ea623626dcc501196236e445c4f67914e22dc2be88a891ff0dbc47f451f8a02223c28f88909ecb0dd41b788b69cf739ec44a4f619ece31ea73cce7911e13d2e2cb89830c3216246f84f0f83be2ca26afc44508a515f66af8bfa86b318dc2be835897ff2ffc6304ec18c1e18ac3b68d970dce3d2a722c8bd022e210234fc36f06161a7c6b54e438afa0d5271bcb631722055c5ba4def8c063cd2680cc0104c20b447ad4bbd834a2ef23bfc3750efd33260e98d4e995337c44c1cd511b2d26064c0898297f70dd46544bdb821a06824d3c6090c06269a539c9ff14e50fbe0dc83ee870f07241c3464183ce1902126c2bd0499094e2348252966f035459b4ae788c62b9a1c6c0671bdd099e22e8266868f0d1c1c64b33839a3e5a598c0d116612cbe01a8b2e82b7056c7b24b1980d63d82308c6250c21289e18b8f0e942f11847604a1180322cca308c6030c21216e42d8a2693bf19346fd4811942228642848a168da720445e846b5985a114a10ac05504290fbe0698d0081f706fc07d41dd84161b4c35e87110ad211ac66f8bdb13be2d0c0ee840f07de0efc35a49df84161b4c6458665007e3e545838de90e9f09cc5e641dd84161b4c35e87110ad2337c5ed81dd0d6b11345f141dd84161b4c35e87110ad22fec65586cf0e4a1ad415f846b00ca0efc66e874f160e2f3470580e31b4e277c58c877b03ba2e5a5fdc20b0da61af43888569011602445a18be317ca337c2268bda963330dc0ba8b6b16f6010c07a83848e9f15a470786bd0e221d3c1398b06870f0b041c343a787460e9c31c463b8bde33222dec1c90c7616f24e0cb191c86270258cce4516322fea5eece3717b93fc6324852c9c57191c7154641977a1e243204fef85b616c42e84fed88562e5230ac30b0c293fae2d683909fd3097c1a74fe78b5a182c50f4fe580a638125ffc78917792c6658c8bfe85ef0d9c32582f69fc70f9402984529c3b387457e4fe18eba047c632410f821e13e27efc44509ea123c0918057009e37b27eec5390c7a3f6e29e83369fb3169c2d08edf859a17226ecc64d1af9287e6ec85ce90b7216c25f8ede90b7214c2618a00897312e4502885b0982287a35fc08f0d7d3f5e02b83e48d2f04bc34b4fd5971e2dcc0ae8af89fa709d4167c2cf04c10f0e10783c29c570d94541c32b0be218c2498c5ad1b751d0e28088808e7f0c2c3b344c58a721e0c3c287470e822a0a23ac4751252165c49b858b126624e42d684c50a4238aa262cea10e861d7a23ac4c508ea24dc2c4858f126624c449c85390b5a173c39f875f08261d0419b4fd188ba11e2382c04107b61c1404f4dd78b12273a1dac2270e8e1b5c1da855a8bb714dc2ed8dd70b453f3e73f8fcd8be635e228fc37518c21dfc3bb851f1f9919062648c608a4b0dd43018f190c821dfc3c585251f9b1bf45de469f97021e0c3c586d70dce1bf434f8cba9e33147c6cb818d150d1a7e5de869f1e312d565aa8c609f97) (q (ReplayFast.packedGroup 6 0xc406681f314a501a63c880688ebb134462940698eba00ac0344c69992a07540c44c5f8476047c7da4c53890e39ca61fc64d03f633f260dcee51449062e0fd818a980b0d9c17887fc94a7062c07f8188931b2dd40b08afc90df1404437497594a625d248fc91f1319224644888b4936326c442e4bfd8bee12aa5f0c1d5048928e60fa85328b7b11b42de433186220cc251bca3714712f5e0c983629337266c28088aa971b132c42e4b7f8f9214ba5becebf125d2d1e77a8122963b123427a4a3b947613244304233847e08cc018481387be204a57bc1f303052bd62fe85451dfd2ad65b88867168e2c745bf8e3b171929c63108f2694db2c1c5b58163172d288627b8e88840b02e4064820492f325e45104a679446130c42f4a378a0223aa4bac97514cd086e10d85a494270f1474f4a059066130c4b04a039452130c43249e5824a2daa4dbca3b0a0223b24cac1f90f351f164de8fc3028e1f124c9c3dd089d26460fe82f9075925e6261885c924b0c5c79148cf8276061a463c0ff06a920d609d8030902f289c5e2481584763ec2409c7890f81203655a8a36900f395c7468ed2891312242a747f98202048a2edca0d0ba31fe42ed88db0ba21cfe25b8ff08bb7283c4c989c318c21db4373835d04ee32c40c6876b0c120dfc604819709ee11fc2ed873e8a0f2044283850d1425194617886511c691ffe13b85da8ffb19346ed47f9941a065c50786031386264c505837f0fea1bac3c5863f1c4216ac46b8a088feb32c41ae87ef831a09dc7e747ed8a9639fa3f5c2dd1da51f862e285c7019907960f287e1130d1fa601c8d108fc307944f289b683cb07941b78979132913162628d528fbb1bc43b842ff85fe17623ebc1df15bd1f4617482f301991f3e05b8c1a8f9707340a847c9817203240ff47c78be617dc46343319f860cc23cac2f90f29005600a8af48f8b0054536448f802a123a246c01509191f0600a892487a700541e94215802a08523dfc0151fc10bb600a82ec8f6700547e547a1802a39622a6c0150a99153e00a854e8f3f005468d479d802a317a3cdc01510691e6600a89908a8f00542a34795802a33e23aec0150eb91e4e00a8f148f2300547814789802a3c02377c0151d951a5e00a8db08c7700546ae42ef802a0bba11ac0150469033600a80cc80630054018461784de17622e8c5011409131661685808783281428088da833b152c7964197940613fc46d41959fc6113a060c195032e3222059cfe3189501b62228bd709f101ae00a86ee80d3005476a4067802a08c47658551091d008e13b8fa4804303fc0a6401f97fa053200ac7e10b2e00546ab8f4d0ff213443f0401580420f04034806b00461e2400a801f01820674090806d1c4a0e941a787cb05f6204c31d87ce80430f04034806b00461e2400a801f01820674090806d1c4a0e941a787cb00ce2bac5388f4f0a3202cc17880ab05aa139c6fa840f163e0084218862915ee1dcc32e85d108c23344574406d878203040ce86971e8e1314011806b00d20d3c1b6878905f6030403686170c3e16042d58be08d2f1e643038793098a1e441828df518d118ee3d984c31e661f021e0c015003e03040ce81210f7e20543e280c10f3e1e24011806b00d2019c5758e25096e07641d2834f0d2e1f42010c78900460bc400a8021048e38942fe83aa833b1e240118365033a09bc199419d9c4603067a787890046030400f826f078231140ce85f709ee1ecc27f87f487830f0431d47898fc2019c403806b0b22162c13a87fd0ffe087c741463b804601a403381fb0305185e3cf879d0f42393c3cd44c58c2e1e52061c45d07d9017601a8cd0804701743ca8f4f0186008c3f7863b0989030e03380690fc213740c481d90fae008c035880d01861f241a7836d0f1113163f084dd00ce01a40c4806d098a34643ee8816898b076402e87e1081e1f5c7b887c68047008c40340c38fae030c060833506f60e5426247e79eb22dea02ec15500ba388c712405d82aa017230bc4c30fdd131603488cf16ea12645ea40239dd6164c2c78b7d0b2e1f5c03387ed0c1e008c3f587e70c2e395c3c3865d0ba20b542c484c50fd1185e036806b0b5616b430b87e8919f01b40358069119d1fb62cb87ec96fb165c73547458a720fac2ac8745066d233e4678b7c8c7701a4035863b00da36325ffc5391d692de662d8b298be635c23e5c6070c121f2a58ac5a10b4e0b346094af5812a386a235c0bb07250fce23583f294db18842588d050bee24924d3c607134d249675d89248e9b2bd470843d381320f4c7f0448f8bf21236247848d00610f4e1e9874c94d311842e6847c9213151448440f1810607e40784279841e0adc13c4a3d884a365251acc010b4528566d08afc93d70da46f049cb84ce35646a349c5811a32323bfc49701f51ca63bf8729119125d64ba8a74930b141c2828a1492ef019c0248e8492cb121c257495b810e16624a8c461187d25166a78bdb018223d47814943806e03640b18072926b09c419941dd97d62e945f28bdf03ba2eda23ac92f08ea24d21e5c3cb1c411c262298709089d242611c856291fb09fc2a98a6c91af11146a948c79f8a1602451c3171a1122464ad88910326252a372c36f0dca23fa150c29b0542158c22685a6906323f427f8a6883cb25e44e241db83ca076c74444ef8dee) (ReplayFast.packedGroup 6 0xb3c1b2833300921e4461b81f104d609cc2cc89ad075a10041698397016a2f840bf80888a9f28545ba42cf9bb207c416786190a9e32a4744454f8b120b3a244cd2116210b3e24482cf03e218841878365067e17fc7d983c91f46113c67a8d9504ba1f12255ccf500d51226167838303e20d9468d825f004a3ebc47342cf9ba6153c24482cf1b0e1662167c2cf047a1662244ccf5095607c41b2840109120ccc19683130ddd12260f884ab0a9e01562ff876f00aa0c9c118856f09111dbe2bc82748a9f12ac1b28cf50a9e0ccc1968c5d06262c9c22883cd0ddd153e2558cf50a9e36541788c910ede08f411d8d0708a11dbe6ca8365188a2c9c228454f86ca0bac1788ee703e212ac30e85ff0bee17d460985730b4512ae25581f106ca35bc5a0832d0bee17c43b789f6895733d4255854f181616622a7c1f10be217dc4fb8c5f06ca322403444ab83e20d9425582310476153c19685f50f2208dc5accfb916af110c2d3454f8c3a17fc19387a10a9e04744fb44ab83e218741b28333188a17dc25589f6969f336425a4aff89d6349400e840715fe12ba255c4ab09690b3e67a81f106ca311413a85f70be20c442cc82cf06620eb408f80691b220f146108c75096112ae0b984aa86630b3c19882608f8b0c3c2ff84eb0f891dbe5a0832d0bee17c43b74b4198ea30841224b2799f63c42591c56f10a126165918985082a107c5f94b2397de2c3420c8bec9623152c2444ad996462b6420a8b27163e2c440d38b4e89132efc244803096232d5c20a8b5895ff032466c4985961e104458849778aea09d2408ca5b1945191e6168d1e875f31a457c433194360eb20f8c1f106ca0cc419985ff188a17d42f88cf5062225dc22183af066217fc62285f50be217dc58a43af86ca0cc419981f10bfe31142fa80490be22d1c61b83130bee0bc460283ad1b922882198c27103e1097604c844300d107de1f283c708a507c61b285ff1afa07dc0f8836504ba191c1c1833112ca0ebc7c985988c8f08f412e83651b3216620b0cbb702c22dca2d4c3e5078e111e5c28551059a169a12ec1f703e20d9412e8c45066609d42f88d250af215d40278e35033909760f885890a9620442c2823b046208dc12e84470bb509762a583e5078e0972223c237046207c42c484e7138230b42a5825d8b4e0d6414141f783e20d9417d82f104de0e0c1988965188a0ccc7c985f5178e349400e81f704ba16647158dd909c50f4e09c8cdb01a22d0212ec58909ce27042ed41f7985a3a7c2d441f186ca0f4c1c18c45062207c43258bdc83e3317c1e9838319ea31143c8831106ca111c13a83af130a07dc0f8825d1a0216621d7c6470b120eba223cc5f07a631142fa831306220bc45e38aff1b520e0c22385db0b3233a44e08c2d0ae616a2674cd5d088f0f4c2238e2a95ff3e4c3c98d16888f0f4c7da817d05e2317c6228311178e0e0c67a8791062617d42fb85891f8e2bfc5c28da907aa111c6744da98f26169a1e9c3650bfe0f4c6bec64b0c7109763f0825d1aa6111c0664d5d9bb2138268fcdc10b510f4e11b8231047a317c1b2826f1aba347c2cc83d303ee07c467a80690fc22e121e9c365075a26141e98c4d0b4d35763238d7c99472f7c7208b0698d32ec420c8bb4983b3e842d142cd859a0a0a2d2c5a30b4a02640354bdd85f6161c1d74bd980ae2d1a57fcc1d081500b6016801d0245298e6928332943702dc0638200930b0d943fe83ad09c231a2408c3650bfe298a283c5071022261450d4a77806e00d458f43af9fa60eba535cbdd15fe2f645824a5b94b62c1420b8b0094b7106c71e43f1841637a41f84a5594aa296a458c5011161298e7d188e70c3e3bd252dca5b14ee14345354a5594aa298c5354aff9c66104457f4c1d8196328a4d9c32b065a015460e43fd87fa18745fe84b106560cb424589b294f7015c7eb802d024525966ae83329277188426a814312c91cde39b8628912b162c20648739d2622523ebc93b14f61f5c439454d9b5215343cc4bbd97f62ef465d4da186560cbc31a811f08ae381467e4d97843e17726c6c37f1c41362e0d88dea9a8b13547f84d339bee32bc22b437991c623ac1f588da82630de40988340929f223c27f894e94d30dbc47f81a51ee109066a289eb1b36090408f83df0f21299e13b835c93ef13ac25548499f9221224dec2b318e522a61dc88a893173ea443049518b0a27ba1fcc5f117fa0fe43c8484d9cfa24520f3c1b115bd078e0f381e3109a27da2e8c6250ba123ee0718a688a2f117c28b489b81c2226a0f6c0e103d9120e0e9819e832302340c840fd81fa120a473c30f1379234615a895091531064718482b837a34ca28bc1bd0a2d002e15e800a800f070c003453b94ce29220f6c1bd03d90f661ec853b0ab1079e468882b03ce23ea0f0c8a903c2262a25dc8e70976238a6aec0571a49130e42084c3138d35662f787c69aaf029c70149ad8c3a17d46ab87908c833d2477c837b12fe19044bd49a9935213f44d6446b817a11aa687cd0f141d355e20085809a8f132c4324d1b861e187c12f83550bfe051c76386ee9a331934688c1fb0a65343e25f8a289a133a241b28cf518be23d40344d0591c613fc50e4cfb8476015c1994cf9933213fc4554c9588022ff248bc87d0a02245a646c2dd1979322647a8e8898a701ec22d8d1294a7))) (q (ReplayFast.packedGroup 6 0xda42448f9307c60cc44358837023a33d41ef80310a8a05fc4a2c78f1fb221de2228e8885a3300416848378a8a0e3c10184eb098e3f0c0918a731a0203fc16181e183c220da244c2590b310b4625585a505a2307212cc3310b1209641c78e4909c221ac5ea42598662005c2c48325071e0da4435861d0bfe16147e085db10ee21e408f848904b224d648f8a5904e9247e648845690f3131c5ea48778a9618742c28fc109d621440bf898490eb26142058409019602e40178b4090e309cc5cf486f9cca21bc5f7841717d921be209841d17e5213e04480ed173d031603580c5012e16922b7c5851f2634042b78a73009a20ee161827487ff36545ee83d107fe3f623c7c0cb01723074180821704e9193e2ca84e687f30fe441d887906f6213a2cec32b04822d041688274888f2bf45c88b7517122cf21fdc0cb1cc50fde11e8f9287bb15445ac43d593b627e41b789ae86673f640658a72865702dc05c85c8818b01ac2ce80bd01890b1e2a88b8284830b1c18042378c9e3da20ebc2711309005e00b84470482005c22382370656075c19984df1505075e00b832b088e08dc3c78d9b1e6e38bc03485ff1b060f542cc8017088e08dc3c78d9b1e6e0cac7178069170a25146ab87e106620e3c4f58f6f03e605cc0eb43d587ba17d42fb825d07aa0fdc1fd8fd8888f005c193c32b04ba33d419380690462111a435cf490fcf3be41ba837b12f51e3e00b832b06673a2447a8b2500d10cae11d8dca864f0ccc195811f0bee17c42fa8326805300a42258b1c859b169c16685a08adf3e4c3c98b14864f17fc12e8b14802f005c2cb8ad90f1e08f4193856f0f8b218c10f89a70abb21745f3855d0f6f0f5c625456f9b1e2f9a1fcc87710ea27f443843278f1e08ec1188331071e0fe43db823d0f8a15bc13885ff064e18e23e2ca11029d0c9e193852b0f891ede39484ff1e9233d477c89d907fb12346b843f98f1e08f411d821f06620e3c2b7801709a20fe41fe87b704e21f164c68bd48f6f26044da8e83123d1e3e5318333009e259422b469b9a76305c13a858b04c115be2b78597002d193e65989b08adf005c2ca856e8c831d345ea43279c3a26cc193886a89933da44d884c91476327451f41e18fce28ac0f08b9887f326cc3db8a1107f2053a2b7c3310add16a649a88290b52327443745a99ed221d22b7c64f0b51078e33b838f0406078a196c641136908d606380b51681078e0f18b9080ab25d453784fd14e9005e00b823500fa09c4531401786620e3c02a8017004a02c405d81ff02461e3a02acad900aa1a6c2b7832d0be21f1432286308f8b15bc199832d04761e4402a869b0bfe360c198823d071e29ac57586770f8a216c5ea4a6b8626053c3e2c7c50b3115be535802d1f860cc402a869b1fae15bc32285890b2618c42f68be10f9234ec14185c90b452f8632285308adf0cc42ed802d00aa27045fa87c91a720cc469d85ff0b32305c2b7857717c208ec5a34bf580aa14bc34d405580aa2b664f5823712ca3494349c04f08ad015634d80550a5616a62ff863880ab1a6c02a8333065a08c411d8313006216a46a1814f0d2623d45f345a980aa0cb41898333046208ec018823d0662139c2ed8bf50b522b625fac32d0be217dc3498be71a9a0f3425a4ad99e2e129c0a580b501562b6202ac69b00aa1914299405580aa29ae11e89651f25015653d85db09ce29ac22b844f192201546ca4a838c8a2a0a589cbf7162610645fa4be18bb609d42cc857914d51a6e19882030d3602c423582351e621e3e3db8093012a1a4c33b87f70f1d1f162f88c948d371a6c3e289ea93ef164c275469b93ee08ec53c869b065929e63c88fb914f12f762038e091b2a032c10d49878fce28ac4c34b839e0a168241bca2b0fce20da593c67716ad2bfe06380b506012b661c78ad90e5226124fbc331040617fc199832b0bee17c42fa8311071e34944b28049164e2c542c985db09d6131c4fb87bb185a2dc433b8bf1082b2c4c20a8bf493ef164c692804913ee2bfc3b78bc71c511a9e06380b5050638a42d182610d4e09d2593c3331a4a0124198838f04062c9c3dd84e309722dc433b8fdf16af219c5fc4b2786663494024801d06620cac18885f50be217dc0818b27016e02d405c8283029612bc2d184eb0b1217225a0c3011ef92c9e2bf814b095e13ac59380cb0602377a593c0cd096a0b0c3b784068aff031c06482830602168c2bf82748c8f102c6bf864694f317d45ab879086630cc453c8c3f03e129e6684833091cf15445ab43319bb20d94473832d066208dc67a823b0f2217d41188a79189a2d5a53cc8e706ca0cb418983310bee09bc1d68d49144129ce1418c1c94cb13944ff443984e210e250acd610f8103162a885a5018a17224ffc38317d124d651d887691cf0cc411d869b82462e0c744438393fe29e4539850514c90cc61b28333066207c40408d24866307c42ca81f1188a0e0c188869b04ea162c19847c59fbe3a2234dc2f1188a0c44175828303e2162c2fa8c1c859f12bc21584b4846b30440448049066507c616781f104e20e0a0f8c1f11ade0b3c1b28c37126907c634d82cf03e20d942ff8cf5181608f46c382350be217d43e2817f02e212c459385628f8b01245a3469b859e09c416781f106ca17fc1998c45009217c42fa87c50d362d1a3e2ccf5188a) (q (ReplayFast.packedGroup 6 0x7840f18209043e08d41fc8ea7046e2f5211acbd509923712104c12b00b610d410441e383c2016c2c88153025610cc11a84e483c30cc402d82d102560e3c7ef81e10862078c3a68b5683c7016c0958153002e0ca47e1843100ae048c08280ff06d20cc421a84130835078602d812b00ae048c07f833105a2080c1c784351c3904ae02d8597002e0da452c801700b6092c194812b03c213741ac8d8083c30cc400b805b0b22092c194812b03c2005c02d812b049618d422b8cd31da1053e268814f03c5092e0a9812b00b6005c31a824b0412095621b852c8497005c1b48a59002e0c94095805b06d218d41988da11f861a6c29941e190d607840f1c38f0a9e1f120f0c635029f05440e685328257016c198838f0256092c0f1808704060b44138832f04aa0c4c13582730e9a053c0f0425580b60cbc2f8842f17f9078e125801702a604ac198805b071e17fc104832310d6078c31186411b02081425e843883c7054c0958209047608c4125805b002e0da419881e31b02061c7de87cf027a01ac53941e38662016c2c881530256082410f886b04960e3c1018bd504aa2dc42d481e284ab3c5c7c7424b80b6005c0a9812b06d2092c2728087041208c4191825503060d66669845684ab188c2ff82550be60ffc744425594e617e406389008497016c00b859102a604ac1b48a59046b0cc402d84d705a20e3c104821f046a153c4c18e88846b0fe4753855c8413005c1b483310add04ae198805b071e092c43582090256021c320412b82a60824311824b002e0ca41928369066217fc1ac82031f861eec3a6841b046a2dc424485f3025613da104c01704120cc400b836902a6092c19482550036047c20d82350be617b466c84ae84ab092c00b8329064a054c1b48331082a0474196855304a910567e18123083603fc08284138bda12ba125c01706520c940a9833100b60da42ff824b09ca188c0438359823a047c196802f0aa61e3c2fc8fd9088a30a2196c0c50835092e26b8fc3065a048c040841b046a17cc66c824a865b135c7e180ff020a296412542d1865a19da125c41b0856092a0f2c5530189054e2c5805b802e054c02d81e505a2085e2c783690c6a17fc1ac82170c6217c4209421786b2163c1b483310bfe137c10b8413865e08ec323421786d218d42fa83110edd07961988017042e016c0a983690c6a0b442098329046208ec0f286310bda29cc05b80ab1bda065a0f2cd4309be09c442981e5071e153c78b814f021613dc0cb4413842e005c1b482d10662079402d838f0c6a105431885f1065e24a443886350c6217b42f8841b04ab1e3c7ec8255082510560a982d11a860cc400b821703ca016c1c7836909be105448188af0b3a0cbc2fa831114e6031c69d8d4f0fee38dc413459d920624a4024884e882b054c16884df042e016c00b8369066210542b7c32f0bea0c4420dca730586167220acfdf032d0b4610b85da814b106c0528414842f0cc400b838f042e0da4118805b05a217fc11e823b0646191c43581d6842f005c198836900b6085c0a9856f065e18d42f885f5062218c426f876f8afe29ca2b7c2170ade005c1acc58f06d20d6220dcbed161a106c5f8459d8b3a28d413a456f82a6085c02d8331002e0da452c856e8aeb2d64018456f9a8621ac1c788748827168c60a891f04e909562cd82550b39090631a8532842f005c1b485ff0826151410b832f0bee17c418883130add085e209805b02a6005c1b486350662085c6b98d170656090460a844704e9085e00b83250826016c0a983690c6a0cc410b8447986e14ca10bc545088e09542d18217050209d460b853284ab167c7d082550439111e2a28d01107629ca209c05b0b310d661ee8fd684130da452c405b8b120cc400b838f06d217fc690854b0b0a176c02d823104760c8c1ac8b11185a21ac5ac83e503ad02962108413161d016e198801702a616242a58d2106d218d42ff80a5065e17dc2f8831106262c5453c8441088a2f6c02d807f0a6607cc0fc87e1019a08240ce405b8a96016c60a85750b45016e435854b0a320e3c02d844d009a09d457f82c3182e052c3fb844680b7176c435854b1a420e3c52c805a814b161400b854b06d22d647eb854b14b224d460a891f014915fe69d853286b3152c1ac8dbf0b4d0ffe6a884f682a7005c0a98323047608f41188369066217fc1ff857f0c8f0f241f285ed16b115fe1e0886b05a20e3c0eb44759bda3a221ffc23106d2152c43b82cc85a32f741ff85510c8d09662c48dc482a7005c1b48153065e17fc2f885f70bea21dc58a40a592ee168a02dc44100b602942bf8985019a0826161876e82a711d412c801719ea0cc41c78369106e047408f806b05a2054c4818bcb186e05fc22b8ed716b200c47eb85550b1e09cc724886b0412261a0a9c01704b20cc41b48475106e047c08e82d119ea01ac13a8aff0586054c539891f18320624017878d1fad20de10187bb09c612e40168fc31fbe12245b880490112296405b8fd70a8a29ca244c38f164d11d612c8017064a0da431a83310bfe11d42c7861916423f0452c8f291f86122411a8b4e891333d434987a088eb0f0400b8cf506d209641ff84891f260f8c1ef833110d620dc08e80310aaa0e3c4b2820908ea296c438c90310e108261048ba71626240c1398b450d5e2f3a4b2c01704b2) (ReplayFast.packedGroup 6 0xb400b8323066709941924323864600b411d8029002e0c3c31283310b2a00bc42d84e71fe20ccc1948fdf0ff226cc101833504ca09c41a78ab51e1602aa199c6250052165419885ff04760c3c32384e71fe208c4632863504e209bc132862509ce216c19a85cb0406185c2e182831382115c625850701561d947858a2a865b00843518ab4864b08ec118830f066217fc3108a1506aa0d442a8814708d61bba191c017005a00a412ec23b04620cc413282cb0652047412e82d3170611ac41f42cb85da0b4c09d89251e420d3c2f68f0b03a631343cf85a280d70c3c1988d751f5e050c165825b023a122c72e8110805b00a400b806b005a0c46310830f1a6e35ec2ff80a506223f0c31083230132166c3e08bd90d2500b603580171a6e0c3c6bd8029066217fc016859514f624d2016c02d0bda0c442cd832388a6113c0278595079100b60168fdf18523f0c16685f9081a0d241a68323064a165453d43259a66115c2ca82030972240c6488b711456270442343238c4a193a052c30f06aa331c05243118c6a09a42ec406b802e34dc6bd830f005217fc40a811d05da01ac1698b5904ae0874188859f089e16541f243118c6a176464885950c8e115a176c09901621c22169c06b0ae90b2e40a830f066217fc6ba8faf08d6095c03587c084c730546268bc706220d3a0ebcb2500d60c942f784f5089611240188257043a0a040ca834f179604fc1768274832b397427b4029832a005c18783310bfe00a430f825f1cea0d440ea854b0bf2075c40b84a90b02171c1c941d78662097c30f85ff0a96289c18783511cea075425b862518da11ac05286ef0b161bc472485810b8a265429740a5861e0d441988d7b197e0c4a014c2630bfe0cc400b81950052075c18780a5046208ec50a85f3096e3e240cf81e505961ea2052c331002e065401481d7096e35ec16580a502450b2e0828a7084c7005c01482d083af189450184c31dc61d6460d853b1dda16b40eb402984c600a4194832684c700a41188017102a065425b826303ca35845ac86ee805300a400b88150c4a0cc46bd8d37023a07941618a7304ae3a240f085988587096c161895b04e900a600b8815032a12dc196823105960ca408e8029012e026405e80bf1a461692014c81500521efa165c231102a098c0f28d610462123446e86ee84c704ec19181870bda098c539834f05a60b2c2d1432d802e0cc440a830f0bfe35ec08e81e51ac20c942f78d7083c3021c0f08ed8864b123c12b8e4d04390c8e09d892504c6061a189c35506232f2c13a4195802e0c3c19881950c3e097c73a835103aa152c2358f0b1ada1f842d142d1861e3f7c222832f04622ca41664195866206544eb8e91058e37f428f83750c063aca0cac1950c0a180c52541958662005c0ca862705a21db43a3830f1fbe1114197821f0462156c29b82cc85a31ddc37e89ed06221f5c16889cc8623241c46182d186ea092e0a7866283c716b475b4195802e0c3c19885ff032a187c12f87bd1cea31b40ea854b0bf211ac78583930fc2032c2c587c6832b0cc431687770dfa065474882c71bfa078c28f419584960cc431682d1148227b447a8327088a18d40ca42d1849618b447a8331064e111431a82d113e2293c4e8837502a50b460ca89ef1d72207a0cac76b1812065448e89331dda24e20cac7770dfa2b7c0ec8cfd03290b1e44084ff12590986118881507f9092e4068a37046f1edc40f423591fe1fbc601420987aa25fc4dd41e385ba32f44eb41d798923ada0a9c391029f16ac5bc40a580ae1a4a041cd9519c6168202dcfdf1d1d005e00b859500b5005e02d858d02a6005c1b480a5120601fc04184571ef21c22052c05b02a6164c0a780a50c460cc400b886b0bb60e3c1b485ff005e26140eb81e304760c8c32341d78bfe0c947e040a580b6054c6a280a50b26016a052c331002e0da402d80a50b1a21ac2ed8153071e17fc2c3802f03c608ec191864703ad078e19885ff065e17dc2f885f506220c4c5ac8d61162a00c4220807f0d4e0bb413a8c011c4e0982052c05b0b1a005c0a980a506d2240c08f83250bfe191c23a40a580b616340a78331002e0da402d886b02a6047c08e8325071e17fc2ed802f0c8e029422a81e309c100be6ca8bdd005e0b1a0f1c06b10a226120a9c05b0b2a016c2c9805b0b1a078c00b836902a6240c02681f682a7016c0a9858d041233d4198801706d2053c0f18e391a761f247f28453078e0f9400d823b04c20cbc13a85f50d4e0bb2104c3310412016a0f1c05b0b2a016c2c98331002e0da40a78a5903c508261c789f705a221e20a9c05b0b2a054c02d858d14f5054e02d859500b6164c0a980170c6a111c198814f03c70e3c43585db1e5226120a9c01700b6053c19883690b2a00b41c789f70b260b442ed8bdd10dd053e2c3805a82570134044405b802e016c0a7812b09ba1492095c01700b6053c043815302560da40f18329046208ec11b8209030e35440858a208413016c218812a83c70cc400b836902a6016c0a780870256082402b811d065a07944a241e189ba18d478f414f8662005c31a805b025607840f185970b2208d4194886b029e14b211bc79d03ca0cca11ac05b02a60cc400b8635025607840f1836904123f0c218869b0a69078e219852c83c3016c2cb81530662016c1c7859105a2))))) (q (q (q (ReplayFast.packedGroup 6 0xd1c625845300a6029c14f829b0bb23f3c3d9819b0f3d0a2e153828b12710a9e15382d303ae31ec4cd82ef0a362212169ce9b1cf508c6301860904623392168c445189623d47f142a78622192422283251895075e00b82d303ae0b42151c367068d075e1b382a70a3e2c942ee821f05e238d415180a903ad0b4e15382d11cfa24e2168c2a712dd08c673e891880d30b4c168864b088a363c62581e50b82170c034823109cd043e169810e85df14047c08e7a85a30b4c67a82d117921c2421f82ee85fb02a41f08dec85b316ac6a942a7802e0a9c65a876d0dce0d6416c89711cfa1aec10f8b7d06ce0bc41518a6711810b661ac82fd054e32d43b9865d0eda1b9c36b839906d20a141b389a912e2177410f839b0726379c13b88c11976358c0d682d909fa22b21cdccb50ed630243b9865d0e7a14e47508e210b5a18f419b851d1b76072403287cd13790e4e458883086d3245c74d897086b30d641b382a7196a1db4373899b1cf61aec10f82f10546299c46a4359854e11141ac8d530b56266c59d88d486b30bf4594811e85fb005c2c3864b054e0bf41b38e89068f18e42f48d7085fb0a9c73d8e7d05fa140449742fd854e32d43b58885110e21f443d85391d0213f423f8d7111050a9e153864d06ce303c6b88dd9196a1db417e86d7180a33e44398c5117cd0bf61538c3d0bce19341b38c0f1ae233e41a688bc854f0a9c6ec82fd0a960d1c1a6894d1cfa24721a6ccb50eda1b9c59d835d0b5609dc2d142fd996a1db46ec86e70dae0bf41a3834d18ae39f40d68cb112390d364b589691be625321a3c84d12810c46188887285fb37641a38555069a1aec73e870f05fa37cc43f434d913e223c6f988a0868f21f474d888c854f33d415342fd91121e94153c2fd1c7207960fa81e483fb0a9c70c82f71bba17040fe879a867f1db43bb86d70dce1bf45de432f84ee0cba199c1db06d50cc612f858b00cd0cbe2d58f06865b152c3cc43299ca60dd43ff432792b239f449043238d760c1477089e11da60dec6b58c470b66071c74a8f70862714e474e43119cfa0b1a17fcedd12f239f450242ed90da259a169c64d14710b4632582fe8183023406040fd80c203f2150c54505410b2e16085bc8587038458d428b9cfa25ba140c2b51db5098e32684d5165909863c98b1c84bb279c3bb86fd0eda1b9c36b8a2912c2238c5de89c6847b05dc299423b97d22f7c5f28b070832141a118c4310a69085e4ab8953045a252a0fcc4310a5907960fe879e83c311147ec80c9021d077673f81d784fe0ff20b9ca851a4d051e159839b0da105160f981f90f3d047e2228c5b06561c2208ecba516861abc5e640c788621382062ca47144a0fac50540a59a8e283a035c1c70da501a6229863b0a69019e2a584c48053238c24088e4802f00a42c48067002e0c8c6ea80290c3a097c68d80a480cf00a42c48029066217fc00b830f0c3e097c1a8832300ce205449280a508d608c4246854c80cf0c8c01480170c3e0c3c12f8e750bfe205c02dc1d11f9900a602d801700ce00a47d7811d018d00a60148067002e0c3c02d861903ba096c1988d43028e3a22033c02900b6164c033405b8052165c03480171f560f74014861b0b26016c0358815064e047419484ab02e20292035c61b09c607746d182650501016e014861b18ca35ec31a8da319ea016c2714069802e3eac19880290c36164c18785ff1b26191431c82d100d20ca47e181dd04c6096c1348e9100d600841a387611bfa147c16389d705ba0dd4145406b86a63bc42994069802e3eac0148d930b26165c3228da30bfe18e410b84550c360f74198830f1af60994377835506a205140b9839280b7099449286ee8053005c014862100d201ac1698333062100a603480171f5600a42ff80c500b60ca46c1835904ba3f7c532405b818a01a41988017061e00a42ff805b023a047c0eb8e8e80b70314014805a818b01a400b8fab00520cc46bd82310476165417680c504ca0b2a062c4e71fe20ff4273885b13fd019e00b8621061e17fc6bd8067046208ec50a85f3018a1ea4196819e80d30cc400b8fab0052098411e805b023a047c0f28d6102e22d6403486ef058616640f08dc4847b098400b830f1f5600a42ff823d07ee151454783df062617bc6b88e8e84c3005c7d58d7b04620c8c1688445059a17cc7958260865b05147bd8352864b114c7f28532864700a474742d3847a17fc1fb8545151e0f7c1f18b47065e17d43c8819587c6158a0a3c487032a260c6c44067802e37546bd823b0462188418783310bfe0c94033825b028e0c8c6c442818c6a34da0eec017061e02941aa8329136505ce2bf84e282e3095c12d8a7281071344297402980523eac00b40298052161404140c784ae0d32041c029047a005c6bd833f0c6a0c3c19a8625066217fc54783f70b2215142c6805707be0c4c2f78621018e04741698257043a0a04041817102fe0d3c6b681951ee63a22041c28104ae189419a80c701061e3c13a85c915fe305c65f834f0a6605cc72481dc818f015c273885b1f863f7c1668a73089a02dc0638d3b0afe0224196431380ae17e45a38ef505a6095c6368313043a12445848d5e805b00e47ca40298052161c01643598b2a39221a6c621061e0cc42ff88151aea050c23587c10f4200c41e884b4864711ac2468194805b) (q (ReplayFast.packedGroup 6 0x8be2f7822e85730714017859719da1d34272812504bb2f345bd82b9038e2fa20e2c02f0b2e09743a684e517aa2f345bd81c5024a0ae65bd8b07066a2bac5b58b7701ea31fa12ec3ad0b2e07440e6814d021613dc3a684e504972fa44348e86805f00bc1258d8484a309d40a6802b0032091a125c24b09cd08ee5d884691771019e0dd81b916f607445c54051976e2f341588b0704ea036c17182851b7e014478e402f849621542748399066a019c7058b4304760e241c58e47172e034c01785650c3e097c1078bb704ba0a141788bcd0562094212ec399066a0a0c5e18a7d19561b3c59b874e805f13a442a8e47172e382c5a183990b320bec6ee8be9037a2f340178bdf00ca11a41358271176e2e94158877c847721542748e0b168609742cc85cb05f62f341d680d5184a0ae40308b7a80cf092c42a84e907322c1c02f80670b32172c32582fb179a036c15c836d07120e2c1738b4d005e0cc411d42e789d221545838c3b081618ec5ef8b4317ca00d47ca81250cda2dac32b8f5d1042369c1c842b9979a0e6419a8bd5075a0acc61d82e708162fa4365865717be07243768dcf08d20e1c5f18dd117d6167c5e140679586187c12f825d05722f0c2a5881700ce17dc664859f0ae613ec11d42b984ba0e2c12f8bb7160e0e6419a8cc31956322c367866505722e5c4a189e4857333c410080e7179a2cdc5a1425d84be2edc30f820f0aca0e6419a8bd51fd209744df81d105e22f1c35c8b8b05722f0a151c2a31bf10c965b48b6508222d9a125c593064a39841254357931620842d68fbe868b19341d881f506ad0c5e11c859105e23854054836f0ca20c5c13a82a70a8e0d121b7c2570bfa1514484824310250c5e310831686d3048c2a28d71048612320eec545048607720cec5c703390d1603f803107be09c42b14233881a10241e784f4843b103476b844e82e319342a28af505d605c41ee8369068a08cc18a821d0f2a09d41ab838d0a65047e2a2811e86d30f74018823307c63e4a1acc54518b50d361ef83e30f110d1e3a1892e868b0e2c0a4834e85e7128c1a242d985f60a2c32689910f3e1762125c61b1a86083c2c485fb0496193416c86388497350c145861b041e165c00b82eb0496277c00c80cd048e0bca18bc3171e490cc62228d7109f217bc2fb81d100da0d4a192c4e318c5086e066879f1cce086a091c31502450c8e3f08ec885e7022417942eb81721104384424b829a277c12580cc85b30bac1d18269107e29ca087ce8f088a043a125c3891ced08be2f985f7102d048e11788fc80d3048c6bd405b92de1894034824b088a0b641b6811f00b63ba2188c89711321434751863d0b56227c30f83308617097c73a42f384b609d216cc61f0a96083c16642a7862a3eea151c821131632747df429f82861d6c63640f1814e0bcc078428b83ea1a7213cc0a907c2115a12ec25f0c3e0eb47f48ef31f0d094612882e2846b03343e880a701e108c609f8af6830b04fc0c281cf069d085e04b8824841f00ac18a82571789075e221899280f7335403d40b3888a02ca0e0c86b17a506a62218030831f3304597418d88561602098c64b054503f600b825d03ae08c4142818d035218245d086290eda1ddc37386fd026203f45348d8b13a903f630486290eda1dac36f8ba10d76088c11489b913ea1b9c69686d718a20c14304837f069a0d746588ea9068214dc13c818f0ece03f4360413183ae182431487770dfa1dac36f8c090eda1b9c35d821f17420c1414287291d5207041078235180623fc734874903b614e474084f10261083e46488c50f5e0c8a0e0c6090c521dac60488d911720c4446941a9831a08c4142825d03521db40e041a98352070665a89a4835306a43bb86fd038225ec19f89a483831b9c36b81a903ae1ca445988a7116e1eb41cf839d15e60e4467f8cb701be0b6c0de85b304461afa0d4c1d713110636118828503ae097467286290eda1dac3bb86e718121b7c37e828b031a085c4a78c0311fe0dbc79e830b03820e7c1ce8063041e0adc06f86bf0352229445085b31cad085e222823512aa255c77082d9042d06364ae894b116a0a7c1a6818d1f990a2e0eb893f129224f41ba83910b562de4416423183ae097411886290eda1dac3bb86d70dce302436f86fd051639f442282a717420c941cf81b111161e8c4448323845a0c8a192c9271236248c188c54b06990a9e48c887d12262ef4488428b84ba075c11886290eee1bf43b686e705160c4414f8325054e23fc1b7869e864b075c39488a11d6621ea188c6e712b208d4153c955121a1fac4ab428b927e25244a3893d191a242a098c8bf11e6300c47f8f3d026209e407b86a08327064c3bc425d84ba3a240eb825d088a2d4475386290ed630243b686e705160a9a177cc4b08a60b4e05483e4854f27d44cd823513a90a2e145899b0537053c72b428b83ae31ea12ec28b05363a9c145829b04b90a7e448895c853719242df8e4a84bb0a9c0eb86490516066c314829b0eee1bf43b5829f10d609742408d6513de3dfc4c4429f8c521ddc37e876b18121db437386d703ae27a414f88070a3d0a9e32481d70516076c6c182f50bb216ac314876d0dce1b5c2e5838f10d60e445648ab31dee1b3477e429f935625f45de88ac85371ddc37e876b181225bc4ac88071281066e67a8649088a) (ReplayFast.packedGroup 6 0x39ec0638dc500b6203473e85dd068e087c17882ab0b1602a41f28c4a818f163c40689b700b6005c73d85890b2e0f040638d9918f5031e51b8e790c16235407c8eed0a7a0c4a02dc05b002e39ea02dc0c7146e016c3058e7880b718d40638a3700b60d1c002880d0a7223541838e8918960f5c201847f1ae1016e18c805b07320a141b5405b98f60d9c02d83471cf203c46e281119d36009c40640f1818e31ec1b3805b11aa0c1c1a38a370b1e0d0c40640c781e231ec1b3805b1cf2031c1a38e9b04b103c61cc85891b8a035674484451aa616ac73c8f610721031e2c2880c80b70d9473d402b8f9234ec00a8d0b022100162a285fd0c720a84002402987d62f7a002c5850472083c15280051802031c2fe85630c72076c2c7859104ea00a457784e71ec500a611c820f054a031c10d821704fa08d40f98532800b031c11c820f054a086c2b185850b2217f431c81db1dae163c2c68285000a139c0788029030214ca014c1550a32005c13a805b01aa2c647c2817d1dea3f640db80290692167c015808b02e62c2c57d8a17160900ae59c8147167900160638239041e0a9410d85fd0ac618e40ed821707be090c2c78591002e001442d80f1023a3e14015818504ea0b24529418582f614c208ec21701aa09ac0c28697019a0d3c13d883481ab09d41188b18800b08e42b185850b223b5c2aa8004818f08e42b185850b2217f4107863903b63b5c2c785551c92031c002c11d16862e945e680050416329406a8bb70cea09ac3348b07102201da10dc21b0882114a10dc5fd054218e2107c2e90b1a16142fe8639052a30720fec83d19d506766fc80fd1eb905c64da80fd130102ee1dd8db71d86027a041c60517fe39ba013c545001a16342c281e11d11003600b800d0716346467a801f1a86009c17d82f9190e1e540ce80bb0106166205dc00d004e0e8c1254027802e346467a801f004e02ec2c2831702e10676310819c8177005c68c8cf5003e1884006838b0712277c06680bb033b152c12f83228177193468c8cf5002e007c0138d431bfe1662013c1fd19ea00341c583890c9a37ec10d400d8c9a33dc0068d11002e007c0138025013202ec0a68ee9059900364c8862119ea0ae410781f5001a0d3c7d384b504b611bc066400d8c9a14b4326899119ee33d415c820f05c6188426884a7033a00343268cf719ea0b646a181710b310b8e2208d0a841f19341d8820f075900360a181fb09aa00340c442b98c42193467b82b90bee17ac2fa8b148573193467b8621132236241a8814904b60bac06640f986ea0c1c29c8e2107963f9c3c1878b0a4e1d1c36b86e70ece0adc2ac8cbb17f603e41de84f1090a140a15bc6fd0dba1bac5de42a381ea2b92145ca7700e9097625d88ee84a30ac4317406980d2295a02ac38301fa0152123c211002e091a125c64d1ad10906304821f0ca507a60e28ecd1781071622d8756827310447e841218dfe2f0208fc68d0e0e126c2348f771005043e5bf840a8103102c20480b91989019e0668d0b039e3e9a02dc05f00ca2c02028cb6f16c100be72d81210f12231a014caf102e62caa00fc01f0b2200bc00f85fd045e163c028858d0b0a1844273885b176e189c092876b038a30247df882113160d5c7278beb06da37041a78bdf03a2159c5c584f7035a00a41888f4513ad014600f858f09ce216c0928f5d16d500be092801f0b22007c2c784e710b62dac00f826504d217f40178c3d121e3054784402f84be163412b802f1c2a02a41fe824a805f047c744401f824a0144017805b003e09cc1b6859700ce02042ca81e8810310dc0e2406787320cd47ae8b5d16c22da415880e300ce0a1417186cf195618bc1388b5a80cf2d845ae8903163e0ac419a827116b637a4317401f80b6007c01780810c9a33dc04280ab086a115a02dc02f003e014402d838b00ce1e5422c83a3074a0bec178838906da14642cb840f021e04e40f4c58b03d104e65748b6904de3d0c5ad410f88b2103c7ae8a9716ba2ba45b48b53045e043c38c8862821f2a5c0e8834b029a28445a58c1316b602340dc8b5f00720adc09c4067805e007c028805b06da14642c58275043e16541518ae916d2019c0e2802f0b2e043c00f4067881e10c42158b6516ce00ec79f405b8c9a165c1cc834f19ee0744033824104a23d746fc8821121e0bfc74d805b10e5094619a8b5d16c62d2c1d98b5e8483193467b8bc700560c541a2820f87520902033c64d19ee0d3c145825080a3007c017812504d6097c2cb805106da33b40338aeb10c607142ca81e8838b2dac2618a0318ce2812033c05104be165c0e285190b2a0db403381e990420d5c1c8406795d2019c5b441c58a323d745b48f5d15d2019e207826508562d6c7a08b6680a309a44c8825b051603343268cf705d5007e092802f00a2162c139802f0b2e13943a68b6b00a201bc033801f0b2e1d341b685971eba2084331859506ad007e561822f075a0d3c41f81d9025a07440e684f7003e27fc3008be90c4e219c3ba865f02d9019e1358051805e165c207805105e20714092874d09ca2c1c1cc8b6b006e083c1d28b9714da019c2ab81e8841f2edc19a834f17aa07445c583b306b62f0c5cb8bc7039a33820e2c26900a300bc2cb840f038a0ae43a684e5024a2c1c5e68389073209745b5834b006e083c7ab8ccf00a1))) (q (ReplayFast.packedGroup 6 0x2dc05c863b166a022c0758af9006a03bc5d58bb51772117c0788b2f07a6199c157867317520a0c142874a822302d405b80b90c762cd40758af9006a03bc5d580f1019e2e6c3a88b2e81db000c2fb84f7000602d46a740e78212129c599408580ae01a600b812880bb116c5d940598d462e1a010c49304cd000e5da80b9155a2ee40018521176e00245d8842b00423e642058d59185d008621584a509421f72004cbb900122ecc05a80b701722ed42918b8f0c762cd404580eb15f2017c0778bab08be03c401082891752167c5dd82b50b9a23443b4850b0b761c8a010c0b5016e02e45da8523171e18ec59a80eb15f203c40c7874a80132ed42918b8f016a02dc05c863b166a03ac57c845f077e03c421e81110e2d000e5dc80031762002459a8021171e00b607581728043022c0328bb508be03c40678059005a2ed422f80f100422be40768bab055e2ea40c2871f0e3a1c2c38a859f17660efc7af8db70876126c5c384ed03462dca010cbb508be03c40678f9b006a01bc0ec80f1176a02d40588aad0e1619a45988e3f02aa3f540b180d5176e2d7407f802109261884251826701862ebc1db8057042a01a2016cbbb005a2eac0768af901de2e3c03280f1176a02d402e80e70ea61c7c38d8669010a1cec59885b70a2e05547ea8163092604c2073c02d175603bc5c780ed15f22ed422f80f1019e16c47cd808581e202d4385866907e6094c598849316e605540b1813080bb2e3c0458bb508be03c40678059905633aa016c08b00ca2ed422f80f1019e0ad447d871b0e2620f44e281c7175a2e1c0a38b728013000c5d88065177203c45da80e901ce2eac5c78009176602440168bbb056a1734161402d81ca2be45da8bb901e201640168bae80b3117c78d402d976602440738b8f037a03a45d580e515f201945da80f1005a2ea4157868700b20b0a016c0531766039457c8bb500ba00b414c8561048d00b657c802d173501765da845f01e2033c332866f0e0e1c9466e847d00b315942e5832a80130024337872501e22ed422f805c8013039457c80091769000e5da8bb908be000c02c8bb3010a2cd40728af9030a1c7c3348009889a0022042cbb9000601645d9808515f203b45d582b5055e05f45dd41118cd22cba02ccbb508be03c405a81850e3e1c7433487150ce601645d580e901de03b459a8b8f15f22e8c01a8b3116ba38fc0aa8fd5176e129c010405981e22ed455682b3056a0abc5d68bbb175205a459a8ca5173608441078baf00b22cbc57c80eb041204445c7420f978213b42798483170d082605c80b1078a10a40188407187215ec77a416981ca2be45dd8bb513ba00264fd8bae80072ed45dc845f00122cd407280e7030a2be402f8b8f176a117c07880cf0e36000c4e2815502d23f545c38bb7094e07420c2c0f1176a017606784768007017c38f871b0cd220ac001807480132ed45dc845f01e2033c045800916e601840e384ac80132ed45dc845f01e200245c780eb00ba2be20b9caf9010b00d45da845f01e23342004c08b176a2ee422f81730926061437f882b0012021421e8bb2810b017c57c8085185906160788bb5019e33aa0b9cbb9037a022c5da845f01e2033c25681d901e2017c57c80850fc61f94253852e81e32ed405c8aad081e03c45db8423083a105c57c8baf176203b407280eb078a27745d58b35171e10145dd85cd0a520ad45dc8185037a1dc40b984a900c22dca0c2cbb501e22edc20e8baf08462be4026841717620f14058878901d62e3c29480ed0a5e08d41d68209175905ce5da845f0116033c32c40f182e6103c5da80b9041e27742b98baf01e2365407680e517662eac59a81850ce21bfc007420f82e62ed406780b901622ab45dd8bb9041e2ebc69a83c51ab615f42b28b230aee124c2538b7300c2071c10d8231175603a40778b35171e3f54291823716ba015c77a89ad1f0908de0d78c851e7508d605a80b701621e241cb423180c22ee45dd8bb5019e02d405b80b105aa17341188b3500a6039c3c48b8f072e0eb45d687df059508c65da8bbb0b9a0ad45dc8461019e022c70387350b71086e5da8461019e03b40728bab166a0ad40458c9b0309083e5dc8bb508c2033c20f8af901da03940758bab166a2e3c2e681850a463b3a0b9cbb5075e2ec407680e501d601945d58b35171e022c0c2867102e62eec15a882b177105ce0b98bb883e705e45b9417381d62e3c0de8172830b32941388b9a82e72ed422e806502e62ecc0728b35011603b45d580cf04e22e6c01f828d030a19c40504185819e1c4c157817d8b3e2ea20b9c0e5166a03b45d58bb508ba0efc1388b9b194a19c437f843c82a73d7c0a7c4951771051e0838dc8826300845ae411d837a2ee2088cba316b903c657c8bb5075e107c69a8bae81ab2e3c57c8fd502c633645ae40c7829e035202dc05b018e26da02dc05b0b5639e474485ad11ae28da02dc05b1cf23a244cd88d501ab183c1bf863f0f061b9c3fa40c781e2016c07e85931b89016e73c805b018e190c6e280d5068e005c73d8e9b01e3163440640d59d12016c06386431b8a39e40988f6102a5031e7448b2501e20d1c06383691019031e06a8a37018e371411b8e8881e3031c6e280d5146e181431489b71cf216b43b9865d1d6e31ec00b81111cf503560638dc501aa161474488f5002e) (q (ReplayFast.packedGroup 6 0x2ebc0018f39176901a66a5804b025a01240c48fdf034101260248068810b00ec71f404f976a013c5d8804b176e000c22e8417019e1c7c38d8669010a2ecc2268b3516622be45e5800902f62dcc5c784990376034a067c04f1762012c5db841708ba016c28c80eb019e2be2075c04f1762012c5db800902f6226c5c740cf81ba11da042c04b176e105c3858152809f02140258bb700b6146400180f301fe04045b98b87037e013c59a8bb500ae00bc09a86950e4a033c57c8c370a5d033e5da804b176e016c28c80dd0846017202bc003081e10a457c80dd019d013e21380ff16e604045c381bf01e6012c5db805b0a32000c01781350d2230d4354866b07de2e3c61b8af91662108c5da404b955a04440258105009e2ebc02b80851a0e040c35a8cd70a862efa027cbb501d600fe01f8af880972ed40758af900962ebc01fc03f01e1012e0278111078a109404283e50202012c5c3411180b603ac57c851917622ed41d7845d01ba11dc05c871e820b016c26e800881e3016c076c51900063e4479c40eb82fe002202ec44d00ba11da074cbb515f2108c1d784a7176d039659880d11865035657c800300f1034e383868d07da004409a40cf889a314c5d9403581c2000c01a8d2e80f70384001807a8177355407d40b995f2000c656404b81fe2dcc0df810502060f140018aad0abe1dc461787631dea11642048bb3176a2ee424984a509e603ec5db86950a421bcc28a402f892e2ee2016c0031e7219bc392866b0e4e13340e28493185a2eca003c017003e0542001cbb502aa00040168b8f0096001c00181fe800f001c0168b8f02aa073c0e6834f0172382c2cb8591002e067401740b9805a2e3c0e68b73000e055457c816102b214ac5ae8caf1e6e0492001c04b0a32000c5d8845d000e00b45c7815500022ab40fa80b115f20ebc06e80b9195e38145ae801900a6056423b8baf16e61c7c1dc814d0e16124c1f640b9955a00040aa802d171e012c0fa8ae281632b8c481404b80062ec40328007005a2e3c0aa80010402080c0db81cb039e0e645c38bb9175a023402589031a520a144de8baa8097000c5d8802d171e00040aa8201039a2dcc5dc849b03962e1c04681cf175a06dc61d820314361174032800715f20ebc06e815916ba32bc69e82f7175623441598bbb0d0217243858f9e808310dc7054003800e0554001842f1c15000e003802d171e05545568af9000601045ae804f195e012c0588161089e3654616861d03b618e429582030a9607c463540b1809e2e4c0f88c428097001c0168b8f00822d740278c1f15f210ac0b0404195f2000c5d7802d171e05540ac816716e62edc0e684a7085607445c38aad02a208bc20f8c2d14022ecc5dc84fb09e6286428481e88007001c0168b8f02aa0004556800316ba05640b38b73176e073425380e7084a05441178c2f1dad000e1e28155195e2b8c06481cd02c210946ad800309421dc2003c00102aa01045d7800716e62bbc57c815900122d72003c041175e02c457c8007075e00b45c78b3502aa012a058c15500022bba025c1cd007e00040254007805a2e3c058816f16ba2cd40aa81d1170e06ac0e6814d01e601045d78007084a10a405c8bb6800f30b45dc8007176502e60b38af881632cd40208baf01622d740168b8f02aa00045778af902ce2edc25383af047602d60e6804a816301045d78155002e3102025c03519a214641004041966a035c0aa80010082103c208841f17622be4138808904e62e6c00e8bab051a32945ca86791776195c15a82e480832cd40258af9008200fc4fd8cd10cce19cc2808de280972cd405a801d009602c45cd40b796662dca058c0d702aa02c41398bab194a19d433d870b0e4a339c5dd8b9517621174381826708ee2edc249851909c502d659a815500020224058c437085e2edc3818bb0807f117c5dc402f824a2d72016c02f16e605540ab8b5d005a2be4024800102be02845db402f805a2be40aa803f020e2ed4017805980022bbc5d781d1092636bc21b827104e62ec47058b9b17562cd414689ca805f2edc0b2802f16b900fe0168af902aa000401f8b5d02ca01645db40a38002016602c8019014310dc0444059886e2ee45ae800115de2ebc0228b87034a2ab46088e0b17362cd406980bb176609cc5d587811a1a2eb433881d50296053470982f3176208ec2cd8065138a0ad45dd403f805a2be40aa80ff005f005c093402d82c62d740aa8009802e0492001c5f50be22f62000c0b1016a000c2f88009171e000459a80e515f200b40aa816301aa2d74187804f005d00b60008b3501ca2be402f80e917562ee40048b8f037a2ed429180ed08be000c07880cf016a3334332866b0cde1aac3928dad03de1d4c5c382db138900065dc8009171e2ed4291845f01e2033c04584770e3a1c6c39086730d5600b40f6809f000200fc01a882b17362be41368bab05ae028a016c02d16ba00245c780ed016a069c02c402d976a2ee40048b8f0a46117c07880cf007a06bc762809e8013000c05c80b5016e18ec0778b35175600241428289175208641414009801219d405a80b7017218ec59a80eb15f200d406780a0801304445ae80b5016e02e431d8b3501d62be45dc800301e219a4598815902ce2dcc5db80e717620024016411181da2ee452e8b870386000c0888213016a) (ReplayFast.packedGroup 6 0x2e4023c71f00b901065dc8009092a012c24d804900d62eda01ac179176d005600a8b8f006a2cd401ec00916ba06bc0084035802a2e3c5dc81bd176a00545c78bb90a46117c04280e1006a2ebc01e800300022ab40f78399008201a4332871b1e7211dc23d8af9081e172c02389031c161a0c0ed84d90d9101065da8015171e2ee4291845f01162ec4070803d008230b423b842d00f62be2045cbb5006a2ebc208845d002a2e3c070800916ba000c5dc8085037a148c0f58477034a1c7c03d8b870e162be40258266810b00d45d7803d00061aa4352866900d23ce457c8085176210b461640858d4a01a40208003006a2ebc35486691e722be43858bb9002a2e3c01e800904ce012c024811f00d7028c5b94041806a2ebc2078411185a2ec200ac03d176a010400a8bb1085630b200ac003006a2ebc00a8af91e7219bc39286650e0e19a406e805f008200f466f808516e601ac0e68b87011a022c0e18bb88117117401a8baf0132000434082ad019a11c45dd85b10271021601e8041010a000c01a8baf002a2be479c86650d1a033a042c00916ba03cc07a80b6802b005459a803d0002011c0c080a0808300d45d7803d000601a43328f3915f206040204069892600d45d7803d0e0e1a341338bb1009e2ee2020c015166a010401e4015806a2ebc01e800916ba01a42498015030202145d88bb50022035c133845d082206ac3858b870e3e33bc7974085810a035c5da4085807a01a42538b73177211bc249800916ba02740d58b87176a117c042401580d2124c04d808b007a00245ae800300022be4068809f03562e1c05a846f079a129c00a8bb916e60ab407a81c7192611b47f68bba816b2be42498035175e00240018bb11bca0a2c33287070476347204fcaf901a200245ae8035175e0114001809d1bca039204ec06900122d7401a8baf008a027c01e406980122d740348b8703560042034c03d00d62dcc5dc81c700122d7407a8061011600d45d78045000600045da80d700d2117c5d8846f185a0054207842d055a31bc06a406988221174401849b0d2a1c4468e4035807a00245ae8003089a2cd401a806917622ed400880d7035e06ac5c78b8718462be41d7828b0cca01ac5b9811f177101ae0838b32807b027405d8b3500d62ee401e8b87176e00245ae8003089a2ed45d7841d0a4202d426684cf0926125c312802d16e6097461281a5171d02d6290845f083a00245ae80f700061cc439787330d121a3438f8db302b611dc0d28b7301c62e3c6a08baa813b02ec59a8bb9176e00245ae8bb1092a11345da8baf04ce3e0c603406b977202745da403d977200f405d8b35176a02745db8003089a2ebc20e88db010e20a201ec0bb166a2ed45db852108be00245ae844d175e107403584770e3e1a4401e406b976a2edc04e800916ba148422f800301c22e3c05a8b73092e13fc035409d95f2037404e40d3976e000c0008175011201347a88bae817700245ae81b5002102d66158d85184902765db800916ba2be401b8003176a108c290845f007500f60ad8d5116e500861278074802302d413880b5173600245ae802101ea2dcc0088bb5007a000c000827315de2eac0bc8175051a2edc5c78529023a027205acaf900122d745da80d7007a000c6814021976a035c0048b5d007a000c68a4011976a00245ae803d00062ebc6988de315f219d4385868b002210745db8021023500465da8baf000600240088b5c804300245ae80f501ee2dcc5c381791b5e07440108bb08023378c33a868b01ae36cc0088704813f2ee40278c310d1d01a62128c2c809f00245ae80030926129c5308b72806b10c4249800916ba000c01a804f094e2ee45b981c717a21a3c61a86730cd62cc457c8c2300d100d65da803501762be201ac09f006a02d45c7403580122d740d78034816b124c5d8809f01ae000c0048b5d007a01d422e86650e0e0fb400880d316e605dc5d8845d000202d2069c0030e1a30d4067c803177102ee2268b35013e2ec422e849300122d74000804d011202ec5db824502ea2e3c5d18c83113502ee0048b5d0006308c0bc8b8f16e62e8c0dd80d30ce1027e2498bb100122d740008417075e2edc2268c2315de2cd45c7817917462dcc33a86911e75013e2078d95078e2ee405d809f009d02ee2078c2d0926365423783c7089a2ed459a80d708be02145b980e9013f013419d4085811600245ae8003000203d40e38c9317a20ab434780150ce601a65d18b8e809f2be42078c2d092600245ae803700062e1c2268bb501d22cd406b8b73035602ec04f404b8926126c02481d116e5012624a849b03e62eda016c02d084e3b5c35a83c500a60cea01dcd1300e900b65da802d175e2ee422f80ed15f210b401d403f9e7233540e2402d975e2ed45db841d0a32000c016842f007730b4227402d95f23ce4016866f0e4a071444a8bb28013013c5d7800916e62ed45e5803e8013013c5d7804b176e000c0248101170e01a40048af900760354332868d005e03ea004c05b009600240bd852e80d3013c5d7804b176e10745da4049809e2ebc0258bb700d210840244069825a01a45c380cf010a01260248af8810b2e3c0278baf00962edc02d8519000601bc04281890cd61aac1f786b71669033e5dc8069170e012c5db80030efe30d433580cf15f205ec00440cf809e)))) (q (q (ReplayFast.packedGroup 6 0x297a052c6290c0a32d45258cb5014a18b425b8cb50c4a3abc05c8eaa814b147c3168cb512761d7405240b9828630345ce40b780b61cfc31640a181421752035c5e70bfa29fa012c06b004902d6035882a816301ac63940af80d62c5a055c06b1b99028e035867c814301ac1c2409f80d602ba04ec06b0cfd026e0358712812301ac342401380d6004a047c06b0ef502360358ca6811701ac638408980662b0a042c01712c501ee00b8872806700cc54b40758bc2127a039c367049501ae039806b196a203a039c76d002e1b9c3e98d2d0f8501ae407806b0fb21f4c039808d011e0d84375878b1dda20042c4880880e720142c9880880d7016c404804d09b607c426f87c30f2e1ed408b87d31aee34b2034c01712b10196092819d009d017617d805b19ea192c2ec81e50a65016627584c71585015e04b8099017a02fc7164053813206a2027ca970c71004641c8011115501366c2805a8097005c4b04049802e25a2023c82f1cc2350c429858910ca217c3058047108603e44254047807a18f43a2850d07ae312c42c4045807a3882020c593141500fe1bf8eb0804b32d43b9865d0b5a0e4472889311d421404012403d8a7216b43c187850f0e1d1c3a0865d15ba0cdc20885ce8077184c2d6837b1c3d00d6314876d0ee61b1432e802f851e008c75b402d805a089c16e8293005e06d4190402f8dae1bdc0d98ade805b089c36386c3189e1bec0f3832080570bc41b387fd00b5009622f82b301c607f2010c54503c1005607e800d00b5004608b89408013181439b856c800f036c1068039192d000e1ba8390800300040038047084e2eba000c00115f200445d78003083e2ed2001cbb9004200245ae800115f200dc0038003002a0ce402740158042000c004801116ba2ebc4298001030e04f47c5801517662ee423283bb15f200dc1ed87010dfe10ec6db84ed0dc62e1a010c011175e000457c80151766000c5da8bb9083e3ce401f8a010cca1414090401180022be400383c50022124c2028bb508b22ee40108bb7084614840124021800e0f140088493080a3a7c76b8035171e2ab401080e702ee1f2c1178c2e80432ee40008af9176a03745dd845900122d7401b8015176602440018b73038e00845d582b5191d00865dc8b73038e000457c80dd17760324065805f006a2e3c00a8bb3012200245ae800300421994334868d1e1a0a8c5d683351b7900860008af901ba00245ae8037000601ca008c01100022be45da80dd002a2ecc00389dd1776119c0048b5d006e000c0108bb7084601d4337872508ee14845dc402180022be45da80dd00122d7401b800700062ee464c804e802300445da800700022be476b8a0108462edc2c484e08023001c016801508a62ed400a8bb3000e27745dd846700a6341c28c800115f200d45c78e05004a076c2118d690a562eda000c011176e001c0108429006a2e3c000804d011205d45b9802f00122d7407a801517662ed422d8091000627741398bbb17560ad40718c93038e2ee2010c015089d00460038035171e005421681811846382c2284007800e00f45d88035171e00545d9800916ba000c5da8011184a2be41d7803701ba0082008cbb5000e00d45c7803d039a2ec400a8bb300122d740008aad0a3200ac0ba80b1166a004406b84b30356103c5c3805901a500ae5da801517662ec42318af9075e0092003cbb1000e053c5db402580122d74001803701ba00ea003c493006a2e3c01e81cd001200045998177004a042c0848007005500f600a8bb3176200f4347871515ce13b45dc84f3170e00d45c781cb033d00f65d88b7300122d7407a8003019d00d601e8b35008e2ebc0228bb9176a148c0ec803500c2017c0328b7315f22ec470581790a5e09cc4ee8bab1776173440d85930b0e163440e8ed7053e03f440c403597722ed429180e1002a2ecc23281bd012200245ae8003006a06c46794035807a2cd40238baf00922dcc025803513ba2eec15a82bb17562c245d44035808a00f459a8bb5176201041d78417006a382a020c01517660efc334870b176a03840048b5d0006030c0208f1315f1012e01e8b35008e2ebc029809317722ed429180e1037a00545d9800916ba000c00086a90e3e07ac0f78c27034a0b6c0558b8717560a5c14e81070346098470b84f480932ee45da852301c206f40048b5d000601245d580570b9601745dd804b0d221aa4103404b80122d7407a8047175e01145dc800300950176156803d166a000455682c105762eb45d48297074e0c0202bc00916ba03d40238baf17722ed429180e1002a2ecc23281bd000611ec38f87210d221aac79d813302b6200c0f78493066a2edc5d8839906ee356c1fd8bac809300245ae80f5008e2ebc0228bb9176a148c0708015176611940de809100060a045dd804908f61c7c348804b9e76200c2498a13176101260048b5d01ea011c5d78bb9176a148c07081bd00060b6c0f789dd0d522ec43488802808f005475c404597722ed429180e1002a2ecc232800916ba103c0238baf008a0eec5814047808e2ec401e8b3517722ed42918056808f103c01e8b3517722ed429180e1002a2ecc1df804b175e01245db849501861c2c023404b802a2ecc1df8bb9176a148c0708465000600fc23b8af90e3e010438580c28093103c01e8b3517722ed429180e10866) (q (ReplayFast.packedGroup 6 0xe601b8665000e00245448ac100020ac402f8038806f003c544800b00aa1cb431b86330bfe01dc01b80d0809f017c31b8633138a026c55281c71a962a6c02781d1006e124c069808880ab010402d84dd1ee900e655380b51589007e7ba805a801f2a245608419083e003c55d87a71579003e003800b04e900260058ab0800f2b04132800b15121cb400f85fd0bf61664207800918022ac45558007155d00262fe85fb0b32103c124800b04b62ac45558d3f0cde1c940078009050e2abc02d851911f62b1c76f845908ed002669f866f0e4a199c35686650e0e00e40058ab100aa00e40058ab10bce17345638fa11dbe167c2398abf157a337400480830a8208aa007c5fd0bf616642078aab1a7e19bc39286650dfe1c1c01c800b1562095c12d85e70c66307403280550b9a2b1c76f859f08e6016455f8abd158a003c7af8abb092607e41c140658bce0a1453940558f7202b423c401f951215e42c580cb0081002e0678055003e002c61686b51ed6113a02acabd003e010420c8ac0803f007c04b85e70132169a00fc01f00aa016c3198cfc80ab01542f285eb04d2019455c835110d501961628ef080ab007c0fd85e5074a0554207800b0bd617a455c8065151209a4137835100022aac105803900f21994645824d1536369427b8055158901960ba842f086e05ec54d8abd15861264044401f801617fc06a80c9003e0192064c0ef019207fa06ac0cf04d217fc09286370c6617ec06a88631066035c02782d50bfa179c2f286330bfe37e44108e9b121e0bd44c58dbb0b560d5c0c6853481af17ec00584e50e9a2b0a06ac5ff024a002c2fd80d709ca1d345548163153103262f285eb039e07341a9806480b317a454840558bfa17ec02a400b8bca17ac02c80c900160d42067c2731511002e02c80cf0286002c24985ff01a9002e00583a500b2033c25380e51df5033e06480590bca17ac1aa40c980b2097c067405984d2033c2c5804104e601940aa8059158101962fe86370c6617ec2ff80648017033c2c3800a80b309bc2b28a8900022aac06e841919962af433285731916383c563400b819e162c020827304d2016406d856509262b04544800101ba106421180c9157a2b0c55c8573094e2b1c54d84610015032657f8db480b3032406780db01ce07540e981cf04de162c13980e90bf617fc02c8a9b15562a245538aa50a32057401c80d90fd2218c4198c81034a2e82074c0410bfa05040c185d715821004544841f1fae2aea073c2e90729032606d80c881cb162c06740c98bfa17ec06440db81b6052406785eb0615036e06785eb01b603bc12f8c6d03fd036e02d80d78c6614ca067c5fb0bfa033c2cc83f500b50356092808881a710c42158abd158222a455d40d1824a013a067c2731512165456080410846107c20c8ac315762af451e8f6b08a5033654480cb9582106455e40c982e22ae205fc60d06fe3152020c0bf141201040cb85cb0aca35c42f981e0816314e42d68dc707963af47f387850f0e037c05885270e821af419b87250d65030e77682b70f1502fe2c480be8083010405fc05b141a17440068a0d017e030c2e880171416281c06488e11126232c45d80ab1ca6000c19788de8193005c4af8a0f007a029419f89c2818702fc5038a0d01fa02fc50680c300b624a40cd8196818702943b68017140e0ed44af40bf8b1a02fa060c22d012102fe2a2858503c2065a046c1c70936023205ec23f032902ee16388731cfa3a2a009c5410a7e1ac400940b789fe23aa057c56900010286105808e813f06b437240919cae35ac236837b060a1bf436e8661073a0e7c7368c4701be06f4057403d802e00f404889ec807b256404f89f30bba08a44dc80b7007a27bc12f809f13e602943b686d7119a04543738747197606b42c58d6313c600041ec83c2813f00f42c489ee80d300f44f78589012227b449089f31cfa01a2048c951007b02442d5803d13da0d647484091812202ec4f94091816e02943b9865d0eda1b9c36b89f5072202844f88e5103920cd43ea89b9070202f449089311d420b7c22f80170122027c4ac8c7918fa3bbc6338307044a0944110828700120d8c29f80f7032203040cc40bd937202dc052876d0dce27d401e89ed002e25647778c67119a010c18382850fb607744f48c7717ad02ee01e858f13d900f64fa80b7014227c405589f3007a165c4f140b18c1616b429c87390e7a367c128856c815716b429c8335014a002472889311d060e443b982510e7a197465583371d42117407180aa807b02844f885ad0a7202dc3ea8017007a01144ac863d0392016c05d89f3014a00244988e9b0ee60af432e80b11d4102ee05089f1007a18f405b840f002e25642b286451b26368c26989e707d614344f48233024a21245b340b7817a27b405b89ef0176278c05089f113ea1f9c02240bd8a8a028405b81e11d2102de2c489f30b0a02da05dc5910b2e27cc05bc0fd13d9028602d858713de164c4f9801712b202846508307137102862c989f30b1a27b407e858d13da005c4ac8223045202ec2ca89e30b0e27bc2c989f30c0a14e43ea8335016e1db43b986d70e7a39542d588cd137227d41c880830ad604541c083e9014102ee2c680bb0b2627ca05dc017064e27b205cc2c710e60ed42c28e8a814b18b465a80a51a1e18a430386050b16) (ReplayFast.packedGroup 6 0x166202fc45305a6113a018c8f5088a0bba012c015000215541688019063203f4052876d0dae1ddc00d8285007a275c65b8cbb0446208401282b70f6100a600d82f5042e00a402d8e55028a38e2014c01500320c64000862500b6192402f833309ce14b2000c01b0b2a000402b82fd088a00a458e400181fa02943b680190002044c36b8cbb13ad0006000807d01fa000403d80930036029c054812300ce075c0184067810e04ec0c1818709ba383410287cf00ce228a03ecc3f00b501ee00080fd0036048c043805b04f2137422988cf00a501160ec82d5008a0e8401e4001800203f4052876d0dae006418f85df19761d1c2ac83d7089e11144eb40018036165402d8cf504f2006418c80fd014a1dac604898b104202ac3018fbf03ae000402a847f1092177418d81230bc6123419489d6805309fc7db4019802e006404a80970f563f3c0144019802e03f400d812300f600641fe887280f701ec01880a91abe21ca03dc8f510e5006e00a801a80f30dcc1cf81b906bd016616d83708037016c00b836b01fa02943b687470aaa01ec2ac853700be01e405d84451cfe0784166861f003608642c5805880f7005c2aa83d700f3312c05d4077856a022a039c2a700c101be052803680d7382c03e81f708ad01966fc80111f7e1b6c487400180020cb2030c0010f81017e0008d8280b300041e44055800230f2022c0010755010e31588bc807f32e44d04039847200de0198017006e00e402180450c5a1db43b58c09007e002c67c84ff0a3e275c05c8d8d11d500fe2a2803e808b00cc2a28037007e010402d84bf0996005c01c851f196a1dac3bb8c0919f221cc060803d17ce098c68240438066005c01b80390a8a3e4c1ef8195151e010c005805b00e621ac022896f11e226940c989d4808b32d47f5876b0eee3024022404f92de23c472f89d4808b002c02d8cf909fe21cc28f807301222332021c00103c21fb462d827f0ae200c4246848f021a35e201cc037006600e4476403f8b0a078201cc5850a8a078401440378b1a00ce07e8033001300244ce4033808207c401980fd171a00dc3b686d71bf20bb201bcc611f1900ce68c805a805313fc0054025996a1ddc37e876b18121db43738bfb1ca6208c5768cbd0006070c15d80df08da1afa003c375000e394a007c5910081002e007800b1d1d007e1bd86d709dd002e02d800b09be1914296400b80162f9a007c07b001e00cc052851f11ca0cfc4eb400b8052002c020801f0b2223da00fc029003e002c28f8041145a1fcc2c68583146200945174029802e21cc472801f01fa147c052877700660adc4e4401f9466002c2cb80408017005c439800b1d1e23947d684cb1e6a2722005c05b1a86007c01b88f30982002c02d840f02aa1624087802911f100de0aa8017024a021408b801f00b600dc50e84c116d500de3228d9c803f007c01981df11c900ce0058e90803f002c0aa801700b6134c0928085003e103c5a987c900662ba46118dab15c20c92019c40f00de370c7ce813680470114058400b80b60034005401f822e2392005c00f00163a3a00ec07300b5003e007851f0c0633e469586e90f0a275c1ae8023007d003e07e8a2c8017002c026805b09a63412005c04d00b6137c28f807b11ca266442c830518a21b5436f80bf1391002619a80fd13da002419a80fd1489002619a80fd0c12002400b86290ed61ddc6048091113a13fc14d89728013016c00b837b1fd618246b381d91c720cd407e890512d606c45d040078c060e446338eef0cb616d4021828718ed0006003800f1796001c0058087000212dc00485e50bf617a4217858b04d62b1c55e84b10039003e003800b010e000400485fb001e124c217858b04d62b1c55e801d815e14ea007c0330001002e56080410002105c20e8abd001e2aea000c009001618cc2ec8001000e17f42fd801d0b3209ac1388565003e05e4561401d800e10dc56140018012001c00585fd0c6617ec2ec801d086e166413582710aca00240058aab158e2a6c5628ac11562000415a846d038e038c050401f800e002c7058aab156200041f88a94803b0074004800b0c6617642f285e915ae2adc55184af0a5a2b545698ad1056a11b403081c70b9a038c52a84f5185a103c051401d87ce002400586330bb2001c2f285fb158610dc135806a8013002402d400f800e17f47b64009801e01040058ab11582038c00480070bfa17ec2cc826b04e215942b9800115562af415883f10416117420b8411152a023c5618abb1c16308c0bc8aa703762a6a007c0070c660952004c0070c66002421b800f157a3fb400e8dab0a65003e0038009086e010456084111576308c71c400995822b0c00780091579003e00389dd085e2aec20e80408013105c0044007951200e400f800f000e002c31985d9009e2b04004841f006e27740654037959e129c01b404f8bca17a455082cf0bae01044ee841f153900e60038595003e003c003800b0c6617642fd8f9900722a0454984e7047a138201cc0410c6617ec3f884e709c214cc0bb8aa108322a7a00fc007001618cc2ec85950082007c7cc80cc806f2b2c56684191515007e00580070b2a161c09685d71b2a18cc2ec89dd089d003e25b801e80131654020400780162a24396800f0082002400380551582000415880370cca00e4562845f009d))) (q (ReplayFast.packedGroup 6 0x4401080030b2e0004249858914960014005821d071e0702001c00b0002008401e8011002e163c2c985970b12002400189a1133e030c4bd4003801600040108011002e001c2c785930b2e137c2c480090c8a00f436c800b0002000c2c9858f007a008400880170b2e162400481b1035a2a1c4e84003801600040108011002e001c2c785930b2e137c2c48009007a1914009801f18ae000c0d8809e80270dec002822d0b5a00ec59f87830f0a316403186d70e82315c08a8337023214e40094009801600f44a0896b12d2259c002822d0a723f6a003c0010b2e00042c9800b002e0084306803d00220064011894110660dec09781df000e00746f583cb0a22144c37c86f50d321b84604816d06820cf472b8009061a0afc04740238022005c00c80250016000401e858f004500960058011004200f40ef81170016000400b812509262d4c3e587c916922db424d8b670b12102a00cc00b007a00644b540118002002c00b8021007a016c6c9801112de20cc30681df0016000400b896f007a16242c9804912d616b4546894c8023002c000801700b6364c0928021092600f400a85890b26165c00880c5131608745b340118002016c008802390ba00b402340118016077c08b8b531a761f242e4840b16d2014413980108043002c000805b003628a401e8021132e008c512801712c216244e380c31445008e005800100b628a401e8ff109be215c74b804a8043002c0008a29007a005c6c9896110ae045c78789c68037350c000401990c23a5c4d040158b1e0002005c05b0002006c005401195d200545b3400f8b120002006c5930001002e2c7804d09a6165c2c48017001a04940078b6516d200640058b6701022ba2007c017024a00342c48597009a134c76b8b6716d20054574806b0255003600b802303f6003c2c98017004607ec0068011104200841bf80428043005c01181fb001e16247df8021131620841ab860b0c7e1e0c3c287470e82287c2c78df90a722b7400c83368047005c0008589009a134c00d8fbf10420034008804300460dfc419805d1f5236343c286e10c2a2582011c001003600343268b4d002e16242c780648043005c08985970072003a00ec0751701006e26f804c80331044020401588320102005c41f008100260388040800f1304020400587d60102001cdd7000d000602d80150012001402a800b00060084000803d000e031c1ba80190046006a00cc0150012001c0638019088a13d42fb806d1ce1002e02d80150336001600a802111ea001400185950165001600e80210002002c004801500b6001400380c700320034016803c8017005c00540218b1a000c2c285cb00420052000c0011485007600089368037000452440198002268a00ac0011d1d003e0008f5c801700044b6400980022942003c00113a5001600088ee80072934000c00f001200a40138009001e16440208007099608e403787770dfa1dd432f87730e7a1db436b8029066a16342c28031007a0014005800115b60c7c2ef830913a2275445e89cf05c2077c7008e51066e05ac1be850f0119000600380090b1a16140008031002e20841ab8002800b003c0048005047238bc0ee4003822e000c45e4007801e002411c80051c5e00040ee8be68003003c000801d0032003c000823900de1db437380050c6a38bc00b80070a8a24240ee800b055209dc0274007807a003c00080050c6a08e430180070722196c2d582d51ae6242422682aa800f00f41ba800f000208e40028e2f03ba275a000c001148a1fec00d89ed000e172c4c78603001e0a141c88af31ace196c23681bd0029006e015800e8033003c01585910b2a001e0008a4113da00045228031000e2732007c05b00121634018800f101624e452789d5060e0064052876d0ee61ddc36286d70dce197437e8cbb0b0a292c006806900f22b7c02c8eb70ba616ac2d780e11eb6026c13b867117460a4200cc00f0062002400d82411349003e00486030062003c01e800d0036087c64f8024801f0024547858d001e00bc10f80191f260d342a280bd008a01842c28037008231843b5872b0ee619740f0800b006602dc2d6849d1d6e24aa019ca47093a2892017cc610ee619743b686c500622d544e88009005e247200cc0090062180c00d821f197200fc01a8914801f00242c680330032003a01bc591001100660048545017a2a3c30184cb097e006405287730cba00dc10f85851f260d3402280611256288c0f18a24808b00242c280a50ee61974018854904ee394c4e7891d03c6274201bc0a50eda1b5c0048545017a2a3c0188cb7063a0c0c01b8073108100de004892b006a289200cc0091342006c00c8914806700c419a82410037164401b4009800200cc00480a50066005c00d403380b60034000805b139a00cc0188001148a005c6fc8c66806730fc0194039810e13740c54031802e00044b380170b0a16342a281e110e500a62c88038804b39b465b897a80370004522803d12ce23a419f89cc8033087c01a401581be01da000c0191b2e005400c8319000203f4052876d0dce1b5c00d85550062002c01e89d71976044c0128b8511ce16ac13b8003009d009607e8025003600a402b8001014a1ddc37e85550c4a017c220805308ae0f9403f859904be09d43e88045027e060a029c1230152014c3c4813b0616) (q (ReplayFast.packedGroup 2 0x54007801b0026005c0008519000a000c004800700220de43d8882911c614e400c400580b600144784019866e3f743aa87410a26143428886fd0ebe0b847f786550139004e02d80130a59001e00388ea8003136c000401789be0002009c6450001002e005803c8023001c476400991d2001e02d80058002) (ReplayFast.packedGroup 0 0x6805b0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23459 : (runProg 6 (evenMask 217) (s23459,get4 s23459 0) p23459).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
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
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h64 h78 h84 h92 h93 h102 h104 h106 h111 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u118 := (R u126 (R u117 (R u102 Z2806 102) 117) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s23459 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4571 u42 42) u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z806 u78 78),(R (R Z5663 u42 42) u106 106),(R Z806 u78 78),(R Z806 u78 78)⟩,Z1805,Z3018⟩,⟨⟨(R u84 Z183 84),(R (R (R Z4927 u42 42) u78 78) u106 106),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u117 Z1062 117),Z5962,(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R u57 Z2095 57),Z3385⟩,⟨⟨(R u65 Z418 65),(R Z5040 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1232,(R (R Z6841 u28 28) u92 92),Z1232,Z1232⟩,(R u62 (R u46 Z2364 46) 62),Z3632⟩,⟨⟨Z590,(R Z5425 u93 93),Z590,Z590⟩,⟨Z1568,Z7298,Z1568,Z1568⟩,Z2665,Z3881⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4735 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z869,(R (R Z5755 u42 42) u106 106),Z869,Z869⟩,Z1833,(R u121 Z3060 121)⟩,⟨⟨(R Z270 u38 38),(R Z4949 u78 78),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1119,(R Z6214 u104 104),Z1119,Z1119⟩,Z2217,Z3446⟩,⟨⟨(R Z487 u78 78),(R (R Z5237 u42 42) u106 106),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6892,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,Z2459,Z3692⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z5470 u42 42) u106 106),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z7524 u28 28) u92 92),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z4046 u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4816 u42 42) u93 93) u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z908,(R (R Z5776 u42 42) u106 106),Z908,Z908⟩,(R u117 (R u102 Z1900 102) 117),(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u71 Z327 71),(R (R Z4972 u78 78) u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z6550 u28 28) u92 92) u104 104),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2251,Z3521⟩,⟨⟨Z526,(R (R Z5317 u42 42) u106 106),Z526,Z526⟩,⟨(R Z1364 u28 28),(R (R (R Z6996 u28 28) u92 92) u104 104),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u57 Z2522 57),Z3757⟩,⟨⟨(R u7 Z719 7),(R Z5519 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1674 1),(R (R Z7645 u28 28) u92 92),(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u117 Z2854 117),(R (R Z4274 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4865 u42 42) u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z969,Z5814,Z969,Z969⟩,(R u7 Z1987 7),Z3339⟩,⟨⟨(R u7 Z343 7),(R (R Z5001 u78 78) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1202,Z6719,Z1202,Z1202⟩,(R Z2289 u106 106),Z3575⟩,⟨⟨Z555,(R (R Z5373 u42 42) u106 106),Z555,Z555⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z7118 u28 28) u92 92),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R u116 Z2602 116),Z3829⟩,⟨⟨Z771,(R (R Z5586 u93 93) u127 127),Z771,Z771⟩,⟨(R u102 Z1751 102),(R (R (R Z7751 u28 28) u92 92) u111 111),(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R u57 Z2947 57),(R (R Z4474 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4583 u42 42) u106 106),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z811,(R (R Z5667 u42 42) u106 106),Z811,Z811⟩,Z1815,(R u57 Z3022 57)⟩,⟨⟨Z189,(R Z4934 u78 78),Z189,Z189⟩,⟨Z1079,(R (R Z5990 u28 28) u92 92),Z1079,Z1079⟩,(R u121 Z2123 121),Z3413⟩,⟨⟨(R u65 Z427 65),(R (R Z5056 u78 78) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1245 57),(R (R (R Z6845 u28 28) u92 92) u111 111),(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2407,Z3644⟩,⟨⟨(R Z597 u92 92),(R (R Z5433 u42 42) u106 106),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1584,(R (R Z7355 u28 28) u92 92),Z1584,Z1584⟩,(R u116 (R u84 Z2701 84) 116),Z3885⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4741 u42 42) u78 78) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z884,(R (R (R Z5760 u42 42) u106 106) u127 127),Z884,Z884⟩,Z1848,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u102 Z292 102),(R Z4953 u78 78),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1127 u118 118),Z6334,(R Z1127 u118 118),(R Z1127 u118 118)⟩,Z2230,Z3471⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z5248 u42 42) u106 106),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1331,Z6925,Z1331,Z1331⟩,Z2472,Z3699⟩,⟨⟨(R u46 Z656 46),Z5485,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1646,(R (R Z7568 u28 28) u92 92),Z1646,Z1646⟩,(R (R u117 Z2771 117) u125 125),(R Z4059 u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4828 u42 42) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z917,(R (R Z5781 u42 42) u106 106),Z917,Z917⟩,(R u117 Z1911 117),(R u126 Z3304 126)⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4978 u78 78) u93 93) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1167 71),(R Z6582 u104 104),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2261,Z3531⟩,⟨⟨Z538,(R Z5326 u127 127),Z538,Z538⟩,⟨Z1385,(R (R Z7043 u28 28) u92 92),Z1385,Z1385⟩,(R u121 Z2542 121),Z3778⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5543 u42 42) u93 93) u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1694 65),(R (R Z7690 u28 28) u92 92),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2876 u127 127),(R (R Z4330 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4869,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5818,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,(R u7 Z1995 7),Z3353⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5015 u42 42) u78 78) u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1209 84),(R (R Z6738 u28 28) u92 92),(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2293,Z3593⟩,⟨⟨Z564,(R (R Z5377 u42 42) u106 106),Z564,Z564⟩,⟨(R u126 Z1544 126),(R (R (R Z7132 u28 28) u92 92) u104 104),(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2632,Z3854⟩,⟨⟨Z779,(R (R Z5609 u42 42) u106 106),Z779,Z779⟩,⟨Z1768,(R (R (R Z7763 u28 28) u92 92) u111 111),Z1768,Z1768⟩,(R u121 Z2952 121),Z4494⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4594,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z843 65),Z5672,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1819,(R u57 Z3032 57)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4939 u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z6010 u104 104),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R Z2131 u106 106),Z3425⟩,⟨⟨Z436,(R Z5208 u93 93),Z436,Z436⟩,⟨(R u121 Z1270 121),(R Z6851 u104 104),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2418,Z3651⟩,⟨⟨Z605,Z5441,Z605,Z605⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z7444 u28 28) u92 92),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,(R u116 (R u84 Z2708 84) 116),Z3986⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4785 u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z892 84),(R (R Z5765 u42 42) u106 106),(R u84 Z892 84),(R u84 Z892 84)⟩,(R u116 Z1858 116),(R Z3120 u92 92)⟩,⟨⟨(R u71 Z318 71),(R Z4961 u78 78),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),(R (R Z6494 u28 28) u92 92),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2239,Z3495⟩,⟨⟨Z512,(R (R Z5271 u42 42) u106 106),Z512,Z512⟩,⟨Z1339,Z6939,Z1339,Z1339⟩,(R (R Z2503 u110 110) u111 111),Z3726⟩,⟨⟨(R u46 Z665 46),(R Z5498 u127 127),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R Z1655 u92 92),(R (R Z7590 u28 28) u92 92),(R Z1655 u92 92),(R Z1655 u92 92)⟩,Z2832,(R (R (R Z4081 u42 42) u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4837 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z942 u20 20),(R (R (R Z5788 u42 42) u106 106) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,(R (R (R u102 Z1972 102) u104 104) u110 110),Z3319⟩,⟨⟨(R u7 Z335 7),(R Z4985 u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1174 71),Z6638,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2273,Z3548⟩,⟨⟨Z544,(R Z5333 u93 93),Z544,Z544⟩,⟨(R Z1389 u92 92),Z7061,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u121 (R u117 Z2550 117) 121),Z3787⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5548 u42 42) u93 93) u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1701 65),(R Z7727 u111 111),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),Z4362⟩⟩,⟨⟨⟨Z159,Z4892,Z159,Z159⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5836 u127 127),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,(R u71 Z2019 71),Z3372⟩,⟨⟨(R Z386 u104 104),(R (R (R (R Z5020 u42 42) u78 78) u106 106) u127 127),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u84 Z1219 84),(R (R Z6783 u28 28) u92 92),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u46 Z2302 46),Z3610⟩,⟨⟨Z574,Z5390,Z574,Z574⟩,⟨Z1555,(R (R Z7192 u28 28) u92 92),Z1555,Z1555⟩,(R u116 Z2644 116),Z3861⟩,⟨⟨Z790,(R (R Z5614 u42 42) u106 106),Z790,Z790⟩,⟨Z1789,Z7772,Z1789,Z1789⟩,(R u121 Z2957 121),(R (R Z4556 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4649,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z854 65),(R Z5686 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1825,(R u121 Z3047 121)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4944 u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1108,Z6154,Z1108,Z1108⟩,Z2198,Z3434⟩,⟨⟨Z457,(R Z5221 u127 127),Z457,Z457⟩,⟨Z1288,Z6865,Z1288,Z1288⟩,Z2454,Z3670⟩,⟨⟨Z621,(R (R Z5465 u42 42) u106 106),Z621,Z621⟩,⟨Z1606,Z7457,Z1606,Z1606⟩,(R u116 Z2713 116),Z4014⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4803 u42 42) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z903 84),(R (R Z5769 u42 42) u106 106),(R u84 Z903 84),(R u84 Z903 84)⟩,(R Z1866 u104 104),(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126)⟩,⟨⟨(R u71 Z322 71),(R (R Z4966 u78 78) u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),(R (R Z6534 u28 28) u92 92),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2247,Z3503⟩,⟨⟨Z519,(R (R (R Z5276 u42 42) u106 106) u127 127),Z519,Z519⟩,⟨Z1358,(R (R Z6982 u28 28) u92 92),Z1358,Z1358⟩,(R u57 Z2509 57),Z3743⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5511 u42 42) u93 93) u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1663 1),(R (R (R Z7594 u28 28) u92 92) u111 111),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2848 u53 53),(R Z4093 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4860 u42 42) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z947 84),Z5796,(R u84 Z947 84),(R u84 Z947 84)⟩,Z1977,Z3328⟩,⟨⟨(R u7 Z339 7),(R (R Z4990 u78 78) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1186,Z6713,Z1186,Z1186⟩,Z2278,Z3566⟩,⟨⟨Z548,(R (R Z5342 u42 42) u106 106),Z548,Z548⟩,⟨Z1393,Z7075,Z1393,Z1393⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3824⟩,⟨⟨Z758,(R (R Z5565 u93 93) u127 127),Z758,Z758⟩,⟨Z1715,(R (R (R Z7743 u28 28) u92 92) u104 104),Z1715,Z1715⟩,(R (R Z2928 u104 104) u118 118),(R (R Z4431 u42 42) u106 106)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4903 u127 127),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1046 u53 53),(R Z5852 u127 127),(R Z1046 u53 53),(R Z1046 u53 53)⟩,(R Z2053 u38 38),Z3378⟩,⟨⟨(R u1 Z396 1),(R Z5031 u78 78),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u84 Z1225 84),(R (R Z6808 u28 28) u92 92),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R (R (R Z2345 u110 110) u111 111) u125 125),Z3616⟩,⟨⟨Z581,(R Z5419 u93 93),Z581,Z581⟩,⟨Z1559,(R (R (R Z7252 u28 28) u92 92) u104 104),Z1559,Z1559⟩,(R u116 Z2649 116),Z3866⟩,⟨⟨Z802,(R Z5637 u127 127),Z802,Z802⟩,⟨Z1793,(R Z7791 u111 111),Z1793,Z1793⟩,(R (R u121 Z2964 121) u125 125),(R (R Z4562 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4578 u42 42) u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z807 u78 78),(R (R Z5664 u42 42) u106 106),(R Z807 u78 78),(R Z807 u78 78)⟩,Z1808,(R u57 Z3019 57)⟩,⟨⟨(R u84 Z184 84),(R Z4929 u78 78),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1070 u93 93),Z5974,(R Z1070 u93 93),(R Z1070 u93 93)⟩,(R u57 Z2097 57),Z3386⟩,⟨⟨(R u65 Z421 65),(R Z5042 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1235,(R (R Z6842 u28 28) u92 92),Z1235,Z1235⟩,(R u46 (R (R Z2370 u38 38) u42 42) 46),Z3633⟩,⟨⟨(R Z593 u92 92),(R Z5426 u93 93),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1569,Z7299,Z1569,Z1569⟩,(R u116 Z2695 116),Z3882⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4737 u78 78) u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z873,(R (R Z5756 u42 42) u106 106),Z873,Z873⟩,Z1836,(R Z3069 u127 127)⟩,⟨⟨(R Z271 u38 38),(R Z4950 u78 78),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z1124 u118 118),Z6218,(R Z1124 u118 118),(R Z1124 u118 118)⟩,Z2219,Z3449⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z5242,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1319,Z6894,Z1319,Z1319⟩,Z2463,Z3694⟩,⟨⟨(R Z651 u93 93),(R (R Z5471 u42 42) u106 106),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1634,(R (R (R Z7526 u28 28) u92 92) u104 104),Z1634,Z1634⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z4055 u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4817 u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z909,(R (R Z5777 u42 42) u106 106),Z909,Z909⟩,(R u117 (R u102 Z1903 102) 117),(R u126 Z3301 126)⟩,⟨⟨(R u71 Z328 71),(R (R Z4973 u78 78) u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),(R (R Z6554 u28 28) u92 92),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2252,Z3522⟩,⟨⟨Z529,Z5319,Z529,Z529⟩,⟨(R Z1366 u28 28),(R (R Z6997 u28 28) u92 92),(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R u121 Z2535 121),Z3763⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5522 u42 42) u93 93) u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1675 1),(R (R Z7648 u28 28) u92 92),(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u117 Z2855 117),(R (R Z4275 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4866 u42 42) u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z999 84),(R Z5815 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,(R u7 Z1990 7),Z3341⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5012 u42 42) u78 78) u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1203 u20 20),(R (R Z6721 u28 28) u92 92),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R Z2290 u106 106),Z3579⟩,⟨⟨Z557,(R (R Z5374 u42 42) u106 106),Z557,Z557⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z7128 u28 28) u92 92),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R Z2611 u118 118),Z3830⟩,⟨⟨Z774,(R (R Z5588 u42 42) u106 106),Z774,Z774⟩,⟨(R u102 Z1757 102),(R (R Z7755 u28 28) u92 92),(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4477⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4585 u42 42) u106 106) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z814 1),(R (R Z5669 u42 42) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1816,(R u57 Z3029 57)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4936 u78 78) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,Z5998,Z1082,Z1082⟩,(R u121 Z2125 121),Z3415⟩,⟨⟨(R u65 Z428 65),Z5193,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),(R (R Z6847 u28 28) u92 92),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2411,Z3645⟩,⟨⟨(R Z598 u92 92),Z5436,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1585,(R (R Z7358 u28 28) u92 92),Z1585,Z1585⟩,(R u116 (R u84 Z2702 84) 116),Z3886⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4745 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z887 u20 20),(R (R Z5761 u42 42) u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,(R u116 Z1852 116),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R Z294 u78 78),(R (R (R Z4956 u42 42) u78 78) u106 106),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1128 u118 118),(R (R Z6362 u28 28) u92 92),(R Z1128 u118 118),(R Z1128 u118 118)⟩,(R Z2236 u111 111),Z3472⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z5268 u42 42) u106 106),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R Z1336 u92 92),(R (R Z6936 u28 28) u92 92),(R Z1336 u92 92),(R Z1336 u92 92)⟩,Z2499,Z3716⟩,⟨⟨Z657,(R Z5487 u127 127),Z657,Z657⟩,⟨Z1652,(R (R Z7578 u28 28) u92 92),Z1652,Z1652⟩,Z2825,(R Z4060 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4829,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z935,(R (R (R Z5782 u42 42) u106 106) u127 127),Z935,Z935⟩,(R u117 Z1914 117),(R u126 Z3305 126)⟩,⟨⟨(R u71 Z332 71),(R Z4979 u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1169 71),Z6602,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2262,Z3545⟩,⟨⟨Z540,(R Z5327 u93 93),Z540,Z540⟩,⟨Z1386,(R (R Z7058 u28 28) u92 92),Z1386,Z1386⟩,(R u121 (R u117 Z2544 117) 121),Z3780⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5544 u42 42) u93 93) u106 106),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1695 65),(R (R (R Z7692 u28 28) u92 92) u104 104),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2878,Z4334⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4876,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5820,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,(R u7 Z1996 7),Z3355⟩,⟨⟨(R u71 Z365 71),(R (R (R Z5016 u42 42) u78 78) u106 106),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1213 84),(R (R Z6754 u28 28) u92 92),(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R Z2294 u106 106),Z3596⟩,⟨⟨(R Z569 u28 28),(R (R Z5379 u42 42) u106 106),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R Z1547 u78 78) u93 93),(R (R Z7133 u28 28) u92 92),(R (R Z1547 u78 78) u93 93),(R (R Z1547 u78 78) u93 93)⟩,(R Z2634 u52 52),Z3858⟩,⟨⟨Z780,(R (R Z5610 u42 42) u106 106),Z780,Z780⟩,⟨Z1773,(R (R Z7765 u28 28) u92 92),Z1773,Z1773⟩,(R u121 Z2953 121),Z4502⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4610,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z845 65),Z5673,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1820,(R u57 Z3033 57)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4940 u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z6014,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,Z2189,Z3427⟩,⟨⟨Z440,Z5209,Z440,Z440⟩,⟨(R u121 Z1271 121),Z6852,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2420,Z3661⟩,⟨⟨Z609,(R (R Z5444 u42 42) u106 106),Z609,Z609⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z7446 u28 28) u92 92),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,(R u116 (R u84 Z2710 84) 116),Z3990⟩⟩,⟨⟨⟨Z35,(R (R Z4789 u42 42) u106 106),Z35,Z35⟩,⟨(R u84 Z894 84),(R (R Z5766 u42 42) u106 106),(R u84 Z894 84),(R u84 Z894 84)⟩,Z1859,(R u126 Z3200 126)⟩,⟨⟨(R u71 Z319 71),(R Z4963 u78 78),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),Z6498,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R Z2240 u111 111),Z3498⟩,⟨⟨Z514,(R (R Z5272 u42 42) u106 106),Z514,Z514⟩,⟨(R Z1340 u92 92),Z6950,(R Z1340 u92 92),(R Z1340 u92 92)⟩,(R (R (R Z2504 u104 104) u110 110) u111 111),Z3727⟩,⟨⟨(R u46 Z667 46),(R Z5502 u127 127),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R Z1657 u92 92),(R (R Z7591 u28 28) u92 92),(R Z1657 u92 92),(R Z1657 u92 92)⟩,Z2833,(R (R (R Z4082 u42 42) u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4839 u42 42) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z943,Z5790,Z943,Z943⟩,(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),Z3321⟩,⟨⟨(R u7 Z336 7),(R Z4986 u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1175 71),(R Z6674 u104 104),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2274,Z3550⟩,⟨⟨Z545,(R Z5335 u93 93),Z545,Z545⟩,⟨(R Z1390 u92 92),(R (R Z7072 u28 28) u92 92),(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u121 (R u117 Z2551 117) 121),Z3789⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5549 u42 42) u93 93) u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1703 65),(R (R Z7734 u28 28) u92 92),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z4383 u42 42) u93 93) u106 106)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4893 u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5837 u127 127),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,(R u71 Z2022 71),Z3373⟩,⟨⟨Z387,(R Z5021 u78 78),Z387,Z387⟩,⟨(R u84 Z1220 84),Z6794,(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2310,Z3613⟩,⟨⟨Z576,Z5391,Z576,Z576⟩,⟨Z1556,(R (R Z7217 u28 28) u92 92),Z1556,Z1556⟩,(R u116 Z2645 116),Z3862⟩,⟨⟨Z791,(R (R Z5615 u42 42) u106 106),Z791,Z791⟩,⟨Z1790,(R Z7777 u104 104),Z1790,Z1790⟩,(R u121 Z2961 121),(R (R Z4557 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4661,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),(R Z5692 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,Z1827,(R u121 Z3048 121)⟩,⟨⟨Z247,(R Z4945 u78 78),Z247,Z247⟩,⟨Z1110,(R (R Z6194 u28 28) u92 92),Z1110,Z1110⟩,Z2207,Z3437⟩,⟨⟨(R Z462 u42 42),(R Z5222 u93 93),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1296,(R Z6874 u104 104),Z1296,Z1296⟩,(R u46 Z2455 46),Z3689⟩,⟨⟨Z638,(R (R Z5466 u42 42) u106 106),Z638,Z638⟩,⟨Z1614,(R (R Z7491 u28 28) u92 92),Z1614,Z1614⟩,(R u117 Z2757 117),Z4030⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4811,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z904 84),(R (R Z5771 u42 42) u106 106),(R u84 Z904 84),(R u84 Z904 84)⟩,(R Z1893 u38 38),Z3231⟩,⟨⟨(R u71 Z324 71),(R (R Z4967 u78 78) u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1145 7),(R (R Z6538 u28 28) u92 92),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2248,Z3505⟩,⟨⟨Z522,(R Z5302 u127 127),Z522,Z522⟩,⟨Z1361,Z6983,Z1361,Z1361⟩,(R u57 Z2515 57),Z3750⟩,⟨⟨(R u7 Z710 7),(R Z5514 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1666 1),(R (R Z7596 u28 28) u92 92),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2849 u53 53),(R Z4095 u78 78)⟩⟩,⟨⟨⟨Z87,(R (R Z4861 u42 42) u106 106),Z87,Z87⟩,⟨(R u84 Z948 84),Z5799,(R u84 Z948 84),(R u84 Z948 84)⟩,(R u7 Z1981 7),Z3333⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4992 u42 42) u78 78) u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1191,Z6715,Z1191,Z1191⟩,Z2285,Z3568⟩,⟨⟨Z550,Z5344,Z550,Z550⟩,⟨Z1461,(R (R Z7085 u28 28) u92 92),Z1461,Z1461⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3826⟩,⟨⟨Z764,(R (R Z5571 u93 93) u127 127),Z764,Z764⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z7744 u28 28) u92 92),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,(R u57 Z2939 57),(R (R Z4432 u42 42) u106 106)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4921 u78 78),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1050,(R Z5861 u127 127),Z1050,Z1050⟩,(R Z2054 u38 38),Z3380⟩,⟨⟨(R u1 Z398 1),(R Z5036 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1226 84),(R (R Z6829 u28 28) u92 92),(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R (R Z2347 u111 111) u125 125),Z3617⟩,⟨⟨Z583,(R (R (R Z5421 u42 42) u93 93) u106 106),Z583,Z583⟩,⟨Z1560,(R (R Z7253 u28 28) u92 92),Z1560,Z1560⟩,Z2651,Z3868⟩,⟨⟨Z803,(R Z5642 u127 127),Z803,Z803⟩,⟨Z1794,Z7799,Z1794,Z1794⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4565 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4579 u42 42) u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z808 u78 78),(R (R Z5665 u42 42) u106 106),(R Z808 u78 78),(R Z808 u78 78)⟩,Z1813,(R u57 Z3020 57)⟩,⟨⟨(R u84 Z186 84),(R Z4930 u78 78),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1076,Z5978,Z1076,Z1076⟩,(R Z2105 u42 42),Z3388⟩,⟨⟨(R u65 Z422 65),(R Z5044 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1239 57),(R (R (R Z6843 u28 28) u92 92) u104 104),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2402,Z3641⟩,⟨⟨(R Z595 u92 92),(R Z5429 u93 93),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1574,Z7300,Z1574,Z1574⟩,(R u116 (R u84 Z2696 84) 116),Z3883⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4738 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z881,(R (R Z5758 u42 42) u106 106),Z881,Z881⟩,Z1846,Z3071⟩,⟨⟨(R u102 Z286 102),(R (R Z4951 u78 78) u127 127),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1125 u118 118),(R (R Z6254 u28 28) u92 92),(R Z1125 u118 118),(R Z1125 u118 118)⟩,Z2223,Z3469⟩,⟨⟨(R (R Z489 u78 78) u106 106),Z5244,(R (R Z489 u78 78) u106 106),(R (R Z489 u78 78) u106 106)⟩,⟨Z1320,Z6923,Z1320,Z1320⟩,(R u46 Z2467 46),Z3696⟩,⟨⟨Z653,(R (R (R Z5472 u42 42) u106 106) u127 127),Z653,Z653⟩,⟨Z1640,(R (R Z7527 u28 28) u92 92),Z1640,Z1640⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z4056 u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4825 u93 93) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z910,(R (R (R Z5778 u42 42) u106 106) u127 127),Z910,Z910⟩,(R u117 (R u102 Z1905 102) 117),(R u126 Z3302 126)⟩,⟨⟨(R u71 Z329 71),(R (R Z4976 u78 78) u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z6558 u28 28) u92 92) u111 111),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2259,Z3528⟩,⟨⟨Z531,Z5320,Z531,Z531⟩,⟨Z1379,Z7005,Z1379,Z1379⟩,(R u121 (R u117 Z2538 117) 121),Z3775⟩,⟨⟨(R u7 Z722 7),(R (R Z5531 u93 93) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1689 65),(R Z7682 u111 111),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2863 117),Z4306⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4867 u42 42) u106 106) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5816 u127 127),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,(R u7 Z1992 7),Z3351⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5013 u42 42) u78 78) u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1205 u20 20),Z6732,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R Z2291 u106 106),Z3589⟩,⟨⟨Z559,(R (R Z5375 u42 42) u106 106),Z559,Z559⟩,⟨(R u126 Z1539 126),(R (R Z7129 u28 28) u92 92),(R u126 Z1539 126),(R u126 Z1539 126)⟩,Z2613,Z3833⟩,⟨⟨Z775,(R Z5597 u127 127),Z775,Z775⟩,⟨(R Z1762 u106 106),(R (R (R Z7759 u28 28) u92 92) u104 104),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u121 Z2949 121),Z4485⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4586 u42 42) u106 106) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z817 1),(R (R Z5670 u42 42) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1817,(R u57 Z3030 57)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4937 u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,Z6002,Z1088,Z1088⟩,(R u121 Z2126 121),Z3422⟩,⟨⟨(R u65 Z430 65),(R Z5194 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1250 57),Z6848,(R u57 Z1250 57),(R u57 Z1250 57)⟩,Z2413,Z3647⟩,⟨⟨Z599,Z5437,Z599,Z599⟩,⟨(R Z1600 u93 93),(R Z7392 u111 111),(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R u116 (R u84 Z2705 84) 116),Z3915⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4750 u78 78) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z888 u20 20),(R (R Z5762 u42 42) u106 106),(R Z888 u20 20),(R Z888 u20 20)⟩,Z1853,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z316 7),(R Z4958 u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1129,(R (R Z6410 u28 28) u92 92),Z1129,Z1129⟩,(R Z2237 u111 111),Z3489⟩,⟨⟨Z493,(R (R Z5269 u42 42) u106 106),Z493,Z493⟩,⟨(R Z1337 u92 92),Z6937,(R Z1337 u92 92),(R Z1337 u92 92)⟩,(R (R (R Z2501 u104 104) u110 110) u111 111),Z3722⟩,⟨⟨(R u46 Z659 46),Z5491,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R Z1653 u92 92),(R (R Z7588 u28 28) u92 92),(R Z1653 u92 92),(R Z1653 u92 92)⟩,Z2830,(R Z4061 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4832,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z938 u20 20),(R (R Z5786 u42 42) u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,(R u102 Z1957 102),(R u126 Z3306 126)⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4981 u42 42) u78 78) u106 106),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1171 71),(R Z6610 u104 104),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R Z2264 u42 42),Z3546⟩,⟨⟨Z541,(R (R (R Z5330 u42 42) u93 93) u106 106),Z541,Z541⟩,⟨Z1387,Z7059,Z1387,Z1387⟩,(R u121 Z2547 121),Z3783⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5545 u42 42) u93 93) u106 106),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1698 65),(R (R Z7693 u28 28) u92 92),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2888,Z4343⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4883,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1008 84),Z5821,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u7 Z1997 7),Z3357⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5018 u42 42) u78 78) u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1215 84),Z6764,(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2295,Z3606⟩,⟨⟨(R Z571 u28 28),(R (R Z5380 u42 42) u106 106),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1553,(R (R (R Z7134 u28 28) u92 92) u111 111),Z1553,Z1553⟩,(R Z2635 u52 52),Z3859⟩,⟨⟨Z782,(R (R Z5611 u42 42) u106 106),Z782,Z782⟩,⟨Z1787,Z7769,Z1787,Z1787⟩,(R u121 Z2955 121),(R Z4510 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4614,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z847 65),(R Z5679 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1822,(R u57 Z3034 57)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4942 u42 42) u78 78) u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1104,(R (R Z6062 u28 28) u92 92),Z1104,Z1104⟩,Z2194,Z3430⟩,⟨⟨Z446,(R (R Z5212 u42 42) u106 106),Z446,Z446⟩,⟨(R u121 Z1276 121),Z6859,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2423,Z3663⟩,⟨⟨Z615,(R Z5453 u127 127),Z615,Z615⟩,⟨(R Z1604 u127 127),(R (R (R Z7448 u28 28) u92 92) u104 104),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u116 (R u84 Z2711 84) 116),(R (R Z4010 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4799 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z899,(R (R (R Z5767 u42 42) u106 106) u127 127),Z899,Z899⟩,(R u116 Z1860 116),(R u126 Z3203 126)⟩,⟨⟨(R u71 Z320 71),(R Z4964 u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1139 7),(R Z6514 u104 104),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2241 u111 111),Z3500⟩,⟨⟨Z515,(R (R Z5274 u42 42) u106 106),Z515,Z515⟩,⟨Z1341,(R (R Z6961 u28 28) u92 92),Z1341,Z1341⟩,(R (R Z2506 u104 104) u110 110),Z3729⟩,⟨⟨(R u46 Z670 46),(R Z5508 u127 127),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R Z1658 u92 92),(R (R (R Z7592 u28 28) u92 92) u104 104),(R Z1658 u92 92),(R Z1658 u92 92)⟩,Z2834,(R (R (R Z4083 u42 42) u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4840,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z944 84),Z5793,(R u84 Z944 84),(R u84 Z944 84)⟩,(R (R (R u102 Z1975 102) u110 110) u118 118),Z3325⟩,⟨⟨(R u7 Z337 7),(R Z4988 u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1182,(R Z6690 u111 111),Z1182,Z1182⟩,Z2275,Z3563⟩,⟨⟨Z546,(R Z5337 u93 93),Z546,Z546⟩,⟨(R Z1391 u92 92),Z7073,(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2560,Z3792⟩,⟨⟨(R u71 Z748 71),(R (R (R (R Z5550 u42 42) u93 93) u106 106) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1706,(R (R Z7737 u28 28) u92 92),Z1706,Z1706⟩,(R u116 Z2911 116),(R (R Z4429 u42 42) u106 106)⟩⟩,⟨⟨⟨Z163,Z4896,Z163,Z163⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5842 u127 127),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,Z2047,Z3375⟩,⟨⟨(R u1 Z389 1),(R Z5022 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1221 84),(R (R Z6796 u28 28) u92 92),(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R (R (R Z2342 u110 110) u111 111) u125 125),Z3614⟩,⟨⟨Z577,Z5401,Z577,Z577⟩,⟨Z1557,(R (R Z7248 u28 28) u92 92),Z1557,Z1557⟩,(R u116 Z2646 116),Z3863⟩,⟨⟨Z794,(R (R (R Z5616 u42 42) u106 106) u127 127),Z794,Z794⟩,⟨Z1791,Z7778,Z1791,Z1791⟩,(R u121 Z2962 121),(R (R Z4558 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4665,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z859,(R (R Z5753 u42 42) u106 106),Z859,Z859⟩,Z1829,(R u121 Z3058 121)⟩,⟨⟨Z268,(R Z4946 u78 78),Z268,Z268⟩,⟨Z1114,Z6202,Z1114,Z1114⟩,Z2210,Z3443⟩,⟨⟨Z469,(R (R (R Z5225 u42 42) u93 93) u106 106),Z469,Z469⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z6878 u111 111),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R u46 Z2456 46),Z3690⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R Z5467 u42 42) u106 106),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7513,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u117 Z2758 117),Z4038⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4812 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z905 84),(R (R Z5772 u42 42) u106 106),(R u84 Z905 84),(R u84 Z905 84)⟩,(R (R Z1894 u38 38) u53 53),(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u71 Z325 71),(R (R (R (R Z4969 u42 42) u78 78) u93 93) u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1146 7),(R (R Z6542 u28 28) u92 92),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2249,Z3506⟩,⟨⟨Z523,(R Z5313 u93 93),Z523,Z523⟩,⟨(R Z1362 u28 28),(R (R Z6992 u28 28) u92 92),(R Z1362 u28 28),(R Z1362 u28 28)⟩,(R u57 Z2516 57),Z3754⟩,⟨⟨(R u7 Z714 7),(R Z5515 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1668 1),(R Z7627 u111 111),(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2850,(R Z4096 u78 78)⟩⟩,⟨⟨⟨Z88,(R (R Z4862 u42 42) u106 106),Z88,Z88⟩,⟨(R u84 Z950 84),Z5800,(R u84 Z950 84),(R u84 Z950 84)⟩,(R u7 Z1984 7),Z3335⟩,⟨⟨(R u7 Z341 7),(R Z4995 u78 78),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1197,Z6716,Z1197,Z1197⟩,Z2286,Z3570⟩,⟨⟨Z551,(R Z5351 u127 127),Z551,Z551⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z7097 u28 28) u92 92),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3827⟩,⟨⟨Z768,(R (R Z5576 u93 93) u127 127),Z768,Z768⟩,⟨(R u102 Z1739 102),(R (R (R Z7749 u28 28) u92 92) u104 104),(R u102 Z1739 102),(R u102 Z1739 102)⟩,(R u57 Z2941 57),Z4434⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4922 u78 78),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u117 Z1053 117),(R Z5868 u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2055,Z3382⟩,⟨⟨(R u1 Z402 1),(R Z5037 u78 78),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1227 84),(R (R Z6839 u28 28) u92 92),(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R u62 (R u46 Z2351 46) 62),Z3619⟩,⟨⟨Z585,(R Z5423 u93 93),Z585,Z585⟩,⟨Z1562,Z7258,Z1562,Z1562⟩,Z2655,Z3875⟩,⟨⟨Z804,(R Z5646 u127 127),Z804,Z804⟩,⟨Z1799,(R Z7808 u104 104),Z1799,Z1799⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4566 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4582 u42 42) u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z810 u78 78),(R (R Z5666 u42 42) u106 106),(R Z810 u78 78),(R Z810 u78 78)⟩,Z1814,(R u57 Z3021 57)⟩,⟨⟨(R u84 Z187 84),(R Z4932 u78 78),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1077,Z5986,Z1077,Z1077⟩,(R u121 Z2121 121),Z3390⟩,⟨⟨(R u65 Z424 65),(R (R Z5046 u78 78) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),(R (R Z6844 u28 28) u92 92),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2404,Z3642⟩,⟨⟨(R Z596 u92 92),Z5431,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1578,(R (R Z7322 u28 28) u92 92),Z1578,Z1578⟩,(R u116 (R u84 Z2699 84) 116),Z3884⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4739 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z882,(R (R Z5759 u42 42) u106 106),Z882,Z882⟩,(R u116 Z1847 116),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R u102 Z289 102),(R (R Z4952 u78 78) u93 93),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1126 u118 118),(R (R Z6310 u28 28) u92 92),(R Z1126 u118 118),(R Z1126 u118 118)⟩,Z2224,Z3470⟩,⟨⟨(R Z490 u106 106),(R Z5246 u127 127),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1322,Z6924,Z1322,Z1322⟩,(R u46 Z2469 46),Z3697⟩,⟨⟨Z654,(R Z5480 u127 127),Z654,Z654⟩,⟨Z1641,Z7535,Z1641,Z1641⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z4057 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4826,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z915,(R (R Z5780 u42 42) u106 106),Z915,Z915⟩,(R u117 Z1909 117),(R u126 Z3303 126)⟩,⟨⟨(R u71 Z330 71),(R (R Z4977 u78 78) u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1165 71),(R (R Z6566 u28 28) u92 92),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2260,Z3530⟩,⟨⟨Z535,Z5324,Z535,Z535⟩,⟨Z1384,(R Z7031 u111 111),Z1384,Z1384⟩,(R u121 Z2541 121),Z3776⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5542 u42 42) u93 93) u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),(R (R Z7688 u28 28) u92 92),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2864 117),Z4322⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4868,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1002 84),Z5817,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u7 Z1993 7),Z3352⟩,⟨⟨(R u71 Z362 71),(R (R (R Z5014 u42 42) u78 78) u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1207 u20 20),Z6733,(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R Z2292 u106 106),Z3591⟩,⟨⟨Z561,(R (R Z5376 u42 42) u106 106),Z561,Z561⟩,⟨(R u126 Z1541 126),(R (R Z7130 u28 28) u92 92),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2629,Z3835⟩,⟨⟨Z777,(R (R Z5608 u42 42) u106 106),Z777,Z777⟩,⟨Z1765,(R (R (R (R Z7760 u28 28) u92 92) u104 104) u111 111),Z1765,Z1765⟩,(R u121 Z2951 121),Z4490⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4587 u42 42) u106 106) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z823 1),(R (R (R Z5671 u42 42) u106 106) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1818,(R u57 Z3031 57)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4938 u78 78) u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z6006,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u121 Z2128 121),Z3424⟩,⟨⟨(R u65 Z431 65),(R (R Z5198 u42 42) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1265 121),Z6849,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2415,Z3649⟩,⟨⟨Z602,Z5438,Z602,Z602⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z7413 u28 28) u92 92),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,(R u116 (R u84 Z2707 84) 116),(R Z3976 u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4774 u42 42) u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z891 84),(R (R Z5763 u42 42) u106 106),(R u84 Z891 84),(R u84 Z891 84)⟩,(R u116 Z1854 116),(R u116 Z3114 116)⟩,⟨⟨(R u7 Z317 7),(R Z4959 u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),(R (R Z6454 u28 28) u92 92),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2238 u111 111),Z3491⟩,⟨⟨Z503,(R (R Z5270 u42 42) u106 106),Z503,Z503⟩,⟨(R Z1338 u92 92),Z6938,(R Z1338 u92 92),(R Z1338 u92 92)⟩,(R (R (R Z2502 u104 104) u110 110) u111 111),Z3725⟩,⟨⟨Z663,(R Z5493 u127 127),Z663,Z663⟩,⟨(R Z1654 u92 92),(R (R Z7589 u28 28) u92 92),(R Z1654 u92 92),(R Z1654 u92 92)⟩,Z2831,(R (R Z4067 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4836,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z940 u20 20),(R (R (R Z5787 u42 42) u106 106) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R Z3315 u127 127)⟩,⟨⟨Z334,(R Z4984 u78 78),Z334,Z334⟩,⟨(R u71 Z1172 71),Z6614,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R Z2268 u42 42),Z3547⟩,⟨⟨Z543,(R Z5332 u93 93),Z543,Z543⟩,⟨(R Z1388 u92 92),Z7060,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u121 Z2548 121),Z3784⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5546 u42 42) u93 93) u106 106),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1700 65),Z7701,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),Z4358⟩⟩,⟨⟨⟨Z141,(R Z4888 u127 127),Z141,Z141⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5827 u127 127),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,(R u71 Z2016 71),Z3359⟩,⟨⟨(R u71 Z368 71),(R (R (R Z5019 u42 42) u78 78) u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1217,(R (R Z6769 u28 28) u92 92),Z1217,Z1217⟩,(R u46 Z2299 46),Z3609⟩,⟨⟨Z573,(R (R (R Z5381 u42 42) u106 106) u127 127),Z573,Z573⟩,⟨Z1554,(R (R Z7136 u28 28) u92 92),Z1554,Z1554⟩,(R u116 Z2642 116),Z3860⟩,⟨⟨Z783,(R (R Z5612 u42 42) u106 106),Z783,Z783⟩,⟨Z1788,(R Z7771 u104 104),Z1788,Z1788⟩,(R u121 Z2956 121),(R (R Z4554 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4618 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z849 65),Z5680,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1823,(R u121 Z3046 121)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4943 u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1105,(R (R Z6130 u28 28) u92 92),Z1105,Z1105⟩,Z2196,Z3433⟩,⟨⟨Z452,Z5215,Z452,Z452⟩,⟨(R u121 Z1277 121),(R Z6860 u111 111),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2426,Z3665⟩,⟨⟨Z618,(R (R Z5464 u42 42) u106 106),Z618,Z618⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z7449 u28 28) u92 92),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,(R u116 (R u84 Z2712 84) 116),(R (R Z4011 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4800,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z901 84),(R (R Z5768 u42 42) u106 106),(R u84 Z901 84),(R u84 Z901 84)⟩,(R u116 Z1864 116),(R u126 Z3206 126)⟩,⟨⟨(R u71 Z321 71),(R (R Z4965 u78 78) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),Z6518,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2242,Z3501⟩,⟨⟨Z518,(R (R Z5275 u42 42) u106 106),Z518,Z518⟩,⟨Z1355,(R (R Z6972 u28 28) u92 92),Z1355,Z1355⟩,Z2507,Z3742⟩,⟨⟨Z705,(R Z5509 u93 93),Z705,Z705⟩,⟨Z1659,(R (R Z7593 u28 28) u92 92),Z1659,Z1659⟩,Z2843,(R (R (R Z4084 u42 42) u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4859 u42 42) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z945 84),Z5794,(R u84 Z945 84),(R u84 Z945 84)⟩,(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),Z3326⟩,⟨⟨(R u7 Z338 7),(R Z4989 u78 78),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1184,Z6698,Z1184,Z1184⟩,Z2277,Z3564⟩,⟨⟨Z547,(R (R Z5339 u93 93) u127 127),Z547,Z547⟩,⟨(R Z1392 u92 92),Z7074,(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2570,Z3823⟩,⟨⟨(R Z754 u111 111),(R Z5559 u93 93),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1712,(R (R Z7741 u28 28) u92 92),Z1712,Z1712⟩,(R u116 Z2922 116),(R (R Z4430 u42 42) u106 106)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4901,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1023,(R Z5851 u127 127),Z1023,Z1023⟩,(R Z2052 u38 38),Z3376⟩,⟨⟨(R u1 Z392 1),(R Z5030 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1223,Z6798,Z1223,Z1223⟩,(R (R (R Z2344 u110 110) u111 111) u125 125),Z3615⟩,⟨⟨Z579,(R Z5402 u127 127),Z579,Z579⟩,⟨Z1558,(R (R Z7250 u28 28) u92 92),Z1558,Z1558⟩,(R u116 Z2647 116),Z3864⟩,⟨⟨Z801,Z5632,Z801,Z801⟩,⟨Z1792,(R Z7787 u104 104),Z1792,Z1792⟩,(R u121 Z2963 121),(R (R Z4560 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4666,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z864,(R (R Z5754 u42 42) u106 106),Z864,Z864⟩,Z1831,(R u121 Z3059 121)⟩,⟨⟨(R Z269 u38 38),(R Z4947 u78 78),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1116,Z6206,Z1116,Z1116⟩,Z2212,Z3445⟩,⟨⟨Z480,(R (R Z5234 u93 93) u127 127),Z480,Z480⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z6891 u28 28) u92 92),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R u46 Z2458 46),Z3691⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z5468 u42 42) u106 106),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z7522 u28 28) u92 92),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u117 Z2761 117),Z4042⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4813 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z906 84),(R (R (R Z5773 u42 42) u106 106) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,(R u102 Z1899 102),(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u71 Z326 71),(R (R Z4971 u78 78) u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1148 7),(R (R Z6546 u28 28) u92 92),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2250,Z3519⟩,⟨⟨Z525,Z5314,Z525,Z525⟩,⟨(R Z1363 u28 28),(R (R Z6994 u28 28) u92 92),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u57 Z2521 57),Z3756⟩,⟨⟨(R u7 Z716 7),(R Z5516 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1672 1),Z7634,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u117 Z2852 117),(R Z4114 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4863 u42 42) u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z952 84),(R Z5810 u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,(R u7 Z1986 7),Z3337⟩,⟨⟨(R u7 Z342 7),(R Z4997 u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1198,Z6717,Z1198,Z1198⟩,Z2287,Z3572⟩,⟨⟨Z553,(R (R Z5353 u42 42) u106 106),Z553,Z553⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z7108 u28 28) u92 92),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u116 Z2589 116),Z3828⟩,⟨⟨Z770,(R (R Z5580 u93 93) u127 127),Z770,Z770⟩,⟨(R u102 Z1744 102),(R (R Z7750 u28 28) u92 92),(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R u57 Z2946 57),(R Z4467 u127 127)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4923 u78 78) u93 93),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u117 Z1056 117),Z5954,(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2083,Z3384⟩,⟨⟨(R u65 Z415 65),(R Z5039 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1228,(R (R Z6840 u28 28) u92 92),Z1228,Z1228⟩,(R u62 (R u46 Z2358 46) 62),Z3620⟩,⟨⟨Z587,(R Z5424 u93 93),Z587,Z587⟩,⟨Z1566,(R Z7287 u111 111),Z1566,Z1566⟩,Z2659,Z3880⟩,⟨⟨(R Z805 u78 78),(R Z5652 u127 127),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1802,(R Z7823 u104 104),Z1802,Z1802⟩,(R u126 (R u121 Z2998 121) 126),(R (R Z4570 u42 42) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23459 ok23459)
