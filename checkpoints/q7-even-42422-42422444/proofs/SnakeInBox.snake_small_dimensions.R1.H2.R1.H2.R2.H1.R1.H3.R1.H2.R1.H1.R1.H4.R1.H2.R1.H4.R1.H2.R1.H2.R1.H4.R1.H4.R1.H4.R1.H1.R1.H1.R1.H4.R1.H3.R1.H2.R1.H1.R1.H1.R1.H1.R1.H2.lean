import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s20672 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 1035913683316555804) (lf 1106053) (lf 1106053)) (node (lf 11879702695) (lf 123153758814272) (lf 11879702695) (lf 11879702695)) (node (lf 193520556703776) (lf 7231979442191768993812) (lf 193520556703776) (lf 193520556703776)) (lf 3490145)) (node (node (lf 14161207443) (lf 7527091336166825705524) (lf 14161207443) (lf 14161207443)) (node (lf 12416639129) (lf 8855473100950141190230) (lf 12416639129) (lf 12416639129)) (node (lf 16712016101) (lf 101166210400294) (lf 16712016101) (lf 16712016101)) (lf 963869285364187188)) (node (node (lf 119857371906203) (lf 1008906378532044854) (lf 119857371906203) (lf 119857371906203)) (node (lf 1908945) (lf 1130507970141470742) (lf 1908945) (lf 1908945)) (lf 2023603) (lf 8412490000317058220056)) (node (node (lf 125906229436579) (lf 116555346772026) (lf 125906229436579) (lf 125906229436579)) (node (lf 186922681647124) (lf 8560009900915381501960) (lf 186922681647124) (lf 186922681647124)) (lf 3547567) (lf 7895981168451274506268))) (node (node (node (lf 13221601413) (lf 810742499382820908) (lf 13221601413) (lf 13221601413)) (node (lf 132503030849709) (lf 8486457149184428113996) (lf 132503030849709) (lf 132503030849709)) (node (lf 15369789635) (lf 828752501456273430) (lf 15369789635) (lf 15369789635)) (lf 3482023)) (node (node (lf 86321931657349) (lf 1080962874132086836) (lf 86321931657349) (lf 86321931657349)) (node (lf 368669) (lf 1026943868799320160) (lf 368669) (lf 368669)) (node (lf 1957999) (lf 8781505959779352690736) (lf 1957999) (lf 1957999)) (lf 117656804573242)) (node (node (lf 990879889489035404) (lf 918834386655871030) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 114912724082829) (lf 138002266619940) (lf 114912724082829) (lf 114912724082829)) (lf 8121147447) (lf 83567179153432)) (node (node (lf 161635054829607) (lf 123153758814266) (lf 161635054829607) (lf 161635054829607)) (node (lf 1761493) (lf 8191210127429340741640) (lf 1761493) (lf 1761493)) (lf 3244321) (lf 8855247889082935050268))) (node (node (node (lf 1253513) (lf 918828887084367916) (lf 1253513) (lf 1253513)) (node (lf 819754100241744018) (lf 8043744303011894837332) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 57731273482279) (lf 8191291199919214952470) (lf 57731273482279) (lf 57731273482279)) (lf 3359103)) (node (node (lf 152837888065559) (lf 918833288486420532) (lf 152837888065559) (lf 152837888065559)) (node (lf 14161584323) (lf 1117018060370149476) (lf 14161584323) (lf 14161584323)) (node (lf 62129856913457) (lf 1044939574134489150) (lf 62129856913457) (lf 62129856913457)) (lf 1035944471588290644)) (node (node (lf 53330676293657) (lf 8855464076158700388406) (lf 53330676293657) (lf 53330676293657)) (node (lf 14966972619) (lf 138002266718256) (lf 14966972619) (lf 14966972619)) (lf 206716307161192) (lf 918817893981454360)) (node (node (lf 15637880999) (lf 1026932871938015296) (lf 15637880999) (lf 15637880999)) (node (lf 9224371956933029675162) (lf 1044916486806503444) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3424567) (lf 981870486714007580))) (node (node (node (lf 1695903) (lf 963864885371519020) (lf 1695903) (lf 1695903)) (node (lf 11437260579116744491030) (lf 1080980467258097748) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1108016365787996326) (lf 101166479573024) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 83571943931928)) (node (node (lf 18143619768329) (lf 981883683269722164) (lf 18143619768329) (lf 18143619768329)) (node (lf 15369674949) (lf 1130517864806744072) (lf 15369674949) (lf 15369674949)) (lf 9445818464106941382832) (lf 15436071014)) (node (node (lf 15235063971) (lf 7114063930) (lf 15235063971) (lf 15235063971)) (node (lf 8855446076609906966672) (lf 8191020976244990836744) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 1941725) (lf 1008889887871205400)) (node (node (lf 95669055742114) (lf 1035945568885194816) (lf 95669055742114) (lf 95669055742114)) (node (lf 1576312652513886294) (lf 828744804740546580) (lf 1576312652513886294) (lf 1576312652513886294)) (lf 3391829) (lf 8412634117704157593628)))) (node (node (node (node (lf 1204359) (lf 85770363551772) (lf 1204359) (lf 1204359)) (node (lf 12819226795) (lf 1117018059967332416) (lf 12819226795) (lf 12819226795)) (node (lf 123710025113761) (lf 747682210605482006) (lf 123710025113761) (lf 123710025113761)) (lf 3506533)) (node (node (lf 1220629) (lf 8264961099116549947444) (lf 1220629) (lf 1220629)) (node (lf 16711622809) (lf 1080981566769725526) (lf 16711622809) (lf 16711622809)) (node (lf 1974505) (lf 111061815050278) (lf 1974505) (lf 1974505)) (lf 100064618299446)) (node (node (lf 2214830101) (lf 1080963973643714614) (lf 2214830101) (lf 2214830101)) (node (lf 113813212455107) (lf 16845717658) (lf 113813212455107) (lf 113813212455107)) (lf 1859795) (lf 6715425574329711493144)) (node (node (lf 12148056197) (lf 1008923970718318650) (lf 12148056197) (lf 12148056197)) (node (lf 14832803989) (lf 7231871349203642138632) (lf 14832803989) (lf 14832803989)) (lf 3227913) (lf 8855211860285916020764))) (node (node (node (lf 1122439) (lf 819749698637578284) (lf 1122439) (lf 1122439)) (node (lf 132503030833297) (lf 8486529206778466173004) (lf 132503030833297) (lf 132503030833297)) (node (lf 1035953273856082082) (lf 7674593214670058078230) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3506547)) (node (node (lf 99516339626117) (lf 963869282075672628) (lf 99516339626117) (lf 99516339626117)) (node (lf 69823350956087) (lf 9150666047623862812768) (lf 69823350956087) (lf 69823350956087)) (node (lf 69826438324327) (lf 999903583229689918) (lf 69826438324327) (lf 69826438324327)) (lf 9060728890)) (node (node (lf 14966595743) (lf 954863185017077814) (lf 14966595743) (lf 14966595743)) (node (lf 114912724033677) (lf 1130525563401519142) (lf 114912724033677) (lf 114912724033677)) (lf 7986798679) (lf 1035911484024504344)) (node (node (lf 12282355879) (lf 1117018059967332410) (lf 12282355879) (lf 12282355879)) (node (lf 1761433) (lf 675621317361451028) (lf 1761433) (lf 1761433)) (lf 3326245) (lf 7527091322972686172188))) (node (node (node (lf 112711552966797) (lf 1026915279751872556) (lf 112711552966797) (lf 112711552966797)) (node (lf 101716973740181) (lf 8855401042256591503444) (lf 101716973740181) (lf 101716973740181)) (node (lf 61029808365607) (lf 999890387076890662) (lf 61029808365607) (lf 61029808365607)) (lf 3473791)) (node (node (lf 100615985488019) (lf 954862084163272756) (lf 100615985488019) (lf 100615985488019)) (node (lf 1017928978064244931) (lf 1080990362862747750) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1657386792661942320) (lf 127556905664582) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 1008923973335646294)) (node (node (lf 123705863954589) (lf 1035927978309894198) (lf 123705863954589) (lf 123705863954589)) (node (lf 62128917192781) (lf 138001460543550) (lf 62128917192781) (lf 62128917192781)) (lf 17249018041) (lf 8486457120597125791768)) (node (node (lf 15637880997) (lf 112158642372672) (lf 15637880997) (lf 15637880997)) (node (lf 14832853197) (lf 82472767897622) (lf 14832853197) (lf 14832853197)) (lf 3522881) (lf 1080949679992553500))) (node (node (node (lf 10805715085) (lf 9150566939844758159404) (lf 10805715085) (lf 10805715085)) (node (lf 11437512784544503480342) (lf 8486484176279750525014) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 66527500755045) (lf 999900283084193824) (lf 66527500755045) (lf 66527500755045)) (lf 1116976279532273688)) (node (node (lf 1261025489527685128) (lf 1008905281033994292) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 117111747289221) (lf 137999447851040) (lf 117111747289221) (lf 117111747289221)) (lf 974899) (lf 6641530511643681980440)) (node (node (lf 12013887651) (lf 963882476215304250) (lf 12013887651) (lf 12013887651)) (node (lf 6107619411) (lf 675614715594063880) (lf 6107619411) (lf 6107619411)) (lf 1720444884563640382) (lf 1026904286380720152)) (node (node (lf 11678343330) (lf 117656200593472) (lf 11678343330) (lf 11678343330)) (node (lf 122610245099727) (lf 828750302298767380) (lf 122610245099727) (lf 122610245099727)) (lf 3539285) (lf 8855392004271011168284)))) (node (node (node (node (lf 1597587) (lf 6715425585324827770924) (lf 1597587) (lf 1597587)) (node (lf 16040583343) (lf 1117019159478976576) (lf 16040583343) (lf 16040583343)) (node (lf 15101206689) (lf 6125039690877872898070) (lf 15101206689) (lf 15101206689)) (lf 3391851)) (node (node (lf 46732801187861) (lf 8855256909476329340980) (lf 46732801187861) (lf 46732801187861)) (node (lf 483381) (lf 8855446081551400173658) (lf 483381) (lf 483381)) (node (lf 24294285410) (lf 8191291208715307974694) (lf 24294285410) (lf 24294285410)) (lf 963870384875814966)) (node (node (lf 121506572230797) (lf 963870381587300406) (lf 121506572230797) (lf 121506572230797)) (node (lf 981897982156300482) (lf 16845979802) (lf 981897982156300482) (lf 981897982156300482)) (lf 2040053) (lf 8412526029114077249560)) (node (node (lf 125906229502117) (lf 1117010363385823290) (lf 125906229502117) (lf 125906229502117)) (node (lf 52232641372183) (lf 8191102041038283653128) (lf 52232641372183) (lf 52232641372183)) (lf 3195157) (lf 810733699129049116))) (node (node (node (lf 17716936713) (lf 963864884029112364) (lf 17716936713) (lf 17716936713)) (node (lf 3691421747) (lf 8855473095452583051340) (lf 3691421747) (lf 3691421747)) (node (lf 13134550210374361710628) (lf 101165136658454) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3424633)) (node (node (lf 6641530511650192507012) (lf 1035926877187342388) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819284126) (lf 8855473108646722584676) (lf 12819284126) (lf 12819284126)) (node (lf 131957436235982) (lf 127556906319976) (lf 131957436235982) (lf 131957436235982)) (lf 15301640256)) (node (node (lf 12819095703) (lf 963870384271835190) (lf 12819095703) (lf 12819095703)) (node (lf 8707854109071898132676) (lf 138001864015940) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16712130775) (lf 83571339903000)) (node (node (lf 11879637157) (lf 1117019159478976570) (lf 11879637157) (lf 11879637157)) (node (lf 2040033) (lf 93468421619732) (lf 2040033) (lf 2040033)) (lf 3260711) (lf 8486322014807327686684))) (node (node (node (lf 1187975) (lf 1116987273641459756) (lf 1187975) (lf 1187975)) (node (lf 1098979476296319124) (lf 1008922873220038740) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 108203214782563847118798886) (lf 7231862355198526914592) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 1105984)) (node (node (lf 6715326495144419672198) (lf 8265105214304626065460) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 13758931139) (lf 1117024657439916144) (lf 13758931139) (lf 13758931139)) (node (lf 132507192074417) (lf 1071978764487606342) (lf 132507192074417) (lf 132507192074417)) (lf 1080981567373705302)) (node (node (lf 725166411895472272) (lf 1116992771602710582) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 132505178595533) (lf 16845979718) (lf 132505178595533) (lf 132505178595533)) (lf 2105595) (lf 8265105198911463276568)) (node (node (lf 15637880969) (lf 1035944469373550656) (lf 15637880969) (lf 15637880969)) (node (lf 14832804045) (lf 127554758475880) (lf 14832804045) (lf 14832804045)) (lf 3211591) (lf 954848888547180572))) (node (node (node (lf 14027071633) (lf 1026915281496997932) (lf 14027071633) (lf 14027071633)) (node (lf 9076653869361651925158) (lf 8486511197877514797142) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 132506789404901) (lf 7674701306558673305632) (lf 132506789404901) (lf 132506789404901)) (lf 963856091224653852)) (node (node (lf 12416393367) (lf 8855473082258443518004) (lf 12416393367) (lf 12416393367)) (node (lf 21878194247) (lf 138004682342510) (lf 21878194247) (lf 21878194247)) (lf 1666396739890462770) (lf 8412417942723020161048)) (node (node (lf 55528894341157) (lf 112157300195386) (lf 55528894341157) (lf 55528894341157)) (node (lf 14698602707) (lf 720660611901685768) (lf 14698602707) (lf 14698602707)) (lf 17249018081) (lf 9150666008041444212760)) (node (node (lf 95119232770189) (lf 119853881704512) (lf 95119232770189) (lf 95119232770189)) (node (lf 1008928926708973726) (lf 8560009907512451268628) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3440987) (lf 8855401011470265925660)))) (node (node (node (node (lf 11074084997) (lf 8043591158634331406380) (lf 11074084997) (lf 11074084997)) (node (lf 167130062790700) (lf 8456585280) (lf 167130062790700) (lf 167130062790700)) (node (lf 6913040483) (lf 8191075027137100775446) (lf 6913040483) (lf 6913040483)) (lf 3309935)) (node (node (lf 99516071190675) (lf 1008905279020417076) (lf 99516071190675) (lf 99516071190675)) (node (lf 532525) (lf 1035947769519194202) (lf 532525) (lf 532525)) (node (lf 15906676941) (lf 127555698245736) (lf 15906676941) (lf 15906676941)) (lf 100064618856502)) (node (node (lf 720662262378037388) (lf 100062672191542) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 119860593516738) (lf 1130507970812559392) (lf 119860593516738) (lf 119860593516738)) (lf 2023543) (lf 810731504266543128)) (node (node (lf 1368103) (lf 1026943867054456890) (lf 1368103) (lf 1368103)) (node (lf 14430134423) (lf 101164197134344) (lf 14430134423) (lf 14430134423)) (lf 3408153) (lf 8264952078723155656732))) (node (node (node (lf 17716936713) (lf 94565114003500) (lf 17716936713) (lf 17716936713)) (node (lf 12148170915) (lf 1117004865827848268) (lf 12148170915) (lf 12148170915)) (node (lf 9003056068993060733092) (lf 7674701301061115166742) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3539321)) (node (node (lf 7822230220957885309060) (lf 7822338320538517733428) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35738356162593) (lf 1117018059967381604) (lf 35738356162593) (lf 35738356162593)) (node (lf 1080995317645164718) (lf 882809985267433534) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1032256)) (node (node (lf 1318945) (lf 9150593966940080570422) (lf 1318945) (lf 1318945)) (node (lf 8707854109071898083468) (lf 138003608846430) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16577650871) (lf 83569997774872)) (node (node (lf 12416589991) (lf 1117024657037197370) (lf 12416589991) (lf 12416589991)) (node (lf 190221820584018) (lf 81373256269844) (lf 190221820584018) (lf 190221820584018)) (lf 3309873) (lf 85766202408988))) (node (node (node (lf 1302663) (lf 9150539918246993887276) (lf 1302663) (lf 1302663)) (node (lf 1499191) (lf 9150621005030519259220) (lf 1499191) (lf 1499191)) (node (lf 1108016365787996386) (lf 747685503771656224) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 16644104312)) (node (node (lf 7896026205551422750854) (lf 963869284760207412) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 125908377182403) (lf 138000118906888) (lf 125908377182403) (lf 125908377182403)) (lf 9445818464107210014928) (lf 15435907174)) (node (node (lf 1008894837687255184) (lf 119852807749690) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 14027432081) (lf 138004280197224) (lf 14027432081) (lf 14027432081)) (lf 2105581) (lf 981868290106933272)) (node (node (lf 1044936279761125512) (lf 116556688949312) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 53332690034775) (lf 882809989965054014) (lf 53332690034775) (lf 53332690034775)) (lf 3244369) (lf 85769021030428))) (node (node (node (lf 12013707411) (lf 9150666019036560490540) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 8486529212276024311894) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16712016103) (lf 855785095276511268) (lf 16712016103) (lf 16712016103)) (lf 12080070708)) (node (node (lf 120407194837147) (lf 918834384642457654) (lf 120407194837147) (lf 120407194837147)) (node (lf 1712325) (lf 1130491477466808342) (lf 1712325) (lf 1712325)) (lf 2007219) (lf 9150287705672744402968)) (node (node (lf 12148056227) (lf 963886874261880890) (lf 12148056227) (lf 12148056227)) (node (lf 14698569875) (lf 7010483398720960593928) (lf 14698569875) (lf 14698569875)) (lf 3318163) (lf 6715389547731715719196)) (node (node (lf 1062946280693907596) (lf 1035951066443415616) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1843297) (lf 855785094202769428) (lf 1843297) (lf 1843297)) (lf 3244383) (lf 1008892086894460956))))) (node (node (node (node (node (lf 1204357) (lf 8855473069064303984668) (lf 1204357) (lf 1204357)) (node (lf 12819243183) (lf 1035953265466703936) (lf 12819243183) (lf 12819243183)) (node (lf 15101321425) (lf 855765297758978068) (lf 15101321425) (lf 15101321425)) (lf 3514795)) (node (node (lf 12013756563) (lf 7822239241346715402292) (lf 12013756563) (lf 12013756563)) (node (lf 16711622839) (lf 9150621006130030886998) (lf 16711622839) (lf 16711622839)) (node (lf 1908965) (lf 1071957877524906022) (lf 1908965) (lf 1908965)) (lf 1035926879402246196)) (node (node (lf 119857237680274) (lf 1026920777309962294) (lf 119857237680274) (lf 119857237680274)) (node (lf 1712265) (lf 137998776188950) (lf 1712265) (lf 1712265)) (lf 2056419) (lf 8486276976612030644248)) (node (node (lf 12148121765) (lf 1080980466318344250) (lf 12148121765) (lf 12148121765)) (node (lf 1531270608053633044) (lf 738665110377365512) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3383707) (lf 8412490002516081475612))) (node (node (node (lf 11074183301) (lf 819749694074175532) (lf 11074183301) (lf 11074183301)) (node (lf 16174686383) (lf 963882477557563468) (lf 16174686383) (lf 16174686383)) (node (lf 15369789603) (lf 6494001593950499291158) (lf 15369789603) (lf 15369789603)) (lf 3359091)) (node (node (lf 99516339658901) (lf 98964502691892) (lf 99516339658901) (lf 99516339658901)) (node (lf 1564735) (lf 9150621011627589025888) (lf 1564735) (lf 1564735)) (node (lf 62129856929895) (lf 882809992917844030) (lf 62129856929895) (lf 62129856929895)) (lf 126452897726522)) (node (node (lf 10805829787) (lf 9150503894947532996662) (lf 10805829787) (lf 10805829787)) (node (lf 112713566560397) (lf 138000119152678) (lf 112713566560397) (lf 112713566560397)) (lf 8523800679) (lf 954846689523875864)) (node (node (lf 161635054829607) (lf 1035953265466703930) (lf 161635054829607) (lf 161635054829607)) (node (lf 14430150809) (lf 8560145008904202862600) (lf 14430150809) (lf 14430150809)) (lf 3178789) (lf 810733703289798684))) (node (node (node (lf 95118293082253) (lf 954857684640202796) (lf 95118293082253) (lf 95118293082253)) (node (lf 1482805) (lf 8265105231896812109908) (lf 1482805) (lf 1482805)) (node (lf 61029942616135) (lf 8560226081394077073430) (lf 61029942616135) (lf 61029942616135)) (lf 3383707)) (node (node (lf 87421443301523) (lf 8265096207105371308084) (lf 87421443301523) (lf 87421443301523)) (node (lf 15235326147) (lf 1117019159479009382) (lf 15235326147) (lf 15235326147)) (node (lf 62129856716849) (lf 1071961172301365310) (lf 62129856716849) (lf 62129856716849)) (lf 1080980467862077524)) (node (node (lf 1297071879269613592) (lf 1026920779055136822) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 16040714443) (lf 1130534360165761072) (lf 16040714443) (lf 16040714443)) (lf 25233924214) (lf 9150503878454858579992)) (node (node (lf 12416589989) (lf 1035940071326974016) (lf 12416589989) (lf 12416589989)) (node (lf 9224371956933029609626) (lf 1071938084570775572) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3522871) (lf 1008892084880883740))) (node (node (node (lf 1695919) (lf 9150548925446248644652) (lf 1695919) (lf 1695919)) (node (lf 11437512784544503578662) (lf 1117009264277127252) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1108016365720846502) (lf 855777398426681376) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 954846692946640920)) (node (node (lf 18143619751945) (lf 8412724202890844700724) (lf 18143619751945) (lf 18143619751945)) (node (lf 14295801989) (lf 1130525561388253192) (lf 14295801989) (lf 14295801989)) (lf 9445818463007429755056) (lf 136348502524010)) (node (node (lf 11476983971) (lf 131948912050234) (lf 11476983971) (lf 11476983971)) (node (lf 1728595) (lf 6124994647185017716744) (lf 1728595) (lf 1728595)) (lf 1153058959936815324) (lf 8486529178191163850776)) (node (node (lf 95669055742114) (lf 117654858416192) (lf 95669055742114) (lf 95669055742114)) (node (lf 1576329145255452762) (lf 675621312663830548) (lf 1576329145255452762) (lf 1576329145255452762)) (lf 3424597) (lf 8412670146501176623132)))) (node (node (node (node (lf 1335431) (lf 9150666010240467468316) (lf 1335431) (lf 1335431)) (node (lf 16040452267) (lf 125352782102592) (lf 16040452267) (lf 16040452267)) (node (lf 15101305041) (lf 84672462241814) (lf 15101305041) (lf 15101305041)) (lf 3359079)) (node (node (lf 29139004497941) (lf 8412535051706494795828) (lf 29139004497941) (lf 29139004497941)) (node (lf 1116994424628740248) (lf 1117010363788755030) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 2040041) (lf 999890383050162214) (lf 2040041) (lf 2040041)) (lf 100064618348598)) (node (node (lf 88521223397525) (lf 1116992771199549494) (lf 88521223397525) (lf 88521223397525)) (node (lf 120410416455883) (lf 138000521707568) (lf 120410416455883) (lf 120410416455883)) (lf 1859763) (lf 810731499703140376)) (node (node (lf 15369412773) (lf 1026938369496236090) (lf 15369412773) (lf 15369412773)) (node (lf 14295802005) (lf 747672309632122888) (lf 14295802005) (lf 14295802005)) (lf 3260681) (lf 9150359765465805717532))) (node (node (node (lf 1237127) (lf 94562295431212) (lf 1237127) (lf 1237127)) (node (lf 16174686353) (lf 8855464088253328293964) (lf 16174686353) (lf 16174686353)) (node (lf 57731139018789) (lf 8191102048734865047574) (lf 57731139018789) (lf 57731139018789)) (lf 3252619)) (node (node (lf 117108525670533) (lf 981883680853590068) (lf 117108525670533) (lf 117108525670533)) (node (lf 69823216705591) (lf 1080987064327864416) (lf 69823216705591) (lf 69823216705591)) (node (lf 1648386740367253610) (lf 1044939579503476798) (lf 1648386740367253610) (lf 1648386740367253610)) (lf 116557292929088)) (node (node (lf 10671579287) (lf 8486466144289054965814) (lf 10671579287) (lf 10671579287)) (node (lf 121510062301325) (lf 138000521838640) (lf 121510062301325) (lf 121510062301325)) (lf 7986798647) (lf 83569997725720)) (node (node (lf 15503581351) (lf 125352782102586) (lf 15503581351) (lf 15503581351)) (node (lf 1843413) (lf 84672328597524) (lf 1843413) (lf 1843413)) (lf 3162407) (lf 7822239228152575868956))) (node (node (node (lf 774704907479523460) (lf 1035922479140831276) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 99517816152213) (lf 8265123246295321624660) (lf 99517816152213) (lf 99517816152213)) (node (lf 56631493189671) (lf 104465953931326) (lf 56631493189671) (lf 56631493189671)) (lf 3506559)) (node (node (lf 118208171532435) (lf 8855392017465150701620) (lf 118208171532435) (lf 118208171532435)) (node (lf 1613893) (lf 1117019159881777254) (lf 1613893) (lf 1613893)) (node (lf 1657386792259289136) (lf 130855440597062) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 123159664394326)) (node (node (lf 88521223381137) (lf 1080963973644107830) (lf 88521223381137) (lf 88521223381137)) (node (lf 184724396580940) (lf 138002266832958) (lf 184724396580940) (lf 184724396580940)) (lf 16712016057) (lf 954846691000483864)) (node (node (lf 15637717129) (lf 963886874261880896) (lf 15637717129) (lf 15637717129)) (node (lf 14832853149) (lf 111060741881878) (lf 14832853149) (lf 14832853149)) (lf 3547567) (lf 1116978477548388380))) (node (node (node (lf 11879456909) (lf 8486511174787770613804) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091751) (lf 8855419057754612645974) (lf 105015777091751) (lf 105015777091751)) (node (lf 66528037642343) (lf 1044936279357980704) (lf 66528037642343) (lf 66528037642343)) (lf 83571944439832)) (node (node (lf 1261025489527668744) (lf 8486529193584326639668) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 125907840311429) (lf 16845717644) (lf 125907840311429) (lf 125907840311429)) (lf 811091) (lf 6715317487938654404632)) (node (node (lf 15235113123) (lf 1008918473160097850) (lf 15235113123) (lf 15235113123)) (node (lf 14698586323) (lf 8191029983444245594120) (lf 14698586323) (lf 14698586323)) (lf 1720444884563509310) (lf 1035911484293300248)) (node (node (lf 1417261) (lf 1008926169741606976) (lf 1417261) (lf 1417261)) (node (lf 122610245099679) (lf 7231844334202947633172) (lf 122610245099679) (lf 122610245099679)) (lf 3359063) (lf 8412679153700431380508)))) (node (node (node (node (lf 1597603) (lf 810742494819418156) (lf 1597603) (lf 1597603)) (node (lf 8781505959783715651750) (lf 126452293746752) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 17248821409) (lf 828750302432985110) (lf 17248821409) (lf 17248821409)) (lf 3441003)) (node (node (lf 1243022086335823893) (lf 819754096684089396) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 483373) (lf 9150593986731289870426) (lf 483373) (lf 483373)) (node (lf 16175177957) (lf 8560289140584953397286) (lf 16175177957) (lf 16175177957)) (lf 1008906381149601846)) (node (node (lf 88521223348365) (lf 1008906378532094006) (lf 88521223348365) (lf 88521223348365)) (node (lf 113263389532354) (lf 138003608715358) (lf 113263389532354) (lf 113263389532354)) (lf 2007269) (lf 8486313005409049673752)) (node (node (lf 125905692565637) (lf 117656200593466) (lf 125905692565637) (lf 125905692565637)) (node (lf 12618104422856248672326) (lf 8560036922513145774088) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3227925) (lf 7527082315773431414812))) (node (node (node (lf 17716936713) (lf 1008900880973905964) (lf 17716936713) (lf 17716936713)) (node (lf 3959873587) (lf 9150621000632472748108) (lf 3959873587) (lf 3959873587)) (node (lf 1603336999258325028) (lf 999900282413105174) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3449251)) (node (node (lf 7822122132367603810436) (lf 98963160563764) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819218590) (lf 9150621013826612281444) (lf 12819218590) (lf 12819218590)) (node (lf 131957436235950) (lf 999913478834339920) (lf 131957436235950) (lf 131957436235950)) (lf 15435874368)) (node (node (lf 14966579351) (lf 9150566945342316298294) (lf 14966579351) (lf 14966579351)) (node (lf 8117504253868195217548) (lf 16845717574) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16712130743) (lf 954846689523925016)) (node (node (lf 12416508069) (lf 126452293746746) (lf 12416508069) (lf 12416508069)) (node (lf 1843353) (lf 792714907673296916) (lf 1843353) (lf 1843353)) (lf 3309863) (lf 819740901202378780))) (node (node (node (lf 1302673) (lf 94566456229932) (lf 1302673) (lf 1302673)) (node (lf 9002839869819446395028) (lf 8855464092651374805076) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 131407277777063) (lf 738678304516898848) (lf 131407277777063) (lf 131407277777063)) (lf 14228185172)) (node (node (lf 7895918115861830975622) (lf 8412679166894570913844) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 14295802051) (lf 137998105640968) (lf 14295802051) (lf 14295802051)) (node (lf 141303419363537) (lf 1071984268219891816) (lf 141303419363537) (lf 141303419363537)) (lf 1117010364392734806)) (node (node (lf 1008894837821505688) (lf 112155286831162) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 16174948559) (lf 138002668585030) (lf 16174948559) (lf 16174948559)) (lf 2056429) (lf 9150548914451132366872)) (node (node (lf 828759099600830600) (lf 116555346772032) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14832803997) (lf 104465953816638) (lf 14832803997) (lf 14832803997)) (lf 3227975) (lf 963856087936139292))) (node (node (node (lf 14027202705) (lf 1035922479409578028) (lf 14027202705) (lf 14027202705)) (node (lf 9076653869361651925142) (lf 8855446079352376918102) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15638257893) (lf 8560145022098342395936) (lf 15638257893) (lf 15638257893)) (lf 1116978478555529244)) (node (node (lf 12416393365) (lf 1035926878798266420) (lf 12416393365) (lf 12416393365)) (node (lf 21878325319) (lf 1130491477332590612) (lf 21878325319) (lf 21878325319)) (lf 2023669) (lf 8486204919017992585240)) (node (node (lf 160532187676709) (lf 1080976068271767610) (lf 160532187676709) (lf 160532187676709)) (node (lf 14430134467) (lf 6051252706886319079432) (lf 14430134467) (lf 14430134467)) (lf 17248952545) (lf 1080947481909264408)) (node (node (lf 97318390243469) (lf 1080983764853276736) (lf 97318390243469) (lf 97318390243469)) (node (lf 1008928926708908190) (lf 7010510426915794632724) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3473755) (lf 963856090620674076)))) (node (node (node (node (lf 13221568645) (lf 8264952087519248678956) (lf 13221568645) (lf 13221568645)) (node (lf 167133284016172) (lf 1117024657037197376) (lf 167133284016172) (lf 167133284016172)) (node (lf 7181475939) (lf 8560009908611962896406) (lf 7181475939) (lf 7181475939)) (lf 3375473)) (node (node (lf 99516339626131) (lf 1026919677798334516) (lf 99516339626131) (lf 99516339626131)) (node (lf 532509) (lf 1080983765792981082) (lf 532509) (lf 532509)) (node (lf 15906676909) (lf 936853187506864190) (lf 15906676909) (lf 15906676909)) (lf 9060220986)) (node (node (lf 990879889489084564) (lf 1080963973643763766) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1679437) (lf 137999447277600) (lf 1679437) (lf 1679437)) (lf 8523817079) (lf 819738698957897752)) (node (node (lf 19730448423) (lf 1035951066443415610) (lf 19730448423) (lf 19730448423)) (node (lf 14967038103) (lf 999900281473581064) (lf 14967038103) (lf 14967038103)) (lf 3424537) (lf 8412526031313100505116))) (node (node (node (lf 1122437) (lf 1080958476085575724) (lf 1122437) (lf 1122437)) (node (lf 12148170899) (lf 112158642618444) (lf 12148170899) (lf 12148170899)) (node (lf 9003074083391570215076) (lf 8560145016600784257046) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3187075)) (node (node (lf 1237015) (lf 7896125296833490157620) (lf 1237015) (lf 1237015)) (node (lf 4362477601) (lf 125352782151780) (lf 4362477601) (lf 4362477601)) (node (lf 131407076245678) (lf 7674728344649111994430) (lf 131407076245678) (lf 131407076245678)) (lf 1117004866834595916)) (node (node (lf 35736342732825) (lf 1008906380545622070) (lf 35736342732825) (lf 35736342732825)) (node (lf 14027448523) (lf 138004279935080) (lf 14027448523) (lf 14027448523)) (lf 1117028512710705334) (lf 1080947480969347096)) (node (node (lf 11879637129) (lf 136347898544186) (lf 11879637129) (lf 11879637129)) (node (lf 23220412498) (lf 111060607664148) (lf 23220412498) (lf 23220412498)) (lf 3195187) (lf 918820090991296540))) (node (node (node (lf 1433735) (lf 8043744281021662281772) (lf 1433735) (lf 1433735)) (node (lf 30239992635415) (lf 1080980466318524500) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076870068535266394278) (lf 909818394931675168) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 810731504870522904)) (node (node (lf 1253401) (lf 8265123228703135580212) (lf 1253401) (lf 1253401)) (node (lf 14295867589) (lf 1130507969201946632) (lf 14295867589) (lf 14295867589)) (lf 9445818464107210014896) (lf 131956831289446)) (node (node (lf 11208532131) (lf 123151745286202) (lf 11208532131) (lf 11208532131)) (node (lf 132506252353741) (lf 138004682850414) (lf 132506252353741) (lf 132506252353741)) (lf 2105565) (lf 8412724187497681911832)) (node (node (lf 1044936280432230536) (lf 981902372551442496) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 69825498701915) (lf 999903580276899902) (lf 69825498701915) (lf 69825498701915)) (lf 3293521) (lf 1080949679992602652))) (node (node (node (lf 14161191059) (lf 1116987274044571692) (lf 14161191059) (lf 14161191059)) (node (lf 12416639157) (lf 8855464093750886432854) (lf 12416639157) (lf 12416639157)) (node (lf 1908967) (lf 855774093852000292) (lf 1908967) (lf 1908967)) (lf 98965106720820)) (node (node (lf 120407060603027) (lf 954863182198292534) (lf 120407060603027) (lf 120407060603027)) (node (lf 14027366537) (lf 1130494776001740822) (lf 14027366537) (lf 14027366537)) (lf 2056439) (lf 702645113209454616)) (node (node (lf 15369281699) (lf 1008922871206674490) (lf 15369281699) (lf 15369281699)) (node (lf 1744981) (lf 7231844327605877866504) (lf 1744981) (lf 1744981)) (lf 3449251) (lf 774704901707366428)) (node (node (lf 1062944631225090188) (lf 123152416636992) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53332689952801) (lf 936849887495585812) (lf 53332689952801) (lf 53332689952801)) (lf 3318163) (lf 8486529180390187106332))))) (node (node (node (node (node (lf 1335429) (lf 9150620974244193681436) (lf 1335429) (lf 1335429)) (node (lf 16040468655) (lf 125351439925312) (lf 16040468655) (lf 16040468655)) (node (lf 17248821471) (lf 8560145015501272629268) (lf 17248821471) (lf 17248821471)) (lf 3391845)) (node (node (lf 14161240211) (lf 7896026217641687826484) (lf 14161240211) (lf 14161240211)) (node (lf 12416622745) (lf 1035945570495938646) (lf 12416622745) (lf 12416622745)) (node (lf 16712081641) (lf 7231979452087373643814) (lf 16712081641) (lf 16712081641)) (lf 1116991672695062580)) (node (node (lf 119857371898002) (lf 1035927976698921014) (lf 119857371898002) (lf 119857371898002)) (node (lf 1908873) (lf 138002266505238) (lf 1908873) (lf 1908873)) (lf 2056403) (lf 774702705905336344)) (node (node (lf 11611185285) (lf 116556688949306) (lf 11611185285) (lf 11611185285)) (node (lf 1531270608053633044) (lf 6494001586253917896712) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3178761) (lf 8486276978811053899804))) (node (node (node (lf 13221666949) (lf 819749694476828716) (lf 13221666949) (lf 13221666949)) (node (lf 11879686289) (lf 981896877409255500) (lf 11879686289) (lf 11879686289)) (node (lf 15504007363) (lf 828753600967917590) (lf 15504007363) (lf 15504007363)) (lf 3391859)) (node (node (lf 99516071190661) (lf 918833285130879028) (lf 99516071190661) (lf 99516071190661)) (node (lf 35738356244535) (lf 1035951068054077536) (lf 35738356244535) (lf 35738356244535)) (node (lf 69826572574827) (lf 104465953243198) (lf 69826572574827) (lf 69826572574827)) (lf 15435874362)) (node (node (lf 10805829783) (lf 954863183674900534) (lf 10805829783) (lf 10805829783)) (node (lf 121509793849485) (lf 137999849930790) (lf 121509793849485) (lf 121509793849485)) (lf 8523800663) (lf 1008889885857628184)) (node (node (lf 12282290339) (lf 125351439925306) (lf 12282290339) (lf 12282290339)) (node (lf 1843415) (lf 8781505937789120135176) (lf 1843415) (lf 1843415)) (lf 3195173) (lf 819740897981153308))) (node (node (node (lf 95118293049477) (lf 963864884029161516) (lf 95118293049477) (lf 95118293049477)) (node (lf 3557072917) (lf 8486466160781729382484) (lf 3557072917) (lf 3557072917)) (node (lf 61029942616103) (lf 8781695096670051434518) (lf 61029942616103) (lf 61029942616103)) (lf 3408255)) (node (node (lf 100615582834835) (lf 8412670159695316156468) (lf 100615582834835) (lf 100615582834835)) (node (lf 14161633475) (lf 126452293779558) (lf 14161633475) (lf 14161633475)) (node (lf 62129454063665) (lf 999910180702109758) (lf 62129454063665) (lf 62129454063665)) (lf 1117009264881107028)) (node (node (lf 1297089471455658008) (lf 1035927976967716918) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 16040845519) (lf 16443326648) (lf 16040845519) (lf 16040845519)) (lf 25233924200) (lf 8265096191712208519192)) (node (node (lf 11879620745) (lf 112157300195392) (lf 11879620745) (lf 11879620745)) (node (lf 9224362949183415074970) (lf 738672811656380438) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3391803) (lf 1026906483658801180))) (node (node (node (lf 927837191354318982) (lf 8265123224305089069100) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11437512784544503578646) (lf 8265123247394833252438) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1908841) (lf 855785095008075808) (lf 1908841) (lf 1908841)) (lf 963853892201398296)) (node (node (lf 1261025489527685140) (lf 8486511179185817124916) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 15369543813) (lf 137998776762390) (lf 15369543813) (lf 15369543813)) (lf 974947) (lf 1117024658043895920)) (node (node (lf 12013854883) (lf 136347495432250) (lf 12013854883) (lf 12013854883)) (node (lf 5839167571) (lf 828744803935240200) (lf 5839167571) (lf 5839167571)) (lf 69826438225983) (lf 1026904285038542872)) (node (node (lf 11678351531) (lf 1080981565829988416) (lf 11678351531) (lf 11678351531)) (node (lf 123710025195727) (lf 8191029990041315360788) (lf 123710025195727) (lf 123710025195727)) (lf 3473749) (lf 8486457122796149047324)))) (node (node (node (node (lf 1597575) (lf 1080949680932519964) (lf 1597575) (lf 1597575)) (node (lf 12819226791) (lf 126450951569472) (lf 12819226791) (lf 12819226791)) (node (lf 15101304993) (lf 111061010399254) (lf 15101304993) (lf 15101304993)) (lf 3457383)) (node (node (lf 46731190542357) (lf 8486322028001467220020) (lf 46731190542357) (lf 46731190542357)) (node (lf 172627486793778) (lf 8412724223781565628506) (lf 172627486793778) (lf 172627486793778)) (node (lf 199018987479138) (lf 1044946175365283878) (lf 199018987479138) (lf 199018987479138)) (lf 12214337590)) (node (node (lf 88521223397517) (lf 918834384642506806) (lf 88521223397517) (lf 88521223397517)) (node (lf 120410282221763) (lf 138001461231678) (lf 120410282221763) (lf 120410282221763)) (lf 1728691) (lf 810731500105793560)) (node (node (lf 15369281669) (lf 117654858416186) (lf 15369281669) (lf 15369281669)) (node (lf 9003002017000365523092) (lf 909818393321062408) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3293449) (lf 6715425576528734748700))) (node (node (node (lf 1368199) (lf 918828887084318764) (lf 1368199) (lf 1368199)) (node (lf 1080961229026328720) (lf 9150611993433217990732) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1603338648727339076) (lf 8560036930209727168534) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3375481)) (node (node (lf 117110136348821) (lf 1008905279020466228) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015575691422) (lf 1117015861346893920) (lf 105015575691422) (lf 105015575691422)) (node (lf 132507192058063) (lf 1071961177267748926) (lf 132507192058063) (lf 132507192058063)) (lf 117656804573248)) (node (node (lf 12819095707) (lf 963870382929657910) (lf 12819095707) (lf 12819095707)) (node (lf 130306155323533) (lf 16845832362) (lf 130306155323533) (lf 130306155323533)) (lf 7986667575) (lf 1080947480969297944)) (node (node (lf 15503646887) (lf 126450951569466) (lf 15503646887) (lf 15503646887)) (node (lf 2040021) (lf 720657313635237908) (lf 2040021) (lf 2040021)) (lf 3211559) (lf 8264961085922410414108))) (node (node (node (lf 918820095555379332) (lf 94565114052652) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 101716973625493) (lf 8486511196778003169364) (lf 101716973625493) (lf 101716973625493)) (node (lf 61029808136231) (lf 127555698114664) (lf 61029808136231) (lf 61029808136231)) (lf 10201653272)) (node (node (lf 118209782145171) (lf 954862085505450036) (lf 118209782145171) (lf 118209782145171)) (node (lf 55531042086981) (lf 1117024657037197418) (lf 55531042086981) (lf 55531042086981)) (node (lf 132507192107185) (lf 999913472794427462) (lf 132507192107185) (lf 132507192107185)) (lf 1035945571099918422)) (node (node (lf 123705863938201) (lf 1116992771199942710) (lf 123705863938201) (lf 123705863938201)) (node (lf 184725470445649) (lf 1130525565012131902) (lf 184725470445649) (lf 184725470445649)) (lf 9445854497302812360888) (lf 8855392002071987912728)) (node (node (lf 12416589961) (lf 1008922871206674496) (lf 12416589961) (lf 12416589961)) (node (lf 15101305037) (lf 936831195261042710) (lf 15101305037) (lf 15101305037)) (lf 3227973) (lf 85770363158556))) (node (node (node (lf 14026940557) (lf 8486529189186280128556) (lf 14026940557) (lf 14026940557)) (node (lf 105015777091735) (lf 9150566962934502342742) (lf 105015777091735) (lf 105015777091735)) (node (lf 66528037642341) (lf 1071957877122252832) (lf 66528037642341) (lf 66528037642341)) (lf 819740903148535836)) (node (node (lf 88520954929301) (lf 8855464075059188760628) (lf 88520954929301) (lf 88520954929301)) (node (lf 125908377182341) (lf 16845471814) (lf 125908377182341) (lf 125908377182341)) (lf 811059) (lf 702645108646051864)) (node (node (lf 8338730055520019054755) (lf 1026932871938015290) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14295916739) (lf 8559964864919107715080) (lf 14295916739) (lf 14295916739)) (lf 14093884494345342271550) (lf 8855473066865280729112)) (node (node (lf 3288703013) (lf 1026940568519524416) (lf 3288703013) (lf 3288703013)) (node (lf 1008928926708973774) (lf 720657308937617428) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3490135) (lf 8486466129995403804700)))) (node (node (node (node (lf 873787397950718084) (lf 810742495222071340) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1450033) (lf 131948912394304) (lf 1450033) (lf 1450033)) (node (lf 9445746397716005126304) (lf 720658408449245206) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3457387)) (node (node (lf 1243039680132513813) (lf 98960341942324) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 483357) (lf 1026940570264436826) (lf 483357) (lf 483357)) (node (lf 16175177933) (lf 8781650069469870669862) (lf 16175177933) (lf 16175177933)) (lf 1035927978913873974)) (node (node (lf 121506840682637) (lf 1026920777310011446) (lf 121506840682637) (lf 121506840682637)) (node (lf 119860593524939) (lf 138004682457198) (lf 119860593524939) (lf 119860593524939)) (lf 2007253) (lf 810731502924365848)) (node (node (lf 125906229436549) (lf 1080983764853276730) (lf 125906229436549) (lf 125906229436549)) (node (lf 12618104422856248672278) (lf 8781397851398063046664) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3162391) (lf 7822230220953321111580))) (node (node (node (lf 2162697) (lf 1026915279751823404) (lf 2162697) (lf 2162697)) (node (lf 1378133375436881971) (lf 1035940072937799756) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 9003074085041039229124) (lf 1044936278686892054) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3473785)) (node (node (lf 7822230220957885309074) (lf 1080962874132135988) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 105015575691422) (lf 1035953267077333092) (lf 105015575691422) (lf 105015575691422)) (node (lf 1080995317645164718) (lf 1071978769453793374) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 868416)) (node (node (lf 14966841503) (lf 8412724203990356328502) (lf 14966841503) (lf 14966841503)) (node (lf 8707800064226900869260) (lf 16845979818) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16577781975) (lf 1026904284635594776)) (node (node (lf 11208532105) (lf 131948912394298) (lf 11208532105) (lf 11208532105)) (node (lf 2039961) (lf 101165003014164) (lf 2039961) (lf 2039961)) (lf 3178801) (lf 8855256896282189807644))) (node (node (node (lf 1433745) (lf 7896161321232462676012) (lf 1433745) (lf 1433745)) (node (lf 1098977826827436180) (lf 1035944469642133588) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 131407143526567) (lf 8560027928508030550048) (lf 131407143526567) (lf 131407143526567)) (lf 14362402902)) (node (node (lf 7896026202252887867526) (lf 8486466143189543338036) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 15369543875) (lf 1103463281693196296) (lf 15369543875) (lf 15369543875)) (node (lf 141303419363505) (lf 8560289163674697580624) (lf 141303419363505) (lf 141303419363505)) (lf 117656804900950)) (node (node (lf 1008894837821505680) (lf 116553870213178) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15101206733) (lf 138004279394374) (lf 15101206733) (lf 15101206733)) (lf 2056413) (lf 963853891597418520)) (node (node (lf 1044936280432230564) (lf 1080980466318344256) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 14832738461) (lf 13557497996) (lf 14832738461) (lf 14832738461)) (lf 3293511) (lf 1026906483658850332))) (node (node (node (lf 10134659219) (lf 8855473077860397006892) (lf 10134659219) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 9150593984532266614870) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15638257893) (lf 828753601907441700) (lf 15638257893) (lf 15638257893)) (lf 1116987274648551468)) (node (node (lf 6789122479188201341064) (lf 1080962875072053300) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 179227241136199) (lf 137998641971220) (lf 179227241136199) (lf 179227241136199)) (lf 2056437) (lf 702645111867277336)) (node (node (lf 1315106070263595045) (lf 1117004865827602490) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 14430134419) (lf 6125039683181291503624) (lf 14430134419) (lf 14430134419)) (lf 141303889133792) (lf 1116976278928293912)) (node (node (lf 792728653582860428) (lf 1117012562409111616) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1008928926440472734) (lf 747678906701889556) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3490139) (lf 8412724189696705167388)))) (node (node (node (node (lf 10000375941) (lf 8486313016404165951532) (lf 10000375941) (lf 10000375941)) (node (lf 167133284139057) (lf 131949851967552) (lf 167133284139057) (lf 167133284139057)) (node (lf 7181492323) (lf 8781370837496880168982) (lf 7181492323) (lf 7181492323)) (lf 3408241)) (node (node (lf 117108525670547) (lf 1035926877187293236) (lf 117108525670547) (lf 117108525670547)) (node (lf 434221) (lf 1117012562812010586) (lf 434221) (lf 434221)) (node (lf 15906480301) (lf 1071961176328224830) (lf 15906480301) (lf 15906480301)) (lf 524346)) (node (node (lf 990879889489084556) (lf 1116992771199598646) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 22280798285) (lf 138002266587168) (lf 22280798285) (lf 22280798285)) (lf 8121147495) (lf 819738699360550936)) (node (node (lf 19730841639) (lf 123152416636986) (lf 19730841639) (lf 19730841639)) (node (lf 16577650839) (lf 1071957875511640072) (lf 16577650839) (lf 16577650839)) (lf 3490073) (lf 8486313007608072929308))) (node (node (node (lf 10268844169) (lf 1116987273641410604) (lf 10268844169) (lf 10268844169)) (node (lf 12282388643) (lf 9150666036628746534988) (lf 12282388643) (lf 12282388643)) (node (lf 9003074085041038983332) (lf 936831191234428950) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3219847)) (node (node (lf 47832447000599) (lf 8265060178308352278580) (lf 47832447000599) (lf 47832447000599)) (node (lf 1441187619047604256) (lf 9150666049822886068324) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1974385) (lf 8781532989073698357310) (lf 1974385) (lf 1974385)) (lf 963886877550231636)) (node (node (lf 53328528777241) (lf 8486529194683838267446) (lf 53328528777241) (lf 53328528777241)) (node (lf 14966989007) (lf 138004682588270) (lf 14966989007) (lf 14966989007)) (lf 2039929) (lf 1116976278525181976)) (node (node (lf 15637815463) (lf 963882476215304256) (lf 15637815463) (lf 15637815463)) (node (lf 122610245001371) (lf 936830095749414932) (lf 122610245001371) (lf 122610245001371)) (lf 3391797) (lf 954848888547131420))) (node (node (node (lf 1695879) (lf 8265105209906579554348) (lf 1695879) (lf 1695879)) (node (lf 34638307581975) (lf 116556689129556) (lf 34638307581975) (lf 34638307581975)) (node (lf 1071984270166999206) (lf 7674593220167616217120) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 819738704125280280)) (node (node (lf 18143619768341) (lf 8486484157588052852788) (lf 18143619768341) (lf 18143619768341)) (node (lf 15369609413) (lf 137997836664840) (lf 15369609413) (lf 15369609413)) (lf 8892402629997261095088) (lf 1117019160485757030)) (node (node (lf 11476967587) (lf 125351036977210) (lf 11476967587) (lf 11476967587)) (node (lf 16175079633) (lf 666609719791747080) (lf 16175079633) (lf 16175079633)) (lf 2007277) (lf 1008889886529028120)) (node (node (lf 1044936280432214152) (lf 1008923970718318656) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 69825498701911) (lf 1044939576550686782) (lf 69825498701911) (lf 69825498701911)) (lf 3342673) (lf 1116978477548437532))) (node (node (node (lf 10403111059) (lf 819754092120686644) (lf 10403111059) (lf 10403111059)) (node (lf 101717107974297) (lf 1026938371241181270) (lf 101717107974297) (lf 101717107974297)) (node (lf 16175145189) (lf 8781505953182282924068) (lf 16175145189) (lf 16175145189)) (lf 12080119860)) (node (node (lf 120407194820755) (lf 963870381587251254) (lf 120407194820755) (lf 120407194820755)) (node (lf 1908933) (lf 138000119021590) (lf 1908933) (lf 1908933)) (lf 2023651) (lf 774702703086764056)) (node (node (lf 99517413499043) (lf 1026937269984591930) (lf 99517413499043) (lf 99517413499043)) (node (lf 46734814781461) (lf 720650711867850760) (lf 46734814781461) (lf 46734814781461)) (lf 3482023) (lf 774704902110019612)) (node (node (lf 1062946280693858444) (lf 1080987063388209216) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 193520556818512) (lf 999900282278887444) (lf 193520556818512) (lf 193520556818512)) (lf 3408225) (lf 8855464061865049227292))))) (node (node (node (node (node (lf 1597573) (lf 1080949679992946716) (lf 1597573) (lf 1597573)) (node (lf 11745452199) (lf 1080989262411497536) (lf 11745452199) (lf 11745452199)) (node (lf 15101321377) (lf 8781587009179482718228) (lf 15101321377) (lf 15101321377)) (lf 3424613)) (node (node (lf 7748434236364146507923) (lf 8043600170231632674868) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622837) (lf 1117010363385987158) (lf 16711622837) (lf 16711622837)) (node (lf 16712081641) (lf 8560145025396877279270) (lf 16712081641) (lf 16712081641)) (lf 98965107228724)) (node (node (lf 1286173) (lf 100062672142390) (lf 1286173) (lf 1286173)) (node (lf 127557309071496) (lf 137999850618918) (lf 127557309071496) (lf 127557309071496)) (lf 2056371) (lf 9150359763266782461976)) (node (node (lf 15369347237) (lf 981902372551442490) (lf 15369347237) (lf 15369347237)) (node (lf 186922681532436) (lf 828753600028393480) (lf 186922681532436) (lf 186922681532436)) (lf 3211529) (lf 774704904928591900))) (node (node (node (lf 13221798021) (lf 819749697295401004) (lf 13221798021) (lf 13221798021)) (node (lf 16174686381) (lf 9150593979034708475980) (lf 16174686381) (lf 16174686381)) (node (lf 15504007331) (lf 747680006213517334) (lf 15504007331) (lf 15504007331)) (lf 3424627)) (node (node (lf 117110136316053) (lf 954862082686713908) (lf 117110136316053) (lf 117110136316053)) (node (lf 69823350956091) (lf 123153758896224) (lf 69823350956091) (lf 69823350956091)) (node (lf 69826572574823) (lf 936853188446388286) (lf 69826572574823) (lf 69826572574823)) (lf 136348502523962)) (node (node (lf 12819112095) (lf 9150539923744552026166) (lf 12819112095) (lf 12819112095)) (node (lf 130305886871693) (lf 138002266636326) (lf 130305886871693) (lf 130305886871693)) (lf 8523800631) (lf 1026904284635545624)) (node (node (lf 15503515811) (lf 1080989262411497530) (lf 15503515811) (lf 15503515811)) (node (lf 2040023) (lf 1044909887320539144) (lf 2040023) (lf 2040023)) (lf 3309861) (lf 819740898383806492))) (node (node (node (lf 112711552835717) (lf 1008900880973955116) (lf 112711552835717) (lf 112711552835717)) (node (lf 1387137825643986964) (lf 963886875604074580) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 57731273252903) (lf 91269800443942) (lf 57731273252903) (lf 57731273252903)) (lf 3441023)) (node (node (lf 100615985504407) (lf 8486457135990288580660) (lf 100615985504407) (lf 100615985504407)) (node (lf 15235375299) (lf 9150666050922397696102) (lf 15235375299) (lf 15235375299)) (node (lf 1657386792662138928) (lf 8781695118660283990078) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 116557293273172)) (node (node (lf 88521357631641) (lf 9150620988537844842550) (lf 88521357631641) (lf 88521357631641)) (node (lf 1712209) (lf 16845979832) (lf 1712209) (lf 1712209)) (lf 17249018103) (lf 8412670144302153367576)) (node (node (lf 12416491657) (lf 1080976068271767616) (lf 12416491657) (lf 12416491657)) (node (lf 14832853205) (lf 747680010911137814) (lf 14832853205) (lf 14832853205)) (lf 3350935) (lf 85769020981276))) (node (node (node (lf 9731940489) (lf 8486484153190006341676) (lf 9731940489) (lf 9731940489)) (node (lf 11437512780695877238806) (lf 8412697199984778100822) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 62129454243941) (lf 101165807747104) (lf 62129454243941) (lf 62129454243941)) (lf 1008889888475185176)) (node (node (lf 1261021641035644936) (lf 8855446060660679245876) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 125908377247941) (lf 16845586572) (lf 125908377247941) (lf 125908377247941)) (lf 974931) (lf 136348502573176)) (node (node (lf 15235080355) (lf 8456241210) (lf 15235080355) (lf 15235080355)) (node (lf 6107603027) (lf 7010438362724686807048) (lf 6107603027) (lf 6107603027)) (lf 1720444884563640414) (lf 9150611964845915668504)) (node (node (lf 11544125602) (lf 1117010363385823296) (lf 11544125602) (lf 11544125602)) (node (lf 123710025195679) (lf 6125039689778361270292) (lf 123710025195679) (lf 123710025195679)) (lf 3490133) (lf 954848890023739420)))) (node (node (node (node (lf 1335443) (lf 1116978477951549468) (lf 1335443) (lf 1335443)) (node (lf 16040452263) (lf 1080990361923141696) (lf 16040452263) (lf 16040452263)) (node (lf 17248821457) (lf 936833394955386902) (lf 17248821457) (lf 17248821457)) (lf 3342697)) (node (node (lf 46732801155093) (lf 819754095341912116) (lf 46732801155093) (lf 46732801155093)) (node (lf 532539) (lf 8486511200076538052698) (lf 532539) (lf 532539)) (node (lf 199018987479138) (lf 1071967773129556006) (lf 199018987479138) (lf 199018987479138)) (lf 954863185621057590)) (node (node (lf 86322065875085) (lf 954863182198341686) (lf 86322065875085) (lf 86322065875085)) (node (lf 120410416439491) (lf 16845586502) (lf 120410416439491) (lf 120410416439491)) (lf 9224480056518695862450) (lf 7822230218754297856024)) (node (node (lf 99517413499013) (lf 1080981565829988410) (lf 99517413499013) (lf 99517413499013)) (node (lf 1761367) (lf 7674593206973476683784) (lf 1761367) (lf 1761367)) (lf 3326217) (lf 810733698726395932))) (node (node (node (lf 1122313) (lf 954857684640153644) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 1035940071595622476) (lf 1466419) (lf 1466419)) (node (lf 1603338648727339044) (lf 855785094336987158) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3408249)) (node (node (lf 117110136283269) (lf 1026919677798383668) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819284142) (lf 1035953265735155812) (lf 12819284142) (lf 12819284142)) (node (lf 132507192058031) (lf 130854232637510) (lf 132507192058031) (lf 132507192058031)) (lf 14362001472)) (node (node (lf 14966579355) (lf 9150548930943806783542) (lf 14966579355) (lf 14966579355)) (node (lf 130305886822541) (lf 138001461362750) (lf 130305886822541) (lf 130305886822541)) (lf 16712130791) (lf 1116976278525132824)) (node (node (lf 8486322024707295297670) (lf 1080990361923141690) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1745049) (lf 747678911399510036) (lf 1745049) (lf 1745049)) (lf 3227943) (lf 8412535038512355262492))) (node (node (node (lf 918828891648401540) (lf 1080958476085624876) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1098979476296319140) (lf 9150593983432754987092) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 108203214782563847118798918) (lf 7010501426313609642016) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 12214919222)) (node (node (lf 118209782210711) (lf 8043744285419708792884) (lf 118209782210711) (lf 118209782210711)) (node (lf 178127595208773) (lf 136347898544234) (lf 178127595208773) (lf 178127595208773)) (node (lf 132507192074449) (lf 1044957166320730182) (lf 132507192074449) (lf 132507192074449)) (lf 126458199326806)) (node (node (lf 123705863938193) (lf 100064014712886) (lf 123705863938193) (lf 123705863938193)) (node (lf 14027448525) (lf 1130534361105285182) (lf 14027448525) (lf 14027448525)) (lf 2056411) (lf 8043744270026546003992)) (node (node (lf 15637881009) (lf 1026937269984591936) (lf 15637881009) (lf 15637881009)) (node (lf 15101304989) (lf 1044917586318131222) (lf 15101304989) (lf 15101304989)) (lf 3162439) (lf 918820090991345692))) (node (node (node (lf 11879587985) (lf 9150611975841031946284) (lf 11879587985) (lf 11879587985)) (node (lf 7010591510958326464662) (lf 8412724221582542372950) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1621361844068098148) (lf 7231979448788838760480) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 85770967138332)) (node (node (lf 10268893333) (lf 1026919679543509044) (lf 10268893333) (lf 10268893333)) (node (lf 8412670172895966150788) (lf 16845979788) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 679987) (lf 702645109048705048)) (node (node (lf 1351717) (lf 1035940071326974010) (lf 1351717) (lf 1351717)) (node (lf 14295916691) (lf 8781325793804024987656) (lf 14295916691) (lf 14295916691)) (lf 17249018097) (lf 1116976278525526040)) (node (node (lf 97318390292621) (lf 1035947767908483136) (lf 97318390292621) (lf 97318390292621)) (node (lf 8265145767599913156766) (lf 8191075026037589147668) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3359067) (lf 963856089278496796)))) (node (node (node (node (lf 9463472261) (lf 7822230229749414133804) (lf 9463472261) (lf 9463472261)) (node (lf 62126769446957) (lf 136347495776320) (lf 62126769446957) (lf 62126769446957)) (node (lf 1859683) (lf 7674566193072293806102) (lf 1859683) (lf 1859683)) (lf 3285391)) (node (node (lf 86321931657363) (lf 963869282075623476) (lf 86321931657363) (lf 86321931657363)) (node (lf 532533) (lf 8855473103149164445786) (lf 532533) (lf 532533)) (node (lf 16175177901) (lf 104465954062398) (lf 16175177901) (lf 16175177901)) (lf 1116992772206690358)) (node (node (lf 121506572181645) (lf 1035927976698970166) (lf 121506572181645) (lf 121506572181645)) (node (lf 119860459299010) (lf 138000119103520) (lf 119860459299010) (lf 119860459299010)) (lf 2007221) (lf 8855247886883911794712)) (node (node (lf 8412526040113556504708) (lf 119855223881786) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12618104419007622332438) (lf 855785093397463048) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3277079) (lf 7896017197248293535772))) (node (node (node (lf 17716936713) (lf 1035922479140782124) (lf 17716936713) (lf 17716936713)) (node (lf 12282405043) (lf 1080976068272013388) (lf 12282405043) (lf 12282405043)) (node (lf 9003074085041039229092) (lf 1071957876451164182) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3506553)) (node (node (lf 7822230218758660702340) (lf 98964502741044) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362592305) (lf 1080989262411546724) (lf 4362592305) (lf 4362592305)) (node (lf 131957436039342) (lf 1071984267011932264) (lf 131957436039342) (lf 131957436039342)) (lf 9060728896)) (node (node (lf 8191210140627843104918) (lf 1008906379203444790) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8707854109071898132620) (lf 138002669322320) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16577781943) (lf 1035911484024553496)) (node (node (lf 15637733541) (lf 136347495776314) (lf 15637733541) (lf 15637733541)) (node (lf 1117015867253227672) (lf 855765302456598548) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 3244337) (lf 819740902544556060))) (node (node (node (lf 1695889) (lf 954857686116761644) (lf 1695889) (lf 1695889)) (node (lf 1098979476296204436) (lf 8855473099850629562452) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 135805726941351) (lf 828753601639006240) (lf 135805726941351) (lf 135805726941351)) (lf 15033491552)) (node (node (lf 7896026205551489900678) (lf 8855401024664405458996) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 125907840311491) (lf 1130485978969063432) (lf 125907840311491) (lf 125907840311491)) (node (lf 132507191877809) (lf 8781695136252470034526) (lf 132507191877809) (lf 132507191877809)) (lf 1117018060974129252)) (node (node (lf 1008894837821472912) (lf 117653516058682) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 16174948557) (lf 138003609108574) (lf 16174948557) (lf 16174948557)) (lf 2105589) (lf 8265123213309972791320)) (node (node (lf 1044931881714614408) (lf 1117009263874179136) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1826911) (lf 127555697999976) (lf 1826911) (lf 1826911)) (lf 3391821) (lf 1035913683047809052))) (node (node (node (lf 10403094675) (lf 1035922480751755308) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 1008923972731666518) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16175145191) (lf 7010510435711887654948) (lf 16175145191) (lf 16175145191)) (lf 98965106671668)) (node (node (lf 87421711769747) (lf 100059853570102) (lf 87421711769747) (lf 87421711769747)) (node (lf 179227241136199) (lf 138002266488852) (lf 179227241136199) (lf 179227241136199)) (lf 2007267) (lf 8855139800492854706200)) (node (node (lf 11611185315) (lf 112158642372666) (lf 11611185315) (lf 11611185315)) (node (lf 14698569923) (lf 828750301493461000) (lf 14698569923) (lf 14698569923)) (lf 3187075) (lf 6641602571436743295004)) (node (node (lf 1062946280693907620) (lf 1026943867054456896) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1004422578034032798) (lf 8191102047635353419796) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3162463) (lf 1008892085552283676)))) (node (node (node (node (lf 11074117765) (lf 8855247897879028072492) (lf 11074117765) (lf 11074117765)) (node (lf 11879702701) (lf 136347898544192) (lf 11879702701) (lf 11879702701)) (node (lf 15504023779) (lf 6125057705276382412822) (lf 15504023779) (lf 15504023779)) (lf 3457393)) (node (node (lf 117110136283283) (lf 98963160514612) (lf 117110136283283) (lf 117110136283283)) (node (lf 434205) (lf 9150612004428334268512) (lf 434205) (lf 434205)) (node (lf 1080994217999302828) (lf 855785096081817648) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 116557292929082)) (node (node (lf 990878240020267148) (lf 100064014368822) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 130306155323595) (lf 138000119136292) (lf 130306155323595) (lf 130306155323595)) (lf 8121147479) (lf 819738703521300504)) (node (node (lf 161635054829607) (lf 1080987063388209210) (lf 161635054829607) (lf 161635054829607)) (node (lf 1108007568553951382) (lf 7674701293364533772296) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3522841) (lf 810733701947621404))) (node (node (node (lf 1187977) (lf 94566456180780) (lf 1187977) (lf 1187977)) (node (lf 12282388627) (lf 1117004866230616140) (lf 12282388627) (lf 12282388627)) (node (lf 1892455) (lf 999910178017755158) (lf 1892455) (lf 1892455)) (lf 3416479)) (node (node (lf 152837887819799) (lf 8486421107193269551156) (lf 152837887819799) (lf 152837887819799)) (node (lf 13624713411) (lf 1080989263351119972) (lf 13624713411) (lf 13624713411)) (node (lf 62129856913489) (lf 936853181466984510) (lf 62129856913489) (lf 62129856913489)) (lf 1008922873824018516)) (node (node (lf 53330676293661) (lf 1026920777712959542) (lf 53330676293661) (lf 53330676293661)) (node (lf 16040730831) (lf 1130507971886301232) (lf 16040730831) (lf 16040730831)) (lf 206716307161192) (lf 83571339952152)) (node (node (lf 12416508041) (lf 1008918473160097856) (lf 12416508041) (lf 12416508041)) (node (lf 9224371956933029675210) (lf 999880490532716564) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3359031) (lf 963856087936090140))) (node (node (node (lf 1433759) (lf 8486466138791496826924) (lf 1433759) (lf 1433759)) (node (lf 65424633159703) (lf 9150666041026793046100) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108013067185963174) (lf 8191102054232423186464) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 83571943882776)) (node (node (lf 13745439023113) (lf 8855419039062914973748) (lf 13745439023113) (lf 13745439023113)) (node (lf 13758931077) (lf 138002266390536) (lf 13758931077) (lf 13758931077)) (lf 9445818464107209818288) (lf 126452897923174)) (node (node (lf 12013838499) (lf 126450682822714) (lf 12013838499) (lf 12013838499)) (node (lf 16174948497) (lf 828743704423596040) (lf 16174948497) (lf 16174948497)) (lf 2007261) (lf 9150593950447406153752)) (node (node (lf 96218878664867) (lf 1026938369496236096) (lf 96218878664867) (lf 96218878664867)) (node (lf 69825364451415) (lf 6124994653782087483412) (lf 69825364451415) (lf 69825364451415)) (lf 3375445) (lf 85770363207708))) (node (node (node (lf 12013723795) (lf 819754092523339828) (lf 12013723795) (lf 12013723795)) (node (lf 136901614297269) (lf 1035945569153761366) (lf 136901614297269) (lf 136901614297269)) (node (lf 16175145189) (lf 855785095410728998) (lf 16175145189) (lf 16175145189)) (lf 954862086109429812)) (node (node (lf 86871888846994) (lf 981884780365168694) (lf 86871888846994) (lf 86871888846994)) (node (lf 1613961) (lf 1130500273559961622) (lf 1613961) (lf 1613961)) (lf 2023635) (lf 7822194189957278826520)) (node (node (lf 125905692565667) (lf 1035944469373550650) (lf 125905692565667) (lf 125905692565667)) (node (lf 186922681647172) (lf 8191075019440519381000) (lf 186922681647172) (lf 186922681647172)) (lf 3514795) (lf 7822194192156302082076)) (node (node (lf 11879702699) (lf 1117015860944044096) (lf 11879702699) (lf 11879702699)) (node (lf 193520556818464) (lf 1044936278552674324) (lf 193520556818464) (lf 193520556818464)) (lf 3440993) (lf 9150611967044938924060))))))
set_option maxRecDepth 524288 in
private def p20672 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c06010804c95ff0fdc1d283f295f7153c18c4af9805a08040324453841e12dc25d845309c52bce12e85b295db0d14268c50309f6081426841ef83fe07ba15bc2b7043906f60de845886b30d6403241f183e22d3a574c20b03d2004c2a783430631133e19f850309f61f9c10584b70976133c22f4ae5841607a2464c02100951b2e07080be8207018402f81030a9e2c240f4801306322c4235cc25d1a7a066a312c63f0c4a13c22e7c2190062165613585b68983155427d85510a0a2c5c5758b3516662d0c1c8839f082a2cdc1fd86ca8207040c09784c116521f9c59c44c18206018402f854f09822c8c0f4801306322c9a260c6b90b9e18ec2c287e70b2a048c2608b168d7316543f38b3307220bc22cac10304122bec3f38afc8207082402f810315ca082409681031602048c57c85950a0e13ec0cc827915fe0ae434641038b2a048c10485b311920384579810315d116ce35c85fb0b66066a35cc58d0061134625d84b709a2117a2cac595024604b41048af916022c2c57682b90d3a0aac35c4b0b8412017c572cafd03de2b922cac123025a097458c80e10062161431d8595025a048c58c80e1025e2d3405f839116912bb659f825d15fd2b8610284ba8b9b18ac2e641ef83de079256ec20509b1232606f88c895b309b40a14ad7852e227e147889e95a707f40fd81ff03d12ac6148829712c1171631f85c49193038c57c41f380d607cc69847e782c6081c0f447158fce1c54464808d0f3d1f9e558808b011e1f9a558c74b01221bd23b9c3671a4115fe2bf85e68db728c41ff46d98a361502318c6330c6117b62f686030c95178631f85e08c8304b415945af8a4a0f742b5458983ce0794007805f19d115de2348cee841304ac69341038a9e01dc087810284070844101820889eb190c3208d1a89bf0d141f944c181c200c2191c62b0b5d09b62d0826b8c561622104c26b04122c9c36c8b22841309b41358b2b04da07c4585826b0aa6154428184fb1a860c8c0e481c709b6116c26f8b0515be2d6426084450eda038458e8d2f04122cd226fc1c909be1b643b986da89bf11142268b5486472c2c13581f10aa6154428184fb09be136c22d832316421b6458f43238a0613d42a9843703ae15dc36c81f706461dce2608b3a86472ccc5758b3b089a019c00b8ab1009e10ac1918b308db3153c5a945779a822d642bb819d098233ea2bbc1eb1a4a2cd226fc1d103e209ac26f8adf1a8229fa26fc1f104da2b5c6a186d90aa615442bb844d094612a456e877309be0d1c19d8aec8ee71dcc0708b1b1a5e08245994577833a16ac2bb85b51a7a2b645a18ad295b307c45858ae10986086c0f58d2515b12b5e56b8b031a8b113453fcd3d03391b66135826d1a8a1b6459a8209056604b458846d983e2140c27d846314fe08245918b33089a1b6253fc54f0a0a13ec1598061026a0c641cf801303d229fc5914d458a9e2c1457e8b53841207a4159801300c20c6253fcb33167211341c88a7e95db153c18a8aed06422d4a6a1c281055d3506593844d16a134fe583844d161d34c600f804a965b0084027426d9a6209b45964b4386762d0a69ec5ab0aee161401a45d38c56174a596c209165934c609882b29a5b16cc2fd85d49687153c6964b2b8a0e13ec13a82ae96172cac0968b0a96572c2c5958ce904122bc600781e8882301c420881568b730cec03245798af216e230bc63b0b2909ae106861704d62cb230bc16303d109ae13582ae83e307c45a18d3115e207bc59e41f183e234c42a9821503ee08240f4800f0c2e2c520f8caf11a6207c459e4d3b841a09d269cc10d1a6534de31d85aa9a6b18ec2e74127824e080c1594d338a9e0402698cd25167934be09382b28c2f04b467445b180ea03422cbc5970c2e16c22c8c63d0b2134b619083149a5715e42d94d298c8a184631f86109a4f153c30f4d2584120792136c26d055d187e03e81048afb15f430f4ce98a9e04122e1c51b19d10ac61aa84d8855f0ac402f82ae8b03084425d80610565059e2c085c282cb05940b3850e9a4706641314d218702347e2f385430aff15fc31b45838b06190268ec13d07fd346e28d856a8b7b18fc2de4d198a2e34622c1c5830c5a150a68cc23704a1345668a88349a2f14442b784870a99345614788489a2734241ff4d118a36150a0afc15f0029343e0a083fe9a1b178c1c04d0b8a4e15aa2dfc6430b7d121624284d89a13178431f85fc9a0f02f413246278c4e13c22f1c6330bc516762bf859c8bdf177c32185ee8af715ec2e082649a0b177c2f5c6430bd510a6287800f002210a2681c52d017a0e52680c20703c5186e32086430c3533fe1fe8a318c6218cc2ff4a2d8a4e0aa41314a2b86ca0dfa514ca291456119c2368a32945728f42348a30945328b4515846b145133f64b6897508da25ca67dc21b0b5618ec2da4cf98c2e165a0b0c05d0029057e0af81610a1d17de31d85f699ef0f3419c415980a201640aa415382b2014c0a94cf5893a158a1f8c517031610f21f6c3f100c20fb2679c3d50ac533c610581e483c3058c0f04cef8a8210bc676c62f0c0b18fc3024ceb879a158a674c54119cf15a43168ce58c861902671c51f0a853386290854299bf337c147829b0f91337e3ed829512c5337614d82a1109d1e263ed82990f11336e1b6836f002933660b18207035d) (ReplayFast.packedGroup 6 0x158408e457b8a422d6a132c57b0c8d059e0b3826496b709945acc54302cf059c31c44e58bce0e021c9c5e70c6e33820b5c4e509d60e4a0b4c16902d6143a5abc40707e92d56039836096a7029412b4b518a4615a25a7ca03053221b243cca1b053221e227ac4f50c592d36676854090f721ec14c8a1e90d321a44fa49d78532275a5a5c41b0865215e4e9829910ad21a614c8868969315f431a488f911e0a5c48c463f8832107449f44e9852e1c2217ac07100d22ef2134c63f05e9098613084e904d12d1e01180b6865b0cb4027849706c12d0e01380149683109459fc5370a1d17d622182f2843b130c10e40d9825601f406c45f38bea192c2f9860d094a12342728566967b129464e4b3b87aa01240904b3996660f742ef8ce50acd228e14b88a2944b0d245124b37966e0a3c14a829303061df259bcb370f720a640c1877a966f0a6c150818310551ef63de829b12a92cd620c842e96670d941c04b31883216d22f1c3650bc52cbe1ff8b298c02192a2f1c5af0702178c3234b2781460942592c183049d2c8e051828504a12c8614b895e8173146c3b940b58172000c05a4b1f894a15a258ec06d06c1175e2eb8612963715bc2b14b198926138a58ac06d009d2c4e2f08605085a13ac1bf4b1186ca2c3e2f0837e961b0dac1c64b0b83220952584c47d08692c1e29c839e960b14e41394b038ae6158a57fc2310552099257ec5170ac50eee1dd85f186ce34342f846b38c5e150a352c6b3051e1a9257cc5fd0bfe1784318838109ce150a57bc18304a92bd60a0840095df02ac1c64aeb8846108400a4ae987020dfc04482cb02420ce409c834708012b9e1108b0a95c7053c0a4806495bf02b412a4adb8316093a56cc6310c250c761a4831c90b718c42a14789883612421ddc367077517562ea8d2b0339190e1e483c48c7f2ca401a463d879e048231dc01700990fa61f48371077d0e6e04180fe80630ae401841018736036203bc0770246042c07f408581fe040404283be84db135c116419f84da067a319c237049d102620481568c57163c2ee834c865702cc05c8079049d09b669682f4828b09b40a2411780da045c195804c8c53026c0bc80148c4f01d4068462386ba138a310c35709c5186610882b4832f003c03f8251032d185616182c10a1d09de30083fc84df09bc280827683430684307cd2d05e509ae13580348c0f33743c446038c66189a2e0c6330b81166e319859a8baf18cc30345cb8c7e175a2c9c62b0b2517262e585c88b3f172c2cf46018c0618022fac6030be9179e30185e68c1b188430a460b8c4218322dac6430b6917ee321860a8b8f171c30745dd8b8e17722ddc5fb0c31169e2fd85a6846b18f411a45a58c7a1692278c62909e116d631184f0846b16ec11a44378a2610da129c51704a5095628b8254835f00b40d743c18a9e0f021e1c54f07850f162a783c4877f153c1df40d18056034206bc02b01ad036601580d881ab00ac06a40d38056034a21ac513086910f6289843c8873144c21c443b8a2610ea1c6c5150719094628b825084af145c12b424f8a2e093a2a6c5110a9916c60168cd88207040c57145a182062b6a0a1c5a1028500c656c803081db049401580ed0b6116ae24e81f684330ae410c458987ba216a104c357066107365a38b11039a048c69c8aee839b2c440e6810315be06fc5938b4b04122c1412e819b0b5618ec2da8b41163a0ae410c81eb0b122cd2370c01105dd073637081cd168d1b860818ade8d9f082c25d45b3898a0d322aac2930f7113063d282a90f7107be1118064837b0e940ab4103837a080c08182b3037b040c2a781bd161a04140088b4b0632018c58c41bd837a07bc3f3854f02061554584810500220c641a08afd16722bac69c84c08aab08245844505965600d20f7c54f020614145878b250412041403b81ee8a0b06f4282854f02061554082801115ce0c622aac505162a2c1c69f8a7e8a0b040c1a18ae915f60044268cce9161106f65a881bd0fce2cd20dec54f02062c6c57f81bd1622082428284fb073e140c2318b5b160a2d5c6a083910d9d07be58181ef15e906f658d81bd020615542a78b111a660414004807709a2114c107806500e201b409044d1962208242a78103020a01dc5938b0515ee07be12e80df0b6506f60de8b1903fe2cba0dec103037a13443f3820103de2c22268c1bd0206153c26886e106322c3c00881048dc313440de8103161e07bc0ff8b348acb089403244d1837a153c0818aff09f613442818463037a040c2a78565063200446748b15162634fc370456589a206f4081850709f62c4410481ef04f207fc2b241ef8aaa153c57c41bd837a018c58f41bd89f613440f7820915ce01742a78103020a003c2818063037a2c82573cae706822c6e0318b1a95cf082428384fb04f2018c2a78103020a003c0f485659672159459e844d1645159627d850308c62cf45918afd0aca09744a441ef961207bc57346e18aca1b82590c50709f606bc0dc827295f334cc082800900ee2cc403244d1840a040c2aa854f09a21f9c5848d33020a01dc5908af9166301ac037812096570bc4594cd350b092c66081854f161a2c6459744d189a20814590c34316352c7e081854f161e2c645994b1b8206153c5888b3516332bc40824b1788f6117a229c5510aa6114a585c22900c9)) (q (ReplayFast.packedGroup 6 0x10f2374c1410dd1353e180845c9a7b228414a87a09a63122431047b9852e0a7c14887b89a270a5c14f87d88f1f342c14d828f0f1d342e3c882951129040609981008c530624314419780ea065a634c46918d12ce62928b38872f147c1cb45f3894a17ca196c06d06592d5e0948b568c4715cc3114621892a188232ec12f0cb90a261ea8288966b119c59a44d18552342a005c00b00b607a4004805909a134260518d4e822f007408b4d0589120c1a34ec29705221a722bfc57f19c5340628f8d1f1acd33ce1a3802f05960c1a66bcad90a853356285845e99a3143413a420b8686082c25a4ccf826a0fca3dec7bd051e0a543e84ccd851e0a543e947f38fe60a544c94cb388da11ac4d14c95859a2d2a1cbc365072d2966294851f0a4a2b2a519ca59059a28ca31dc0670c75324e1b583c09923143c30a8c8b884e00520b1c1631a0119761a083bd07e512ce1e785730cb9056e0ad81ae896312c403184b298d3147420c8d590a813106226819c97430f540904b83821a01325b5c36706fd2b562c185668d931ab4207c29b0ce1102e207840b0ac502fe1c880be84370a6410d46bf805a14d422f40f38052002400085170a2a2b5407980b6828b03840a280328d2700ac28484fd073d1a2e25382a916a1199e02d80590569198e27a86d88cc307245c1465d892e158a227c2910d4d05ae0b5844e8c3314fc2da862c88c3145c679445d88c213f422e459781be2fb2298c51b0acd0a2624e80490671097e1b583ee84b3017400684950625040e24583a7075a097c1448531017a096406f80e100b2014406d815702060d1c014800900020c1c16585970c321974347461986ca344c1c1459781b60024000865d0d2514c612c828904be037c0708103068e00a436483ad060e1af416583ff1a120e1a12fc25900b2014414480db02ae040c1a3802904be14c407183ad060e198c16586bf0a5a0d9469e83828a63017402c802b0a61097e02c80510512036c0ab805d0056097c298c3f51831097e02c80510cc1096602c805d005600a412c83f516d5096602c80510512036c0ab8103068e00b4014866704b202f435686c90d7e0eb4183859717022dd45be82cb0a62111c12e825f174218645bc466780b2014414480db02ae0174014866707ea2dfa333c05900a20a24330c0db02ae0024000868b075a197633380b705061522144c2891ae2016402d82b500ba0e9c1da866107ea19ac32e82a9195130fe09c80f485130a246b74c2b892610d25f0c3c915f9152601580290a912e8634a86c10d9a0d9405e8d0496c3023c1c346678a6609fc6b545958b2a086a30cc61908c114c602e80590a620fd22cbc05900a200a406d814102ae2dfa2a4c1a30a922d7c01580290a9703745b245498056068c0148b768347068c07080e317c1068e5f480df182503060d185970181135e0708c68863f00ac0148b6b0a962dfa081c66701b6017402c8051074e0eb41fa810309ae055c18f44d780b201741fa80db001200042a480b704fe135a2a4c02b005215245b5854b81ba2d822a4c02b192a038c5f244d780b201741fa8c2b01b6016c015800900020ad434584d7192a038c6498be489af00ac0148b6b04ba2e8218fc02b00522dfc64a8c188207040c333805900ba0e9c1fa8c2b0a9600b40148d711ae60c7c6488cb309ae076a18fc05900ba0fd4015831e8207199c02c805d074e0fd42a5802b1916040c6b88d73063f1a5469886cc8207016402e83a707ea199c1d680290206036c2888051005600240008549199a2dac620836102ae30640718be5187e02cc18f8cf2999b016402e83a707ea199c1d68c9500b201741fa80db00a200a4004800102ae2dfc06e8c9316c1325606d805900a2002400080df01c2055c5f78c93850e02da615c0db00b20144016802b00522e4461580e102ae317a645c05d00b600b421f84b91966324c6458443192932ce6598ccf088a3342659c447089a335a648c02d19aa33342238c908a97152c1808cb28ccf0ed43334d7380ba016c016852f0a9a11842b784b684ef09dc2b546679ade35c432e86670cd619841548d0b04ef09dc3254d7180b60164016802b056609ba6b7c2871add1a2e34981410d1535be33082970cb51afe36481410d591aae1e585628cc7198c35f81410d5534161ca8d0506fd35b605e8694986300ac0148c31173203846334d6b805a00ac11b82749ad3107c22f4d67811e2cca2c5c58b006535961e5812084d70d2c13585d89ac7015c02a84ba9ac30dcc270c2c70a1d137626e855909c10fa61e4830b07d1357e3da829b123533d628b8cf49abb0e943f14d5b86860b1c18948c595c635423f1c51f13ca0a3c4c74747918a1d1c378808f0fc51d1e04580910e8d2316388879b011a23126acc62f0c0a10b26abc51d0a7d355629c850e9aa7106c2164d51879e10526a7c27d1a3117ce1ed85f309d6139c2468d290acd17ce1ed85f307713536275837d0865352e2b0811d023600740274d33883e34ca6a4c23b013e09521dcc3db0771351e251841d0919350e24e804903f1350616a82e500291b8600186e09a7f060c12b4d3d8bbe17ac1ca4d39811a2cca699c473086934c605e8c329a5b13c42f3837e9a57179c2784d278926158a686c3d5066d33be2908cee9a0f106c2174cfb8a160952674c367070133662968d0696b7) (q (ReplayFast.packedGroup 6 0xa4445b4dd19a92095411c8014916737444594e93936e12a44d84e91815a095a747c53906ea08fc28748ff8ad223fc2b34b03879e2c0a47fcda3054e24041ed88fe9d1b051c09b4e8780923432525c0a304ad23f615382a911f91d666d18e870ad11cc615287308eaf290c1ef8a4a8e9f1d3c3ab83df0ea11d563ac83d90ea93a2e4aa82ab121d3a261548e87854e242a742c0f907893a0e0678b069d0301e403d850e925f146c4974da180ae01840ab414b8296368273fc129023539f61e583be9cf70de41e04e798a3a2a1273bc9190e7202f44f14e7588d211b44784e559c3a14fa1acce5506b139ce735824e93b70d9c1b289da9ce30b2c6344e6f893e158a497c5250a4e24ba1fbc05707ed07b623384a303d939b629a850f191710946454209892a0b6c1044e2d884e38b22f6c5ed072913d628d84f49cd705e40c480149cd314dc0d68e67884a117a732c4a108b9398e1668dcd19292d061b98b409cc30a5c445486f90de0a645044e539ca609526cec2cd192a36745b54cef87aa043c199461d883633ba0f6c1ed0c3a397e3088e509beb14846fa4e5d84560d7c26e4ced8a7e33b46834e5b853221722ebc6050bc2341c2eb83809cb3246472bc299104d38262f08b329037382440d4b2f965e15aa288c3d50a21175e04484c782de09520f6c41b098e07b42eb8e509cab0a5c40f435986b222d2535c3db07ba29aa729c089166516261ed85888e9f0f6c1ee874e9c1b0f6c70646498c92394620d848e9c9f0a5c5034e4d852e0d6614e884e869f0d3c1ac4e4b81120e1a724c3d907fd391e27181c5060d047608d811d003a02da6f5c493161210dc17c8dea84d30e441344e4580ae0fd257ac34915e9339e67385429c87278c14c88609c83120c71e4e3f86820c5271ec18b087138ee19d83149c7302a40ca82549c6f0bfc0ec4d039c4e008408f436986d20f646814e358366117a719c217098d38c617284389c5f0d041894e2d834e117a715c53708bd37162498dc49c53124c21e4d1f8a42347c5b54cff99fe150a713c11b023e01a4027401b8036075a59fc513083e2cfa712c47f1bcb063421e42d785ae10ea6edcddb1bca229a711c2310a42098a710c34107e9387e23586189c3b146c290851d1291386e0c582549c33128c2474e178a42147c44248118532204270ac45f08b206ac25b48cf919e23841ec88d8919f0f741ed88ce903f207c14c88b49c27148428f89109c23055c08e4e0f8236047c03481569613124c5844e0d87ba276a6ccc4991b31382e0da845c9c130a7414b88469c0f11e42a64e0581a20e7a288c4950a21299e1ed8a669c0714dc213850e8fff282414d87fe94eb0f7c1ed8a749c03128422e81bb09b937fe1ef8a6e9bfb1b6c2a1417b884605ec21b4a358a36147451a4dfb8a6a143a6fcc34309b9377e14f87d49a5312a46ef8d2916a12d365a68d529bcb0a6440b4dd786ce0d9453647778eee0a5c14f8de48eef375c3bb481d91620a6440e481b903622b26fbc4a90a46159a6fac2310c4a1aca6f9c2cd1625206e14c881a903322ac14c88189043208414b829d10a520864108299116d37c614b8a009bdf023438c4dbd95ba36f26e6cdcd0c1137b61ee85669bd7070c2714577883214742bb4add95ba138a570cae109c537a629b82749bcf107c2f4c5371ba5121e2b784868b3f17a42cf80ea83df08ac0f74dd19ba222da242c3570909121e299848705070a0c2a64de5853a1df23bbc77705321e42270c2c509c111c62388dc51bc711740d884dc9bc311fc26c4ddf883a12a42464ddd86ba13626ebc29b1bad376e14b829d108537661a180649baf0a8440a4dd5803e01326e9c1ad08bd374625488b09b9f01b40264dcd8bce0e1a6e5c1dd1b9318ec0fe4dc7852e1f5a6e2c41f08e210da3c9c793053622926e1c33b062537061668a2a9b7f14d422c4dbd868612ea558cab1113d36ee09f813b0eb536e604e80149b6f050409f86f097f72fec3ea46f5827e1bd2533c3dd14cd0ba61e882e915dd36d60248db395d215126d8c28f113936be11882469b5b146c6d44dab86e600526d4c08f0ee5369e11381fc9b4b0d1c1444da38a4e0aa42b44da1828e0192574c3d50c5e18dc2f0860115d1367e16582888c33107428e86189b3b179c3044cd78a3a335c6a34d9b8f3a0a6c4584d5788d6355a6ccc2dd1a65365e165843489df13bc1c04d9588da131a6c8c7db1a7936061a184b69a2718bc2a2438585960e122f8cd911b010ee62f883b88f3f344c3cf4d938a5e11623edc29f052e1f6a6c8c29f052e1f7a6c7c4a50952295a520c3db07ba29026c6c091011e1bea1dcc367077117be1b383b90bde0dfa538c3df14e1362e1ba80cd160d361e14d879896370d946c345118a222c6a20ac573082934861b28d209b13347c1c3489f913e22ca518c4010c2728c42a244f589ea150a301cd1f1665124630186130921361e0488d209b0b11d421b4d218a3e34822c1c51b0b0616ba6c1c29b1169192630686490ad136063d1829b116d35fe1758193087535f61ab847d05ba0c1a6bdc4a716a135e609180649aef11fc21b4d75830e10f22ebc5d7085d2ff6317853e8f1f1ee43c74bfb827a1cd25f4cbfb17d20fec5fe4d73915e0a6c3cd47958f2a0a7c14b87d08f2b1e5414d88a68f3f1e7c14d88b29adf11ec22e4d5988fe) (ReplayFast.packedGroup 6 0x2d72091caf11761030618c831307920f0203ec07d175502fe22a8ea080732ee405f803907222efc0978baa807300e45db812d175500e60918bad0b162d7401c8baf0182111c78541e18ff22ee201cc039175a048e0918baa80733c6401c80e1017f2ea40958baa80733c5c02f8bb5037e2d7401c858d0af202fc5db85cf175204945d681e10431173e5da81bf0b9e2efc78d86171e2502fe78d8617177204c409a8ba9017e2efa78dc58500723c622e7c1350252173c5d64f199e222d7278bcf151765173e78a805f17662d745db82b90b9e07860f581e117613c560dc8bb49e2702fc5dc4f11837e2ed2787c1cf1769030612e80c09e1b041c07f40f181e22ed25a1c61516853c2e7838bc08b6f0d0c5dd421d86360c4a10dc5b7043a16dc261821a8b6f16dc2e985f49e1307045da4f0783a22ed274ac4951a95228e74a828f11453ad61488954991b0a3c501485190a20a3c41e4761892e089c3b04b779b1a0a4c14c8894929332344d982a51291250e4a18a0b054a26aa414c829122a0aac4ae482985520a9c481473f991a0aa415389048e631cc4412882b0556214a398ceb510520a9441f471f8e361cc439f415b82b6077238dc71b0e3d29b65368b769e0b0a3c4174e89873a2c126f7c3cb1d11363614b829d052220aa559c3d506611e765198ab28de71bcc3f2808f0f391c6e38d871c8f4736346f787a293d304a40ab49299252261415289d89327264c49882a513d13c0e0d681da9e030d242004eff86ce02341c04efd84f6346277dc18b1b893be62ac81fa9def140428584589deb31940708c2e97f3037c5fc4cd58a023352779c1ad08be142c1384ef18306292a758c01106ee190c75883be9ddf07ec6e9c06b00991d860c181f68e871d7c1a487428eab13dc2798dd286531224113862084470ca458041a9844606a40ed474f8e9e1d543b042798a6e09e2776c3650bad2ff65898bfc9dd711ec6df4ee9830e126c21b42838a660a0a6f0c4931bc13b9e0ea81d700820a2a2f6c3ab05dd15ae1ed853080cf14942f6856a802f005c033401f803e2c5257dcafb057e0732772c4a5091d3b8e1a28ede9dc3126421e4cd387a60e32665c27b0c653326652844718fd1fe622387f8991f14d47168e6700293236509895f0556245a644cc89191a33242268cd29913332c6448443191d332e223844519952d265a484ca9dbf084425b4eb1825e03fa099c13301ad383e7078d85824a046a649c07d1d611fe62ea82f28df71bec500873f027a1f7a37dc6fb0ff204ec3b046fb828204fc37d4c33883e361260cc07501a92fbe2f08d6697cb029c12b45958b2a00d22bfc57f14552f86143818b049e1404285854d0ab210da58ec2851639026674c8015013209425cdc2a919cd2c76249818b02f60fc421b82530586009404c801495cf02b468c459f8b3e0e1a306c60d1ca105761ab849515ce350c144804905be07f40ae80149623153c5f0432186422c7233dcb111a21045608a85628cef0f1c64945af8cee19ea18fc02b063e16bc5f780e117c916be06f80e31831099629282650b5d1a9e14786a68d372e6c34d867a97370a5c33bc28f0ced1ab635682a90d21135e61984d717351ade14b869b85221a6a343c6b7052e1a1a76ec53d076d355e31b8d56896b017402d84b49db719ac1ee86649db30b845844ed78d220f7434c444f889e1a12769c5391da52d265a485409dab14dc769c27b1ad52d66016802b0a1613f413a45b5845e16d2133c23116b2099a768c233054a098a73dc04d03f92c46588862e9c5700b401585371c56142c13c4e698a6e35aa712c2e11a6535fe0b481e899f30f2c73d4c4188ee3892365c47b1cd108261e88208866b12746bf41ff879607fa0bfc49b02fd0cce19a85610665183e226860f1881162e070858b19f21b2a00cc01902bd3b3e113818303b9241e48c828f120d3b3621a817b1a813b2e11d82508f670a6c3d94ec98f660a6c48c4ae1827e0ffa26ccae109b13b1e02a8057096d3b1602f8061096d3b0e13981b304f13b0606282749c4b088c25784dc85d7124c1758e2480cf019c0274ebf88420b6421a4ebd8232036407a4ebb84de06c421b8eb98a1613f41394ea188ae143a38dc2a70e353a5e09a82b29cf30bb474b417f884605fc21b4a93895e07a253ac1230209290653a8a4115252dde7508a1e96bf0dcc1644a5994b239e2409c1fb03fa08840f4454b851e204a0d1c1a316ee152c5af4d77892635da75bcd6309b937e61a88df89aab153c6aa4eb585520a9c4114d55873a355219ec33d07e93ace05181569cf7026c07d811e83ff03ec73d41e583fe07926aac3711aa93ac609580d29d5f0a3c41f4ead82ba079a755c12b00fa034257dcafb03993aa613a82711d4f04c406943f780a60fda752c3df13cd388671083c49d47084425d4ea193760a944a8495987b6256274fc2371aa938be1e5837901f63a7c71783c49d3f0f2c73e83c1062603ec0b04e8981f20f020b3c51b02ce34424b3c2930532259a536ce8914d9040608080f49d3b10dc28584210846095474dc09b00293a6611c823b00293a5e16c8e96873b08f474c4399873a0e642874e99847e00525d3cb6d07222e9a2c0c5810399339e28d8ce695ab146c56a4e97815a374273fce7f1c1d29b64b282ab123929061ee8a6c8eaf29043ab4e9592ce)))) (q (q (ReplayFast.packedGroup 6 0x1404283850d02d21f9c572845a9263148428d89308a5b24bc2968950953b290454e4b2b8a4a37b23aac47b0ea92ca61868eb0881304a42044a59801e2962553c49d154d2c4624e8b108b6f14d42db407383d62dda01cc07300712c261428ef0896b14d4733432186760c8212cc25909692bfe2448e5c890b14f4242415f892a057a30fc12b0c3d12062408be095ef13ec281822388be12c2036c06d0445006601480189027125c4094af388fa37aa52cc0031c5d065e00181968adf145c74f44858a36296211ec23d1c05057e2b7848482b7056c0ed406980d22e0a011c02302bd2bc627f8cd088e30d4c24984ad08e102ae055809d19151bd637a813d02821f6237ac6f50e712b861668bfc8c27184c68e4a318a3a150a15dc2bb1461132e1b28ae8893308541a384ca84ef0f7413b42e9854a2b0a173c49905ce3afc61585090846334c1748db8959b2ca457045b9817a16e236dc5131a4d164e36d8ce282870d9428f85431bfa18bc31685e10bd62ccc1ca80dd0126164c0a14ac38466336230bc4830c2d2ab61a284b6954f0b7454dc4831ae9186e2b4861b09912a462f38d56951f02346904a89841e076a53bca77158e12a45664a77894a129c5614a6995962b442518ace94cb3bd45cb4a5198da30dc0708b9c834311340d04085810a0f0a1f5c3eb1bdd292e1ae83b6822f045c57e4a438ab60a1c2a6850104a1262616e8b089203124c21b463398ae30940708b86841b08340d7427f84fe18ca2bbc16f0aed219611986248efb31d463c825d184105960d68457017e059412044d5868a3a8a266c4d5099a158a3bdc50b047e08f46a08c2a8117022c04787d08bf70b74770416b8a5217ac2fd816a8aab15543be828f0ef5155614c8554907b0a8414a883c90bb001400780b28de709345a340918de6217404680910e2521763a4808b118d0f2619c83c906320cca03dc07b1b551fe6575819103c11f0600e8dce8ea30074026474591fa2442392ca4115591c7e020847b03b91c6e24b8e948d730a1452546b395d610e233dc4950ae633aa315c497030a369a30bcecd02f62bac6a08de48bab3a6412a45cf99f610e2239c2cd085909f620f84731c61094e11b827d014a094a2e2c1ad1add16e62a280e50b3a18da2dbc42508b116ce11384970c45169e0c18cca8b1b12740fe458b85360a3c3e0443b805a083c6ec434186aa33da17ac3d915110a3653483dd151d09ce5488a6b153504be097810484cf13fc2868272841708ec04d8b0a8407080c15941e1893610ea0b3c2851d9d05760ae820b03c214d40b3898904660aac13380ad05e9099e28c84ff19a60bf46888ce70c5a12842df8d2308b9059e0ae820b03c2146427f843f051a162c39280bd19c618bc31b86050b3a099c16582e11332163421984ed0682059a2c6c16f087e13fc28c81e104160574146858b0e4a02f467186370b3a099c31685bf0a0216342d382551131169e57f895a84cf334c04480ad01ce226453f82668b1b0e2c0ae458b875e0572146c1e104160aac146415d83c2082c0ae82ab06830aa44ad415d83c20d04688862d0b7e1404105815d19ce1284146845d0332388c1308899017a2c8c392428d9a2218bc2e28233051915e64cc828f13ed05760ae847513320a3c0ae847313ed0d0629a89dd02ba29bc0788e5a85eb0a44468415d8a321acc10581e10b8a057411982ab0519057629a81e104160d040ae820b0a6a14044c48365133a106c6fa8b231131057629a81e104160bd41a086110bc215e44c48dc110660d941e581e11a2218b42f5820b0cae146427f896b0e4a012405e8d01133a0e5444c83d719f20efc6f7830b061a39440ae84a5133d15e629a85190a0215e442e875114ca36a43b9858b11a115e60f085351a22082c280857907be1d3c4328d0111b61784599858b81122bda2bcc3650c5a17ac28c8395017a1c921a0ca4312f60bdc3a283410522230a1a0c50116450bde1558233017a059a17ac2930532256a15bc2a319cd09b6165867a84370be4669420b8a6e244c147890083c337c447481e10a6a29dc28c85010a8618bc2f08e1b011202b45998a50840f106c6fa41e18a6e24ec670862f0c222a843c48aa6826b04d41fa41c1831e02bc12a412d893a3a1a091c50b09fa09c2078c49b030e30ca03ec71b0e3e0aa4155872080df156c0904039840a09b2018c0310246015401c82b2806303c45d4812303c22d745db8031176601bc5d680e1040e3c5c018c0f117522edc0f08b5d00621ae45d7403182462edc0188bad05ea07845ae8bb503822f0426280350b1a15e415b403183c22d745d580f1175201f401c80e11e1a00c2078cbb901e20e3c59581e1006a2d72078c07d007203c2091c123177103c607880d28247048c5d781e116ba35145e18a7f087e111c5e08bb1177612241054123824600b401c812d177a16e45dd412d805a04b401c8f09178201945dc821b068104b65d9812d05ed0c8e31580348433169c2c6412d843204b42238bb8825b086409681e183c2162a0cec4470b661764191819c83c33c1c0f08bc0868316dc5e142f79e1e2f02103caf3175d01f603e8bbf175600445dd8341077a0c62091c207176101f603e8baf1762081c091407d80fa2ea45dc8391001e0bdc2268bc315ca2ec217bc5d505ed162e7888bae84333c545d7412d94fe) (ReplayFast.packedGroup 6 0x4d40158be3021e302a086c40f0a3a150c31b859d02aa0164028802b000203a40868c1502ae10441fc8c3d04d60c6c5e480691815043602c8155081e14742a186370b3a03a4072844d088e10c42278411026a00ac28c8c0f021a2f3228cc05902aa0144207851d0a8618dc2ce80e901ca11342238431089e055c1fc802b000209ac18d84d5179601a460644d580ba0034189444f881e14f4130815500ba016c0158c1d18360c0460b80350b1e14142ee838f076e0fe41a684bd097110c609a810706f61a6c12180350b0e164404a440f8cb22ebc01942b5853205ca09ac651026a0a3c33742ad8a1a0e32130c03304c20ab45d786e2855b00cc5d78261006611ec15a802d08ba33540aa800b00ba016c36b82ad167e0a2c77d84b6856b0ad4207843104c211ec1d8802d08ba128422786450ca23b5434b8da30dcd10c615a802d04c211ec66a8155005218142f084310cae0ec41d586690da61b141b28dc10d760d5418382cb16960e0c0b78089011e09543424431856a0fe4207c02d04c211ec66a865105360a640aa869b00660a1c1db86750ce60e4e0c18ade856b098432883a70d4d098623d82610ca20554016845d09420ad435f869307ae2b5433583a1074a1b1c32b814107fe37f457c852101121a1c77e8698856b00b422e84a10daa339c1518e2b0d590986016847b08ba12843288261054638ac15a8b9b054e1a2215ac5490ca10986016847b08ba1284671862d0b7e10fc0aa805b00b200ac0148ce70cd60e4c15a8699017a2d9c53f8260872700cc13d869a855b142427f802d162d09be275843082b301242c64155976200ca09fc393070d04d614d8650806700cc156410382aa1942019c0330ca20ebc147869e81270e442c940338ca2040c35381350ca2055401983b30cad00ce32886b7026a00ac014803302b204e409f826f075203d404980891a4109be015802d04de0a8c5ac8af10016196c2b786650b0619aa0acc03316b200ac0168af107f21adc1bd81350206002c0ac865b0ade0eda0acc03307f20ea434d8d091ad614646fe815918ce00ac60983910d9100ce3288033055a0ea430142ad826a19320aac28f0cbd024e01580290cca1a0433880a301e900ce1fc837b020600ac014838f19c60d9431785e107020224019813901ea0eda019c36519c618bc2f0838101120e3c1fc86b706f604d4081805900a200ac014840f055a00cc2c383b70b2203d40aa81070125103e56c8dfc855b00ac0148b6507222e6209ac1350d3506f614b867e826b194402d8059005a00ac0148135037a18cc61882ad081e1b1c26a868f056a2ed226ac02d005609bc73482a317721b02207c1bd005200ac20784d7055a30c401686330ca2016c02c859914ca13d415a8e690dbe113426a8a508b3300b401582a304de15244a182a90d11103e32881bd005600a46b8866714ca103c2a4c699054a1aa2207c2ad005600a40de840f0a9235c456c85430c5e1784044866714ca2ccc356440f87ae103c016802b15e22c1a207c029037a194401583a50cae0504609802d0c66016c02c82b514ca097432742ad820619620dec0db020601640288157037a0ab41d286d2855b040c09a81bd0d8a016402880db02a20ab40448157079e1944016802b081e02f434b826f1cd20a8c36e86e70b32179c59945998016192c6bd82990dca19d42b98afc881f04e40728e090b3106f615680890272194420781bd0a42150c31b859d01ca02f4301c28f0d4106f602c805101b606f2207c05900a2036c0ab83a5055a022409a8d7115b21a44301868e855b016402880db02ae194468c83a5055a0a3c34442ad8ca2016402d82ad0052103c26080bd0552264a207c02b051e30bc15486a8826b036c02c8051026a0eac0ab41358206194402e8059005600a42a48c3107420eac05686570282304c09a86d307220fd426b41358056195c0a08c13005230c4016805d177619b4137813509ae0e44207466d95b2150c31b86010d2219b41c88d1c977702f42074bb9889a339a5dbc0ad19a614341284bb585522992081cd710ca2016c02c8051005a00ac01482b507620e9c32b81031dae0ed476d8157028218cc532825d18252ece1a38b4895fb125c57e4bb1850a1a6a5d7c2870d352eb620c846708592b6628f85210d212b4600880091dfa18a46654a698fce07d246dc7e703ed233e4678a6911b52a8608281189263147c4984a7799b60e323e6c54f0a1e0de61bc837700291e4e24e83408ebb1e4c14b875c89832fe45cb416382c63494138439b89820e6c3e64a6991d20f7c468483d9bfe2a823e5cad91a8d1e2e41e87cb05261e2a464cacb15a2119c560461f8232359430f43cd94ee29a219bc573079a0d6c271833700d623220c9c49b08fa064c0bf8d40975714341b6836f1cd62b7a239c2cd1b9a11ca5d4c5010a16116a464c33711920cc20c9c43515d6064c21e47df873a2ea2260c39b09811ede0bb818500290e6e1cd87b70fbd2ea629c8d3b1d111ede15587a68853260c235897e87370a9c15287b681ff0e6c21480fe973b238c3cd813f115d2b3656684d0970f050409d87c28fef281c14789a68ebb0a7c3e74565843e159237ac6f513f61fdc09d875c9707061c6ac4b7788fe061c7144943854e13d2414c82912852d764ae829b0f892d1e28084f90a0e14346bf41698a16)) (q (ReplayFast.packedGroup 6 0x94e232804104a60f1a108c1ad0a6e08dc138827502620acc10885c4878f0f1c0628014878f06940bc81d884a7062412943c394060a3c65943bb852a2d721cecb5d052235ca1c8c07b1bf50e3e1b9825886df04f4780436d9b3e2c4a080c2f319a5007e11d83cf029a18f4259867b003e005c080841484cb02f4132418f894a18320bec38d00520dbc1b6818f02fa0052134c75103e905466178b97195209a4652411f80ae01840a8405980b2047a1bcc49905110d460298b2c869f3aac707434d815a3bf21a5c20515110cbe42e82548003000453b431f800235e218dc0010f990c2e00083788047000401142f380022eaa178c0010f6d0b9e0008564832700040c942cf80021f7a055c00101550ae600082e683df00040f742b580021aca156c0010ef509ae00085d484c300043fc407b800201ea12fc001118909760008c8a84b30004736423580022d0a110c00115d508760008c8e842f000458e4099800202620e4c0010c2d052e000814a837b000474e419f800235520cdc0011d3105ae0008e7882ab00046e8413f80020e7209ac001069d04360008e6a8207000464840f380023502071c00115c50386000862880cb000403240158002005206fc00119b503761e183771b8502de0b78d06812b11b402e4093859636942004069893a01240fd405d9be6344a02dc0011ce5016653a812080a300040548e9a806700040248159044208a41ea8b3b023e35e41a8812d0616204c0078a74806315cc6ee402d865e2e82015c36510c900a61568254801702b456f850d19a500261e38b0c800300040aa8102800300cc3288001075600c400480bd00161a3c13d81bc801700cc130803100020e9402c80510ca2103c005802d0c5a18bc00480bd1a42023c06f83650a3e00ac0148299051e066c2d685a5046a05cc31284490882112c0b58661174d016620780091a42023c2d7400980020e9400440518d9a09ec6b6402d8a86338c28e86cc8003002c0188651081e09840aa805900a2195c0ab814100020d1c01683a100b6022420085ff15f218c451886c080b7024c20085ff0c62151468884470dbd00b600086510cae050402c815500a2055c018840f0a7a04d402e83b700d2086c004809306d600b2000c6510cae050402c815500a2055c018840f0a7a04d4000806900b6024e014859716f9016e20786570ca205040008009012600c2004c6030ca1000600086510cae050402c815500a2055c005803104c2016c01483a100122df45bd82fd1702111c360859f011e1a0c769869504ba2de43208b7080131adc00485a50b0e00d2004c00b0cae01640aa805102ae19440a08001074200c406f80950066002405b80e10de62fac17e80dd088e2fc2070c0dd18a2111c17e8c5481bb0e841c7840f04c2067c09f86c0816f0ad4328409582aa00cc328800917da1bcc15a8c528003194432b814100b2055402881570062103c29e8135006600a40048001012a2df406f803517da161c03485a507421bcc05b8c5304860ad204ac651081e00cc01482cb060e11942a286370b3a195c0a0805902aa01440ab80310a7a04d408380dd01d6022407082f10ba2169404a808f03920a640b98b72812b164432882970129038602e805900520e3c1c883b716fe097c66940dd859601640aa805102ae00c4207853d026a017400683b700d2334c1b58505005b0fbc1c8831e801700c4207853d026a0554328805900a200b4014800b0cae055c0a08c5916ea037c5f38505071e01a61db80ad0d3500361c78504801700c4207826102aa016401683a500160c04208840306ba00340708c59021a317a006c02d00522e2c5c98b9107221b3423586d0801700c409a83cf07560e941fc840f04c200b40148069027203740708b8b00160f5c1c884150d9a1af43688a9101c5002e014802d006201a4070803301ba2e3c079805d001a2e3410e802d005209840058135079e2e442028563171a09645ca8b8b07f20d2c2ec85db0ba617342dd82f3005a00a45c58651081e00cc28e84430a862e4c31782fd039e18445c48b85059e0ae426187890cc612aa034c031026a0fe40168069021a085c06f834d18ba09ac18d84d518b50d36016840717ee042c6244217805a00a45ba84071721043601883ab074a0fe4328840f04c200cc1c886cd0d7a14742a1862f0c5a17842df80e3011e1a0413d86911da21a82071cce907c217e42e982f080d300b40148b8b18b2037c5fa810b188d00c6016802b005200c45b180330ca201a40aa80090282195c1d580e317be1bcc60f80350b1e17742c385a50b0a34d400080b70486103c086851d0a8618bc2f083bb18520d342358c2d039e308c10b817287770eac016802b184e0c041ae8c2d08d60bc459986c280d300b4015802900622d8c0aa805900a20004608815708220fe4614826b06362f1c0348c08806300c4086c2610ca20a3c351403184c2017402d802b005200c45b4844d088e2dbc5b68489097100c6328810d0282038c32b83ab081e194428e85430c6a15f40aa802b001200041dd80350b0e163c2d285dd07c610c40188bc9016e11342238243179e05cc1808e33069a2f32218c02b17890f8e01983ab02aa002437980308777195c1d58431089a0e9420786510a3a150c31685eb006a161469b85f70ca619541dd819b06ca2e6c1f183948863) (q (ReplayFast.packedGroup 6 0x140c2848513019a00646be421788ca08dc10b458f9baa07e22c6c465087a10dc1768220891b14e476182cf1d2d0d6e24680e0826315ac09843378ae6038424a835b1b7a0cda2b7c58d0ade22c22c6c29710391626425829312bd1236250848c8b0f169c0b1458585361f922b7c29112bd15ae14d82990f05159614d86f08abb0a543ea455593ee0a6c3fa4549851e262a28cc29312b9143e14789aa80cf0f741b280670bc62cbc04480bb187d0fbe6848162814302841f7450593560a3c50543ef87de0a5c147889b0b4e0a6441a43ef92ba0a4445785a707dd13564cd828f13f112ae5738162814312ac23480a1052e36c42d384c3851e0a6441b44ab88d202844af82911162169c149884a89330a6c3f644538542212a227ca13051e26ca225c75103f9112639482930e05110641e8a8c87d70dc41f544279186238c64a88bc8823014c722438d85361efa1bdc3df13d502ae28480ab04350ade1a9835f00c90ac605784dc84f30b2c515423d904201cc40d858915a908463ab853082c7155414d82a1052a20aa0b0c9f70ad627b2091c299106502be22980bf0aba155c271409f815e027a070c573092a0ac2069c51b07b633fa013c5610ab6136a011c0230719006e013801a8143034c05085c50942048c070812787ae2b5445140e18b8a12bc23285e90a1206b40638d8b1d06087403281ef00760d7c0b081d68143119406980a10b66048c3bb80d308ca06b405081230b660d7462080c7104203841ae85731d2e097a070c465035a031c1d9835d188215cc12f80e307ae2b542508ba900622bfc13c8c930e35031e256845c8143112406980a1018e048c07088ac824706b429b823704f609d4091827081c306b423284411151031e0508449116e09ec09340a18892058c05080c70422361a063c0e111c6171425084108143031c2248163014208f415b821105361e5a15bc5c506f6128415b423d8896058a050c6cb08ca034c29b81ad0141058e224823d02c6084446c423d842223a20b1c449047a031c67186370c02058c2f8821184f608420b1c6cb0a6e038446687190a2a109c0a08e4911c2153c1b581630156143a11ec6cb08ca034c29b81ad050208f40208f0303b2089c086882088930a5c224849913be113c4f1449988920a5c22589f713f6113e688862f0c221714226c4a11ca1112e23281ad0881112612188a2888334443168ce51cca2caa208cd110c5e184467382a71ca226721bdc1ad1a2218b467286cb027e171421384a104f2339c56a856b19260a9c1eb8677130d04fe147897882631f541508848824f084445b412382620acc25785c4818f14f41bd80d3076e1b2c0d6853708ca02861408041047a06a478181d9021a048c05082270eed028629b81270566031c13a80f5014204fa207c29112ad048e140853708ca3bca069c12301a611b42348a0f08da11a414b8e750b4e0a6443a423585a60052091c40f046a034c091838287c30a5c465438388da0e0c69e412384f6048a1c1c46d0fb508d6069846908da08d41f08e750b4e21d41c182a110050e0e29e823501a60f8473a827b046e11b42348a8119c618bc2f084111aba3bf4573824f15a2016c04480a914ae05e43b983651b822a5c1c18a2906160c34165835519de190a1f0c0d308da08d4234844a846b034c236823507c2110422488d6888310441d5844d07c208d4069846d089211021f0c29f046b034c23683e10fe2279423680e104690f8620880d308da11341f0844f0f42169c303444f88da1bdc68083ab0fd10f86069846d01c2113c1f088b4889f104406983ab08da0a5c39d8d0113a911361d9841181a611b42348411089e0a7c226444f81a611a423684111502200c50780d308da11a4671862f0bc20a5c73a8efd011202b45998a56889b39d42d382a110e9112e14b8a0e88231044069846d053e360c224c5a719b911064658a8f0e2d10c61ee8142884f0f4c286813f05c62bba208c41101a611b4688862d19ca1714250842713fa2cac4f2442799ce2b54153899f07ba263a208c0d308da2034207c0d308da038411fc23f052e0f8614788a0847f258c14888b4846b0a5c46b4161804e0c1a069c0d3074a058204fc09f0029034e0698a07046a0a6c3fe40d388d6034c11a87fb053e23ac2d383e081a708d40b083b301a608fc1e1c3bb0fa908fe11a81610766034c14b8d7281a706b429b823704f609c413a813101a601d468c423d847e3b0211ac235047a29ec671862f0bc2393c4768efd04f62b9c0448b3314a508f623583c2846b058411a823d0756273a11ec161046a0eac147897c846b08d4070823d115e34044ef423d81c2101211ac161046a0ecc39a423581c208d414b8710846b0ecc0b0c1610fed038629b8d09046e119477e8ad104f6332c0d680e104e209d425a8ea682c714542a7836b047a334c17182db05a6296400a416182c60f1c2358efd0b4e332c07086cb10da0a4c659412388ca06b425a85370eaa17a42e285030a16109c0918ee31dbe0cfc6c581610076076411a8306878f0f1c202c297051e226a201c3ef12b90f1e1e3895c87df0a4c42443e38942339a1f0c2a110d90eee14d829f115d094e5028b1f1415058e1dd87fd0f8a1fd423587fb0d9614dc0d687d507c208dc13d85a704ea058c12981530de2050463043e185221e6a1e3c291115d) (ReplayFast.packedGroup 6 0xcbc18b85210a8618b42df862f0c221784039843109420dfc0cc8b23076d0666290822f17520664516826307fb100c17c83fd0e6110a612782570152066a1bfc4650a6a38b41bf845d036610a2218c31719ce2e6c41482ab1ca22582214c465084716dc77b805104a90ff615582eb1b82255a1f9c051033609421bfc4650b6e3bdc028825086eb259c757885286b3119422e84dd03560ada199c96b12f6266464a899c865f058c00c8d9900e60c5c29085430c5e1814308833305320a3c3988833107220d441f8583065e20c2199c16300320c5c29085430c5e18443028d9906661cc44238849109a214c2c1832f10890cce0b18019062e14842a1862f0c2218141218d99020e259c149840305f2256c4b0832f0862255a197c4650a6a38b419782cb05a20b7c5a5819b00a2131a197c357060e38047284317862e0a641478822862f23dc149882485f70b4468240739b1a01cc2a5881485f3210c149895485d70a4c4a942cf84720cba0b8c82502e22452159c5351ad10ab61198490854f124c151c18b037a24042858e388503147c290892a84db270c147896e80d7125c03542678b1e07da123c4ad00c906060c080de847b062c35c416199ce14c40b082a914ce24d2115c2af105214f40a9828b18ca1ee45ce4225952a0f6453e4217922a0a3c48141c983920a3c14c883a8393213c1498962838727f4147899e8353247c14b8892834b0c2c07e8642833f0d94103401f850a145c59180a30d72141c00f40fb8a2e060c142876102d2093a07bcd1505321462064ce611229028614788ae813f097422d405780ae08b2033cdc903ad013e4688b33118500f6112803d03b90066050804f00ce0b84062809105d603dc050804f05c2024400c8067018a207a048c18b013d019e02780a100ce11ac17080c505d603ea033c019009e028417080c51c99013e02780a100ce11ac04883c905d6231a048c0a10792019c235804f0122028419980c880cf013c00c80a100ce0f24465406781420f2405080190122013c47a88d700ce207a064c8d511e62074033c26d0189013e027806708d6024400c80a1033e0324214846b051e2742064c4850a8618bc2f0829d16c2359c165885f018b126c54d404f80ce024414b846b0142119417584850e6e0a0442d864701f6126c0c381c9009e031475d8a0d05462c7c5094067803202842328067033e069414e8291052e032450741a58032067c5308a5b1b1e339c4ea82a71305067e05080f11b19019e00c8297033e019c4ea419f80320ecc39d4067852e006404887e3014228742328e4d09363ba414b81c90e760a0402080c51d7227f44f282a300cd05ee20b8d9681230e9404840c98a3a150c31785e1011e2d8405c82cb02de10f424d883a8123028400c82eb0122062c0c380c9103e03de235881c81930284048818700320bac726846b01f5024600c80a107520bac25880f7019211ac0bd8ccb08ca17ec210889f11ca22fc47984a5069217cc46e881d093610f40e48a5905f202d40488c0682f702841758465019211ac1d4829701f6126c21e82cb0e6e27445b085e70c6e344450940fb853a0a4441b40c99996006405084650bf603dc21080fb093610f40e482cb0192232c47388f502f617bc46f417b94b23642064c0a101f6126c0e48465087a0b2c00c85fb01ee10841d482eb05220a5c14f817b019214742a1862f0bc227545b589f282f729643e440fb80320d6207bc0a108ca0bac2898ee908720b9416a8ccb033e03dc23580fb053a239444f88dd0be623ca07dc86b10ee219c2f9887281ef02842898465086e154c21c82e505aa3a3c07981a50bf6067c18b8ccb00320ea417584b1191203264788a5715922a5c6d6876c8173150c31785e10b7a13bc123409f88ca025e21c85cf0842108c04f402380aa018c1b0401988ca00642d980a10792028424984650032188c1ae8031055a15cc56e80230a2615cc26c83430b022c0c3bb40238456124c0e485371b8a11c40d681c3012e0192001c00305da16342328ebf0a2610d4284850309fa008a04bc0c904e901b61bf8b6b0b16276a00cc0a1092611940bd81c90006006417080df00da021e04e8cd280330284249846502f600645c18227030e07dc04382fb15ca1372043c4650fce075a027c0410502077200cc53d012e0edc29e80a10032124c0e4806d08ca03ec04b82ad04f60dd40668011000629640d482f91b1602e4044808701ee0fcc26f80571b423784027806e817301cc6c688a3103202e440b41a9819a14e47148ec3038e34141a98ccf1b1503ee23282ad092607240668b050022000c167837505663a5c741409780da028424981c908ca0ab40208281042e031404b81a901ea0ea40a382b71a5e099c75d808709ba03ec250823c80db0ccc29e80a10032124c23283fd00d72e0c113818703fa01b403543fd81421ddc1e4c18b19950ce644c82a711590cce05082eb88ca379a16ec4850a8618b4672889f119e2b5427a8df711660a9c44e40d387fa034c46783dd0522261a035cb0100d63ada15cc5430c5e17841c387948097344456a862f161e1d5a00cc2dd09260d5c2328d990bf60bac54d898908420ccc02582b9039207cc15683b7003235f46c581c709190cce249833307920ce41a1855b1bc107ce0208d7c8097012c0f98eb680330edc4c4842109fa))))) (q (q (q (ReplayFast.packedGroup 6 0x1b607f806d11e611a447740a1818e089c232802709ba128424b84e30ab6006c02285b3003214f462084ad00ca03f40bb80a101f20c2c1e28def06260afc09480111a0a010408e40a182de006405c889f0142146c6888ce715aa18b419c8ce507b623fc45540b9803205bc451851b1a220a4456a862f0c5a1814672833311fe2562050c8e1119a23046ce88ee804f009c03680a108d236c445840a18142226a036c06d08d20a44590406d85220a5c4ae404b9dce16c40fb402786a6031c113801b004e013c1f5804a809f019425783588097006406382af06a60c540e684650a7a125c113801b01fa05bc013853502ee01142d9805f03d207e403684a109a6012c06180b880970d1c1eb804b15aa013a061c46509ee38d45a240b98ac60454088813701960054120838e80db006429a834708ca36fc284825d01960e7c1eb804b0a36013e29081a88097150c67f862f0c0a0ccc1488427113d009e1a9802700ca12bc0d58d4e804f0064063893108ca14f424b8227003603f40b785b3068e017c01383cb01ba03e41eb8129023602242a1862f0c0a178467f83330522013a013c303018e006c232853d0032125c11380fd02ee017c0f481f906a60c5401384d30b6624c42a186370c020abc0e683ed068e011402581db051601b42b181111d1a030c12e845f02ba034c451406d88ca13cc27b845e8097031c00d84650a7a006424b822701fa05dc02f81e903f20d4c01383470b6606cc1db84a100320abc18a81cd07da017c0a580b91d1a030c036855f02ca0d8c6258829114624c42a186370c0218b4672821101a623fc02582cd137d009e1a984650b66089c0138e0b1a9e0fb400c82af0a7a06cc1db805f029601b405cc12b021e03d2036c11b01de3a32022c0450c55006e00d80c708ca08a424b803f0f1e060c21a401b803600640368063018e125c2328353044e0ca46fc84dd0ab60cc425682d105be02e411384650ec2060c13585b103aa0a1442e81e881730d4c23280c7044e137425684a100d6069200dc0c708ca01b41a9849700c6006429e82270b6601ac05c84e309ba0f8c020855b094212b41a28343035e059c70e8d051dce0ea4165801b05de0b040b78543077e0ae42f8862f0c5a012c3028ce50f2a35340b0406d88ca031c035806c80cf089c24b80670ec101ae0788aa700d501b6063822708ca01b405c835709ba0b743b08183059e2b9216ec06d01720d5c063822708ca137425085b30be202d400c853d0516054c6738ad5073601f41eb829f06720a6c5f4808d1d1503f646d8ee68173119406380fd044e125c00c82670172019e2d8818300cd03f60638227092e119405c85170ec2060c0b4844b04a902e623280c70a7a089c24b80190516372c0b785f10a36344431786050f2a1d743cf8c950e8e0eec05c879a80db031c232804102ce16cc29e8227092e00641d4806d05f614ec21a83e304ce061436781e909b6009c02f85510aae0fd407e82dc86330a5c46342dd8be21ee416e42fb818e01b4113849707c6099c54987e708ca1172036c0c708ca01040b3822706ae1374250806d034b17c407fc3f319cd03f618580ff078101b61ab83a91882019402081a508ca031c24b822706520d5c26e84a10ab6006449881670b6603f42a1862f0c5a1784672831906620b2c2f8806d042106961ab82fa81fb031c194822708ca0d5c26e8431008e125c020843502ee12842ad816716520c2c17881a501fa03041eb8ad50be110d646d81d68863089c24b81fd03f205dc54943e3800a05dc73d42bd8e7e2522146c28f112d0a06261858884db1474140408788ca09b2001c49307a63b6417080030a12021c11040c7818e058c2498465054601ca136c18b0379079614683db14e1031e06382bd04da0eac0f2426d818e09b415ec50508d2113a136c16303ca0d742b980c708ca0fcc1f18d1119ce13d4317863909420f5c2f085c909ba354410a8139074a0af417c840308d209b46e089e087c70fcc23283e301c107962188019018e387415783f3086e10d46888ce70c5a18dc2df860103ca0d1c21c8403169e11142548ed1134910e6063846909aa10040a0858883cb03dc2328ce70942137410a8d110c72172427a80c708d213540f28139057a16220f2c1e508720fec64d443983ca318a21bc019062d10d622484690e4e0a4c380443182c6006403986b9018e0a1475683f308530abc64b43fd850a010405183a91d790fce00c882908d21cfa1bacd6315fd098e131878505321f5a131c29b08a5043648b829b0f61031e06383ab06ea0064063816300e602b41d089310a8618b4672826308ca0bcc10d8cd305c60b4c0aa8de3021a128452c8ce715aa23fc3988e0d06e30a4c4ad432f815a2edc12882b785c60b4c0cd426382c6031c16d8073020302b408040e3895a038a0ffc429031205e41f940dd856e03e406e8dee83330fac1b881ff1c09031e0b18199079e15cc1ae8465018e144c24984711b8a2c640188add04be06c45768562818f00640b1819900e6098c1d2893106ba31042b98465062e150c317862d0bc21844672837508620ff425083d709ba097c06381b9065d0ff668d84d107f90cbe2568ef71bc6093a131c35d188215cc232849501c2188423084ad055e097c57d8aed037634120ccc1991b8a062c039419986ea14f40b1801908ca) (ReplayFast.packedGroup 6 0x21c12a80890106000408886070a4203141658d890fd20a6c4ea402980fe1194043846b005238e4058828108ca01fc043818b04aa00a404d8e39056a03cc11080b101a7069c0b68cf108b900a6235807f031611940438255011217ec05780830032034c13180c50596043429080f9074a00a4671862f0bc228ac2c289d081f311ac2a1862f0c6e17843008387149a1d24510836f0fc9034e078816280ff0004069823f00fe0eac1d280190002034c3fb807f1aba07240c180f901fe246a07cc00101a6006403f8d5d051e24244da8983131e338420d83650c5e18942f0822f1ca5034e07c80d300fe03f458483a508da006410b846d003214842a1862d0b7e03ac4d2895d018626aa07ec46d01ed01fe03f8019000203f448d828f1211044600080191abd03f600c846d042e01fe03f80fd022200040e48b09047d04460008cde81fb03e403f846d01a62c2407b40d388da02360698b5c80ff023407e807f08d200044d78469051e283a03fc00101fa02344d3828f00fd03f60468cb308d611b4646408d8002023411f808d01f311b41e340df8356032e7628aad1c090236000808d0196072406f85210fee070c07c80fd01ff258c50a89e513aa338420d836510ca18ba07ec53d19c20a3c317863713061cb44c785e10c0205045158dc108020b2c6d28cfc81f3060c000801908ca14d41bf8e2d09422b9403480f9142a338472f862e81f33384147862f0c6e260c39689730bc2180468782cd07ae2dac0cc899481bf02b41798cd305c60b4c0aa81830391032e0468521003211b407b818301ba150c31685bf01be032c29085430c6e180431685bf0c5e1784075895d12fa1c9c4c581411456100478082cb068e0a244b640eb851e08cc39a89df10523362065c0cb14dd037e23685210a7a023407b85430c6e180431785cb0002119429a837f1c5a037c0c18ae500d20394147872715ea33f2072c18300d20c744e040df88da15e206ec3930016352411c82e30469023600080dd19be148423680d30aaa150c31786370bc2167430087c508da119414d89cf0e6a2fec046840101d633cc1c340dd80020e8406e83d105b6337c290846d0aaa150c31b859d01ca1bc43ea87eb017a050406f856a81cb148423685430c6e167414d82a10e6a277c5fd8849017a037e072808902f9037600085210a8618dc3008cdf08da03743f0829b1381037623685551e0236dc5fd40d3851e1572065c75b13ee0ba44cc40c782960ff2061c4a5173501b6043818b186609542a9806d083e144c15981a7072102c60bf820b01e6098204cc099001e016a057c18b010e0a1412740ab957e11a4564409d815a002c6698195030102462548b9a810f142c11c823b01e638f2041c2e1012101fe5038469141d01b60c6827c804f01b42358043004e01e6078877680db000469e80010fb5019e0448008809f0a6c3d740278002009a021cd9b053e371a014c49913c1009e1c1839c8037234c14b89de80070cfc25b4001818e006c0018001002b0f4c056817d05c60b4c0c181548003119400c80c70036000400182270ec2019c1ab80c30411000e0638003044e119429e80190002137405084a100d9000e06382270002006c24b81eb097a006429e8465002a000c0258177075e0a2c18181db041a032c64f8595172d005606384650032125c000822706ae0d7c13385b1002a0c0c0ed40158036006429e80268003006c06384971c4a006423282270b6600041ab83a107a20b6c26e83af12620a242508153002a060c0148089055e10d401785430c5e18dc308859d0086339c37d80eb18de313c2158768808720a41cd807d1ca2039c075813b1ced00560008357018e089c232801b092e0b6c26e84a1051200641d08931075e16cc71285430c5e18441158e510f3d000606382270036145424b8465009e1374218800103061d8421a8169072618ea000c0c7009e089c23284dd086212b4250849709c6156c2a88c410b66006c712843f003214f407e816f030a05dc06f83af05160e8449880150086019400080af03b60bfc06f82af19a63064089810f024e04da000c53d075e0a2c157824100f201fc0418e7f00020b2c17f854302a218bc414860516962ac200ac3af07420abc21f851508ca375431d801502a6014c20881db01ae115422b8e81034601f40a84015875e02c400a82d30001013e06384650172119406385b30a7a0d4c1af8347044e006c28a84970032021c1e983a1008a02ac07e893102ee037c10d809d05e20904169804f0592017c71d80dd06360f5c67f815c810f0064063835f08ca14f40438dd506be089c24b843104ce1f9c6a74087844e125c07e4027875e0a2a00dc0c708ca006c013808706ae04b41138d43018713746fc86ce810f009c00d80c706ae1194024822708621372013c0c708ca034c06180270036125c00c8227008a137404384a11c3a150c317861101fe14142348e511589034e0618027018e0064232822703061d842d8830303ad032e41484690579030e06384650186009c00d85b3161201143b08c410fce07a4007821d1db9030e01380c708ca02e624b8227030607f43b085170fce05a422e8255099e134c08b4027818e006c24b80190a7a119411380a1004e015402181fd03f205dc0f440a1844e125c07881870095009e0638465044e009c26e84a10142)) (q (ReplayFast.packedGroup 6 0x35429f862d0bd602f41d5815301a6306c17e8066835309b429f862d0bd618bc3028d5305960eac03341a585360a3c3df40098f3e03ec13680010a7e18b42f581831a9203540d281610e7239dc1d581530dea27ec60d85b906d20bf4044800913e106963f7829b13c5068e422829d115102760c5809c832b0a5c389418f81aa035c007805f03c506366a4826103c2142c0e040d381a636ec5fd89f6815f120c05740878906021a00fcd09003d05ae28f852c82d313e40b4409d82d602720c2c4890b6501c6038840882ef0a5c4e9873917de278a0b6c0c90a8a050631786110f1104f629e828b00020eac2a286370c02227c70b887f110a1c2444481411c92221c1b5813d19a60b2c1708b4d111504f6635811317ad03ee02380f901f504a618184dc81f7011c29e828b000211ec1d585450c5e184403c83d302520a5c07d83c7186a1e2473b4129808e00042a2862f0c22227c07ec789078d03ee60c834e81d70a3c38540b9853a209205ac705104e2184174883880f3011c29e80b908f60edc03c85b30eed01e602380b90a7a0a2c05a800108f62ffc38a80790a8a18bc302853d051602d45ff87471a0e09142a286350a7a0a2c05a8bff1a7a1e540c787a281a71f5437881410fe902e6023800108f614f414583ab02a631ac3dc80b90f221c3409e88ac81730a6c3748798804b009419540a598323b2c06a4095999a0e340b64047808e000404a816302ba08f468486b901ee0c5c0b7861c812b011c142851701e2060c58480fb1a7e2c945f287bd011a337c052850d0a160254061849d005211ec02083b305a205a418382c9064207ea023c0470002034c0ae80e5012602e413d83c91996346407b816f0112341c676860909ce139205cc04701a60574002800108f602e429a8e2d062e148429f862f19da05bc72f84a1084503961a680ad05e60c5c669852105962d3407b818b02d5034e02381628173034c07b409385f20a647824047808e03f42d380f1000a14d404980eb13ee2454670862f0b9611ec0c28e2d15ca02e40728a0681d705dc0238183000a14d4000847b030a38b4250812b01d6397c68940eb800203ac02e81288127011c07e818301e2001429a8001051e151431b860101262664393814108f638b409580b912da3c044d340938002151431b86010c5e18440bb804701fa0014049844d030b14d423d8e2d0306108a023c18302ee0b3c0238cdf08ee02e20bbc3a10009049e0bb829b051e1bb2023c7bd016203c40468001012a030c02381270a8a18d430684a11add03f61d280058002001407e41818f4e0a8441240dd908a0a843e940058b4e060c07880050a7a03741db416588360592049c28f00022674075872b00ba2c4c0a0809312e1037606e8001126214fc3178611011a1e24058417d91ee0a543d341778dde0a54390416d999a255a033c29b051e1f0c3d287bf0dda0da45c3858b00ce16e2002c001000a03f60b1815d01fa14dc11b81ad04f63464138827501363a9a07ec163062e24c429f862f0c5a17842df800b01ee11d420f818b1c7a0b2c0b5802b01fa0a4c4aa8a2b12ad03f607e8a2b108900ae14c828f01fa28ac418400b926214fc31685bf0c5e0c5c0b18b4d19da106c165816f001605b4015829312aa05944ab402b81fa2114015882a82db058c4988b4d059633b40b7800b083614fc31685bf0c5e0c5c14c828f01fa20c40b2c3650b6a175a0aec151109a0a4c4b0415185320a3c41c414b90860a843e8407f80fe213415087d880ff0a6414d8786800b01fc0024129938a0a3c4b840eb93020a3c4e940c38296254c14a87ce8163058404cc961052a1f6203fc4770b6500160ae85a7030603c41d5807f008e01a40ac812b024e073c002801304d60d54094407f9262000429f862d19ca026403f80b101862b844b9828f138d030e4c1828f13a902c60588ae102a20a3c47c80c312ed02c607589d90162243a075c28f130a030c47d4099800224c429f862d0b7e059404c8ae1134a03ac49f407f80fe1fda04cca5d0132249203fc82900fe2c7c287416594761d04511897105ee24820aec5a7126203c4000808d02ca0eac3de847b0b66337c29f815d0c5e18d4023818f024e1fcc66a8eec82bb2b840ae416582c21ce450c896113c60bdc48c416185360a3c3e3415d829605464e480b11219052e14d828f0f7504ee0d5821f03a503ee23b80fa826f08545d9412d8a6a142c2314047893a060c69f8b25047204ac195804715a504ae0348159043e07a2094c12b03be04a2095c1e910ba04b46c0845c81731d8405c8c4103d104a6572845c824f060c3f381b90b55047637d8c7281a711d420f8e3d05aa062c043825501a6014208bc2eb108104564948e8b05520a3c47d40b7816e1ae204cc0990e9504460c4802504ad03fe160830681fb210c417885505d21bfa058c5210a7e18bc308841b1dc902664c08a4705562b0a03fc82904a500a6142819b0131009e1848e1480030004014823f0052009c03f801908ca11ac05883af01f215bc0bf8ee9154e031420b8421059603cc52c80fd052e245c4e889ef0a4208c41b38d2c81fb231c4468d1f11b903e6078807281630064014853d051601fc23280730107061c0bf80f1018a126c025821f035e38da014c07f000211940438029010638e405881c8810700a403f818b08ca) (q (ReplayFast.packedGroup 6 0x1246d98789111624d404783850f2501e62a2862f1cc237cc14b888080cf002c0158009052e220a030c4830105013e10081ae8057013c005800900c20014015806700f2030403f8ce10c5e178406280870596392c58540c1800a338431a829b0fe21fb43f584a30c1901e6005804f00c200140158079012e029614c828f1061025e0c5848300d7126c0354079811629ec66b8a7880cf292466b8a4480570184004800b009e04fc244800b19c218b42df862f0bc20024033801500360b2c01540678012002c02785490912338431786110a7a019c72884a101c20eda033c00119c218bc6f9828f12d1018602781c30015013e0058009009e0014030806700f20d94670862f0bc2025c040c18b0101025e670862f0a42025c3b1841b10ca1ca204bcce10c5e148420e88650e4e022e0a08ce080f31d2466b874c80cf338431785e100021224033808b00f23384317862d0a4205942b2408b89123384316862f0a4200040458165054e1d8a045c3650912000430c822f012e00041b2852119c218bc20e88650c5a0594393406b810e022a033c28f0e45018602780050d4a01ac0308365009e338431785e100021864033822f0316394a033c00119ae1fdc290806719c101ae6708061009e18bc2f0848900d601e613c801a80d700040048ce10c6e16740278521017a18b42f5806106ca0e541eb848900d62a3c002862f00f205943fd40798912148405e800b19c218b42f5806106ca0e541eb86370b3a0024000853d083a01ac1db848919c218bc308818506b604c45478ce10c5a16fc174862f1be61eea035c4bd0a7a0edc5258573014901860058ce10c5a16fc174804f000a0024030898319ae25fa030c53d00020024005804f017a122403083b70ae6061403c849315e6140c035829b05321dfa052c3f9017a354409c814901d2035c1918c4280f3338431685bf05d218bc308878912f901860528c34809f002c29e828b01820d9406e804f00c203e4670862f0a420a5c388841b10ca1c2a030cce10c6a182c000807901d6120c0308c35032a148420e84a30c32096c22840eb800201e40758713040e1d8a075c7cb19c101e63b6871704621862027c0dd0a7a0a2c0058009000202f4075807908f630d41db83cf009d03ae67082970c5a16fc17488a119ae227206ec53d0516002c24480dd052e03aa06ec001017a30d406c8c4c818314f4145800b00120004060807908f60edc1e7804f186a02f407d40c18016002406080dc81f70a5c38740dd87c2335c18c40c18a7a00241db81851bb5006e24983f08017384c000853f0c5e1784004800b121e1c74488801b008e359c43f401b8016245c00d8cd71235006e000800b122200244878365122e1864117871d1c2614fc31785e11a721e9c244801b00ce245404bc18b0926022e71c81bc80cf18b40b2862e8037002c43f829111ed002e70980010a7e18bc308800b008e019c07c87890035019e004800b00f211ec02380f900ce1ccc386819f0e69019e29e800105160edc1e780bd186a013e06b80d918323612005c00b009e278466b89e4809f013c0058e13000214fc31785e10012019c0c5808b01022742045ce130a7e18bc2f08cd703162754040c0871ca5019e000853f0c5e019c4e88a0306ca106c432895e80cf107466b80010a7e18bc4ea836510ca258a027c00b1c260004004853d0516019c0308c350d5e02f4027406181aa035c06c81330022020403080c11961019e29f862f0c22120c03389e11a8e2792033c53f0c5e18440278789139e3404457404f8e661c3439d83650462387c39b400b9c26000429f862f00121224027818506ba019c005818b09260fc46bb82cb0a0601ac06e85e11456052a035c5171605002e244804f030a0d7470980010a7e18bc30880090116107400589cb13be37cc035400b9c26019c005808b800214fc31786110f12280a005ce13000214fc3178009083a002c4e7836510ca2572005c001001501ae1ad89bc80cf15cc004853d051600040358067034501ae386829d0df9019e05e8c3501ae04cc60c805f00c22ffc12f808b01f9013e0048edc802b1224035820b032500260338009012e00543d98009002a24fc07d8945012e2b5c7388100802b025c0048015009e005404b80fb000206a2072c29b051e1e92064c29b05321de200ac0c90002005407240c98192025c004829705361e32064c0970012032400480fb027a0a5c446413d88360a5c00480fb04da000429f862f0c2204f42448e191121025e00480fb04da000429f862f0c0a1c7448b89191222245431f8d53012e05c41d5891282e30b2c08087a70002184c1ee891e812f14fc3178605122a341c0b786110a7a21fc0b889171c32246c025c497044e122402540098012025c170809d018a01ca07ec70d017a30d40c78c98812f002407d8001012e03f40728097000203ec004807301fb09b400a80fc812f1ad40048097039e01cc00080e483a70b2c08041cf812e002407d826d002a000407ec53f0c5e184407e41c3852e0a3204bc1510012005456b40098012019e24182e1018a01cc0c58096801303ec13680010012019c0d2813080ff0a6c14c878080cf01fc004c0fb04da000429f862f0c2200243c4806683830a7c3e94067800203ec004839d00ce1ac413681a5828214fa033c18304da06940d485651a92) (ReplayFast.packedGroup 6 0x404a83af011a14842a0862f0c5a05943de404380120014000808300f2021c0408d99008622d466b88b0808708c43ca8043053e023c30c40818a42150431b86010c5e17843ae87770f2a126c0408791115a22a445a8b3302123c02040c4830101021e002800900f20b84062877680f3148400085410c5e0ebc03c408380120014000808708fa0ebc290853f0c5e124c04088a9114e15fc1658b770eed02062908231010602040e0408780121484000806b0a7e18bc03cc0791a16021c6ef40798bc20f0c20d807904620a7c3128795011f0d943e940878c0a09146834083853e1f42040c5e106ca28ac0bd8624805705bc0154009800a0ecc004404b86e2211a004c00900d6012c03fc23d000901860c8820b1616142c11c80f303c1012e000807300c2012c20788a88097126c290853f0c5e17845158365059634cc03f83651162012c30c407f893634cc11882910c32257a004c06b00120004290853f0c5e27344ee89f706ca106c432895a801314840358009000214fc316862f00fe01cc07b809302ca255c149884480ff14fc31786110f12012424e89cf13be0d946d94079914e2ccc4544009800201ac08380050012090c03c89cf13be050c1ee8a0a80f3148429f862f0c0a02da004c001078e148429f862f0bc218146838009048a0a444aa853f0c5e17845708b33137901ae1d7800480c33ad4453404b8462020200ace3f0399003e24b805504522d1c0fb4009915222946e088a6800b001400489190f66001400480151232003c02389450096025c72b404b8a3a252c00085450c6a15f43178605127e2cd45d6816f059604044928ae11242395c015c37902b100560028009123214f40158e57030e03c400a804a805700140048919127e395c002800912321ecc1138005001200040078047030625140ac851d12422b8463481d31249003e0028009111d002e06481808013002c0028009008e003c147890519ae2422007c91b19ae245a005c005062e001400480470002005470e800b042d0026002800900fe02e443f40098002001400485450c5e14f414580610c221e2473040098d1a0016007800502c2001400781510012025c0048183008e01ac002800f00560004290853f0c5a33943178079010e2b840418159051e08544da8b49068e0db2043cab7155e1a2c55d4083946e28bc3458a3a80f3296c03c8a5480d700140078009008e027414780908013020c002c00f0132003c0ae802b001e285429080050012025c5024009808e28340c180010a7e18bc3028bad059604044e98ae1138a056409b8288800b003c29e828b113e00140308a04800b003c39c80010a4214fc31785bd000a00244e9808f1b522b846d789f1138a05bc1f583e905ce0562015c00f02ba00ac00780b0805700ac11380010a42003c29e806b010e011c0c18159051e02444c089a515c225c2048c1010596269463489ac810f00ac041c00f15ad00ae00780b1001e00ac0238ab08057003c29e806b140a089c00085210a7e18bc3028a0d083200ac0c18159138a37cc21681d313a500ae29e85770095003e007802b02c5003e041800f010e1484015849b09063ba41f8850b05962c2c0448d890f79020e00780870316063417682d907160552015c083001e021c02380970055021e039853d051601840074083801e124c23f82a30a7a003c039806b88fe061c078806b00950206119889480570a0466b81c8801f003c01580470116100c14c886d012221c2034cae100cf045c14782991059003e033802b008e022c007828f134e335c4d140678056060c023808b001e1d842d8822719c218b4672862f0c2212240eb8067094204a2033cda3091e107455a402b81161014007c08b078e011c50180010a4214fc3168ce5141612a44148b50801714fc31a8183044e1d84244860d0b62128409481d680130e84002c0050016241a002c00b00ce390c033802b001e0004002826d001614fc31785e10012020442b40678056003c005806913c6025c03340698012002c0158005000209b429f862d0b7e003c034862f0bc209e406240798d162972033c29b0fdd003e004800b00560014000826d0a7e18b42df800f00d2019c000826d0a7e18b42df82990169019e000853f00ce18ba034c74b010e274a007c009001600ac002800104da14fc041800f051e2632007c009001600ac002800104da14fc04180c10c5e0d94007876b0eca1064432872a801f0024005802b000a060c000826d0a7e020c06080790c5a17ac2df8ce50c5e17841748d39017a0e5c29e83b7001e2004403868b1011003e00080d7093a012403483410b62003c25882fd05fe30b46228d4516d9035e00089a51be625c2060c00104da14fc31685bf0e96021e52382e91301020e317826d13a6019e50689e3140a10641b2886512c100ae000800b0a8a18bc44f800902ed003e06a80d7001e017c0f4400b810e020c005800100ce0014015826d0a7e18bc308829b021a351c3da408780560c5c033808300020014136853f0c5e184401580970f1225046a3893c81070024015831700f314f40c283b680cf00ac0058067052e2212033c02b0016019c03c80830e122c6c3754083951e0a5c3c64079801600ac274853d051600ac005807900c201fe14b881080f3019c1b28001001600ac03c80730a8a18bc30885e1093a)))) (q (q (ReplayFast.packedGroup 6 0x8e428585070a1a060c0f582af01b6090c2ba8cf500820b44002803d14da02d41e68036807b127457281fb064a0b22007c00b02c6060c592823903d60abc02a80db048600140078a6d008200f41e684b1006f31f45d28079006d00f600582af02c6060c0028b25047201540078a6d00820ea423d871f027600f40ec81691ba607ec2b080b51d8a2ab421d80850122331203bc00510dd018651a8a330a56248a02ac18916a5009e2128026809f077402781d8807726441498862804b275c42c400b824e002c03083b102c6060c0128d3f00aa00743c9803b00e62c9428682af000a29b41d28c1914ca047c203840d00ee0f041888bd4811b327c6558c7f194e0674652408b832e035202ec0ab1191014e3b78771167a1dd2005cb37001500ae02f805302b5002e0308257049e0b3c01280550a16007401d81630c56002c0ee81d9043e06bc05c8e4103ba08541db8eeb060e12841a3802b14da02cc02e861b0a4e022a015c2af011a034c01581530b860472046c82917ae00ae2368cde8017122c03080550076054c0058127055e29940028a6c8017049c28b824f0a02143412b806100aa007401281630a0e189c02f808f042a02ec24583010c5615d42858e4108f61194157822f011203740538b1101c200ac00587bd011a030c072c2cd069232ea053c06104ae0224127850b004a390402a8163003a18ac232847b0916145c280850d0a0e189c02f808f042a037405d822f01c202cc05385270ffe1ef4072836719d20ee42ef8b31154503962c589f481c315ec04540d3855e054c06940dd8aea0e6c4148a6d057a045470e8e5515c218bc31a85e10afa3bfc06e8b110185037606e8d95052a129c4cb40dd853627ca069c0d318c9018659b824f04ae0eac1d683a1071230640b18061091201fe11387610fce0752030c153055e141c2ba8cf5000a29b403080dd14ca32ac31d807f0fce06ec0fa407f800a02c4258807e81bb1dc43af87530eea1d0c0b5827680c30c14532806080ff01fc06e8acb15460f7454140dd95962a8c4a38805159a284206bc0050f15020e0928082819329b41e68cac81831cf4147872e81732c9411c8183027600240f48ef88093001402440b799560264654405380be014c11640b588f63bda055c0ab08d611b455a4099813200ca059c80f052a26ea058c50b0a022c5a057cacf147e298c7318ac080572aa45278a27153e00ac55140a792a2249c49983b91271029601f81da814338841e0407b80f6087429a80df0b6d002e51e8abd158e002c52f409d85a204d41834099813202742338a67044902760f28a9907b22a1204cc09908ce110204cc1e51549025629a845d155a0e7a048ca410e4a2a741ec8a8a811f35fc0fa4087898230ba041c0ed1d960342040c4ff059101fe03f8445088e32ba03fcc810886320a03cc21902e501ce0088007016501561958256809b013402a8d7e80931cbc1498706806700cc024406b8a160b22030c6f9052a1cba02ec80b052a26e2024ca7315560f7c139403394d60bd41394025804a095a015c4670017106423940098a5e0a1c70340058016002476480018102002418b80010016002402e8921000a021c04840018012002c49b8005009224b41d1892500ba2484019894b127e0c5c000849d0a8a36d4317863509d615f401540498012002c49b80010a3e14fc02e8921000a396424e8049075e132c492405d8012002c019894b126e2464002800100c224b41d1892500ba023c49f40618692000428f80828067002c0048061124200140f9800b001201844908357092a24dc002806b07462494000893f0122028c4a786d90c5e181472c8049051200cc57482cb02de09ba030c00900160004002806b0746249402e893f00c20242035c00b001224b4004800b000a01ac1d7892480d7147c004800b000214fc31785e114560b2c035835705123962035c0090016246456b800900160004490805d127e0184002400f801e0134409400b800a0ecc039800b0012001403c831700d6028c045407980e6002c004800500020c5c03c807f12260a6c58487ac80ff01fc045849d1b6a139c0d2821680ff243c14d8b090f5501ce03f8073001501fe004800102d90186030831680170024045809100fe002a048c00901221a32045c0e502f9002e04a800900020264045800a8133026414d87a90f5e01743d54099921a245402e890e811701e4045409580120c5c0028b090117022c0048091852e0a3c43e408b80120014000890d122a01741d7890e801300240ae8009011602c2047c297047a227a045c0051612022c0048ad680571814589802b085d022e00486b4810f028c035c191093a0954035850b05ad01ae0c8825504d6142c19a402b859600aa025c04b051e048a030c0a300c1002600483a900090026002808700d600240578001011a14842a0862d0c5e1ef40b280948013021c002823d000a0024043806b1612148400085410c5a18bc04980f702ca0292043c0050766022c0438073954e01ca045c073010e023c0358521001200042a0862f0bc203141658297012228ac46888bb0116235a048c8c31172022c465408f810e11f429e80a100e5022e1a48082810f022c1e3408385762d22004c00901030ecc0024079800a029c1428d3e8087010424481668013002402180af000900260218009000a) (ReplayFast.packedGroup 6 0xae244800c8047008c14040279d2626ea011c15d095221ea006c00f001a002c009802b0046009c15780111959009e005800d000229b424080130056008c013402b830604aa013c829057a1cc40e481ed02b9008e006800f0016109423d82d1006e010c0134011839205742518280801b004c011805700be019c008801300ae03cc011800b001e017c01983a705820cbc00683b505fe013c015816f007201b412840398a02092c2a68a431a0600e4082806f077e104459640338022004c0798001055e29b41e68cc70066019e0c182ff009d00ce43c803310dd017e008801300ae03cc005832f001e02d4592804880af002c0068017049e2c941978070806f109404084588047002c000800f055e122c23d80c8802f1434035400d801600040088013001e0abc12182c7057e0b145db800d0902010c24583a70046010406a8303002e07ac59281831a7e08bc28080890a9a15642ad8057006e2b4c08780a100be06bc0258069195a019c0ba85a30b5234d42e385f508de12fc65f406980d2019c2158cb90c1e3212034ccbd085631f2025ccc71982183c64340379c7e02da00bc2bf001e0b1c00680430916008c00b8481093e004c0f38011074e00fc0058bb7000e0abc28b804b0a9e0f2c18780690a8e138401b81b5038a092c1098121063e389a01bc2af001a120400582bf176e003c163804309160e9c28b80110046012c2a7849f00d2151c270822f006e005c07b8bd9002e004c0f382af17a210ac63c406798ee31ec3be81a0806f20a408a82bd006e10641b2852909e2179c6e0806680470c1c19d8b550046056a034c54f0d55003600582bf176e0b1c0008013001e0abc5368e41001a009c1e68069197a331c0c1879d00ba31f4694842b1571009e15f8bb7058e009a006c2bf0016003c0008a6d176e004c157847b079a330c0348b09060a0edc0068ba480d3000453683cd055e079c64e40579052045415e803708320d942948d2b1665012e1f682af002e012c044805717ba02645ed40579052045415e841900ae119c0e4405788e6019a025ca4300b1010e23c8d928077286c14789b88067119c1404027816a3bac012cb27076d003e157800b001e00940e68027092a118426980331565009e00581ff0016003c0128027096211e429780090ab20b4425883d5066207fc19f84251c29009e01284b1004e002c007803385a207fa013c00b004e01a4593402780162edc0ff842516be0eda012c00f00160094013851109f6345a013c00b03fe00040098ae514da10a2012c00b03fe00041868011068612dc2588ec71d8a083c019802508f214bc0134025855e29b42ba802508c100ce08283d5064e2d6c7598058804b141c57b85a10396093a007c00b004a12040078d170a022c94127825102de02240568042801f00941da802509020abc00781cd00160cbc245803b02220bbc37082c1058600cc0c1805705fe012a02bc1830a2e14bc22f8103041e092c25b8ec71d8a2ab46d08b2d1cfa2a82019c02509160e9c240800b065e003c157803b0dc2035408882ef05820b2c250825701120bfc0ec81dd041e085425b8aad1b4239f40198a650e9e3312019c07d022a00dc26b8387006617942ef85e10afa33942fe84c9010a015c1fd808e810b1494042408f806e015c20083ff07b228940194085967223fc1bd856680af268450082a5127500ee2458069049e09440c4809b0076015c27f8223041e06d400183068077097425840399b4229d45ab8e7c804b002c01c8b270a162c240078001047a143411783af075201dc012803b02d60d9402b82cb1a5a106c0ae4083888e1e72034c50d0a16015e16481fe807b08141164039801e002c0ff8013002200e459281830a1a14042858e9105920edc17f82fd009e04ec76780ca8073003c005803d09120cbc1db837300720bfc164801b0a160126127805504a100e6005832f076e0dcc157800f039a00f424480570022004c027818b00720b0c0008d6314da01a402a82510a0201241cf89e914c901b6044804280d3145c1cc824b00d100e6682835300722a2425d4057807a001c00882af001e07340058517084a11dc0008a6d065e0edc1b98b5f04b201b416582ff0092009403b8057049613046178069810603441a8861e80af128412b8089070e1794306815c807b00f4258404b869612e402b815a807b0044005832f08f60edc25a83730a6a037a007c03d076a003a01ec00b001e2c9c584823d03fe0afc5db80070686010401e804b0912341458a803906be0ff40ed81470875012e15f8343055e12e4011830708ca01a40e480f70126012c072806680d320a453681151c3a01a201ec041161211ec058830703562c54063400f801e002c0ff801315ca1d8401e8b24801f002c0ff82bf176e003c127807184a2062c02ac08902de010e07b809302ba398c0334037806e264a007c501001607fc15f8bb7000e003c32e805500860c0c1808b1500e200e40ee824b023101561a183b707ea345c7624043801e197400581ff057e00f4682803f002e38fc1e583eb1c2100f61a18d5b0962140423d8e14801f140400581ff057e2edc1a18d5b001e0edc68b848b0962140470a40378e8a0aac47e8956801f1404005834303320c52005c00b076a003c1d9800a80533bbc0fb400f82c6002c021800b00aa058c0078029164a)) (q (ReplayFast.packedGroup 6 0x4c76e400f800a002c2558005001e05bc0368efc80270fbc002400f99960012006c047000a08dc005824f02de00646898605039203dc59a8280801709ec0024009891200c2001c001050e001400380090316000c6bb8503001d00260018009030a0004143800c8013000c0008287000a29b400580070ec21f9c004828f121626a44dd85270c921284013847708b900260018001050e001400387610fce060c0058285018229b4504891d143e25944ff852704660a5432482650fba128425489e7008a284409684770a6a095404d809e800700140018001050e29b400484b1079a07c4006800f8316120c2fd85170936025c0628ee902fe0b9428484fd15a60134014400980060004143800501e2001a001c001050e001401d8001050e001453682af00060f342588243001a07ac0c18c7d0012017400a4009800600140008287079a0abc53684b1001a060c63e81eb0486003c009800908ce005666381d1174a01e401a4009800a0022009c005051e26a2007c287142e284450485230c910036002800680130a3c4d8400380020a1c002801f00060004143892f000a29b401d800900162c7c2528e5f0c89002e50b828f136d002600289a9051e2822001c003030611ec29a8e2d001609540068008801714d423d8001050a143411d80b101be3bda004c00303060e941d0847b00020a140398009037206fc3f38a690b56007417787c1060d002600082870aea14d47168183050a117c22e85091d8a3b1c5728627073e025426f821f162209a2001c00500020a1c142851700ee000c0e382af14da008c2d0801b0016002400783ab02020f4c2ba82db1cdd003e1438285038e24bc2d0816f000a11ec28b83b7004a003c25085690c8a191c30285c1060e0b2c2198b4b09da253466c8a86801f06cc6b7400b80360004143800514da000c0e382af0b4206cc0c4824d08f60a141d084b508ba3b1476383a50aea055c0058307067e0d84230832d1741002e177802d08c1000e0008287000a11ec14282af14da006c00581a7037206fc0d58013000609540078017076d003e12a823b0a1a168428b83cf004a3bdc1838ec51d8e10ec5568e7d00b20084596809d0335000e0028a6d055e16840838517049202b40288c19076e000c1fc83cf004a0c1c168849f0ac6104c00780150076131425f8ca0804b102c1aa849e802711ec00082850a6a003412a850d0476032c77b400d80020a14054809b00f60142005c001050e008c00d800514da01dc23d82850162095400980890152026c0eb800d005e0024497845d0942002c2b44023800a007e4dd828f143d002e32286470c22166c728800b01cd006e000828701ad00260048025125e1dd200bc2b7020100565cf8c39028a31c2007cba318e6051461d400d88f60872005c94d017a2a1a004c76f0ee212943ba400780562142000c00b001a145c00380010ae60abc00b80090cf613ec68b8a6d0b4207146984009802e062c0c1800d0016001c00f800f01160abc00083b1065e12245368009002a030404381b5055e29b404382ff0036328c3ce886f01260df41668419147225d449180610559006e6008bf31806020c6024015800e122400b818903060024007800d076214ec0c5800b065e145c0008a6d06ba05e40b782af0112092c00a81b5038a188c26e8553094207fc057892f003613841bb831b1cfa105c1eb856d0c8a181403b842f086633243ce401b815e24bc53680931bae21a41c085df19ca15b43ac8ea4802b0d742d08d050c2a17b2004c00b001a001c00083b114da122400b818b0306007c007808b055e00241288cd5036a021c0604009800e003400583cf002e06240bc824b00120054085840706160f0200ac35d188212240c48179079e105418583e507ce07bc03282b1014900260058517001a001c15780170306003c1ae809b001231041e78001076229b42448015038a16842668de2802b038c26e4009879e002420a80151605005e005800d079e145c003801f0ae6095c127850d0a0e140411c84b3160619ec36d8d17001e122400d8375009e00cc01180170216101c1e0401786ba0f3c20a8d4b05fe0ef400b402380020abc536802300ed00ce0ff800a8047306417f8017062a018c1a181af00d2012a00dc48906ba145c28384b301360f3c620801b082a00241f283e700ca07bc01f81dc80370d746208149029e091c05a4009879e10541fb812f1a95001e003800d00160abc00084b107620322003c00b03fe001c592800b049e11ec00d800f001a00245938adb011600045368ead055e0fe428b8023036a0c0c046402b85260a644b240258ede1d9c324877480470f3c2d081db0356000c0298a650292104c04e8e6e800702fc00180fe803706c4009c45d1d8e00f2003c00d001e002c1e780070146053408d80d9008203d2003c00b03fe004c69f800708f608ec286800d00160f3c77b8cd5041e3b145568d811cfa005c08282d11c4d004e23d8ef719aa083c6c0801700160034004823b001e035417f800114da0abc0608a6502262f4a004c5710011003e1d2800d801607fc006802b001e060c03f400f801a00ac00d800b001e0cbc019801280370b5400d40138016003c0158001006e004c0f38025055e008c64e4025865e16dc05a8024806f002c007800d00020cbc53684810067057c68b85010091) (q (ReplayFast.packedGroup 3 0x8dc0d68de91a3201d40778ea8800300141d38005050e1204000800b0006169c11b84870a66342477e827f0152026c0bc800d1d5206dc0ff828309621564004801107da32dc04c8cb4800b0014003800280130f54185830d0c8639f4742810f067a3432000c0090002002c6658efd0b4e0f241a68054800f169c003400d8a6615c42a681b71d51002e00485870001002613d8002800b00242d38004801300241e480048013011c00280090a72003400782370016145c0b18efd0136093c02d849509120d5c1688ab31c8e15446b04009800a002c255800d001e12542448357002615cc004833709b211841a185808027) (ReplayFast.packedGroup 1 0x869d0cfa0a3c33c40018006001400082370a2e14d413d81ad04e237a406782031682033402d400580020014143852f0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20672 : (runProg 6 (evenMask 217) (s20672,get4 s20672 0) p20672).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h3 h5 h8 h23 h28 h30 h64 h69 h84 h93 h96 h99 h100 h108 h117 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u9 := (R u5 (R u1 Z12 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u7 := Z300
  have u71 := Z301
  have u15 := (R u7 (R u5 Z308 5) 7)
  have u39 := (R u7 (R u5 Z310 5) 7)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u6 := (R u7 (R u5 (R u1 Z195 1) 5) 7)
  have u13 := (R u7 (R u5 (R u1 Z205 1) 5) 7)
  have u21 := (R u7 (R u5 (R u1 Z206 1) 5) 7)
  have u37 := (R u7 (R u5 (R u1 Z207 1) 5) 7)
  have good : Claims4 f s20672 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5047 u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z1161 71),(R (R Z5637 u96 96) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7137,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3762⟩,⟨⟨(R u65 Z428 65),Z5316,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1428 84),Z5808,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u84 Z2707 84),(R (R Z7590 u28 28) u99 99),(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z4278⟩,⟨⟨(R (R Z649 u69 69) u93 93),(R Z5424 u93 93),(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,⟨(R u108 (R u100 Z1861 100) 108),Z6200,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,(R u121 Z2957 121),Z4778⟩,⟨⟨Z899,(R (R Z5547 u93 93) u117 117),Z899,Z899⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6791,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3339,Z4928⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5207 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1212,Z5712,Z1212,Z1212⟩,⟨(R u121 Z2541 121),(R Z7205 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3830⟩,⟨⟨Z477,(R Z5337 u93 93),Z477,Z477⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5842 u127 127),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2825,Z7704,Z2825,Z2825⟩,(R Z4386 u93 93)⟩,⟨⟨(R Z704 u94 94),(R Z5460 u117 117),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1954,(R Z6380 u37 37),Z1954,Z1954⟩,(R u57 Z3022 57),(R (R Z4813 u93 93) u96 96)⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R (R Z5571 u93 93) u127 127),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨(R u108 (R u100 Z2270 100) 108),Z6853,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,Z3471,Z4949⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R Z5236 u96 96),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R Z1282 u93 93),Z5753,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2617,Z7284,Z2617,Z2617⟩,Z3880⟩,⟨⟨(R (R (R Z519 u3 3) u9 9) u15 15),(R Z5372 u127 127),(R (R (R Z519 u3 3) u9 9) u15 15),(R (R (R Z519 u3 3) u9 9) u15 15)⟩,⟨(R u65 Z1694 65),(R Z5862 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2885,(R Z7780 u99 99),Z2885,Z2885⟩,Z4570⟩,⟨⟨Z777,Z5496,Z777,Z777⟩,⟨(R u71 Z2018 71),(R Z6512 u37 37),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z4855 u117 117)⟩,⟨⟨(R u84 Z1005 84),(R Z5602 u96 96),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2344,(R Z6899 u6 6),Z2344,Z2344⟩,Z3575,(R Z4971 u93 93)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z5281 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1362 u28 28),(R Z5787 u127 127),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2664 u99 99),(R (R Z7424 u21 21) u28 28),(R Z2664 u99 99),(R Z2664 u99 99)⟩,(R Z3998 u96 96)⟩,⟨⟨Z551,(R Z5396 u127 127),Z551,Z551⟩,⟨(R u100 Z1752 100),Z6012,(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2929,(R (R u5 Z4707 5) u127 127)⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5517 u93 93) u96 96) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2080,Z6745,Z2080,Z2080⟩,(R u126 Z3207 126),(R Z4888 u127 127)⟩,⟨⟨(R (R Z1070 u69 69) u93 93),(R Z5620 u96 96),(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,⟨(R (R Z2423 u15 15) u39 39),(R Z7043 u28 28),(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,Z3708,Z5006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5053 u117 117) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1169 71),(R Z5641 u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2489,(R Z7175 u13 13),Z2489,Z2489⟩,Z3782⟩,⟨⟨Z440,Z5320,Z440,Z440⟩,⟨(R u84 Z1440 84),(R Z5815 u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u100 (R u84 Z2711 84) 100),(R (R Z7612 u37 37) u99 99),(R u100 (R u84 Z2711 84) 100),(R u100 (R u84 Z2711 84) 100)⟩,(R Z4314 u93 93)⟩,⟨⟨(R u30 Z664 30),(R Z5428 u93 93),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1898,(R (R Z6248 u13 13) u21 21),Z1898,Z1898⟩,(R u121 Z2961 121),Z4784⟩,⟨⟨(R u84 Z904 84),(R Z5552 u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u108 Z2175 108),Z6810,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3353,Z4934⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5221 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1224,Z5738,Z1224,Z1224⟩,⟨(R Z2556 u117 117),Z7222,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3840⟩,⟨⟨Z483,(R Z5343 u96 96),Z483,Z483⟩,⟨Z1560,Z5850,Z1560,Z1560⟩,⟨Z2836,(R Z7738 u28 28),Z2836,Z2836⟩,(R (R Z4418 u93 93) u127 127)⟩,⟨⟨(R u71 Z740 71),(R Z5472 u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1963,Z6440,Z1963,Z1963⟩,(R u57 Z3032 57),(R Z4821 u93 93)⟩,⟨⟨(R u84 Z948 84),(R Z5575 u93 93),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z6884 u6 6),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,Z3496,Z4955⟩⟩,⟨⟨⟨Z293,(R Z5241 u96 96),Z293,Z293⟩,⟨Z1317,Z5758,Z1317,Z1317⟩,⟨Z2626,(R Z7329 u13 13),Z2626,Z2626⟩,Z3884⟩,⟨⟨Z531,(R Z5378 u117 117),Z531,Z531⟩,⟨(R Z1706 u99 99),(R Z5867 u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R Z2902 u54 54) u64 64),(R (R Z7821 u37 37) u99 99),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,Z4594⟩,⟨⟨Z788,(R Z5502 u127 127),Z788,Z788⟩,⟨Z2044,(R Z6576 u99 99),Z2044,Z2044⟩,(R u108 Z3116 108),Z4863⟩,⟨⟨(R u84 Z1011 84),(R (R Z5607 u96 96) u127 127),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u126 Z2382 126),(R (R Z6910 u6 6) u99 99),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3619,(R Z4976 u93 93)⟩⟩,⟨⟨⟨(R u71 Z362 71),Z5290,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1366 u28 28),Z5791,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2668,(R Z7450 u28 28),Z2668,Z2668⟩,Z4042⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z5402 u127 127),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1756,(R Z6044 u6 6),Z1756,Z1756⟩,(R u57 Z2941 57),Z4735⟩,⟨⟨(R u65 Z854 65),(R Z5533 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u57 Z2095 57),(R Z6757 u99 99),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R Z3233 u61 61) u64 64),(R Z4893 u127 127)⟩,⟨⟨(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R Z5624 u96 96) u127 127),(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,⟨Z2438,(R Z7072 u28 28),Z2438,Z2438⟩,Z3715,Z5018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5193,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1175 71),(R Z5645 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2498 108),Z7189,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3803⟩,⟨⟨Z459,Z5324,Z459,Z459⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5820,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R (R (R Z2744 u21 21) u37 37) u54 54) u61 61),Z7624,(R (R (R (R Z2744 u21 21) u37 37) u54 54) u61 61),(R (R (R (R Z2744 u21 21) u37 37) u54 54) u61 61)⟩,Z4334⟩,⟨⟨Z687,(R Z5434 u96 96),Z687,Z687⟩,⟨(R Z1919 u69 69),(R (R Z6272 u13 13) u37 37),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u126 (R u121 Z2992 121) 126),Z4793⟩,⟨⟨Z908,(R Z5557 u93 93),Z908,Z908⟩,⟨Z2207,Z6815,Z2207,Z2207⟩,Z3413,(R Z4939 u96 96)⟩⟩,⟨⟨⟨(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20),(R Z5226 u93 93),(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20),(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20)⟩,⟨(R u57 Z1239 57),Z5744,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2584 u58 58),(R (R Z7250 u28 28) u99 99),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3860⟩,⟨⟨Z487,(R Z5347 u96 96),Z487,Z487⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),Z5854,(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨(R (R Z2872 u117 117) u127 127),(R (R Z7757 u28 28) u37 37),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R (R u5 Z4447 5) u96 96)⟩,⟨⟨(R u71 Z748 71),(R Z5480 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1971,(R Z6464 u21 21),Z1971,Z1971⟩,(R u121 Z3047 121),(R (R Z4825 u93 93) u127 127)⟩,⟨⟨(R u84 Z997 84),(R Z5579 u93 93),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u108 (R u100 Z2285 100) 108),(R (R Z6889 u6 6) u21 21),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,Z3503,Z4961⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z5245 u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1337 u94 94),(R Z5773 u127 127),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2635,Z7403,Z2635,Z2635⟩,(R (R u5 Z3923 5) u96 96)⟩,⟨⟨Z540,Z5383,Z540,Z540⟩,⟨(R u100 Z1739 100),(R Z5872 u127 127),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2911,(R Z7831 u99 99),Z2911,Z2911⟩,Z4610⟩,⟨⟨(R Z805 u96 96),(R Z5508 u127 127),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z2059,(R (R Z6632 u37 37) u99 99),Z2059,Z2059⟩,(R u126 Z3195 126),Z4869⟩,⟨⟨(R u84 Z1016 84),(R Z5612 u96 96),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u126 Z2391 126),(R (R Z6980 u6 6) u21 21),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3644,(R Z4981 u96 96)⟩⟩,⟨⟨⟨(R u71 Z369 71),(R Z5302 u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1389,Z5797,Z1389,Z1389⟩,⟨Z2693,Z7456,Z2693,Z2693⟩,Z4086⟩,⟨⟨(R u108 Z582 108),Z5409,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),(R Z6100 u6 6),(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4745⟩,⟨⟨Z882,(R (R Z5538 u93 93) u117 117),Z882,Z882⟩,⟨(R u121 Z2121 121),(R Z6764 u13 13),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u126 Z3302 126),Z4901⟩,⟨⟨Z1108,(R (R Z5628 u96 96) u117 117),Z1108,Z1108⟩,⟨(R Z2450 u127 127),Z7080,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3737,Z5026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5200,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z5649 u96 96) u117 117) u127 127),(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨(R u57 Z2509 57),Z7199,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3824⟩,⟨⟨Z469,(R Z5333 u93 93),Z469,Z469⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5831 u127 127),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u126 Z2815 126),(R (R Z7650 u21 21) u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4366 u127 127)⟩,⟨⟨(R Z699 u94 94),(R (R Z5439 u96 96) u117 117),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6316,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,Z3018,(R Z4798 u127 127)⟩,⟨⟨Z917,(R Z5566 u93 93),Z917,Z917⟩,⟨(R u108 Z2219 108),(R (R Z6841 u28 28) u99 99),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3433,Z4945⟩⟩,⟨⟨⟨(R (R (R (R Z166 u3 3) u8 8) u20 20) u36 36),(R (R Z5231 u93 93) u117 117),(R (R (R (R Z166 u3 3) u8 8) u20 20) u36 36),(R (R (R (R Z166 u3 3) u8 8) u20 20) u36 36)⟩,⟨(R u121 Z1270 121),(R Z5748 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2610,Z7260,Z2610,Z2610⟩,Z3864⟩,⟨⟨Z492,Z5363,Z492,Z492⟩,⟨Z1614,(R Z5858 u117 117),Z1614,Z1614⟩,⟨(R Z2876 u127 127),(R Z7769 u99 99),(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R (R (R u5 Z4467 5) u96 96) u127 127)⟩,⟨⟨Z758,Z5492,Z758,Z758⟩,⟨Z1976,(R Z6484 u21 21),Z1976,Z1976⟩,(R u121 Z3060 121),(R (R Z4834 u96 96) u117 117)⟩,⟨⟨(R u84 Z1001 84),(R Z5584 u93 93),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R (R Z2316 u37 37) u46 46) u61 61),(R (R Z6894 u6 6) u99 99),(R (R (R Z2316 u37 37) u46 46) u61 61),(R (R (R Z2316 u37 37) u46 46) u61 61)⟩,Z3550,(R (R Z4966 u93 93) u96 96)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z5275,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1341,Z5781,Z1341,Z1341⟩,⟨(R Z2660 u99 99),(R Z7416 u99 99),(R Z2660 u99 99),(R Z2660 u99 99)⟩,(R u5 Z3967 5)⟩,⟨⟨Z545,(R Z5389 u127 127),Z545,Z545⟩,⟨Z1746,(R Z5984 u21 21),Z1746,Z1746⟩,Z2925,(R (R u5 Z4695 5) u117 117)⟩,⟨⟨(R Z810 u96 96),(R (R Z5513 u93 93) u96 96),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u100 Z2069 100),(R Z6668 u37 37),(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u126 Z3201 126),(R Z4882 u127 127)⟩,⟨⟨(R u84 Z1020 84),(R (R Z5616 u96 96) u127 127),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z2402,(R Z7001 u6 6),Z2402,Z2402⟩,Z3691,(R (R Z4987 u96 96) u117 117)⟩⟩,⟨⟨⟨(R u65 Z421 65),Z5310,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1393,Z5802,Z1393,Z1393⟩,⟨(R u84 Z2701 84),(R Z7522 u28 28),(R u84 Z2701 84),(R u84 Z2701 84)⟩,(R (R u5 Z4259 5) u93 93)⟩,⟨⟨Z629,(R Z5420 u93 93),Z629,Z629⟩,⟨(R u108 (R u100 Z1855 100) 108),Z6176,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,(R u121 Z2953 121),Z4749⟩,⟨⟨(R u84 Z892 84),(R Z5542 u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u121 Z2128 121),Z6784,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3326,Z4922⟩,⟨⟨(R Z1126 u94 94),(R Z5633 u96 96),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2454,(R Z7128 u28 28),Z2454,Z2454⟩,Z3753,(R Z5041 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5048,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1163 71),(R Z5638 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 Z2485 108),(R Z7138 u99 99),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3763⟩,⟨⟨(R u65 Z430 65),Z5317,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1429 84),Z5809,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u100 (R u84 Z2708 84) 100),(R Z7596 u28 28),(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩,Z4294⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R Z5425 u93 93),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z6208 u99 99),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,(R u121 Z2958 121),Z4779⟩,⟨⟨(R u84 Z901 84),(R Z5548 u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z6799 u99 99),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3341,Z4931⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5208 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1215 84),(R Z5721 u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u121 Z2542 121),Z7216,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3833⟩,⟨⟨Z478,(R (R Z5339 u93 93) u127 127),Z478,Z478⟩,⟨Z1553,Z5845,Z1553,Z1553⟩,⟨Z2826,(R Z7733 u28 28),Z2826,Z2826⟩,(R Z4402 u93 93)⟩,⟨⟨(R u71 Z733 71),Z5462,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1957,(R Z6404 u21 21),Z1957,Z1957⟩,(R u57 Z3029 57),(R Z4816 u93 93)⟩,⟨⟨(R (R (R Z943 u3 3) u17 17) u23 23),(R Z5572 u93 93),(R (R (R Z943 u3 3) u17 17) u23 23),(R (R (R Z943 u3 3) u17 17) u23 23)⟩,⟨(R u108 Z2272 108),Z6854,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3488,(R Z4951 u127 127)⟩⟩,⟨⟨⟨Z287,(R Z5237 u96 96),Z287,Z287⟩,⟨Z1288,Z5754,Z1288,Z1288⟩,⟨Z2619,Z7285,Z2619,Z2619⟩,Z3881⟩,⟨⟨Z520,Z5375,Z520,Z520⟩,⟨(R u65 Z1695 65),(R Z5864 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2888,(R Z7781 u99 99),Z2888,Z2888⟩,Z4578⟩,⟨⟨(R (R Z779 u8 8) u15 15),(R Z5498 u127 127),(R (R Z779 u8 8) u15 15),(R (R Z779 u8 8) u15 15)⟩,⟨(R u71 Z2019 71),Z6532,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z4857⟩,⟨⟨(R u84 Z1007 84),(R Z5603 u96 96),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z2345,(R Z6900 u6 6),Z2345,Z2345⟩,Z3579,(R Z4972 u93 93)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5283,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1363 u28 28),(R Z5788 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2665 u99 99),(R Z7425 u21 21),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z4010⟩,⟨⟨Z557,Z5397,Z557,Z557⟩,⟨(R u100 Z1753 100),Z6020,(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2930,(R Z4714 u117 117)⟩,⟨⟨(R u65 Z849 65),(R (R Z5518 u93 93) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2083,Z6751,Z2083,Z2083⟩,(R u126 (R Z3210 u94 94) 126),Z4889⟩,⟨⟨(R (R Z1072 u69 69) u117 117),(R (R Z5621 u96 96) u117 117),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R (R Z2425 u15 15) u39 39),(R Z7046 u99 99),(R (R Z2425 u15 15) u39 39),(R (R Z2425 u15 15) u39 39)⟩,Z3710,Z5015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5054,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1171 71),(R (R Z5642 u96 96) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 Z2491 108),(R (R Z7181 u13 13) u99 99),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3784⟩,⟨⟨Z452,Z5321,Z452,Z452⟩,⟨(R Z1443 u96 96),(R Z5816 u127 127),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u100 (R u84 Z2712 84) 100),(R Z7615 u99 99),(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩,(R Z4318 u96 96)⟩,⟨⟨Z679,(R Z5429 u93 93),Z679,Z679⟩,⟨Z1899,(R Z6252 u13 13),Z1899,Z1899⟩,(R u121 Z2962 121),(R Z4785 u93 93)⟩,⟨⟨(R u84 Z905 84),(R Z5553 u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u108 Z2177 108),(R Z6811 u99 99),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3355,Z4935⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5222 u93 93) u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1227 84),Z5740,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2576,Z7224,Z2576,Z2576⟩,Z3854⟩,⟨⟨Z484,(R Z5344 u96 96),Z484,Z484⟩,⟨Z1566,(R Z5851 u127 127),Z1566,Z1566⟩,⟨(R (R Z2849 u23 23) u39 39),(R Z7739 u28 28),(R (R Z2849 u23 23) u39 39),(R (R Z2849 u23 23) u39 39)⟩,(R Z4430 u96 96)⟩,⟨⟨(R u71 Z742 71),Z5476,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1965,(R Z6452 u21 21),Z1965,Z1965⟩,(R u57 Z3033 57),(R (R Z4822 u93 93) u117 117)⟩,⟨⟨(R u84 Z950 84),(R (R Z5576 u93 93) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u108 (R u100 Z2279 100) 108),(R (R Z6885 u6 6) u13 13),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,Z3498,Z4956⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z5242 u96 96),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1322,Z5761,Z1322,Z1322⟩,⟨Z2629,(R (R Z7353 u13 13) u28 28),Z2629,Z2629⟩,Z3885⟩,⟨⟨Z532,Z5379,Z532,Z532⟩,⟨Z1712,(R Z5868 u127 127),Z1712,Z1712⟩,⟨(R (R Z2904 u54 54) u64 64),(R (R Z7822 u37 37) u99 99),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R u5 Z4595 5)⟩,⟨⟨Z795,(R Z5503 u117 117),Z795,Z795⟩,⟨(R (R (R Z2052 u8 8) u36 36) u39 39),(R Z6580 u37 37),(R (R (R Z2052 u8 8) u36 36) u39 39),(R (R (R Z2052 u8 8) u36 36) u39 39)⟩,(R u108 Z3117 108),(R Z4864 u117 117)⟩,⟨⟨(R u84 Z1012 84),(R Z5608 u96 96),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u126 Z2384 126),(R (R Z6911 u6 6) u37 37),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3620,(R Z4977 u93 93)⟩⟩,⟨⟨⟨(R u71 Z363 71),Z5293,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1372,Z5793,Z1372,Z1372⟩,⟨Z2671,(R Z7451 u28 28),Z2671,Z2671⟩,(R Z4046 u127 127)⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z5403,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1757,(R (R Z6056 u6 6) u21 21),Z1757,Z1757⟩,(R u57 Z2945 57),Z4736⟩,⟨⟨(R u65 Z856 65),(R Z5535 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u121 Z2115 121),Z6761,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R Z3234 u61 61) u64 64),(R Z4894 u117 117)⟩,⟨⟨Z1076,(R Z5625 u96 96),Z1076,Z1076⟩,⟨Z2440,Z7074,Z2440,Z2440⟩,Z3716,Z5023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5194 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1177,(R (R Z5646 u96 96) u127 127),Z1177,Z1177⟩,⟨(R u108 Z2499 108),(R Z7192 u28 28),(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3805⟩,⟨⟨(R (R Z461 u2 2) u9 9),(R Z5326 u127 127),(R (R Z461 u2 2) u9 9),(R (R Z461 u2 2) u9 9)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5821,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u126 Z2809 126),Z7630,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4342⟩,⟨⟨Z689,(R Z5436 u96 96),Z689,Z689⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z6284 u13 13),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,(R u126 (R u121 Z2996 121) 126),Z4794⟩,⟨⟨Z909,(R (R Z5558 u93 93) u127 127),Z909,Z909⟩,⟨(R Z2210 u44 44),Z6816,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3415,Z4941⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R Z5228 u93 93),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,⟨(R u57 Z1248 57),Z5745,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7254 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3861⟩,⟨⟨Z488,(R (R Z5348 u96 96) u117 117),Z488,Z488⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),Z5855,(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z7760 u28 28),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,(R (R u5 Z4451 5) u96 96)⟩,⟨⟨(R u71 Z749 71),Z5486,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1972,(R (R Z6468 u21 21) u99 99),Z1972,Z1972⟩,(R u121 Z3048 121),(R Z4828 u96 96)⟩,⟨⟨(R u84 Z998 84),(R (R Z5580 u93 93) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z6890 u6 6),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,Z3505,(R Z4962 u117 117)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5246 u96 96) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1338,Z5776,Z1338,Z1338⟩,⟨Z2646,(R Z7404 u99 99),Z2646,Z2646⟩,(R u5 Z3935 5)⟩,⟨⟨Z541,Z5384,Z541,Z541⟩,⟨(R u100 Z1740 100),(R Z5956 u6 6),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2912,(R Z7842 u37 37),Z2912,Z2912⟩,Z4614⟩,⟨⟨(R Z807 u96 96),(R (R Z5510 u93 93) u96 96),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u100 Z2062 100),(R Z6636 u99 99),(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R u126 Z3197 126),Z4874⟩,⟨⟨(R u84 Z1017 84),(R (R Z5613 u96 96) u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u126 Z2393 126),(R (R Z6992 u6 6) u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3645,(R Z4982 u96 96)⟩⟩,⟨⟨⟨(R u71 Z370 71),(R Z5303 u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1390,Z5799,Z1390,Z1390⟩,⟨(R u100 Z2695 100),Z7459,(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z4114⟩,⟨⟨(R u108 Z588 108),(R Z5411 u127 127),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),Z6112,(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39)⟩,(R u121 Z2949 121),Z4746⟩,⟨⟨(R (R (R Z885 u2 2) u17 17) u20 20),(R Z5539 u93 93),(R (R (R Z885 u2 2) u17 17) u20 20),(R (R (R Z885 u2 2) u17 17) u20 20)⟩,⟨(R u121 Z2123 121),Z6779,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 Z3304 126),(R Z4902 u127 127)⟩,⟨⟨Z1114,(R Z5629 u96 96),Z1114,Z1114⟩,⟨(R Z2451 u127 127),Z7098,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3738,(R Z5028 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5201,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1205 u8 8) u20 20) u23 23),(R Z5650 u96 96),(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,⟨(R u57 Z2512 57),Z7200,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3826⟩,⟨⟨Z472,(R Z5334 u93 93),Z472,Z472⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5836 u127 127),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u126 Z2816 126),(R Z7655 u21 21),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4370 u93 93) u96 96)⟩,⟨⟨(R Z701 u94 94),(R Z5440 u96 96),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1924,(R Z6324 u99 99),Z1924,Z1924⟩,(R u57 Z3019 57),(R Z4799 u93 93)⟩,⟨⟨(R (R (R (R Z938 u3 3) u17 17) u20 20) u23 23),(R Z5567 u93 93),(R (R (R (R Z938 u3 3) u17 17) u20 20) u23 23),(R (R (R (R Z938 u3 3) u17 17) u20 20) u23 23)⟩,⟨(R u108 Z2222 108),(R Z6845 u28 28),(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3434,Z4946⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R Z5232 u93 93),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u121 Z1271 121),(R (R Z5749 u117 117) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2611,Z7263,Z2611,Z2611⟩,Z3866⟩,⟨⟨Z493,Z5364,Z493,Z493⟩,⟨(R u30 Z1620 30),(R (R Z5859 u117 117) u127 127),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7771,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4546⟩,⟨⟨Z770,(R Z5493 u127 127),Z770,Z770⟩,⟨(R u71 Z2007 71),(R Z6488 u21 21),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R Z3069 u127 127),(R Z4835 u96 96)⟩,⟨⟨(R u84 Z1002 84),(R (R Z5586 u93 93) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R (R (R Z2320 u13 13) u37 37) u46 46) u61 61),(R (R Z6895 u6 6) u37 37),(R (R (R (R Z2320 u13 13) u37 37) u46 46) u61 61),(R (R (R (R Z2320 u13 13) u37 37) u46 46) u61 61)⟩,Z3555,(R Z4968 u93 93)⟩⟩,⟨⟨⟨(R u71 Z328 71),Z5277,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1355,(R Z5783 u117 117),Z1355,Z1355⟩,⟨Z2661,(R Z7417 u37 37),Z2661,Z2661⟩,Z3986⟩,⟨⟨Z546,Z5390,Z546,Z546⟩,⟨(R u100 Z1749 100),Z5996,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2926,(R u5 Z4699 5)⟩,⟨⟨(R u65 Z840 65),(R (R Z5514 u93 93) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2070,(R Z6672 u37 37),Z2070,Z2070⟩,(R u126 Z3202 126),Z4883⟩,⟨⟨(R u84 Z1021 84),(R Z5617 u96 96),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z2404,(R Z7006 u6 6),Z2404,Z2404⟩,Z3694,(R Z4988 u96 96)⟩⟩,⟨⟨⟨(R u65 Z422 65),(R Z5312 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1422 84),Z5804,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u100 (R u84 Z2702 84) 100),(R Z7532 u99 99),(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩,(R Z4262 u96 96)⟩,⟨⟨Z632,(R Z5421 u93 93),Z632,Z632⟩,⟨(R u100 Z1857 100),Z6184,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u121 Z2954 121),(R Z4750 u127 127)⟩,⟨⟨(R u84 Z894 84),(R Z5544 u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z2136,Z6785,Z2136,Z2136⟩,Z3333,(R Z4923 u93 93)⟩,⟨⟨(R Z1127 u94 94),(R (R Z5634 u96 96) u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2463,(R Z7132 u28 28),Z2463,Z2463⟩,Z3756,Z5042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z5049,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1165 71),(R (R Z5639 u96 96) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 Z2486 108),Z7143,(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3776⟩,⟨⟨(R u65 Z431 65),Z5318,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1434 84),(R Z5810 u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u100 Z2709 100),Z7597,(R u100 Z2709 100),(R u100 Z2709 100)⟩,Z4306⟩,⟨⟨(R (R Z651 u69 69) u93 93),(R Z5426 u93 93),(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z6212 u37 37),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,(R u121 Z2959 121),(R Z4780 u117 117)⟩,⟨⟨(R u84 Z902 84),(R (R Z5550 u93 93) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6807,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3351,Z4932⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5209 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1220 84),(R Z5731 u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2547 121),(R Z7217 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3835⟩,⟨⟨Z480,(R Z5341 u96 96),Z480,Z480⟩,⟨Z1554,(R Z5846 u127 127),Z1554,Z1554⟩,⟨Z2827,(R (R Z7734 u28 28) u99 99),Z2827,Z2827⟩,(R (R u5 Z4403 5) u93 93)⟩,⟨⟨(R u71 Z736 71),(R Z5469 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1959,(R Z6424 u99 99),Z1959,Z1959⟩,(R u57 Z3030 57),(R Z4819 u93 93)⟩,⟨⟨(R u84 Z945 84),(R (R Z5573 u93 93) u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6855,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,Z3489,(R Z4952 u93 93)⟩⟩,⟨⟨⟨Z290,(R Z5238 u96 96),Z290,Z290⟩,⟨(R u30 Z1305 30),Z5756,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2620,Z7292,Z2620,Z2620⟩,Z3882⟩,⟨⟨Z522,Z5376,Z522,Z522⟩,⟨(R u65 Z1703 65),(R (R Z5865 u117 117) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2897,(R Z7784 u37 37),Z2897,Z2897⟩,Z4582⟩,⟨⟨(R (R Z780 u8 8) u15 15),(R Z5499 u117 117),(R (R Z780 u8 8) u15 15),(R (R Z780 u8 8) u15 15)⟩,⟨(R u71 Z2023 71),(R (R Z6546 u28 28) u37 37),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z4861⟩,⟨⟨(R u84 Z1008 84),(R (R Z5604 u96 96) u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2346,(R Z6903 u6 6),Z2346,Z2346⟩,Z3591,(R Z4973 u93 93)⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z5285,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z1364 u28 28),Z5789,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2666,(R Z7444 u28 28),Z2666,Z2666⟩,Z4014⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z5398,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u100 Z1754 100),(R Z6036 u6 6),(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u57 Z2939 57),Z4722⟩,⟨⟨(R u65 Z851 65),(R (R Z5519 u93 93) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u57 Z2086 57),(R Z6754 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3231,(R Z4890 u117 117)⟩,⟨⟨(R (R (R Z1073 u69 69) u93 93) u117 117),(R Z5622 u96 96),(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,⟨Z2429,Z7050,Z2429,Z2429⟩,Z3712,Z5016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5055 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1172 71),(R (R Z5643 u96 96) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2493 108),(R (R Z7182 u13 13) u37 37),(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3789⟩,⟨⟨Z453,Z5322,Z453,Z453⟩,⟨(R (R (R Z1473 u13 13) u21 21) u61 61),Z5817,(R (R (R Z1473 u13 13) u21 21) u61 61),(R (R (R Z1473 u13 13) u21 21) u61 61)⟩,⟨(R (R (R Z2740 u37 37) u54 54) u61 61),(R Z7621 u37 37),(R (R (R Z2740 u37 37) u54 54) u61 61),(R (R (R Z2740 u37 37) u54 54) u61 61)⟩,(R (R u5 Z4319 5) u96 96)⟩,⟨⟨Z680,(R Z5432 u96 96),Z680,Z680⟩,⟨Z1902,(R Z6260 u13 13),Z1902,Z1902⟩,(R u121 Z2963 121),(R Z4786 u96 96)⟩,⟨⟨(R u84 Z906 84),(R (R Z5555 u93 93) u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z2187,(R Z6812 u37 37),Z2187,Z2187⟩,Z3357,Z4937⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5224 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1232 u96 96),Z5741,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7225,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3858⟩,⟨⟨Z485,(R Z5345 u96 96),Z485,Z485⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z5852 u127 127),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨Z2857,(R Z7740 u28 28),Z2857,Z2857⟩,(R Z4434 u96 96)⟩,⟨⟨(R u71 Z745 71),(R Z5477 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1966,(R (R Z6456 u21 21) u28 28),Z1966,Z1966⟩,(R u57 Z3034 57),(R Z4823 u93 93)⟩,⟨⟨(R u84 Z952 84),(R (R Z5577 u93 93) u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u108 (R u100 Z2282 100) 108),(R Z6886 u6 6),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,Z3500,Z4959⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z5243 u96 96) u117 117),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1328,Z5769,Z1328,Z1328⟩,⟨Z2632,(R (R Z7360 u13 13) u28 28),Z2632,Z2632⟩,(R u5 Z3895 5)⟩,⟨⟨Z535,(R Z5381 u127 127),Z535,Z535⟩,⟨Z1729,(R Z5869 u117 117),Z1729,Z1729⟩,⟨Z2908,(R Z7824 u99 99),Z2908,Z2908⟩,Z4602⟩,⟨⟨Z797,(R Z5504 u117 117),Z797,Z797⟩,⟨(R (R (R Z2055 u8 8) u36 36) u39 39),Z6592,(R (R (R Z2055 u8 8) u36 36) u39 39),(R (R (R Z2055 u8 8) u36 36) u39 39)⟩,Z3119,Z4865⟩,⟨⟨(R u84 Z1013 84),(R Z5610 u96 96),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u126 Z2388 126),(R Z6912 u6 6),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3635,(R (R Z4978 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u71 Z364 71),Z5298,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1373,Z5794,Z1373,Z1373⟩,⟨Z2677,(R Z7452 u28 28),Z2677,Z2677⟩,Z4062⟩,⟨⟨Z573,Z5405,Z573,Z573⟩,⟨Z1758,(R (R Z6076 u6 6) u99 99),Z1758,Z1758⟩,(R u57 Z2946 57),(R Z4737 u93 93)⟩,⟨⟨Z859,(R Z5536 u93 93),Z859,Z859⟩,⟨(R u121 Z2117 121),Z6762,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R Z3237 u61 61),Z4895⟩,⟨⟨(R u30 Z1087 30),(R Z5626 u96 96),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R Z2448 u127 127),(R Z7075 u99 99),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3722,Z5024⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z5195 u96 96),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1182,(R (R Z5647 u96 96) u117 117),Z1182,Z1182⟩,⟨Z2504,(R Z7195 u99 99),Z2504,Z2504⟩,Z3806⟩,⟨⟨(R (R Z465 u2 2) u9 9),(R (R Z5327 u93 93) u96 96),(R (R Z465 u2 2) u9 9),(R (R Z465 u2 2) u9 9)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5827 u127 127),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u126 Z2812 126),Z7631,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4350⟩,⟨⟨Z693,(R Z5437 u96 96),Z693,Z693⟩,⟨(R (R Z1921 u69 69) u117 117),(R Z6292 u13 13),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4795 u117 117)⟩,⟨⟨Z910,(R Z5563 u93 93),Z910,Z910⟩,⟨(R Z2212 u44 44),Z6817,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3422,Z4942⟩⟩,⟨⟨⟨(R (R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20) u36 36),(R Z5229 u93 93),(R (R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20) u36 36),(R (R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20) u36 36)⟩,⟨(R (R Z1256 u9 9) u17 17),(R Z5746 u127 127),(R (R Z1256 u9 9) u17 17),(R (R Z1256 u9 9) u17 17)⟩,⟨Z2607,(R Z7255 u28 28),Z2607,Z2607⟩,Z3862⟩,⟨⟨Z489,(R Z5349 u96 96),Z489,Z489⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5856 u127 127),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R Z2874 u117 117),(R Z7767 u28 28),(R Z2874 u117 117),(R Z2874 u117 117)⟩,(R (R (R u5 Z4455 5) u96 96) u117 117)⟩,⟨⟨(R u71 Z751 71),Z5488,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1973,(R (R Z6472 u21 21) u37 37),Z1973,Z1973⟩,(R u121 Z3058 121),(R Z4832 u96 96)⟩,⟨⟨(R u84 Z999 84),(R (R Z5581 u93 93) u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u108 (R u100 Z2288 100) 108),(R (R Z6891 u6 6) u28 28),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,Z3545,Z4963⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5268,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1339 u94 94),(R Z5779 u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2652,Z7409,Z2652,Z2652⟩,(R u5 Z3939 5)⟩,⟨⟨Z543,Z5385,Z543,Z543⟩,⟨(R u100 Z1741 100),Z5958,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2913,Z7846,Z2913,Z2913⟩,(R Z4618 u127 127)⟩,⟨⟨(R Z808 u96 96),(R (R Z5511 u93 93) u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u100 Z2067 100),(R Z6648 u99 99),(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u126 Z3198 126),(R Z4875 u127 127)⟩,⟨⟨(R u84 Z1018 84),(R Z5614 u96 96),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u126 Z2394 126),(R (R (R Z6995 u6 6) u28 28) u37 37),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3649,(R Z4985 u96 96)⟩⟩,⟨⟨⟨(R u65 Z415 65),Z5304,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1391,Z5800,Z1391,Z1391⟩,⟨(R u84 Z2696 84),(R Z7491 u28 28),(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z4246⟩,⟨⟨Z593,(R Z5416 u127 127),Z593,Z593⟩,⟨(R (R (R Z1790 u3 3) u36 36) u39 39),(R Z6144 u99 99),(R (R (R Z1790 u3 3) u36 36) u39 39),(R (R (R Z1790 u3 3) u36 36) u39 39)⟩,(R u121 Z2950 121),(R Z4747 u117 117)⟩,⟨⟨(R (R Z886 u17 17) u20 20),(R Z5540 u93 93),(R (R Z886 u17 17) u20 20),(R (R Z886 u17 17) u20 20)⟩,⟨(R u121 Z2125 121),Z6780,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R Z3315 u96 96) u127 127),(R Z4903 u127 127)⟩,⟨⟨(R Z1123 u94 94),(R Z5630 u96 96),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2452 u127 127),(R Z7100 u99 99),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3739,Z5036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z5203,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R Z5651 u96 96) u127 127),(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R (R Z1207 u8 8) u20 20) u23 23)⟩,⟨(R u57 Z2518 57),Z7201,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3827⟩,⟨⟨Z473,(R Z5335 u93 93),Z473,Z473⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5837 u127 127),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u126 Z2818 126),(R Z7659 u21 21),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R (R u5 Z4371 5) u93 93) u96 96)⟩,⟨⟨(R Z702 u94 94),(R Z5441 u96 96),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R (R (R Z1948 u6 6) u37 37) u46 46) u54 54),(R Z6328 u37 37),(R (R (R (R Z1948 u6 6) u37 37) u46 46) u54 54),(R (R (R (R Z1948 u6 6) u37 37) u46 46) u54 54)⟩,(R u57 Z3020 57),(R Z4800 u96 96)⟩,⟨⟨(R (R (R (R Z940 u3 3) u17 17) u20 20) u23 23),(R (R Z5568 u93 93) u117 117),(R (R (R (R Z940 u3 3) u17 17) u20 20) u23 23),(R (R (R (R Z940 u3 3) u17 17) u20 20) u23 23)⟩,⟨(R u108 Z2225 108),(R Z6847 u28 28),(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3437,Z4947⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z5233 u93 93),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u121 Z1276 121),Z5750,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2612,(R Z7273 u99 99),Z2612,Z2612⟩,Z3868⟩,⟨⟨Z503,Z5366,Z503,Z503⟩,⟨(R (R Z1631 u28 28) u64 64),Z5860,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2878,Z7775,Z2878,Z2878⟩,Z4554⟩,⟨⟨Z771,Z5494,Z771,Z771⟩,⟨(R u71 Z2012 71),(R Z6492 u21 21),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3071,(R Z4836 u96 96)⟩,⟨⟨(R u84 Z1003 84),(R Z5599 u96 96),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z2336,(R Z6896 u6 6),Z2336,Z2336⟩,Z3564,(R Z4969 u93 93)⟩⟩,⟨⟨⟨(R u71 Z329 71),Z5278,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1358,(R (R Z5785 u117 117) u127 127),Z1358,Z1358⟩,⟨(R Z2662 u99 99),Z7418,(R Z2662 u99 99),(R Z2662 u99 99)⟩,Z3990⟩,⟨⟨Z547,Z5392,Z547,Z547⟩,⟨(R u100 Z1750 100),(R Z6004 u99 99),(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2927,Z4702⟩,⟨⟨(R u65 Z843 65),(R (R Z5515 u93 93) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z2073 100),(R Z6713 u6 6),(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R u126 Z3204 126),(R Z4885 u117 117)⟩,⟨⟨(R u84 Z1022 84),(R Z5618 u96 96),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z2407,(R Z7007 u6 6),Z2407,Z2407⟩,Z3696,(R Z4989 u96 96)⟩⟩,⟨⟨⟨(R u65 Z424 65),(R Z5313 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1423,(R Z5806 u127 127),Z1423,Z1423⟩,⟨(R u100 Z2704 100),Z7538,(R u100 Z2704 100),(R u100 Z2704 100)⟩,(R (R u5 Z4263 5) u96 96)⟩,⟨⟨Z638,(R Z5422 u93 93),Z638,Z638⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z6188 u21 21),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,(R u121 Z2955 121),(R Z4771 u96 96)⟩,⟨⟨Z895,(R Z5545 u93 93),Z895,Z895⟩,⟨Z2145,(R Z6786 u99 99),Z2145,Z2145⟩,Z3335,(R Z4924 u96 96)⟩,⟨⟨(R Z1128 u94 94),(R Z5635 u96 96),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z7134 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3759,Z5044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z5051 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1167 71),(R Z5640 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 Z2487 108),Z7166,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3778⟩,⟨⟨Z436,Z5319,Z436,Z436⟩,⟨(R u84 Z1435 84),(R Z5812 u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u84 Z2710 84),Z7603,(R u84 Z2710 84),(R u84 Z2710 84)⟩,(R Z4310 u127 127)⟩,⟨⟨Z652,(R (R Z5427 u93 93) u117 117),Z652,Z652⟩,⟨(R u100 (R Z1867 u99 99) 100),(R Z6244 u13 13),(R u100 (R Z1867 u99 99) 100),(R u100 (R Z1867 u99 99) 100)⟩,(R u121 Z2960 121),Z4782⟩,⟨⟨(R u84 Z903 84),(R Z5551 u93 93),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z6808 u28 28),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3352,(R Z4933 u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5218 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1221 84),Z5736,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 Z2548 121),(R Z7220 u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3837⟩,⟨⟨Z482,(R Z5342 u96 96),Z482,Z482⟩,⟨Z1557,(R (R Z5849 u117 117) u127 127),Z1557,Z1557⟩,⟨Z2830,(R Z7736 u28 28),Z2830,Z2830⟩,(R Z4414 u93 93)⟩,⟨⟨(R u71 Z739 71),Z5471,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1960,(R Z6428 u37 37),Z1960,Z1960⟩,(R u57 Z3031 57),(R Z4820 u93 93)⟩,⟨⟨(R u84 Z947 84),(R Z5574 u93 93),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z6867 u99 99),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,Z3495,(R Z4953 u96 96)⟩⟩,⟨⟨⟨Z292,(R Z5240 u96 96),Z292,Z292⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5757 u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2623,(R (R Z7325 u13 13) u99 99),Z2623,Z2623⟩,Z3883⟩,⟨⟨Z525,Z5377,Z525,Z525⟩,⟨(R u65 Z1704 65),Z5866,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7796,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R Z4586 u127 127)⟩,⟨⟨Z785,Z5501,Z785,Z785⟩,⟨Z2030,(R (R Z6548 u28 28) u37 37),Z2030,Z2030⟩,(R u108 Z3103 108),Z4862⟩,⟨⟨(R u84 Z1010 84),(R Z5605 u96 96),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u126 Z2380 126),(R Z6904 u6 6),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3613,(R (R Z4975 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u71 Z361 71),Z5287,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1365 u28 28),Z5790,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2667,(R (R Z7446 u28 28) u99 99),Z2667,Z2667⟩,Z4022⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z5400,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1755,(R (R Z6040 u6 6) u13 13),Z1755,Z1755⟩,(R u57 Z2940 57),(R Z4730 u127 127)⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5520 u93 93) u96 96) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u57 Z2089 57),Z6755,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R Z3232 u61 61) u64 64),Z4892⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z5623 u96 96),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z2431,Z7069,Z2431,Z2431⟩,Z3713,(R Z5017 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5056 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1174 71),(R Z5644 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2497 108),(R Z7183 u13 13),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3800⟩,⟨⟨Z456,(R Z5323 u117 117),Z456,Z456⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5818,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R (R (R Z2741 u21 21) u54 54) u61 61),(R Z7622 u37 37),(R (R (R Z2741 u21 21) u54 54) u61 61),(R (R (R Z2741 u21 21) u54 54) u61 61)⟩,Z4330⟩,⟨⟨Z683,(R Z5433 u96 96),Z683,Z683⟩,⟨Z1908,(R (R Z6268 u13 13) u99 99),Z1908,Z1908⟩,(R u121 Z2964 121),Z4789⟩,⟨⟨Z907,(R Z5556 u93 93),Z907,Z907⟩,⟨Z2189,Z6813,Z2189,Z2189⟩,Z3359,(R Z4938 u93 93)⟩⟩,⟨⟨⟨Z141,(R Z5225 u93 93),Z141,Z141⟩,⟨Z1235,(R Z5743 u117 117),Z1235,Z1235⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7248 u28 28),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3859⟩,⟨⟨Z486,(R Z5346 u96 96),Z486,Z486⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),(R Z5853 u117 117),(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨Z2858,(R (R Z7753 u28 28) u99 99),Z2858,Z2858⟩,(R (R u5 Z4435 5) u96 96)⟩,⟨⟨(R u71 Z746 71),Z5479,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1969,(R Z6460 u21 21),Z1969,Z1969⟩,(R u121 Z3046 121),(R Z4824 u93 93)⟩,⟨⟨Z969,(R Z5578 u93 93),Z969,Z969⟩,⟨(R u108 (R u100 Z2283 100) 108),(R Z6888 u6 6),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,Z3501,Z4960⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z5244 u96 96),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1336 u94 94),Z5772,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2634,Z7402,Z2634,Z2634⟩,(R u5 Z3915 5)⟩,⟨⟨Z538,Z5382,Z538,Z538⟩,⟨(R (R (R Z1735 u2 2) u33 33) u36 36),(R (R Z5871 u117 117) u127 127),(R (R (R Z1735 u2 2) u33 33) u36 36),(R (R (R Z1735 u2 2) u33 33) u36 36)⟩,⟨Z2910,(R Z7830 u99 99),Z2910,Z2910⟩,(R u5 Z4603 5)⟩,⟨⟨Z799,(R (R Z5505 u117 117) u127 127),Z799,Z799⟩,⟨(R u100 Z2057 100),Z6600,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u126 (R u121 Z3156 121) 126),Z4868⟩,⟨⟨(R u84 Z1014 84),(R Z5611 u96 96),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u126 Z2390 126),(R Z6915 u6 6),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3642,(R Z4980 u96 96)⟩⟩,⟨⟨⟨(R u71 Z368 71),Z5301,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1388,Z5796,Z1388,Z1388⟩,⟨(R (R Z2692 u20 20) u36 36),Z7453,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,(R Z4066 u93 93)⟩,⟨⟨(R u108 Z576 108),(R Z5407 u127 127),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1763,(R (R Z6080 u6 6) u37 37),Z1763,Z1763⟩,(R u57 Z2947 57),(R Z4738 u96 96)⟩,⟨⟨Z864,(R Z5537 u93 93),Z864,Z864⟩,⟨(R u121 Z2119 121),Z6763,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3301 126),(R Z4899 u117 117)⟩,⟨⟨Z1105,(R Z5627 u96 96),Z1105,Z1105⟩,⟨Z2449,Z7079,Z2449,Z2449⟩,Z3733,(R Z5025 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5198,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1197,(R (R Z5648 u96 96) u117 117),Z1197,Z1197⟩,⟨Z2507,Z7197,Z2507,Z2507⟩,Z3823⟩,⟨⟨Z467,(R Z5331 u93 93),Z467,Z467⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5829,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u126 Z2813 126),(R (R Z7643 u21 21) u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4362⟩,⟨⟨Z696,(R Z5438 u96 96),Z696,Z696⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6304 u21 21),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R u126 (R u121 Z2998 121) 126),Z4796⟩,⟨⟨Z915,(R (R Z5565 u93 93) u127 127),Z915,Z915⟩,⟨(R Z2213 u44 44),(R Z6839 u28 28),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3427,Z4943⟩⟩,⟨⟨⟨(R (R (R (R Z165 u2 2) u3 3) u20 20) u36 36),(R Z5230 u93 93),(R (R (R (R Z165 u2 2) u3 3) u20 20) u36 36),(R (R (R (R Z165 u2 2) u3 3) u20 20) u36 36)⟩,⟨(R u121 Z1265 121),(R Z5747 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2608,(R Z7256 u28 28),Z2608,Z2608⟩,Z3863⟩,⟨⟨Z490,(R (R Z5351 u96 96) u127 127),Z490,Z490⟩,⟨(R u30 Z1608 30),(R Z5857 u117 117),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z7768 u28 28),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,(R (R Z4466 u96 96) u127 127)⟩,⟨⟨Z754,(R Z5490 u117 117),Z754,Z754⟩,⟨Z1974,(R Z6476 u21 21),Z1974,Z1974⟩,(R u121 Z3059 121),(R Z4833 u96 96)⟩,⟨⟨(R u84 Z1000 84),(R (R Z5582 u93 93) u117 117),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u108 Z2291 108),(R Z6892 u6 6),(R u108 Z2291 108),(R u108 Z2291 108)⟩,Z3547,(R Z4965 u127 127)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z5273 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1340 u94 94),Z5780,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2657,(R Z7413 u28 28),Z2657,Z2657⟩,(R u5 Z3947 5)⟩,⟨⟨Z544,Z5387,Z544,Z544⟩,⟨Z1744,Z5964,Z1744,Z1744⟩,⟨Z2914,Z7852,Z2914,Z2914⟩,Z4686⟩,⟨⟨(R Z809 u96 96),(R (R Z5512 u93 93) u96 96),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u100 Z2068 100),(R Z6664 u37 37),(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R u126 Z3200 126),Z4876⟩,⟨⟨(R u84 Z1019 84),(R Z5615 u96 96),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2401,(R (R Z6999 u6 6) u28 28),Z2401,Z2401⟩,Z3672,(R Z4986 u96 96)⟩⟩,⟨⟨⟨(R u65 Z418 65),(R Z5306 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1392,(R Z5801 u127 127),Z1392,Z1392⟩,⟨(R u84 Z2699 84),Z7492,(R u84 Z2699 84),(R u84 Z2699 84)⟩,(R Z4258 u93 93)⟩,⟨⟨Z626,(R (R Z5418 u93 93) u96 96),Z626,Z626⟩,⟨(R (R (R Z1791 u3 3) u33 33) u39 39),(R Z6148 u37 37),(R (R (R Z1791 u3 3) u33 33) u39 39),(R (R (R Z1791 u3 3) u33 33) u39 39)⟩,(R u121 Z2951 121),Z4748⟩,⟨⟨(R u84 Z891 84),(R (R Z5541 u93 93) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u121 Z2126 121),(R Z6783 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3318,Z4921⟩,⟨⟨(R Z1124 u94 94),(R Z5632 u96 96),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2453 u127 127),Z7104,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3750,(R Z5038 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5205,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1209 84),(R (R Z5652 u96 96) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2535 121),Z7202,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3829⟩,⟨⟨Z476,(R (R Z5336 u93 93) u117 117),Z476,Z476⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5841,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R Z2821 u117 117),(R Z7688 u28 28),(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R Z4382 u93 93)⟩,⟨⟨(R Z703 u94 94),(R (R Z5442 u96 96) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1953,(R Z6356 u21 21),Z1953,Z1953⟩,(R u57 Z3021 57),(R Z4812 u127 127)⟩,⟨⟨(R (R (R Z941 u3 3) u17 17) u20 20),(R Z5569 u93 93),(R (R (R Z941 u3 3) u17 17) u20 20),(R (R (R Z941 u3 3) u17 17) u20 20)⟩,⟨(R Z2241 u99 99),Z6851,(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3439,(R Z4948 u117 117)⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R (R Z5234 u93 93) u127 127),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u121 Z1277 121),(R Z5752 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2613,(R Z7280 u37 37),Z2613,Z2613⟩,Z3875⟩,⟨⟨(R (R (R Z515 u3 3) u9 9) u15 15),Z5368,(R (R (R Z515 u3 3) u9 9) u15 15),(R (R (R Z515 u3 3) u9 9) u15 15)⟩,⟨(R u65 Z1692 65),(R Z5861 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2884,(R Z7777 u99 99),Z2884,Z2884⟩,Z4562⟩,⟨⟨Z774,(R Z5495 u117 117),Z774,Z774⟩,⟨(R u71 Z2013 71),Z6500,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R Z4837 u96 96) u127 127)⟩,⟨⟨(R u84 Z1004 84),(R Z5601 u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2342,(R Z6898 u6 6),Z2342,Z2342⟩,Z3572,(R Z4970 u93 93)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5280,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1361,Z5786,Z1361,Z1361⟩,⟨(R Z2663 u99 99),Z7420,(R Z2663 u99 99),(R Z2663 u99 99)⟩,(R Z3994 u93 93)⟩,⟨⟨Z548,Z5394,Z548,Z548⟩,⟨(R u100 Z1751 100),(R Z6008 u37 37),(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2928,(R Z4706 u127 127)⟩,⟨⟨(R u65 Z845 65),(R (R Z5516 u93 93) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z2075 100),(R Z6738 u28 28),(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R u126 Z3205 126),Z4887⟩,⟨⟨Z1050,(R Z5619 u96 96),Z1050,Z1050⟩,⟨Z2413,Z7040,Z2413,Z2413⟩,Z3707,(R (R Z4990 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z427 65),(R Z5314 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1424,(R Z5807 u117 117),Z1424,Z1424⟩,⟨(R u84 Z2705 84),(R Z7588 u28 28),(R u84 Z2705 84),(R u84 Z2705 84)⟩,Z4274⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R Z5423 u93 93),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z6192,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,(R u121 Z2956 121),Z4774⟩,⟨⟨Z897,(R Z5546 u93 93),Z897,Z897⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6790,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3337,Z4927⟩,⟨⟨(R u71 Z1158 71),(R Z5636 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7135 u28 28),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3760,Z5045⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20672 ok20672)
