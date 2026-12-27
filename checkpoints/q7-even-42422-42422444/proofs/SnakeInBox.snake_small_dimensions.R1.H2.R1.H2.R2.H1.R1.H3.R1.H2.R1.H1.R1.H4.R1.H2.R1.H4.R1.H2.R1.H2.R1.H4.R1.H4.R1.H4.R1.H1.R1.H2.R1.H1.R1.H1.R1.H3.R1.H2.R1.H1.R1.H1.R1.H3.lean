import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s23533 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7527082324569524437036) (lf 90117) (lf 90117)) (node (lf 12148056227) (lf 738665108095631368) (lf 12148056227) (lf 12148056227)) (node (lf 16040714439) (lf 8191327237512327004198) (lf 16040714439) (lf 16040714439)) (lf 3260685)) (node (node (lf 1269899) (lf 9150548929844295155764) (lf 1269899) (lf 1269899)) (node (lf 1450033) (lf 7010456379322219577356) (lf 1450033) (lf 1450033)) (lf 9076798002144061472918) (lf 3490135)) (node (node (lf 1220629) (lf 123158187999296) (lf 1220629) (lf 1220629)) (node (lf 991297) (lf 7231916391796985692180) (lf 991297) (lf 991297)) (lf 123710025179345) (lf 1116992772475125814)) (node (node (lf 119307280490633) (lf 9150593979034708475980) (lf 119307280490633) (lf 119307280490633)) (node (lf 1459208065340948484) (lf 855768595756744730) (lf 1459208065340948484) (lf 1459208065340948484)) (lf 132507192074417) (lf 112160387203096))) (node (node (node (lf 1204359) (lf 9150548925446248644652) (lf 1204359) (lf 1204359)) (node (lf 7046750245) (lf 7674593206973476683784) (lf 7046750245) (lf 7046750245)) (node (lf 1080987069898670224) (lf 8191210149419573297200) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3162395)) (node (node (lf 7527046286980976582794) (lf 837769592289312822) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12282405043) (lf 6493992581253686394892) (lf 12282405043) (lf 12282405043)) (lf 136904298930391) (lf 3375473)) (node (node (lf 99516339626117) (lf 963875879414054976) (lf 99516339626117) (lf 99516339626117)) (node (lf 4094124077) (lf 8781587009179482718228) (lf 4094124077) (lf 4094124077)) (lf 135805324288199) (lf 16107044871)) (node (node (lf 837756402579759242) (lf 8486511197877514797142) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 127008023044291) (lf 999890383049900064) (lf 127008023044291) (lf 127008023044291)) (lf 958517) (lf 8486466127796380549144))) (node (node (node (lf 4630618117) (lf 837768495193604148) (lf 4630618117) (lf 4630618117)) (node (lf 860169) (lf 8191327221019652587528) (lf 860169) (lf 860169)) (node (lf 119311307530437) (lf 8560262124484747264048) (lf 119311307530437) (lf 119311307530437)) (lf 3309873)) (node (node (lf 927828394321723526) (lf 126456051843126) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 99517749035156) (lf 8781532961585907662860) (lf 99517749035156) (lf 99517749035156)) (lf 1843413) (lf 3416479)) (node (node (lf 84023517546408279781031942) (lf 123158993305676) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115691405495) (lf 8781415873493153955862) (lf 106115691405495) (lf 106115691405495)) (lf 16175145191) (lf 6641602569237720039448)) (node (node (lf 6375612447) (lf 972854493178429452) (lf 6375612447) (lf 6375612447)) (node (lf 44535388921925) (lf 891820483057057824) (lf 44535388921925) (lf 44535388921925)) (lf 16577650871) (lf 7084360458003596869660))) (node (node (node (lf 1122439) (lf 126455917625396) (lf 1122439) (lf 1122439)) (node (lf 95119232770189) (lf 7969660049559096819724) (lf 95119232770189) (lf 95119232770189)) (node (lf 122610110882003) (lf 8191327254005001420868) (lf 122610110882003) (lf 122610110882003)) (lf 3342663)) (node (node (lf 14027202705) (lf 112162668904506) (lf 14027202705) (lf 14027202705)) (node (lf 1107989974220161174) (lf 6051225691885624573972) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 123160269340878) (lf 1008889888475185176)) (node (node (lf 18143619768329) (lf 16643981402) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953567408) (lf 8781532967083465801750) (lf 12953567408) (lf 12953567408)) (lf 69826572574767) (lf 7084369463003828371480)) (node (node (lf 87045020344130017658339344) (lf 666607513789169672) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 6376005711) (lf 7674593222366639472676) (lf 6376005711) (lf 6376005711)) (lf 14093884496544902529086) (lf 123155772080156)))) (node (node (node (node (lf 155659) (lf 7084387488397454164012) (lf 155659) (lf 155659)) (node (lf 810742502000967812) (lf 972852292208558088) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 62128917192721) (lf 7010555475006696325162) (lf 62128917192721) (lf 62128917192721)) (lf 3211535)) (node (node (lf 42334217805837) (lf 1116991671688183860) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583834161) (lf 8781343810401557757964) (lf 7583834161) (lf 7583834161)) (lf 66526426882133) (lf 3277151)) (node (node (lf 46732801187861) (lf 12885934144) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638576050203) (lf 8191147083631627206676) (lf 34638576050203) (lf 34638576050203)) (lf 1900740) (lf 1008911876090232843)) (node (node (lf 972861642219094152) (lf 8486466160781729382484) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 13758931077) (lf 6494019610548032061466) (lf 13758931077) (lf 13758931077)) (lf 132507124957360) (lf 123155503644696))) (node (node (node (lf 1335435) (lf 7084369478396991160372) (lf 1335435) (lf 1335435)) (node (lf 319497) (lf 7010555456314998652936) (lf 319497) (lf 319497)) (node (lf 6107603027) (lf 7969876242132420296752) (lf 6107603027) (lf 6107603027)) (lf 3178785)) (node (node (lf 385055) (lf 7822284278442500816950) (lf 385055) (lf 385055)) (node (lf 12550856883) (lf 8560036924712169029644) (lf 12550856883) (lf 12550856883)) (lf 123709622493337) (lf 3482023)) (node (node (lf 7822122132367603810436) (lf 9150548936441364922432) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362575901) (lf 6125012669280108625942) (lf 4362575901) (lf 4362575901)) (lf 131407143297191) (lf 1106046)) (node (node (lf 18143888236565) (lf 1117010363788755030) (lf 18143888236565) (lf 18143888236565)) (node (lf 1035945575865442438) (lf 882802288551657504) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 8121147479) (lf 83571340165144))) (node (node (node (lf 11074084997) (lf 7896071253637961613364) (lf 11074084997) (lf 11074084997)) (node (lf 102815948431523) (lf 5534689831825006821388) (lf 102815948431523) (lf 102815948431523)) (node (lf 14564368581) (lf 7305793463174249873470) (lf 14564368581) (lf 14564368581)) (lf 3162431)) (node (node (lf 3288473613) (lf 8265105215404137693238) (lf 3288473613) (lf 3288473613)) (node (lf 4228309015) (lf 7674755338759085572108) (lf 4228309015) (lf 4228309015)) (lf 1745053) (lf 3359103)) (node (node (lf 118208171548823) (lf 117661971955796) (lf 118208171548823) (lf 118208171548823)) (node (lf 864796144299327646) (lf 7674638250666331865110) (lf 864796144299327646) (lf 864796144299327646)) (lf 136355549880550) (lf 6862999526919656341528)) (node (node (lf 4228112407) (lf 5460866824533992112136) (lf 4228112407) (lf 4228112407)) (node (lf 44535388872717) (lf 1071964470836232224) (lf 44535388872717) (lf 44535388872717)) (lf 13872496543863466164312) (lf 9150395794262824747036))) (node (node (node (lf 1122313) (lf 8855355988668131672116) (lf 1122313) (lf 1122313)) (node (lf 95119165653132) (lf 675616912067182604) (lf 95119165653132) (lf 95119165653132)) (node (lf 119311441649815) (lf 8781587036667273412678) (lf 119311441649815) (lf 119311441649815)) (lf 3490125)) (node (node (lf 1812111379) (lf 136351925076026) (lf 1812111379) (lf 1812111379)) (node (lf 4362526773) (lf 738671705165398036) (lf 4362526773) (lf 4362526773)) (lf 1008928926440472734) (lf 83571944439832)) (node (node (lf 48929945346057) (lf 15033417824) (lf 48929945346057) (lf 48929945346057)) (node (lf 1581232) (lf 8781541974282720559126) (lf 1581232) (lf 1581232)) (lf 16175194343) (lf 7822257240352062128152)) (node (node (lf 1335331) (lf 7969660047360073564168) (lf 1335331) (lf 1335331)) (node (lf 7449731147) (lf 8191210142822503530532) (lf 7449731147) (lf 7449731147)) (lf 3318163) (lf 9150539909450900865052)))) (node (node (node (node (lf 548883) (lf 8265006130714777223212) (lf 548883) (lf 548883)) (node (lf 127005875298467) (lf 7674584199774221926408) (lf 127005875298467) (lf 127005875298467)) (node (lf 123709085573325) (lf 7674737340853250474026) (lf 123709085573325) (lf 123709085573325)) (lf 3326223)) (node (node (lf 81000834017453136398098442) (lf 9150593965840568942644) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 132503030833297) (lf 855760899175350284) (lf 132503030833297) (lf 132503030833297)) (lf 66526426882073) (lf 3408225)) (node (node (lf 117108257235091) (lf 9150503900445091135552) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015911276699) (lf 8191237155624174780436) (lf 105015911276699) (lf 105015911276699)) (lf 15570862244) (lf 14228185172)) (node (node (lf 50031738724379) (lf 8486511196778003169364) (lf 50031738724379) (lf 50031738724379)) (node (lf 56630687883331) (lf 7674737332057157451802) (lf 56630687883331) (lf 56630687883331)) (lf 1007699) (lf 10201579544))) (node (node (node (lf 1597603) (lf 8486322028001467220020) (lf 1597603) (lf 1597603)) (node (lf 3288637449) (lf 8560145008904202862600) (lf 3288637449) (lf 3288637449)) (node (lf 14295916691) (lf 8781541988576371720240) (lf 14295916691) (lf 14295916691)) (lf 3227943)) (node (node (lf 1187975) (lf 8855301946572114755638) (lf 1187975) (lf 1187975)) (node (lf 12550824083) (lf 7231916387398939181068) (lf 12550824083) (lf 12550824083)) (lf 1008925627905638552) (lf 3408249)) (node (node (lf 7822230220957885309060) (lf 9150593972437638709312) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1564735) (lf 882787994900365334) (lf 1564735) (lf 1564735)) (lf 1071984270166769830) (lf 1117024657037197323)) (node (node (lf 10537361557) (lf 1117024657037197402) (lf 10537361557) (lf 10537361557)) (node (lf 12175202411205714526218) (lf 1044931877552914464) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 7986798679) (lf 1116976278928293912))) (node (node (node (lf 13221601413) (lf 8855301945472603127860) (lf 13221601413) (lf 13221601413)) (node (lf 837764100167843978) (lf 6124985642184786214924) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 972894631594852500) (lf 7969930293024530235454) (lf 972894631594852500) (lf 972894631594852500)) (lf 3547567)) (node (node (lf 3288604689) (lf 9150620988537844842550) (lf 3288604689) (lf 3288604689)) (node (lf 105015642841239) (lf 8191327223218675843084) (lf 105015642841239) (lf 105015642841239)) (lf 53332690034775) (lf 3473791)) (node (node (lf 6715326495144419672198) (lf 136353669906516) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015844192414) (lf 7674701301061115166742) (lf 105015844192414) (lf 105015844192414)) (lf 15973564586) (lf 7822230218754297856024)) (node (node (lf 14966579355) (lf 6124949611188743929864) (lf 14966579355) (lf 14966579355)) (node (lf 112713566560397) (lf 1071965570347876384) (lf 112713566560397) (lf 112713566560397)) (lf 136905708339416) (lf 819740902544556060))) (node (node (node (lf 79174032212100) (lf 954862083089530932) (lf 79174032212100) (lf 79174032212100)) (node (lf 4228259887) (lf 7453160222693544607756) (lf 4228259887) (lf 4228259887)) (node (lf 135804653068487) (lf 8191291228506517274698) (lf 135804653068487) (lf 135804653068487)) (lf 3342673)) (node (node (lf 12013707411) (lf 102263037837370) (lf 12013707411) (lf 12013707411)) (node (lf 991287) (lf 891794094777696276) (lf 991287) (lf 991287)) (lf 53332690018337) (lf 12080701492)) (node (node (lf 5972893717) (lf 136355548954736) (lf 5972893717) (lf 5972893717)) (node (lf 13356277955) (lf 8191291199919214952470) (lf 13356277955) (lf 13356277955)) (lf 131957436235982) (lf 7822284261949826400280)) (node (node (lf 12013838499) (lf 6124994647185017716744) (lf 12013838499) (lf 12013838499)) (node (lf 14027448523) (lf 7010555472807673069606) (lf 14027448523) (lf 14027448523)) (lf 3178761) (lf 9150548916650155622428)))) (node (node (node (node (lf 1138821) (lf 8486457131592242069548) (lf 1138821) (lf 1138821)) (node (lf 126456052375686) (lf 7010510420318724866056) (lf 126456052375686) (lf 126456052375686)) (node (lf 132506252353681) (lf 8781623050071129653290) (lf 132506252353681) (lf 132506252353681)) (lf 3227927)) (node (node (lf 112711552966797) (lf 9150666023434607001652) (lf 112711552966797) (lf 112711552966797)) (node (lf 131953275011216) (lf 972854491231813644) (lf 131953275011216) (lf 131953275011216)) (lf 66526963769369) (lf 3424615)) (node (node (lf 99516339658901) (lf 8486457142587358347328) (lf 99516339658901) (lf 99516339658901)) (node (lf 104466155389082) (lf 8781541973183208931348) (lf 104466155389082) (lf 104466155389082)) (lf 108203214782563847118569510) (lf 15033171979)) (node (node (lf 85232590957989897410068490) (lf 9150621005030519259220) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12027736550504854511622) (lf 8191327230915257237530) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 1728691) (lf 9150539907251877609496))) (node (node (node (lf 2483101701) (lf 7822257255745224917044) (lf 2483101701) (lf 2483101701)) (node (lf 7046733833) (lf 8191246156226359771144) (lf 7046733833) (lf 7046733833)) (node (lf 12544308436063486623812) (lf 8191291214212866113584) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3309867)) (node (node (lf 1695883) (lf 116560447045686) (lf 1695883) (lf 1695883)) (node (lf 93091568025196665124454420) (lf 8560081960708442816524) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 1117015867454554264) (lf 3187075)) (node (node (lf 84022336846697872777953286) (lf 1116998269160849472) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 69823216705591) (lf 1071939182068498454) (lf 69823216705591) (lf 69823216705591)) (lf 66528037642343) (lf 7084252369413516525592)) (node (node (lf 1302559) (lf 1117015861346893920) (lf 1302559) (lf 1302559)) (node (lf 13758980291) (lf 936853181466918944) (lf 13758980291) (lf 13758980291)) (lf 16712130775) (lf 94568469331996))) (node (node (node (lf 73735) (lf 116560312827956) (lf 73735) (lf 73735)) (node (lf 90673421238057828838834188) (lf 7231790286609372577804) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 48934106488855) (lf 8781623061066245931070) (lf 48934106488855) (lf 48934106488855)) (lf 3211591)) (node (node (lf 11879456909) (lf 864793389076840506) (lf 11879456909) (lf 11879456909)) (node (lf 135802505322647) (lf 6493929535256949604372) (lf 135802505322647) (lf 135802505322647)) (lf 105784551419033653416149022) (lf 864774700399067160)) (node (node (lf 7896026205551422750854) (lf 136353804124246) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362592289) (lf 7305793441184017317910) (lf 4362592289) (lf 4362592289)) (lf 7584194605) (lf 8486313005409049673752)) (node (node (lf 999903581552459926) (lf 7674476113383164837896) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 936861435992506508) (lf 999917870841004064) (lf 936861435992506508) (lf 936861435992506508)) (lf 1007675) (lf 105563585773596))) (node (node (node (lf 221195) (lf 954862085505450036) (lf 221195) (lf 221195)) (node (lf 7449468971) (lf 8781325796003048243212) (lf 7449468971) (lf 7449468971)) (node (lf 9076798002144061571270) (lf 8781623070961850581072) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3490133)) (node (node (lf 14161207443) (lf 112163071557696) (lf 14161207443) (lf 14161207443)) (node (lf 434201) (lf 6494001592850987663380) (lf 434201) (lf 434201)) (lf 1585320401457315872) (lf 12214919222)) (node (node (lf 5972893705) (lf 8855392030659290234956) (lf 5972893705) (lf 5972893705)) (node (lf 14161600707) (lf 8781623039076013375510) (lf 14161600707) (lf 14161600707)) (lf 13577312605488510992464) (lf 8486367048604578218008)) (node (node (lf 801734203301724323) (lf 8191029983444245594120) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 13893198023) (lf 8191210143922015158310) (lf 13893198023) (lf 13893198023)) (lf 3326217) (lf 1116978477951549468))))) (node (node (node (node (node (lf 155653) (lf 8855247897879028072492) (lf 155653) (lf 155653)) (node (lf 12148121765) (lf 747672307484590088) (lf 12148121765) (lf 12148121765)) (node (lf 16040845519) (lf 8781623047872106397734) (lf 16040845519) (lf 16040845519)) (lf 3293453)) (node (node (lf 1400971) (lf 963869284760207412) (lf 1400971) (lf 1400971)) (node (lf 4362477613) (lf 7305604284502109274124) (lf 4362477613) (lf 4362477613)) (lf 9076798001593970114710) (lf 3359067)) (node (node (lf 29139004497941) (lf 126456722931776) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120705049) (lf 7305703368091958116372) (lf 8120705049) (lf 8120705049)) (lf 15101272273) (lf 12483387450)) (node (node (lf 84122707067016) (lf 1117004866230616140) (lf 84122707067016) (lf 84122707067016)) (node (lf 13758931139) (lf 891797393312579610) (lf 13758931139) (lf 13758931139)) (lf 132507191877809) (lf 116558433779736))) (node (node (node (lf 1335431) (lf 9150593961442522431532) (lf 1335431) (lf 1335431)) (node (lf 401447) (lf 7969741112153366380552) (lf 401447) (lf 401447)) (node (lf 1080987069898653840) (lf 8560145030894435418160) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3195163)) (node (node (lf 7527046286980775231620) (lf 8264979114614571089974) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12550840499) (lf 6494001588452941152268) (lf 12550840499) (lf 12550840499)) (lf 123709622509721) (lf 3408241)) (node (node (lf 117110136348821) (lf 8265105220901695832128) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094124061) (lf 8191327227616722354196) (lf 4094124061) (lf 4094124061)) (lf 135805324288167) (lf 16107233392)) (node (node (lf 837755303000948874) (lf 9150593984532266614870) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 127008023109831) (lf 1044926379994693664) (lf 127008023109831) (lf 127008023109831)) (lf 2023543) (lf 9150548914451132366872))) (node (node (node (lf 4630683653) (lf 105565196386356) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 8560262102494514708488) (lf 1400875) (lf 1400875)) (node (lf 119311307530389) (lf 8781623053369664536624) (lf 119311307530389) (lf 119311307530389)) (lf 3375413)) (node (node (lf 1187857) (lf 131953610063926) (lf 1187857) (lf 1187857)) (node (lf 12148048020) (lf 7674737324360576057356) (lf 12148048020) (lf 12148048020)) (lf 1843405) (lf 3473789)) (node (node (lf 100615582834835) (lf 131955086458956) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115691405471) (lf 7010555464011580047382) (lf 106115691405471) (lf 106115691405471)) (lf 16712016103) (lf 7084324427007554584600)) (node (node (lf 2080595991) (lf 972854493581082636) (lf 2080595991) (lf 2080595991)) (node (lf 44535388921869) (lf 936856480001851424) (lf 44535388921869) (lf 44535388921869)) (lf 1117028512710705334) (lf 98966515908636))) (node (node (node (lf 1237127) (lf 131953475846196) (lf 1237127) (lf 1237127)) (node (lf 97318390243469) (lf 8191020978444014092300) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311441748119) (lf 8781623064364780814404) (lf 119311441748119) (lf 119311441748119)) (lf 3162443)) (node (node (lf 936845489248239752) (lf 117660227125306) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1107986125593821334) (lf 6125012668180596998164) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1008928926440472734) (lf 1008889885857349643)) (node (node (lf 2214797335) (lf 1032282) (lf 2214797335) (lf 2214797335)) (node (lf 12953567408) (lf 7674737329858134196246) (lf 12953567408) (lf 12953567408)) (lf 13503521126143398363182) (lf 100065759117336)) (node (node (lf 87046200935750735069642768) (lf 6124985639985762959368) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 7449747535) (lf 8191102056431446442020) (lf 7449747535) (lf 7449747535)) (lf 14093884496544902398014) (lf 131951865233436)))) (node (node (node (node (lf 286731) (lf 102266124582956) (lf 286731) (lf 286731)) (node (lf 1368103) (lf 1044909887320227848) (lf 1368103) (lf 1368103)) (node (lf 12396644407632502292496) (lf 7231916403891613597738) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3244303)) (node (node (lf 80999653353768227677749252) (lf 98964502954036) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 91882494649641645491191824) (lf 738667307118886924) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 48934106603545) (lf 3318163)) (node (node (lf 83417800140907063963435012) (lf 7822338327135587500096) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 94905178124558541550665770) (lf 8560081965106489327636) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1900708) (lf 1116998270033264704)) (node (node (lf 118757524684936) (lf 9150548947436481200212) (lf 118757524684936) (lf 118757524684936)) (node (lf 14295801989) (lf 7305676349792728727578) (lf 14295801989) (lf 14295801989)) (lf 132507124760752) (lf 126454038577176))) (node (node (node (lf 1597579) (lf 100067638165556) (lf 1597579) (lf 1597579)) (node (lf 860199) (lf 7969786148149640167432) (lf 860199) (lf 860199)) (node (lf 6107619411) (lf 7674737344151785357360) (lf 6107619411) (lf 6107619411)) (lf 3211553)) (node (node (lf 647215) (lf 864791190053584950) (lf 647215) (lf 647215)) (node (lf 12282388643) (lf 6494019602851450667020) (lf 12282388643) (lf 12282388643)) (lf 136903762026649) (lf 3506545)) (node (node (lf 7822230220957885309074) (lf 963875881829974080) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4094074925) (lf 7674539171474529533974) (lf 4094074925) (lf 4094074925)) (lf 135805189808295) (lf 1138814)) (node (node (lf 18143888236557) (lf 1035951066443415642) (lf 18143888236557) (lf 18143888236557)) (node (lf 8486466157489704943750) (lf 891809487940616224) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8523800679) (lf 9150593950447406153752))) (node (node (node (lf 13221568645) (lf 864790090541957172) (lf 13221568645) (lf 13221568645)) (node (lf 11611234467) (lf 5682263784414951669772) (lf 11611234467) (lf 11611234467)) (node (lf 14564368533) (lf 7674737351848366751806) (lf 14564368533) (lf 14564368533)) (lf 3277119)) (node (node (lf 5435957261) (lf 963870384271835190) (lf 5435957261) (lf 5435957261)) (node (lf 3691307031) (lf 7969930265536739541004) (lf 3691307031) (lf 3691307031)) (lf 1679517) (lf 3383707)) (node (node (lf 118209782161559) (lf 123159530176596) (lf 118209782161559) (lf 118209782161559)) (node (lf 105565935583414) (lf 7969786155846221561878) (lf 105565935583414) (lf 105565935583414)) (lf 16040681643) (lf 7084360455804573614104)) (node (node (lf 6375596055) (lf 5682227753418909384712) (lf 6375596055) (lf 6375596055)) (node (lf 12249124497688531386380) (lf 936857579513495584) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 136905775456473) (lf 6863008536317934354460))) (node (node (node (lf 9739988966106397196292) (lf 9150503893848021368884) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 96768634421388) (lf 6493929530858903093260) (lf 96768634421388) (lf 96768634421388)) (node (lf 135804250415255) (lf 8560262136579375169606) (lf 135804250415255) (lf 135804250415255)) (lf 3178833)) (node (node (lf 1812127763) (lf 12483280954) (lf 1812127763) (lf 1812127763)) (node (lf 450613) (lf 747678904554356756) (lf 450613) (lf 450613)) (lf 122609909481630) (lf 10470088732)) (node (node (lf 5972893719) (lf 131956831289446) (lf 5972893719) (lf 5972893719)) (node (lf 1597507) (lf 7674755344256643710998) (lf 1597507) (lf 1597507)) (lf 16175194319) (lf 9150422813661565763608)) (node (node (lf 2886000675) (lf 8559955857719852957704) (lf 2886000675) (lf 2886000675)) (node (lf 6375989319) (lf 7969930278730879074340) (lf 6375989319) (lf 6375989319)) (lf 3350935) (lf 963856088204754972)))) (node (node (node (node (lf 548899) (lf 9150449846254446313516) (lf 548899) (lf 548899)) (node (lf 100066766635142) (lf 8191093033839028895752) (lf 100066766635142) (lf 100066766635142)) (node (lf 132506252353743) (lf 7969885246033140170794) (lf 132506252353743) (lf 132506252353743)) (lf 3227925)) (node (node (lf 95118293082253) (lf 1008905281033994292) (lf 95118293082253) (lf 95118293082253)) (node (lf 132504104607889) (lf 882782497342226444) (lf 132504104607889) (lf 132504104607889)) (lf 66526963769429) (lf 3440993)) (node (node (lf 99516339626131) (lf 7896161332227578953792) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015911211163) (lf 8781532965983954173972) (lf 105015911211163) (lf 105015911211163)) (lf 1892455) (lf 14362402902)) (node (node (lf 50031738740763) (lf 8855446078252865290324) (lf 50031738740763) (lf 50031738740763)) (node (lf 12027664488512300269574) (lf 7969885237237047148570) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 679987) (lf 9150503878454858579992))) (node (node (node (lf 7158066364012550996100) (lf 8855256909476329340980) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046832165) (lf 7453367386077380771848) (lf 7046832165) (lf 7046832165)) (node (lf 14430134467) (lf 7969903263730184568880) (lf 14430134467) (lf 14430134467)) (lf 3260711)) (node (node (lf 1302673) (lf 9150449851752004452406) (lf 1302673) (lf 1302673)) (node (lf 6863008549520194945170) (lf 7305703363693911605260) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 9150593986187843240088) (lf 3424633)) (node (node (lf 1237015) (lf 9150620994035402981440) (lf 1237015) (lf 1237015)) (node (lf 35738356244535) (lf 891795194289324054) (lf 35738356244535) (lf 35738356244535)) (lf 1108013067185733798) (lf 136348502573176)) (node (node (lf 10537361549) (lf 136347898544218) (lf 10537361549) (lf 10537361549)) (node (lf 12175256455500754599946) (lf 1071953475719790624) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 7986798647) (lf 6641602571436743295004))) (node (node (node (lf 11074183301) (lf 9150449850652492824628) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 6272559594774731063308) (lf 1417261) (lf 1417261)) (node (lf 1761367) (lf 8191291221909447508030) (lf 1761367) (lf 1761367)) (lf 3178821)) (node (node (lf 5436088337) (lf 1116992771602710582) (lf 5436088337) (lf 5436088337)) (node (lf 100617327796375) (lf 8560262104693537964044) (lf 100617327796375) (lf 100617327796375)) (lf 69825498701915) (lf 3506559)) (node (node (lf 7895918115861830975622) (lf 14362034262) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1581121) (lf 7969849206241004863510) (lf 1581121) (lf 1581121)) (lf 1654954) (lf 7896017195049270280216)) (node (node (lf 12819095703) (lf 6493884492663606050824) (lf 12819095703) (lf 12819095703)) (node (lf 14027432133) (lf 972891874627551264) (lf 14027432133) (lf 14027432133)) (lf 16712007896) (lf 7084387479601361141788))) (node (node (node (lf 83572078723204) (lf 8486457135990288580660) (lf 83572078723204) (lf 83572078723204)) (node (lf 7449485359) (lf 7674521151578461880332) (lf 7449485359) (lf 7449485359)) (node (lf 122609976533143) (lf 8560262138778398425162) (lf 122609976533143) (lf 122609976533143)) (lf 3375445)) (node (node (lf 14161191059) (lf 8486511182484352008250) (lf 14161191059) (lf 14161191059)) (node (lf 532533) (lf 936830091722489876) (lf 532533) (lf 532533)) (lf 53332689952801) (lf 12080734260)) (node (node (lf 2214797321) (lf 16107159664) (lf 2214797321) (lf 2214797321)) (node (lf 13624713411) (lf 8781587010278994346006) (lf 13624713411) (lf 13624713411)) (lf 1974385) (lf 7896071238244798824472)) (node (node (lf 11476983971) (lf 7305586267904576503816) (lf 11476983971) (lf 11476983971)) (node (lf 14027448519) (lf 7969786164642314584102) (lf 14027448519) (lf 14027448519)) (lf 3211529) (lf 1008892084881145884)))) (node (node (node (node (lf 1204357) (lf 8855392013067104190508) (lf 1204357) (lf 1204357)) (node (lf 3288653861) (lf 7231871349203642138632) (lf 3288653861) (lf 3288653861)) (node (lf 1080987069898670284) (lf 7305766433879904206896) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3277079)) (node (node (lf 6346382602072256233604) (lf 1080962875072053300) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131954281685136) (lf 999876089398689804) (lf 131954281685136) (lf 131954281685136)) (lf 123709622509781) (lf 3285391)) (node (node (lf 99516071190661) (lf 8855392024062220468288) (lf 99516071190661) (lf 99516071190661)) (node (lf 102816283967642) (lf 7674755343157132083220) (lf 102816283967642) (lf 102816283967642)) (lf 135805726957799) (lf 15033524320)) (node (node (lf 102815008792731) (lf 9150666041026793046100) (lf 102815008792731) (lf 102815008792731)) (node (lf 98531217821735768159698950) (lf 792724797103849504) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16510501042) (lf 954846692342661144))) (node (node (node (lf 4630585349) (lf 8264979113515059462196) (lf 4630585349) (lf 4630585349)) (node (lf 401417) (lf 7674755336560062316552) (lf 401417) (lf 401417)) (node (lf 12544308436063486623764) (lf 8560226095687728234544) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3326251)) (node (node (lf 1302663) (lf 117659958689846) (lf 1302663) (lf 1302663)) (node (lf 99517816152213) (lf 8781442889593360089100) (lf 99517816152213) (lf 99517816152213)) (lf 52232909840411) (lf 3219847)) (node (node (lf 84023517438318590189256710) (lf 116561923440716) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 69823216705567) (lf 8191102048734865047574) (lf 69823216705567) (lf 69823216705567)) (lf 7584161895) (lf 85772107743256)) (node (node (lf 2214846491) (lf 1117019159881777254) (lf 2214846491) (lf 2214846491)) (node (lf 13893198019) (lf 972881979022753824) (lf 13893198019) (lf 13893198019)) (lf 16712130743) (lf 7822194192156302082076))) (node (node (node (lf 188423) (lf 117659824472116) (lf 188423) (lf 188423)) (node (lf 90673421238059478307602444) (lf 7305577262904345001996) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 52232641372183) (lf 8781650082664010203198) (lf 52232641372183) (lf 52232641372183)) (lf 3227975)) (node (node (lf 14026940557) (lf 8265006138411358617658) (lf 14026940557) (lf 14026940557)) (node (lf 135801968320663) (lf 7305586274501646270484) (lf 135801968320663) (lf 135801968320663)) (lf 105785658228184424395685918) (lf 10201653272)) (node (node (lf 1253401) (lf 14362329174) (lf 1253401) (lf 1253401)) (node (lf 35738356162593) (lf 7453367393773962166294) (lf 35738356162593) (lf 35738356162593)) (lf 7315497005) (lf 8855247886883911794712)) (node (node (lf 35736342732825) (lf 8559919828922833928200) (lf 35736342732825) (lf 35736342732825)) (node (lf 1695823) (lf 1044953867785797664) (lf 1695823) (lf 1695823)) (lf 1711434936395595836) (lf 7822284264148849655836))) (node (node (node (lf 352267) (lf 963869282344288308) (lf 352267) (lf 352267)) (node (lf 4228243495) (lf 6051225687487578062860) (lf 4228243495) (lf 4228243495)) (node (lf 8191327264458147414166) (lf 8781650092559614853200) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3539285)) (node (node (lf 12013756563) (lf 116561118134336) (lf 12013756563) (lf 12013756563)) (node (lf 991285) (lf 8560036929110215540756) (lf 991285) (lf 991285)) (lf 1585320401054597152) (lf 963870384875814966)) (node (node (lf 84122774184073) (lf 9150539935839179931724) (lf 84122774184073) (lf 84122774184073)) (node (lf 14161633475) (lf 8560289131788860375062) (lf 14161633475) (lf 14161633475)) (lf 13577312605488510992432) (lf 8855301930079440338968)) (node (node (lf 1351717) (lf 693629111553441800) (lf 1351717) (lf 1351717)) (node (lf 14966972619) (lf 8560145025396877279270) (lf 14966972619) (lf 14966972619)) (lf 3178765) (lf 6862999537914772619308))))) (node (node (node (node (node (lf 286725) (lf 9150395803058917769260) (lf 286725) (lf 286725)) (node (lf 11611185285) (lf 792708304429383688) (lf 11611185285) (lf 11611185285)) (node (lf 1712209) (lf 8560289140584953397286) (lf 1712209) (lf 1712209)) (lf 3326221)) (node (node (lf 1663115) (lf 1035926877187555380) (lf 1663115) (lf 1663115)) (node (lf 7583703085) (lf 7674539165976971395084) (lf 7583703085) (lf 7583703085)) (lf 1777753) (lf 3391835)) (node (node (lf 46731190542357) (lf 131954281152576) (lf 46731190542357) (lf 46731190542357)) (node (lf 991257) (lf 7674638249566820237332) (lf 991257) (lf 991257)) (lf 123709958062288) (lf 12886007872)) (node (node (lf 972861642219094152) (lf 963886874530332756) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 14295802051) (lf 936833390257373210) (lf 14295802051) (lf 14295802051)) (lf 132506789224625) (lf 117657945423896))) (node (node (node (lf 1597575) (lf 9150666019036560490540) (lf 1597575) (lf 1597575)) (node (lf 3288653833) (lf 8191102041038283653128) (lf 3288653833) (lf 3288653833)) (node (lf 1728595) (lf 8781505959779352690736) (lf 1728595) (lf 1728595)) (lf 3277083)) (node (node (lf 385041) (lf 9150422830154240180278) (lf 385041) (lf 385041)) (node (lf 12148170915) (lf 7231871351402665394188) (lf 12148170915) (lf 12148170915)) (lf 136903762043033) (lf 3441009)) (node (node (lf 117110136283269) (lf 8486466149786613104704) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362575925) (lf 8560262109091584475156) (lf 4362575925) (lf 4362575925)) (lf 128108608413863) (lf 16644104312)) (node (node (lf 837756402512576650) (lf 9150621006130030886998) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 963883583311200390) (lf 792726996127137824) (lf 963883583311200390) (lf 963883583311200390)) (lf 8523817079) (lf 963853891597418520))) (node (node (node (lf 9463472261) (lf 7527136372163099492404) (lf 9463472261) (lf 9463472261)) (node (lf 10994466657705893576714) (lf 8560289124092278980616) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14295916741) (lf 8560289146082511536176) (lf 14295916741) (lf 14295916741)) (lf 3522869)) (node (node (lf 1140957193) (lf 136351656640566) (lf 1140957193) (lf 1140957193)) (node (lf 1499191) (lf 7969885229540465754124) (lf 1499191) (lf 1499191)) (lf 1843357) (lf 3506557)) (node (node (lf 118207768879251) (lf 136353133035596) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115691372703) (lf 7231916392896497319958) (lf 106115691372703) (lf 106115691372703)) (lf 136905372803303) (lf 94568200896536)) (node (node (lf 4228112411) (lf 118755108257824) (lf 4228112411) (lf 4228112411)) (node (lf 42336231399437) (lf 972885277557686304) (lf 42336231399437) (lf 42336231399437)) (lf 2039929) (lf 7822230220953321111580))) (node (node (node (lf 1368199) (lf 136351522422836) (lf 1368199) (lf 1368199)) (node (lf 96768634470564) (lf 8559955859918876213260) (lf 96768634470564) (lf 96768634470564)) (node (lf 122610110881991) (lf 7969930297422576746566) (lf 122610110881991) (lf 122610110881991)) (lf 3195211)) (node (node (lf 1204243) (lf 12482986042) (lf 1204243) (lf 1204243)) (node (lf 1107989974220062870) (lf 7010456383720266088468) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 123160269340830) (lf 1035911486239457304)) (node (node (lf 48930482233367) (lf 131956428636256) (lf 48930482233367) (lf 48930482233367)) (node (lf 1581246) (lf 7969885235038023893014) (lf 1581246) (lf 1581246)) (lf 110621361578709332299202606) (lf 9150404799263056248856)) (node (node (lf 87046201075363972919787536) (lf 6493920521460625080328) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5302214727) (lf 8560036937906308562980) (lf 5302214727) (lf 5302214727)) (lf 14093884496544365527102) (lf 136349911810076)))) (node (node (node (node (lf 548875) (lf 105564659515436) (lf 548875) (lf 548875)) (node (lf 6912663591) (lf 6125057697579801018376) (lf 6912663591) (lf 6912663591)) (node (lf 12396716465226540220432) (lf 7305703380186586021930) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3260687)) (node (node (lf 81000833945388945089052676) (lf 8486511179185817124916) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 106114751766673) (lf 747674506507845644) (lf 106114751766673) (lf 106114751766673)) (lf 66526963769431) (lf 3342687)) (node (node (lf 86321931657363) (lf 7896125303430559924288) (lf 86321931657363) (lf 86321931657363)) (node (lf 94905178124558541550665754) (lf 8781442893991406600212) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 15570862244) (lf 105562176995392)) (node (node (lf 118757524668552) (lf 1008922871206723668) (lf 118757524668552) (lf 118757524668552)) (node (lf 954875284410613892) (lf 7305703371390492999706) (lf 954875284410613892) (lf 954875284410613892)) (lf 132506722107568) (lf 131951596797976))) (node (node (node (lf 1335443) (lf 7527091336166825705524) (lf 1335443) (lf 1335443)) (node (lf 7046750217) (lf 8560081958509419560968) (lf 7046750217) (lf 7046750217)) (node (lf 14430150867) (lf 7969885249331675054128) (lf 14430150867) (lf 14430150867)) (lf 3244321)) (node (node (lf 81605370723245044590002182) (lf 8265006136212335362102) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282388627) (lf 7305676342096147333132) (lf 12282388627) (lf 12282388627)) (lf 136904298930329) (lf 3252619)) (node (node (lf 7822230218758660702340) (lf 1116998268757950528) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4094074909) (lf 747680004065984534) (lf 4094074909) (lf 4094074909)) (lf 1108016365787996358) (lf 117656804606038)) (node (node (lf 15944730714125) (lf 1117015860944044122) (lf 15944730714125) (lf 15944730714125)) (node (lf 1663051) (lf 972874282441244704) (lf 1663051) (lf 1663051)) (lf 8523800663) (lf 1008889887871205400))) (node (node (node (lf 10000375941) (lf 8265006135112823734324) (lf 10000375941) (lf 10000375941)) (node (lf 12550774955) (lf 666609712812425228) (lf 12550774955) (lf 12550774955)) (node (lf 119311307415701) (lf 7969885257028256448574) (lf 119311307415701) (lf 119311307415701)) (lf 3309887)) (node (node (lf 2214731785) (lf 1116992771199811638) (lf 2214731785) (lf 2214731785)) (node (lf 34638307581975) (lf 8191291194421656813580) (lf 34638307581975) (lf 34638307581975)) (lf 123159531061404) (lf 3408255)) (node (node (lf 118209782145171) (lf 126458065109076) (lf 118209782145171) (lf 118209782145171)) (node (lf 105565935583390) (lf 8781442895090918227990) (lf 105565935583390) (lf 105565935583390)) (lf 1949898) (lf 98966247473176)) (node (node (lf 10671579287) (lf 630578716770140168) (lf 10671579287) (lf 10671579287)) (node (lf 114912724082885) (lf 972886377069330464) (lf 114912724082885) (lf 114912724082885)) (lf 16712122600) (lf 7084369465202851627036))) (node (node (node (lf 684626317392527492) (lf 918833288486420532) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3288719403) (lf 7231799293808627335180) (lf 3288719403) (lf 3288719403)) (node (lf 122609976631495) (lf 8781623065464292442182) (lf 122609976631495) (lf 122609976631495)) (lf 3211601)) (node (node (lf 10134659219) (lf 9150539925943575281722) (lf 10134659219) (lf 10134659219)) (node (lf 532535) (lf 855765297221861396) (lf 532535) (lf 532535)) (lf 1843297) (lf 10470121500)) (node (node (lf 2214797333) (lf 136354877866086) (lf 2214797333) (lf 2214797333)) (node (lf 4765294659) (lf 8781559988681230073878) (lf 4765294659) (lf 4765294659)) (lf 132507192058063) (lf 105563317338136)) (node (node (lf 11208532131) (lf 675614713043927048) (lf 11208532131) (lf 11208532131)) (node (lf 7449731143) (lf 8191327236412815376420) (lf 7449731143) (lf 7449731143)) (lf 3482023) (lf 8265105201110486532124)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136350985551916) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 126455045701766) (lf 8560027915313891016712) (lf 126455045701766) (lf 126455045701766)) (node (lf 132506252353741) (lf 8781541985277836836906) (lf 132506252353741) (lf 132506252353741)) (lf 3162391)) (node (node (lf 112711552868493) (lf 8855473082258443518004) (lf 112711552868493) (lf 112711552868493)) (node (lf 105564995944592) (lf 891789696731185164) (lf 105564995944592) (lf 105564995944592)) (lf 53332287332377) (lf 3490145)) (node (node (lf 117110136283283) (lf 954868680159297600) (lf 117110136283283) (lf 117110136283283)) (node (lf 104466155454634) (lf 7674737328758622568468) (lf 104466155454634) (lf 104466155454634)) (lf 57731273252903) (lf 1138778)) (node (node (lf 85231410240267290920763402) (lf 9150593983432754987092) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12027736546106338197510) (lf 8781541976481743814682) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 2023635) (lf 7896161310237346398232))) (node (node (node (lf 1089541) (lf 9150404814656219037748) (lf 1089541) (lf 1089541)) (node (lf 303113) (lf 7674728314962298044424) (lf 303113) (lf 303113)) (node (lf 14430134419) (lf 8560199074089963962416) (lf 14430134419) (lf 14430134419)) (lf 3309863)) (node (node (lf 1695889) (lf 864791192469504054) (lf 1695889) (lf 1695889)) (node (lf 1482805) (lf 7674638245168773726220) (lf 1482805) (lf 1482805)) (lf 1117012018962530456) (lf 3449251)) (node (node (lf 47832447000599) (lf 9150666030031676768320) (lf 47832447000599) (lf 47832447000599)) (node (lf 69823350956091) (lf 936831191234117654) (lf 69823350956091) (lf 69823350956091)) (lf 1108016365720617126) (lf 6346382606463792283672)) (node (node (lf 10537312397) (lf 9150621011627589025888) (lf 10537312397) (lf 10537312397)) (node (lf 113813212455107) (lf 882809985133166624) (lf 113813212455107) (lf 113813212455107)) (lf 7986667575) (lf 6862963500321660567580))) (node (node (node (lf 13221666949) (lf 864790092957876276) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131661) (lf 6493920523659648335884) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232775721031) (lf 8191327250706466537534) (lf 52232775721031) (lf 52232775721031)) (lf 3195205)) (node (node (lf 5436219409) (lf 105565599039546) (lf 5436219409) (lf 5436219409)) (node (lf 105015642742935) (lf 8781623033578455236620) (lf 105015642742935) (lf 105015642742935)) (lf 69825498701911) (lf 810731504870522904)) (node (node (lf 7896026202252887867526) (lf 123159664394326) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362592317) (lf 8191210135125922136086) (lf 4362592317) (lf 4362592317)) (lf 15973564586) (lf 810731501850624024)) (node (node (lf 14966579351) (lf 7231754255613330292744) (lf 14966579351) (lf 14966579351)) (node (lf 114912724033677) (lf 999913472794427424) (lf 114912724033677) (lf 114912724033677)) (lf 1040507) (lf 9150422815860589019164))) (node (node (node (lf 83572548509830) (lf 8855392017465150701620) (lf 83572548509830) (lf 83572548509830)) (node (lf 3154468903) (lf 7969669056758351577100) (lf 3154468903) (lf 3154468903)) (node (lf 135804653068439) (lf 8191327260602071187536) (lf 135804653068439) (lf 135804653068439)) (lf 3391829)) (node (node (lf 10403111059) (lf 9150593969139103825978) (lf 10403111059) (lf 10403111059)) (node (lf 4362510361) (lf 972858889278324756) (lf 4362510361) (lf 4362510361)) (lf 53332287299617) (lf 1080962874132037643)) (node (node (lf 48930482233353) (lf 16644030584) (lf 48930482233353) (lf 48930482233353)) (node (lf 14161584323) (lf 8191327228716233981974) (lf 14161584323) (lf 14161584323)) (lf 62129856913489) (lf 864774697379168280)) (node (node (lf 12013854883) (lf 7674521149379438624776) (lf 12013854883) (lf 12013854883)) (node (lf 14966989007) (lf 8191147093527231856678) (lf 14966989007) (lf 14966989007)) (lf 3227913) (lf 1116978477548650524)))) (node (node (node (node (lf 1335429) (lf 9150539918246993887276) (lf 1335429) (lf 1335429)) (node (lf 319525) (lf 7305658325498614562824) (lf 319525) (lf 319525)) (node (lf 1008921229322190992) (lf 7674701315354766327856) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3293463)) (node (node (lf 7526974222789667537028) (lf 1116991672091082804) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1466419) (lf 1071933684510359564) (lf 1466419) (lf 1466419)) (lf 136903762043093) (lf 3309935)) (node (node (lf 117108257235077) (lf 9150539929242110165056) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362575931) (lf 7969930269934786052116) (lf 4362575931) (lf 4362575931)) (lf 131407277777095) (lf 15436144742)) (node (node (lf 6862900449933387776138) (lf 1117009264277127252) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 118211393151171) (lf 882796790993436704) (lf 118211393151171) (lf 118211393151171)) (lf 991349) (lf 963853889181499416))) (node (node (node (lf 1409392645) (lf 8855274923874838855732) (lf 1409392645) (lf 1409392645)) (node (lf 860209) (lf 7969930263337716285448) (lf 860209) (lf 860209)) (node (lf 12544308434414017740820) (lf 8781587024572645507120) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3391789)) (node (node (lf 1695879) (lf 12214550582) (lf 1695879) (lf 1695879)) (node (lf 12148162724) (lf 7674728317161321299980) (lf 12148162724) (lf 12148162724)) (lf 12765696389844703002698) (lf 3375485)) (node (node (lf 84023517546404981246148614) (lf 117661435084876) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 96111964126363120197550110) (lf 6494019608349008805910) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 8121032807) (lf 7822122132363240767512)) (node (node (lf 2214846487) (lf 1117024657439916144) (lf 2214846487) (lf 2214846487)) (node (lf 927853687049044106) (lf 999903577189629984) (lf 927853687049044106) (lf 927853687049044106)) (lf 16577781975) (lf 9150359765465805717532))) (node (node (node (lf 319495) (lf 12080332852) (lf 319495) (lf 319495)) (node (lf 97318390292645) (lf 7453151215494289850380) (lf 97318390292645) (lf 97318390292645)) (node (lf 103367511432038939215151174) (lf 8781541999571487998020) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3260743)) (node (node (lf 11879456905) (lf 9150449853951027707962) (lf 11879456905) (lf 11879456905)) (node (lf 855784546461073558) (lf 7674521155976508391444) (lf 855784546461073558) (lf 855784546461073558)) (lf 123710025162959) (lf 963853892201398296)) (node (node (lf 18143619768341) (lf 15033172058) (lf 18143619768341) (lf 18143619768341)) (node (lf 4362575905) (lf 7674728322658879438870) (lf 4362575905) (lf 4362575905)) (lf 1957999) (lf 9150395792063801491480)) (node (node (lf 53328528777241) (lf 5534689829625983565832) (lf 53328528777241) (lf 53328528777241)) (node (lf 5436465227) (lf 1071975465952673824) (lf 5436465227) (lf 5436465227)) (lf 69826438225983) (lf 9150449837458353291292))) (node (node (node (lf 614411) (lf 8265105214304626065460) (lf 614411) (lf 614411)) (node (lf 7449468967) (lf 6125012663782550487052) (lf 7449468967) (lf 7449468967)) (node (lf 9076798002144061571222) (lf 8560289168072744091736) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3359063)) (node (node (lf 14161240211) (lf 117660629778496) (lf 14161240211) (lf 14161240211)) (node (lf 8120606745) (lf 7305676346494193844244) (lf 8120606745) (lf 8120606745)) (lf 15101321433) (lf 1035927978913873974)) (node (node (lf 119307280507029) (lf 963882476483821644) (lf 119307280507029) (lf 119307280507029)) (node (lf 945866985711370435) (lf 738675003700281370) (lf 945866985711370435) (lf 945866985711370435)) (lf 13577312604388730732592) (lf 9150449835259330035736)) (node (node (lf 3557138469) (lf 6051225685288554807304) (lf 3557138469) (lf 3557138469)) (node (lf 16040714443) (lf 8191246172719034187814) (lf 16040714443) (lf 16040714443)) (lf 3195149) (lf 7084360466799689891884))))) (node (node (node (node (node (lf 548869) (lf 100067101294636) (lf 548869) (lf 548869)) (node (lf 12148056197) (lf 936823494652723208) (lf 12148056197) (lf 12148056197)) (node (lf 62128917192781) (lf 8781650069469870669862) (lf 62128917192781) (lf 62128917192781)) (lf 3162383)) (node (node (lf 1155085) (lf 1080962874132348980) (lf 1155085) (lf 1155085)) (node (lf 62126769446957) (lf 7969687071156861091852) (lf 62126769446957) (lf 62126769446957)) (lf 53332287348821) (lf 3440987)) (node (node (lf 46732801155093) (lf 136352327729216) (lf 46732801155093) (lf 46732801155093)) (node (lf 1531963) (lf 7969786154746709934100) (lf 1531963) (lf 1531963)) (lf 15637979301) (lf 1008911876090232839)) (node (node (lf 118757524684948) (lf 8265105231896812109908) (lf 118757524684948) (lf 118757524684948)) (node (lf 14295867589) (lf 972862187813208090) (lf 14295867589) (lf 14295867589)) (lf 132507124957392) (lf 10201284632))) (node (node (node (lf 1204363) (lf 1116987274044571692) (lf 1204363) (lf 1204363)) (node (lf 7046832167) (lf 8560036922513145774088) (lf 7046832167) (lf 7046832167)) (node (lf 5839167571) (lf 7305793455477668479024) (lf 5839167571) (lf 5839167571)) (lf 3326235)) (node (node (lf 385035) (lf 105565330604086) (lf 385035) (lf 385035)) (node (lf 12148170899) (lf 8191102043237306908684) (lf 12148170899) (lf 12148170899)) (lf 136904298930389) (lf 3457393)) (node (node (lf 6641530511650192507012) (lf 8855401031261475225664) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4362575917) (lf 8781623037976501747732) (lf 4362575917) (lf 4362575917)) (lf 135805726941351) (lf 16644137080)) (node (node (lf 1286173) (lf 1035945570495938646) (lf 1286173) (lf 1286173)) (node (lf 1035941177349128326) (lf 855780690384781344) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 8121147495) (lf 1008889885857890328))) (node (node (node (lf 10000343173) (lf 7822284277342989189172) (lf 10000343173) (lf 10000343173)) (node (lf 10994520702001000833034) (lf 8781650052977196253192) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 117112149942421) (lf 8781650074967428808752) (lf 117112149942421) (lf 117112149942421)) (lf 3391803)) (node (node (lf 2214731789) (lf 12214845494) (lf 2214731789) (lf 2214731789)) (node (lf 4228309031) (lf 8781541968785162420236) (lf 4228309031) (lf 4228309031)) (lf 1745101) (lf 3539325)) (node (node (lf 100615985504407) (lf 13691240524) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015911309471) (lf 7305703369191469744150) (lf 105015911309471) (lf 105015911309471)) (lf 16712081641) (lf 9150359763266782461976)) (node (node (lf 6375596059) (lf 1044931878425788464) (lf 6375596059) (lf 6375596059)) (node (lf 59928551710733) (lf 999906875724562464) (lf 59928551710733) (lf 59928551710733)) (lf 8121032793) (lf 810733700873879580))) (node (node (node (lf 1630343) (lf 12080627764) (lf 1630343) (lf 1630343)) (node (lf 96768634470540) (lf 8781316788803793485836) (lf 96768634470540) (lf 96768634470540)) (node (lf 122610110881943) (lf 8191291226307494019142) (lf 122610110881943) (lf 122610110881943)) (lf 3342667)) (node (node (lf 1543675923) (lf 131953878499386) (lf 1543675923) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 7969687075554907602964) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 123160269275294) (lf 1080947482513244184)) (node (node (lf 1677910025) (lf 136354475212896) (lf 1677910025) (lf 1677910025)) (node (lf 12953567408) (lf 8191246163922941165590) (lf 12953567408) (lf 12953567408)) (lf 13503584176538181550126) (lf 819738703521300504)) (node (node (lf 87046201075363972785569808) (lf 7674512142180183867400) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 6375989323) (lf 8191147092427720228900) (lf 6375989323) (lf 6375989323)) (lf 3195139) (lf 10470015004)))) (node (node (node (node (lf 286739) (lf 7822284272944942678060) (lf 286739) (lf 286739)) (node (lf 88859811120685952352403462) (lf 7453223270889304653832) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12396716473473078771728) (lf 7674638261661448142890) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3293455)) (node (node (lf 81000834017446539126980612) (lf 8855446060660679245876) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 132504104607917) (lf 792710503452639244) (lf 132504104607917) (lf 132504104607917)) (lf 53332287348761) (lf 3375457)) (node (node (lf 99516071190675) (lf 8265060184905422045248) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015911276715) (lf 7305793440084505690132) (lf 105015911276715) (lf 105015911276715)) (lf 1605796) (lf 13690830855)) (node (node (lf 1269787) (lf 1117009263874228308) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 7969786158045244817434) (lf 1630279) (lf 1630279)) (lf 1007735) (lf 136349643374616))) (node (node (node (lf 1597587) (lf 7896026217641687826484) (lf 1597587) (lf 1597587)) (node (lf 401445) (lf 8191210127429340741640) (lf 401445) (lf 401445)) (node (lf 14295916739) (lf 8560181059691454447664) (lf 14295916739) (lf 14295916739)) (lf 3277089)) (node (node (lf 1187979) (lf 8486367065097252634678) (lf 1187979) (lf 1187979)) (node (lf 12550824099) (lf 7010555458514021908492) (lf 12550824099) (lf 12550824099)) (lf 1117015867454570708) (lf 3375481)) (node (node (lf 7822230220957683957892) (lf 8855446067257749012544) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4094009373) (lf 792716001010778134) (lf 4094009373) (lf 4094009373)) (lf 1108016365787996326) (lf 117656200593419)) (node (node (lf 18143888187405) (lf 1117019159478976602) (lf 18143888187405) (lf 18143888187405)) (node (lf 99739700883462732043010058) (lf 999895880608120864) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 8523800631) (lf 9150666008041444212760))) (node (node (node (lf 11074117765) (lf 8486367063997741006900) (lf 11074117765) (lf 11074117765)) (node (lf 12550758563) (lf 6051198665889813790732) (lf 12550758563) (lf 12550758563)) (node (lf 14295802005) (lf 8191246185913173721150) (lf 14295802005) (lf 14295802005)) (lf 3350935)) (node (node (lf 5435957257) (lf 1008906380545622070) (lf 5435957257) (lf 5435957257)) (node (lf 105015642841255) (lf 8781587004781436207116) (lf 105015642841255) (lf 105015642841255)) (lf 1826911) (lf 3441023)) (node (node (lf 118209782210711) (lf 131955623329876) (lf 118209782210711) (lf 118209782210711)) (node (lf 105565935550622) (lf 7305766419586253045782) (lf 105565935550622) (lf 105565935550622)) (lf 1949866) (lf 7527082313574408159256)) (node (node (lf 12819095707) (lf 6051162634893771505672) (lf 12819095707) (lf 12819095707)) (node (lf 13758980293) (lf 999907975236206624) (lf 13758980293) (lf 13758980293)) (lf 16712122584) (lf 100066027552796))) (node (node (node (lf 684626317392527492) (lf 7896161325630509187124) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3288719399) (lf 7305586270103599759372) (lf 3288719399) (lf 3288719399)) (node (lf 118211661586583) (lf 8781650087062056714310) (lf 118211661586583) (lf 118211661586583)) (lf 3244369)) (node (node (lf 10403094675) (lf 954865384040333370) (lf 10403094675) (lf 10403094675)) (node (lf 450585) (lf 882786895388737556) (lf 450585) (lf 450585)) (lf 53332690018385) (lf 819754097288069172)) (node (node (lf 1677893641) (lf 15436071014) (lf 1677893641) (lf 1677893641)) (node (lf 5033746499) (lf 7969930271034297679894) (lf 5033746499) (lf 5033746499)) (lf 16040911055) (lf 7527136356769936703512)) (node (node (lf 11476967587) (lf 6051207670890045292552) (lf 11476967587) (lf 11476967587)) (node (lf 7449862223) (lf 8560289139485441769508) (lf 7449862223) (lf 7449862223)) (lf 3514795) (lf 8486466129995403804700)))) (node (node (node (node (lf 1106053) (lf 7822338316140471222316) (lf 1106053) (lf 1106053)) (node (lf 1035927981061849222) (lf 6494001586253917896712) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 123709085556881) (lf 8781587021274110623786) (lf 123709085556881) (lf 123709085556881)) (lf 3211543)) (node (node (lf 95118293049477) (lf 9150620987438333214772) (lf 95118293049477) (lf 95118293049477)) (node (lf 131954281685164) (lf 936825693675978764) (lf 131954281685164) (lf 131954281685164)) (lf 66526426865689) (lf 3514795)) (node (node (lf 86321931657349) (lf 8265096213702441074752) (lf 86321931657349) (lf 86321931657349)) (node (lf 104466155454618) (lf 7969885233938512265236) (lf 104466155454618) (lf 104466155454618)) (lf 61029808136231) (lf 15033491552)) (node (node (lf 85232590831888008332066826) (lf 8855473099850629562452) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12027736550504384708614) (lf 7969930273233320935450) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 2023603) (lf 954846689926742040))) (node (node (node (lf 872488965) (lf 102266661453876) (lf 872488965) (lf 872488965)) (node (lf 860197) (lf 8191237149027105013768) (lf 860197) (lf 860197)) (node (lf 963886882651390098) (lf 7969930285327948841008) (lf 963886882651390098) (lf 963886882651390098)) (lf 3195179)) (node (node (lf 1302667) (lf 112162400469046) (lf 1302667) (lf 1302667)) (node (lf 3557072917) (lf 7969786150348663422988) (lf 3557072917) (lf 3557072917)) (lf 1117015867454570648) (lf 3506553)) (node (node (lf 47830836371475) (lf 1080969472141819968) (lf 47830836371475) (lf 47830836371475)) (node (lf 69823350956087) (lf 972859988789952534) (lf 69823350956087) (lf 69823350956087)) (lf 1908841) (lf 6641530511643681980440)) (node (node (lf 86321998758028) (lf 9150666047623862812768) (lf 86321998758028) (lf 86321998758028)) (node (lf 13893214411) (lf 891817184522125344) (lf 13893214411) (lf 13893214411)) (lf 16712130791) (lf 7084324429206577840156))) (node (node (node (lf 13221798021) (lf 112162266251316) (lf 13221798021) (lf 13221798021)) (node (lf 90673421238059478307651620) (lf 7010429357724455305228) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 52232775720983) (lf 8560262132181328658494) (lf 52232775720983) (lf 52232775720983)) (lf 3162439)) (node (node (lf 9731940489) (lf 7822284280641524072506) (lf 9731940489) (lf 9731940489)) (node (lf 135802505322663) (lf 675621310113693716) (lf 135802505322663) (lf 135802505322663)) (lf 69825364451415) (lf 819738704125280280)) (node (node (lf 7896026205551489900678) (lf 131955757547606) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4362592305) (lf 8781505945485701529622) (lf 4362592305) (lf 4362592305)) (lf 7584194637) (lf 8264952076524132401176)) (node (node (lf 14966841503) (lf 7453115184498247565320) (lf 14966841503) (lf 14966841503)) (node (lf 13758931085) (lf 1071971067906097184) (lf 13758931085) (lf 13758931085)) (lf 1007707) (lf 837755301054070812))) (node (node (node (lf 106507) (lf 9150539922645040398388) (lf 106507) (lf 106507)) (node (lf 4228243499) (lf 8191029985643268849676) (lf 4228243499) (lf 4228243499)) (node (lf 135804116066455) (lf 8560262142076933308496) (lf 135804116066455) (lf 135804116066455)) (lf 3424597)) (node (node (lf 12013723795) (lf 1116994970625966138) (lf 12013723795) (lf 12013723795)) (node (lf 8120705077) (lf 1071938082556870676) (lf 8120705077) (lf 8120705077)) (lf 1585320401457315920) (lf 864791193341919286)) (node (node (lf 5972959257) (lf 8265096220299510841420) (lf 5972959257) (lf 5972959257)) (node (lf 13624729795) (lf 8560262110191096102934) (lf 13624729795) (lf 13624729795)) (lf 62129856716849) (lf 8265006119719660945432)) (node (node (lf 12013887651) (lf 7969669054559328321544) (lf 12013887651) (lf 12013887651)) (node (lf 16040730831) (lf 8560081975002093977638) (lf 16040730831) (lf 16040730831)) (lf 3260681) (lf 1008892086894460956)))) (node (node (node (node (lf 1597573) (lf 963864884297777196) (lf 1597573) (lf 1597573)) (node (lf 2617548809) (lf 7453232278088559411208) (lf 2617548809) (lf 2617548809)) (node (lf 1080978823360118928) (lf 7969849220534656024624) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3326231)) (node (node (lf 7527046280383705464964) (lf 102266795671606) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3959857203) (lf 6125057699778824273932) (lf 3959857203) (lf 3959857203)) (lf 119311441764505) (lf 3342703)) (node (node (lf 117110136316053) (lf 954868682575216704) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094124085) (lf 8191291198819703324692) (lf 4094124085) (lf 4094124085)) (lf 131407277777063) (lf 15435874315)) (node (node (lf 711654513434574986) (lf 1117010363385856086) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 127007486173379) (lf 891803990382395424) (lf 127007486173379) (lf 127007486173379)) (lf 958549) (lf 8265105198911463276568))) (node (node (node (lf 2483134469) (lf 9150422829054728552500) (lf 2483134469) (lf 2483134469)) (node (lf 7046832137) (lf 8191291192222633558024) (lf 7046832137) (lf 7046832137)) (node (lf 12544308436063486509076) (lf 8191327243009885143088) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3457325)) (node (node (lf 1695903) (lf 123157516910646) (lf 1695903) (lf 1695903)) (node (lf 12148162708) (lf 7969876222341210996748) (lf 12148162708) (lf 12148162708)) (lf 12765696389844703002650) (lf 3391869)) (node (node (lf 84023517546408279848181766) (lf 13690945612) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 96114251527134608588390430) (lf 7305676347593705472022) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 8121098345) (lf 9150287705672744402968)) (node (node (lf 4228128799) (lf 792710508083281932) (lf 4228128799) (lf 4228128799)) (node (lf 1679437) (lf 1071961172301299744) (lf 1679437) (lf 1679437)) (lf 16577781943) (lf 6862999529118679597084))) (node (node (node (lf 581639) (lf 123157382692916) (lf 581639) (lf 581639)) (node (lf 97318390292621) (lf 7674512144379207122956) (lf 97318390292621) (lf 97318390292621)) (node (lf 103367511432038939215151126) (lf 8781587035567761784900) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3293511)) (node (node (lf 14026940553) (lf 864793391492759610) (lf 14026940553) (lf 14026940553)) (node (lf 1107989974220161190) (lf 8781325800401094754324) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 123710025162911) (lf 1008889885857349639)) (node (node (lf 1677910037) (lf 16107044954) (lf 1677910037) (lf 1677910037)) (node (lf 4362477601) (lf 8191237156723686408214) (lf 4362477601) (lf 4362477601)) (lf 69826572574823) (lf 810731504266543128)) (node (node (lf 53330676293657) (lf 5682263782215928414216) (lf 53330676293657) (lf 53330676293657)) (node (lf 5436465223) (lf 7453232293481722200100) (lf 5436465223) (lf 5436465223)) (lf 14093884496544902529118) (lf 864776898818342940))) (node (node (node (lf 1155211) (lf 8855401024664405458996) (lf 1155211) (lf 1155211)) (node (lf 7449600047) (lf 6272586616372495335436) (lf 7449600047) (lf 7449600047)) (node (lf 9076770979996205891734) (lf 8781650096957661364312) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3424599)) (node (node (lf 7748434236364146507923) (lf 12885639232) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 532505) (lf 7010555462912068419604) (lf 532505) (lf 532505)) (lf 15101321425) (lf 1116992772206690358)) (node (node (lf 119307280507017) (lf 1117004865827717196) (lf 119307280507017) (lf 119307280507017)) (node (lf 1613893) (lf 747682203089240090) (lf 1613893) (lf 1613893)) (lf 132507192074449) (lf 864774699795087384)) (node (node (lf 11611185315) (lf 6125012661583527231496) (lf 11611185315) (lf 11611185315)) (node (lf 14966972615) (lf 8191291208715307974694) (lf 14966972615) (lf 14966972615)) (lf 3244301) (lf 98967589650476))))))
set_option maxRecDepth 524288 in
private def p23533 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x23a122c07b0489065e03c8196833301e40cc439780be0e5a1cac05f0729022e03b808a876301f41d8439380be0e4a1cdc05f07350e6602f8398841f0174107414180b6050209dc05b027504f602d813c827f016c09f413980b604e21d7c07d075d023603b808c812301dc04842b98b420ae221fc59f087d10f62cf843c8877167c21d43b380fa0eca2efc5d50bbd0c2e2ec830a897f175c25f430d8bb20c3221cc59f087117862ea85e08bcb17542f2424780f6091a143c327050d1a5e35a86988cff1ad433f45e78d82179a31ec6c10c79184e35686128cc71ae46a546518d72198a322c6510c891a5634b86948cf31a5c33c46698d2e19a2327c64f0d3d1a36327868c8ce3193c338468b8d161a72344c69b0d1118be34d862e802b1aec00a45db8d8e176a35fc6c50bb5179e35f85da86131b0c2ed40158bce00520e2c309038a09dc19e4cf781d6016c67b45e38baa178a66ec5b919b9324e0338c92877b02141de40a380fe028a04fc07f013d084e0328212842f019410b421580ca085210cc0650431094604182509917020c64543a780ce0e9a0a8c06302a1055e031815682b3018c0ac407580c201d204ec07f0139026e03f809a814301fc050415580c605520a9c06302a5320e0408c82833f02040cf419d810206720d1c08103450ea603383a8874b019c1d24cab86ee32aa1d5c06707551936345864c903f135440f46678c9e199a65ac0491969188635c862082bb039c0ae81389ae302040e88d649adf012464e4d6d828603fa6b5c58501ba0d9414d460d81ae011464c40ad8c1a02b26b4c0dd1ac1359e07083f3018135960708d6387ea03024bec45b12f93586011801d00e1344e689808e8f971f2c19b87d28caf15dc20646538ca6195a6afccf30be117ae02c807d0bd63552311c6230cb134d669a81e49abb0dbc1d94cff81c2196a332c6bb0cc9196e04180c08c170a440604607815a33fc09d406b815a181c30586b90d5a17c432d806b000e0e4a6adc2d506a1195603280c08be717cc1c0c6bb0caa0e026abc1c500f2355a6acc4ed081d355e07582cd1a35194e35c8653070135561ee805906de0e526a9c0590729354605686070d7219ac20646118c2202b26a7c05902c204ea6a6c3730a11325e2798c969a97181c0564d4980b201aa325c69b0c95351e2c282988c6702b431981e48c731a2c31c4d4580c6075423381528cc3193c3304d139a2602b26a1c04f04c235060f782088c1318240564c97815a103c64b86069a7f036414a4d3d83da082269cc059018a34e269dc0b3052934e6045806b0bea17fa69bc6cd0c8f1b043234d358c3218b2699c5430b99326e03080471935345603f80d904c63452698c5db0d621b0435f406d816602ec0364d2f86620d922f7c5ef0cf134b636686858d821a12307c60f01591a0634086970da519d636086749a57046415f4d2983a60b8a2f1c5ad09aa178a365c1cf06a11af635e85da8d931b2c3648cd69a4f100c2734d25808e01ca691c04900e534860f58517041d18c635686309a3f18b42fac6ad0be934760b081e09a37016c0568cff0281346605f83508bfb1aec2fe4d178bc632362ed8c8d0d913456027809a8c6f1aec31b4d138c0e1ae42fd45eb8cc202b42f586109a23182c0564d0f86da343605683950c16342e356865a9a130dbc22d839a9a0f03ac67e4d0580923252681c049193133ee67d80ac80db011c0364d0199fe02b267eccfd01591866356861899ff1864356860a99fb1834658813899f7183c320c28b0bd317a432046158d721852312c69b0c4933e60a180b899ef070c09c4cf580c201b2311c6bb0c4533ce35c865699e30784676c0ad0c6733b431441a18102068230dc61b0d3618ca677c6150d7217c231ac5e90c69069604080f5034933b635c860699d701940f6821299d301940f6821499cf1b44353c57b0bdb17b43534ce58b4a1784643cc870b91338e00f8031041133860258c9499bf02040d24cdd893a173a0fac1f50b3517be2f786b699b7077427c4cd982960b8a66bc5a51985335608c8cd385420afa668c2ab0065333e2dd85ce998b331427c4ccd8b7212942e74ccb8b5e178a664c119198f0a8c15f4cc58cea1b043484cc38baa178a660c2a3197f047c15f46778d6a19da2a2c545197b16dc2e646838d961a0a65dc6830d961aba33ec6cb0cf91ace14980c08d2717542ef85790d921b2c350442389ee1acc35a86928837106c05a84229973006c017838c996f07c40f7831a996b018406e806c80e70184039448186ee1202324c6b90c9132ce32e8cb18d36186a657c3a70a42166a656c2a3057902e605c80bd006532ae03383f9074932a62dc84e0994f100c0604ca581e610da651c5b70ba132860178375025e0aec2cd4c9f81da04a264ec061193703740384c9980c201c264bc6b90cd5120604283f9077911ee240859508f50f360428373079913960338371074d138627280bf09c1325603080df00e101be03080df00dd0f361e683f10779324e1f983a4992310cc21a8599057a323e10382010065323636586bc991707cc12846a984ae18fe2ed863f0d521b0a644c5990b2a07340e782e0990f1abc642c6cb0d91320e07e819e9237246c193881a98b710bc2188032989f316c627851717f132062eb84d1085612f2143c2870ab2095a2e4c59d0b91) (q (ReplayFast.packedGroup 6 0x139a347c6e50d1e02f405886d9098e107236cc06300c21b62372c68f02b612c42dc85cd017a02c47388a068dc3145437e46d996e2059c51f468f8dca1b642428e75094a1b8437485ab09ee1a3c64285df0abe151c3734e758db21b9405d80bd09d2151c28980bd0162019c03284210ae22ffc633851718f51b9636c8e750a861b9273ac6d9017a02ec058806500c212942748547084228fc1148bfe9ce3151c21046d98db239bc37c8e6f017602f425284e900ca018c738834f154e1ca419b87049ce312142e6836506621ca473887169ce7019c032806316ce0b2c5fe4e718b4633966728cc28db3121437086e91cde1b5c36c8365066239c236cc6d70dc21ba424286d9066e39c634c8ce599ca1b4a737c5bb0b992816501822714092e6e116823f17352c2e12e829493cb2c2c4f2822d15f139b637c820d0e3939ae101850e8ddf1bbc17782eb0da91bbe36b82f90ddd39a6032806305420b8a503c06300c239a44fa8163140d39a60b981671669399e03380650a65399638282f30de1398e2fb865d0726001c6a44e61809601ca72fc01f004a00ac0188c5b08a12ec62928ce897472ec41128ba287a30f4472ec373077933c60df835919e1396e0fa82129b33366404d41998976066272cc4330b35395e031806103093956032821500520302729c42d1ca317042cd4e4f8b4a17226f7c50b0a12015c6f74e4d8b8211e225ec4d30979392e02880a29c9301fc041820304d1391e25585ce9c8b166415e4e438cfa117a720c59f0c7d2d565aa8a73078229b25aac3c3078a2d72553cb5505962fe253bca7705962a9a67bc40719ed38fe14c83689c17382c27c4e3d894237a271dcc850bc138e62ae85e08e1715a42c4470195d206ac52746f7885210ea33dc6450cf502de5c086f7004e02dc0a881590e161c0271bc5470ba11c2e666870a8e03009c05b815102b233343804e298d4e0c22646cc8d0bc11bde5c086f69523021404185528def0bc437b4a8195222a0237bc3010ded2e0605b8aed86a20d92548ce2915da06b45484a8195022e0271ac2c31c6735bc1b44e3189a612fa385c2ed0e1538be2f7843a9c5b05f40db4e2b8bda0c22572cdeb08712a0657281af150138a60d481ab14ad389e0d68a989c4b07cc10a4cef99de04e2711c051013d07de0fb859a9c430dd4216838c9c3f145c1cc4e1d81d6181a1f3c07d07ce198a70dce1b09de13d45e34e1b98c213cc5e24e198b56178270bc4010751385612e8bf783de0942516ce15145a08a45fb4e15847a088c11d8a268d931b24357464f80c6193a709c65b0182020418d4e1187860f0452c4d5f9abe0e4a0b4ca6102d22922707cd2d097d193e033847a8c77193c31d4e0d80a604b2705c6950d7d382607380eb1495181e02d86069c0f015c0194e058b7e166a04ac28d012a099a701c0b51ac3358410a4e0188ca0ffc1d44df387f237ca680c1bd1a0204fa6fcc34105520c521aec35d1bf137fe25685d29bfb101c3494dfb884e121c21d4677884e19da662c427090e1354662843a9bf3121c26a85e309f237de34a86d28cef121c2f1843b0cee1b3a6e3c5bb1b8d04c6077819c825704c400d812a9beb03bc0cf4d2f9a5e178a6f9c377074d37c602883d11bdf0dcc1c64ded8a8e142a6f5c6790d7d37a62dc85ce9bcf0a8c18d4de5884e19d421c4de384060b026f0c2a30581377e10182c29bbb052c6edc5c1090537661508dd09baf170417042598c7e09626eac50b0a12015c1ba838c9ba70e1c2874dd18b82052c1704dcf849a0c6a6e6c69109ed372e2e0814b093e11f2343c4290d0e19dc21d43cb880e155c1e54dc9851e0da26e3c5470b99371614783669b8709342a74d319a6217226e0c24d062936fe15183148d970c4c3654dbd80360822045c1e11aea022a6ddc051013936e62fe8658955f09cc13f8aae9b6f016c22d86b9196605026dac03d00b6031c6d8815d1b6718542fd4db1835e022a326c27106b6183c326833c811f03241e28041011d36be01d83951abf357c6a44045808a02726d6c1cd01ea06726d5c08b1aea078a6d4c0fb054606726d3c0dd1b4b012c64c4da382a20564233818c9b43032c02083c9011d367e06e80749b3b056c03a4d9b8aae15ea6ccc4cb013d365e1bc859a9b2b344c1c64d9387e60e9a6c8c401074d363e15082bc9b1b0f843314d8b80c6074c0604d8983aa054200cc0191931361e2c082989b0b16142104d8386860302653c1d7194d3606094813101e20af26bfc36d072535f62b580c09af703b40ac4d7980ae0e326bbc1e3011a35d62fe862a9ae7100c2b84d6786e20e926aec2d905a2166a309c3ff1ab9042e045810b0c2617fa6aec4730751355e14f830a9aa70f240464d4f89ea078a6a5c45b028134e620084e49a430db41ca462183a60d260768150832b03ac0dd85ff0bf6180430c86210c5e04e40ca81e1058a0c1c1a983489a2f036c1ea809e9a270dd42cd4d09991a177a67bc6bf19cb1a5427b4ccb82c233da172c1530b820b7a16ec2dd0b2e0b92657c0771a2532862ea8d168d8f019c65746c580aa32822f5c3e50bd51b0e03e8d5c8d8309ec6ab46bb80be348235cc3e71a111ad603b8d3882bb06f40ae407180ce01c2356c0671acd1a7e0de8d4e8d3b0f7c6a9469b8baa339234cc5d5199512f62eb84bc832b01e40ca408f80ee) (ReplayFast.packedGroup 6 0x14bc788c40107493c3e1f58dae919f0d041b248cb919e1344465409b864a0cac409404d809a036404d4f0d89ae134c4d14d318b3a34c2785c5410a113c262de859a9d873b0c66b4f07855216ec2cd44238846393a774c427133d1f0677487b3064e1f02782c325065a0cac3db4f03820e10ea777c5df1dde13da780c85506061d7a764c8671d9225d2496c2f3125929de0448a769dff12147654efd803a084a77dc4d50bbd3be62dd82de9def16fc1714ef5894a16e42e849ed8a8e27b271bc5b91c6d2b962cf8ae49de717040a5847c8e870be43a14ef18d660da2777c4050aba161a776c04f01453bae1bd859a96f700c400f8b7a9c7314dc71c85869dd30cbc19487fc9dcf0aa41a0831684b3022412c4b7b86e62dea772c38d0a1d3b8e17d89109dc30bec4984edf9bb639340a584b89d771504285484590d60c044224ea987e23aa26f5cdeb087d382e1548e0495131354705483585da20d2541c2a9068e0c5238fc07700f22a245418ebb00f201dc38f8e250a2e29f276ec5ad09ae328276dcedb106e0c744214edb864a0c7c46a4dcd8d0a373276cc2f312693b5e182875e9dab24e417a87b09da710cc0194ed18b5e0cdc2f04ecf86022142766c6b708713b2e2de84789d930bdc48445398abe14e434d4ec785c23b160e680f5033d3b0e198818f062d3aee2a18eba9d83150c2844ebf8a8632f275ec5ab0abe177a75dc5b70a5922c617982eb11613ae61798908930b134c26a89849d2b125474a436386860d8a75bce9712a212344a44eb5885212f265dc429097a124c65d8e4e9d6700cc1588eb1886a166a757c0ed05c53ab621a814d1bb53aae06a8d509d530ff42c54b87970e062a753c3050ead3a96146826a8d6f19e435b8e4e9d470e24750c2050a1d3a7e2ce859f10ed3a762af8e189a03016c6804e9b8baa179c3588e4e9d3332640c14e978926121c4ac4e95890e1e12731c49310c936ae0638daa9b4707546d149fb818e27ea5d1c0cf1cc52e6e5cd8ba29b6f072c6db45eb819e17aa0ccc1c70331387e1f68e1e9aa7032c6a94d4781c2351a6d8c03d1b613a4e1f286c28d7709e435d46b980be1ae235ac0370d693a460e88e729d1f07440cf46d989821b6251bc03d146d356e0e98d5a82bb016c0ae407181ba01c256bc1d11ce9127624e8ad69d1b101c27b4e8b85520b7a334c6690d5501ae0358001001a357a744c1ed042d3a1e2cc82e29a7b012469e4e2785460c5a1cbc36d072d2e1e0ab8d7b031928ee20189e983ae139a4eec053025d1d2618182f70e9126ee51d8e27170d16c630d89f702be27a20b8c5b10b5216b44dd416b8c3605ac0b889dc9d0b03842824e838b7e14b24b6c53f0a7625b2740c78f0a721e2a73fc0dd053539f673e884305fa1db273ec2f706061d32022c0d7008939ee2d28c870bbd39e61b88c929cef14746c84e7581fa337a739c3fb09cd39c61dc854c9cdb0b6c169859a9cd3074c1a74e65849a099270ec1f5042937a6245848f092226526c2c01f074935de05880171b31336e214843893f700f44fd45018a02138a5bdc2090a1d022e063808a96eb32cc1cd4a87886e166a51dc1af03522a1a36cc06300ce1b6423d4a39804a005c1eb8449071928de0d780c701190b9e2e082e693bf009400b84c113bd27ee0d78d7693c3008400b812f0952049a4efc4c3071927660b281bd03c9273651d83c513b1272e33a843e8e4719746858cb11a22002409d471d837a2dfa388c00d07351bf6166827b1a011bae0e18e1c8dc304bc0c1467d8cfa27844e481ab13bd19f633e89cd035a27ea33ec1af0352272a204c4090cfa1a3e37c82ed0e0919f65038e6508131bac37e840909561b6a204c4091cde17342db8a390df239cc33e806504520904602467d80ca01843708a2488131bac37e84850d1e02f405d806500c22dec08085430a8e1b6c38b87110e461c742528409080e1c4c6fd84270b6219cc33e845d072237a46c28a3716ea17ce01d85f31a9128de5bd81010dfa1bac38b87110db612943898de919b628da6f4c06500c60b7439483310ced336e2a386fd0dd61b6c2528d850df202f405d80b100ca08d417586f106d20a64271820317c528de37e86eb0db6129451b4b7b80c601840c186eb0db52dd62718a24946f02f405d806500c213a45128a370a0e2d9e10e8a128dd71bf405e80bb00ce01940318b670b962dd417185990dd6139c24146eb82b61bac25886fc8dd7018c37e806516ea0b741988485093a1c5c38987290bc61b4c34a8cdb09921baa5bac2ef0df12d9e7378b668dc3018c03089f9148a0b2c3704b6780ce019403186f916ea17342db8a390e3a2cec5b3851516f52dd609a871313db16e42e646fd93da019403186fd16ea30041658ccf0df12ff62138438940f16ec73449ed80ce019403186fd08f627b45fe8a07167527b6031806708f608a44f687129b5f0db46d74ad78b722b5a6c2c5431cd92b5e0338063085a11fa51cc0bd017616e427449ed80ce018c0308a4113f2116451c468f8d1e019c032806300c21bf423d89ed148227e45128a390596116466786fa940f116438949ed8d1e1bf42e980bd01620194114823b17fe36145fa46fd817a02ec6f484e88dd305ac4f6468f8db21a3a373c16313b91b964f6815f13c1186e0b9816f02ce2b5a0a0c20f0c36050236cc0bd0176))) (q (ReplayFast.packedGroup 6 0x22447b78f2318750c9619283cb1e3d22be45784c509c122be26284af1d2e315c6208c6b18fa31dc6398ad316ee0d5c1e1845b1219225619282fb1e3d20f61b885330ca316dc2df882881230f0c1d8865101211a4e10282030a0e150c28f851b0a3a1a4c41e8032905b131420d469386fa166441482df1a520d32341ccdf036d176e04382610632385410282030a96092c2ae81a704a615c410a80b5017e0fdc20180b908020d342ed850906ea0e1464c8cdf098a1a4c0ad86831bba39bc416882f92da25ac29e8970905b12bc74b86b594861ad45694683840a02d464c8a2d105a22c417982eb0d0520b610188630a7621822edc0bf0406141c1be84cb0b2a166421984c505be14dc0ac83c71d720bcc2ed8f1311aa229c19c8aa68bb7257449185da8d2704b40db43c790ce217c417884310c621ec7918acd18e2314c34983c7066e20b2043c55307fa021c28483731ee120f654188288d0714ec45745db8b4222b446d892f121e16bc19c831f0aae32820ecc203107a22544198335041a2fea043c08704ca16044c140878a6e13142a983fd075a157418c820303fe141c0ec8ec11e16147c28d851d0992132c1de802f06f6166c15986831a5a021a1e5c2f71cf62422043c3190996154c1d685db069a02cc14d8267010e0f2a2edc5a10632080c2658553077a00bc0ff837b0b360acc14e841b099207ec1d683cb108a0b740438267053602cc66f81b7020238340be88df1d2e0bec15883251db2241c1aa85db05711a0e2ae86831a5b28ec273888183aa0b72341c6831cc6098c14d80b319be06dc70688df10ba219c4408cbb9cf621ec32248df8296120a341c41b0d0507660ff82030a6e13142a983fd010a157418c8571042a151c2c08df30996099c26481b3036a024c30683bd004a0dec06081d90696075c6c58ddb095e3a5c0c288de83b307640ea82dd105107660ec8829029e051c74b88df91be26f617d897f85e6241a46fc6451ece21ec73d8f1e909b134c4b0468390ce210c431885d10be3c8c269828918710f2e341884505e621341e58ee2909b0bec49a484585e63b82341c2030c8a19a41e588448cd3080c4de88988c8b2244180884c8c870bcc48043cb880e155c33483ca8bb7175432186450d06176c2ab898112fe3ad44bd48d991b6236446b8cbb11bd2a0e03180bb069a0b7226fc4df029e120a192c9b30bae0c924dec2031d9d269e2d389a6930709a41328093053520d629f8864905320a441a431989960c64126854f0aa60ff41de8dfd06e60dec287850904062a0c4c185471069267678b893e910321ac4408899190222424c1c24d0a9e154c1fe84cb077a0dec1b985091506143c1018dfd063215c47608834913b0cdc6964325937a267444e89831272167c2ab8325051238a241acf1910693dbe4298289113137f618c824d0a9e154c1fe83bd06e60dec2878509040620a4541c025049a0aa45418e050ae2384c2c0809304cd20a617d88288633132c18c49b1935a267c4bf89b3136213542d685571bf90c6612685530a9e0ff47b78085077a00946c18319033603027b8c4cb07793dbe049828d04cd122e24588fa9ed33da448e4f6d9eda12247b684970ee5122e3b6848b11f93db648984910ee13dae4a8878f091625627b4c92909161df26c4c47f1b1211e24d2c5ab13493d9e42982ff0eb93d96059834e9dab3b5444e4f638b2e173a71cc5a50d621b3471c85c89e8b10a421389208d7b3d1435e45df8b5a117c2ef4e0f8b5a135c2158e0f0bbd3b0e05a84ea8d0312b42e74417885210ac4c54411882e1044060459389ae3b0a22fc68108bd12fe2c984be9d871ac43578685190a3b0c25f4f6182660b72721ce430d5d3d7e189836499b3170466c4f5d8cee2562696c4d31c6234b434c46518ca217ea12bc24304ad38ee71d86a0903f134c40f482f8b5a16bc4174f5b89a613543ce4f1389a63c4a3b0c2f30ec11d2e177874a9eb30fec2714f57806210da7aac47d08fe0ffc2734f319e6214227a9c949091e1e0a7a8c95509161e227a7c0bf08393d362198c8e8edf0c143b74f3d9e7a13da777c6910d9a3bba7a5c2850af53d260d882be933326642a0899a9e8f0d646504f458d0612fa7a1c121040e0b027a0c5cd0ba616e42584eef8b5a13547774f3f89aa3af279ec6950d55253e203894e9e770cac192880c9e730d3c18b4f37850615ea79ac55f0af53cce04f80d906d13cc602b82089e5f052c1734f2d803a00c41c64e31885238c24a6c53d12993cae1c1850e8137026c42983271009125624a878e9e53124c24b878890530bc41808828892b12544b34f27850a095a731c85f1cc6216273ece7d05eb21943c782f5120d3c661758f1882d705ac2d84eb7884e2b9274bceb71e4d2f6e63b8bdb09e631f26f4cf271d2e3c743cc8de913153c9e4a5896709122552792c7910f161e3c29e869a9e47101c42b4f21891a216a445c7ff064e210a43dc87b11161344441487b89aa134c43d4835906a214a640c407190114fe29f88629e3f0c0442a4f1d893212343c24f1b8f1212444aa42b1977631442798c54855f0abc15880328ec30be417587609e330bcc4594dcd8956174a640c4d11b9a3202683c05b1a0d3c5e203895e9a1313542d68d089e2b150c65145d18a861742789c4d5124119a633485789247135c491452f8a66) (q (ReplayFast.packedGroup 6 0x3c4a457c2e301f2166a454c0b30699229608982be914712bc79784b891431704758489d84a2154a399c5531a82142a048c7330121225615282a7006521ee155887a91270194541488f9d5a3344729488780a2345a235c46b0d27118c2cd40918122154c2658251006201443494087810e153a442c3f7083921ee156803290eb308c518822517f5126679487830932252a422c8dd067222ca41dcec91b1e1d9a3d3c4d5133d1dae4c287a68ec30bec1808842892b12544a84645908a19123a4c83d1d91024604c80910a9a1cce2648df08e1b1ccc180870c8d2713241c6430b9eda3da214ec5c1086a0ab42cd4091812215a4043824b06320a746f685471c2a14242c6821506150a7626480910ad2021c1258319053a142428582151c2a124e2c6830b99c219a2159c1010ed610fc3398c85056e21ea14ec0910ad615a4043824b04860c6429b8581042a131414e830b04d6080c15983c79cc60bcc08642b38aba3b2415985db05ea1d2434d42b39d92157415989071d92157473d8829099e3b2442183c71e262112159c2b311d20cd418e887b0d9a191c6ab8864856739ec727869b0d5e0cc419a8c85056621cc44242b3856639ea1e3c14b1de611ec21983a685cf28ec27384e103aa0b9a185c4c50a6e020c049809704c218340da850f1dca1394012837501820c2c161855d031a124c3498e971cc60f1c3b04693831a20a417a85db1c9a20ea249c69310510c2e161818d092506160a38184853b02442628087049615a410a85810a6e090c2ae8319090a12bc25c887504d6080c76488290b82052c43982e306620a7434d887b11d21b34323830b063a0c7c42148859da20cd445184d3114122063b5891c90f7179470c89af09a626d243ac091098a12e4257856b010e020c04982610c1a06d42878a39018205240c1483b9cf61a6c17b887b066a20ea439c14b05b920f608c82c28eaf166416f44938eae124c76a47578efe24e417e885489270bdc78043258972377425742b391ca135c471410d920e23ec24989008123021c12583190122143c28584cb021a150c2b88215016a02fc201840105360d341358097064a183426280b9036a0aca158c2b1056f0d5c1ac8bac856702fc15b875705860acc68985b90ec221b441e47578eae344c16182b28eaf16e42e5815903110ade1ba85bb1a260a8415b87a9106a0bfc3d4887310ea134c321875690eb0bcc3aa487385fe20b43af47a990860be43b647a7930e135c4c6479f9eb61e9c26b879e8f4b3a547a943cb8f5213443d242b79bba0f2c15b887310863c4c32142b7856e21d41ab8a2f17d2087c5fc487597ce08745fa487385e621b643d885e907b0adc41ac83506ae0d7c5de483598420d645d742b790860adc111822f17c50ade58482b717cd043604884cb0a1e0c94086406b80be01aa245c5c30b350c962648cb8821b0c94048850b0a6e143c1bf855d06321524086851d0a3604044148119057a048c3b385ef0b32122a419c055071a04b41508d12864b021c048850b0996143c125808310660c923a4c3350e9120ce156801b0042152465c8c5b1c0917be2f7876585da0bfc3b245ef91660bbc3be448b860217bc2428d89091517be34d8e4f0bde10fc46b833911511d9e41882f1116a0c0c3b3483192720bb446943258122143c08680550a16021c041824b0a92146c28f851d0ade14dc2ae8319150600cc1c18375070a344c150812d098a0c923b5c2f310ed0c9644a81b504d60a6c059834d09ce0b746ee817d1d2e20c448389b11e1a2f641ac8c5483b30cdc19a88a4821b024428580870106092c28785490a36147c28e856f0a6e090c2ae831903b2026404980970c1a04346698a83098a03040198375070a344c14e88950bb60bfc34983c7095e3a5c0c688310f561dac7b38f5b063e0c92418c89505f632ea349ca3b1101176e4578842878f053c6ed4325866a0c2c69b85e483b309ac14d80b30d05043604882c310510246043824b0632080c13083250bb63afc18c80870496080c13083250bb6131470a82050a9615742b88215016a02fc1fb8403069a0f1c048810d01e21d8467a85b909960764334ca2d0ca3090411e822b142d0f1e2dd86508123021c13081b7010e0c642b880bf069a100420183f7016a092c10a820304c20c942ed84c51c2a08142a5855d034e063c07d80fd01ea166c2dc84c90996024474c87608123080c04881d98a6e0f1a048c2030cd21a4c41988310a76094c0ec80908bb720a42ed8571042a02fc1a682dd01da03d40db46698cd2224c436889b10f6101c61c40f181e203cc2cd4831906221cc442889d111920ce419888f10ea22744434091985e30d41b7809083b30d2c10186690d260a240ec46939092383c4254651855a0b7a2edc2ad1c0a03f407981b6864b021c18c82050406152c12580830bb61a4c19280330ca2399a192c319010e020c125854b0bb61a4c2848203107a149c2e68325137a20d2457c2fb120d20d61018834864b0c6404380830a96080c2ed824b0d26142441e85270b9a0c92416c2f305f21dfa334c8550512226a048cc2f18762ae461a83e5019602421e5ceb910cd0c96043854b0632385413080830496176c349850906e20e0c1ba882d0aba080c41e85271cb6344c16982cf070a080c4578ddb08fe133c24284c5064a39ec4bf82030cd2) (ReplayFast.packedGroup 6 0x26b241ac8d3127120ce219837c9063170472c417182e2269a3b3c20711491d9649688888e1b0824341c1ed19b1194618089208c9f0a8470246458a7a240a2f7c8fb091223f22edc5d70bb223c227dc5690a9d10762de8eb0878f235c4c742e78a1e0154173434b810a26c217ac1d7062d0b9e4d28ee485633aec2b4810d9c2a153a048cdef0a99005e48682b10402005c0488987098a132c264807f136a0b9446b8def077a0dec29b82b305ce121474b810d11620c043b281190d0606dc0e6818685cf080410a855d09960ef40128085075a131426483c706960a8466a82e709721e3c17a890712ce21340ef8bd886970eb426284c9069617bc41881191d2206da1e3c3c7060224221e3c4c5099239ec34d84cf066220c41508cd511ca22aa159c2510a9d0ac64868017099201fc4cf424f81663d3a00bc091130e131426584c900fe26d4172801705463d0c6568cc71a5601cc08081b1022612e418b831b0662020c712824f068e139c1588405083a02c4472815305c6168c17a865105650bd641a890885673a5c159890712ce248c369869509ee13ec0ef879e8567243c72742b181060cc44da858d0b16038c29b855d0cb6362c033870d0c9e236434d8a38849f0cc47b28885083a14dc2c5855d049e22b4086424f8ece1a6c2f74017812226d4265807f12fe1534399857f002e13142648987078e132c26484c50a1e0dfc04889b512fe1534399857f10660aa417289831c4a0b9c29b855d049e261c03f8ec90bb61914158833106261a6c0db82f50566238c25742b191460ac20cdc1cd02a5005e50b801700a6066c0db4833930e20a2399c50b0e661c2e02b8508802f260c0418a17002e012407180c085cb15043854091899613244c3807f012228c44868a831a761a0c5238cd302260b946748f0b0b7e20ca341cd2b02320a9c3414a83930e243441e8d8f148f17bc466c301119928c64548294921b261c21c4091930e131426584c9148e2c2425c8a8306620a5405780b1016602d47b280e109ce2b4c1548a1711ca3a5c66388a5020206c418d80910a9a15742b485810a120dfc4868975146225a2486ce97147238e434d8675087e2532048c4c50992261c2658def0a960dec29b85410b36168c5d7809112120c0c4ba4091898a132474b8091190e24325d7ce970f1e17243578c85121a1e42541c9870996291c5418295016a2b4c6a082a31e92389a584c9870996291c5848295016a3d945698cd5142d2c264c384cb148e2a0c14a80b515a633246a04ad3803e015c1de85090b021532541cdbf1305291e287850b0b0215341b983bd148702d414a4987898a13244c34a2f8082354a0f8c1f11e6126d62b58ea90a99261e6e489b50996261c51783689473259c7ae8950946322d45ed4a2f9c2a235c2a785811bdd28b60e78cde942f35044c149bd805a36f24dacdc90996261c4de84b9136a0a8c50b85530a9a15a42b58cc703620d941b48ee7068628ec14985810cb6193c6ea848a942f132c663811306ca0da41a18293142e009405e83bc942f02141518c8f0776384a4deccc9136b132c4c3807f130635040298f5f036d26c61b98032935f0bec76b498780fe24bc4c38cad133d26961b9850e933f132c4c7850f06e632e477283bd0242267a4c3c4cb00fe24bc1b28369134a261c4c749a58996260c287850b062616042a681b716f60154772499f817e1a0a4c7c89d131b00740188ee4930f2dec4c18ee5003a094209dc13b0012198a4c1c54f0aa615ac4bfcb7b077924be147826a80ff01fc49784cb1b920da406c8e230a1d25be17d8866925f01fc02784cb1b923cca25ec37b077901fe264807e882f0b8c16f81d302a501fe03f8439054606d415f40918a9a0eb439288e50122259c49186cd0d0a258420b84bc9247330c2f18f0d133d243e3578c85121b22ac66b48e5916222847a6407f898a01fa443c0b31d85027e2d08e9e812305c44d2407f813e221c048807f0872143c0278d771149238e10a8cd891bf0ffc1d348dd988e301c1128a4691a723dc19988d291b3121423d8e9691af154c0f7889c919b0bc445342e599aa0a8417248b185423942456c301092922ae182879e906b0c044ba42e585ca0b7204fc031110e007c048850f0412142429b8f0b115a027c05980b501b222a412884e70a9e154c2ae83ad1be60dec0da82bf19a6165c418848508f23a5a418c8311212241c46c8e7b0d360ce44554831906a20c418088b109a6259a458c2ed119920c61808830915b00c41dc889c915722ac26988ac910f024473584388e93105c774898e8873176c18082f310c902462648df1012206ce2b4854c8123024421c81b30546221c28381b5058106ce04884c5087237c42a9854d0ad601443068d430e6614dc27284cb1b3206cc1c680b306ea139c46e8d131e720c5c2d183251c9a0cc446b8e970e92191445882f491bb0aa44144439898a026404984390a16098c442c58d110a162221cc0910a0e32b429b805101320e34262837f0e9220a41548d130b823a5c21c897f10c9235e0da818c910f221c46b48a5991e225445248db8b7e211643d859a83b3076442248d79a7e163244fc335113d22d629e896e90770dc444a47498e9220ea459cf1d1e3510e672786b10cea22cc21c842706020bec42448b385f60c0442348b18b921abc6428cc30602)))) (q (q (ReplayFast.packedGroup 6 0x3aa62928e03074d2a0e03080dd01811cb62628a82876301e4053800114960cf4396819d860e069c0ce4035818602c46688d490452293c01a8a5103da0d2a034c06903063a540a5815b01c2297c06180b51d4a359c52d8d550482198453285f919a20ec2752c0e114be293406180b50166296470889830bf219c420584ed09e6138c5314ea1837e09c4331427785aa295c74a8143028e018c0ad82c5010a0ff406080c3149a07142a58a52838b0d640df807b04ee02b4678864b034e071419e8a4b060e067274fc07b04ee344274cc23b14a93a56732818d1cca27240a58e9514be0f7c1ee83e314b629745338c230a5239ea74ace6513920f6c0a581471926296c1f5850114c5324e64983a50b7e365c1698e7b84522942732c17f1cc933fe137827514aa33fc5294e659cf6399452f4e7b82960f7c1ee8a5b1ceb32ac52e4e659cca037c0c64e65831a052c0a3806307b62b9c52d83e514ba02140604e079d1e292a51dcd131c0d0ec62838a4e81eb034c02f83dd00fa0ec452a86e71cca19bc68881bf038206f40dd8a5714c6292452580f514762aa46a2ca6102fe351251dc57714ce3b142628a3a9ccf0b5452843b19b4e38441b783dd1cce0e5432c86650761399e06e85131a063264527801d043a08545284e6587ba0dbc68583951ca3144c1178a4f19d2388a373c26d04de09cc5298a510dce299a717c15b1c530d7c0f24dbd87d636f45314d7f9afe2df2711c22314a138661178a4e9c27367c52a4e0f8caa37f65048a509bcf3bf464c463b84f2091431d85629b970b141a28341149a39d40de81631c1204e26dec3e507be297452f8085161134760de81bb1492292c2658a82994308ec4e44be59c4a294a5cdc231149d2df66708a58941335bc41ac21d149d126628d859a892b126424a46e9857a334c0298128807f06ac01f84f31b5511c6236847103e905e60bc8a0902ce2cda0bcc1790dd107660ec88349637033468e4853923a1f740848852878b2df458d83c514bd2df61e483c114b92bee0b0813e95c310044d2852900620eaa55cc1bd08b204fa554c3df09ea103a553c0e7130d2a8e0a584ae8d770b1435d4a2780aa04ba0c2c1851cf9282e7128ce904d12816303872300220e4a4f5c9eb17ca090450649eb846a08dc51342c7858e2a9a4f2c31b039e0c524edc9db13ca274c11389d093cb08b411f8aa293b72ae455489da93c72e6c5028a0a8f7327943dc89eb044a2bea44fc0fb03391ee6570822713c50cde19b889e8dcb0644707461b864e0ca43dc416d8c3605b43724af9895a12942704ae3879e328221dc427091210ea4ddc9bb15c52ba635c8b8095c308b411f8af88e031c045704a8b95162df40d68ae89b67140c2c64a8d835a2a3200cc0af0031126e216849b08fd36c60d581e28d73020c0408de68c471ae43118198828b04440a2849f031136661c58ea09aef09347328269013b036404e4d7583fe374a6b1ce250a9d357e29a8cab0a99355e27981c103c932d665a83689aa70ff42b847e9892e1d323d6c24d1bf10f561ea8dba8f3f1fa408387c887971e7c1e587ac9a9f14d472d82cf0b35352e2328caa9a8703c40194d3f854a0af269bc2030a1522b645680329a6b100c1fd854c85eb074417a49f380b2016c02f89f29a5b10b4661c5c1029611fa22fc5ad08be330a694c4c5033d347e2168dca94fb06bc0d48a7c8eaf16543ab4d1783da0b541094cfd837e034c3084c9387e60ea257ac59f0bcd28de51b8a5095d7037c573cc93003e3262571ca6115ce06ac57a4a3795c606ac57541e7818e06bc51b8d7503cd2aa61128aa899a300e46a449f782c605cc0bb89f699771cfc17d873699430fec72e4c8783ae13aa373c1f30a3e08520fbc1f704a100de01b8d4882db05b430d86e698e70e140194c7185aa0d8253fc07b00f229fa62bc3e307da2b0a62ac0dd06d1311e0de8c4698a706f40b18c479a6a04e261dc0d31a9d30d62a1850a985f07cc109419b81ea066a611c3f906ee0eaa610c2a100a60afa603c0ed02a92fee0e9815697f3052c0c54be9977a21ec66c4be7842208225edc8950066043c15f4bbd874214ca35bc42709121adc21d468385421a0c4714bbb8246334a23ec5990b2e11f25d7c34506c1195e02b834a81ab035432b44e58a4a13925d1c209198e094259dc3eb1afd2c2606f806103ae358a569c3e506de0e4a541c0f51d1d28e60e58d4a946328dc6d9815c8e531ca417d86f0936308a460049ad80c601840c5472d819a078468f8d488e531c9438bc71708121ca426a84d30e590b1e16482c71675269e71785c8934b14a410a47c19e0a1f024cfc0c71b61176e2ea85da931f16ec34046fd80ba1bf24c3c05b19f919360df864c8e47016c39149838076352234fc161174632c434f80110006357a375c0790dd525fe14680c0925b015465c81289247080c135492180aa0e32487c2a7057d24361bf85088d931b2472748f1860a0bec3a8469989a61a62049c0931d4923662a78c8b0a6905360a6847f11be11f2469c14d05c522b643d88a09157050c17148a5870a142215bc2b7183e0d7c5dd48a3807a06fc04548898a4e166a1e3cdef078d0b9e0eb834c80ff16fc2994017899601fc00b890d040609ac28582c30b02048c173854c908b16fc62d8844910b07fc285484d80aa04b23d3cf0d0f4e) (q (ReplayFast.packedGroup 6 0x28b2119ce010a4a388a110c081003e327477041d588e62b9a0a0c3ff08ca1402040c3ff149a237c1d2845308ca11cc5308a4901022944294852514ce299454882210282075452f414187c60502110c0a704e608ca0eac0df19c2340c2864141837a016c49f84f50aea04ec207408187fe0e942398a4908da114c46f851300c2029c41a8a5f044224fc0ea8a650a3a1b1c533827d0dd605045258a571d72020418888db06a108ce5418a54844320d452f83e314ce39dc53281d58442089c5278d6f14a902b61ac81e4814f3ab452f80a707ba29741f08a631612296c0568d4b14c102b61198a511d5a297c05383e114c6075c52b81d514920b3452681d11c1224fc27a816506b2311a053cead14be24fc5268eab1392029c52b81d31492058c0eb8a6309e6073c704823314a20b2c623835f14122952053cead14be24fc37e8eab1392029c5268b0914b608cc528805d037202fc059827b015a18bc2fc8a4903aa298c279835903ca056c76884691daa0e922fcc23314a23ab452f893f04f62c2452d814108a617e2053cead14be24fc5848a5b0466294405f807d00f2029c52e8a4b06ee07340e78a4914ae050422983a4927f034c52646fd8a263aac4e48a4d1612296c7568a5f0466294405f80b3074e0ea46f9801f06e2114c52e83d919ea01f4708815b0292292437e8a57039e075c5258a63097624fa584c23314a22c246cec22913912c265848a491dd205fc6ce4ee99d5a297c5848a49149a075453184f314c2141476884550f1205244aa4ed19da22982584cead14be0f7c1198a51037229340698b0908b6298c0eb81d114ae292c704827b059a01e44c3815b02c236744e44b099d5a297c52680d307be2c2452b81cf14963ba40b186ea9dd308cc528826f14aa3ab452f8a4d07be034c34f89c9046637f2584cead14be29341ef80d30d3e27240598b089dab007c67a4ead9d5627246828a4f04663ab2767c22514a13aae1198e7a9c2703445264d9d816601d26c2c525042935860b389c89677058c5264b0985923aaa2fcc0bf0166361464c4233837202cc2fc8a4903a6075452b8a63149a2c241198d610432084c675801d149e33d40bf8a611daa08dc2788a6714ca0fbc2ee8da50a4a296459d8a5a9ac32c2411985f9149202cc0a38cf50092293c11b822f14ca0cfc52a4b098166056c76789c919ea0124527822f1c2517e658485f91392059c1194b7d8c3e19841cc4b098166084c00e8b0902b633d476789c89613084c00e80b3193208ca2fccd610a2602cc771851f0a4a299c52d8d9d07da02cc6d28a59058a29342fc8a5f1a0a293c5848b7d14ad17e61f6836d01a617e41ca8a570cba073c0eb8cb11c1228e45314ee394ca35a4770c23d14a935860598d609daf0fb4533423384662932659ccb3027d3b5676b814719d63b5410c4ed7816633d400e8049042a3b56527851f046e2992768c17714992cee22a8b3b09b61a2432e4ecf82e62932653c45b073108ce4e482331b9517e60dc827f07da17e422d8a6303a2292c7048079130d17e63918d0100f60034529839b0a263892119c1f314ca27240668bb119d2296c289851f14ce0fb46d7850714b107ce12089c8826f097414c402391420e9200ac1f314a601ec0f68a490466116c53181d708a6144c4438a4f1492116c53181e90052008c00e80c107ea0fec52f8a5d002a32644e4401586de017c01c8d550bd6196409b8014846707cc52981ed149e114c0188029004609e45338233194e298c22d8a5b0a5210041d5423384f2299c1368a55046617e26b5c1d302b135a606e8c990092012c286433f85aa0cfc6b58a5e867f369c52c82db05a6166c52682d514ae0d646ac82c501a60cfc325cd6904290cfe28985250a3e296c533805f07be0db413f83950cba342c3258d11067e0cf403c85dd060e292c56b8a629d9333a46e5c235149d355e06781731aad2dd603282d30b36344c07c8c5b086d2c2606f8a4d037a00646708c991612296400e8a6306da085422d851316e933f61648a57149a058c0de8237043a08bc00c8a6514a229546d380dd1bce326452c8dbd058a00741b682150a26182c52f8b0914c6116c5bacb75027d182e16b82cf0b36369c52c836d058a36f406e8a4d0032058c0de806101ea29741ca865d196204fc09c8dcb08b6382473f829514c607441fd860a859329340b181bd00be0b245be8a5f07be08745288237045e299452a8da701ba326452c801d06da0854289851f072a299c32e866104fe32c467e800902712df65be83311d9235ac7614ec986fe07ec2864ec3845e2952760c2c914913aae6818a4e8283072402d82cd0016344468d8631001e083a005c009001605026b9c5771d5535660de81bf14920b5452b42338a3e299405a80b3015e35644e48a83046629526acc51f04722992611c0e114be0f741ef83e107c6297452d8a6314ce0ddc2398f108bf303744e480e114be08a452885f9184608522fcc0dd139208a452885f914b63b0410a45f9949a03744e48161037a01ec02c80e114be030c05a80b30d3e116c668845314c617c42fc86630ce209e45338d730ae635642744ec1806202d41d34c2387ba0f7c1f08a5d14b6298c2388c22992f0f8464b483581be340c41a4eb9809220d209dc66f0cd6186409d4eb59a063264527801f1d633aa4756c21d14a1) (ReplayFast.packedGroup 6 0x5a60b48513042904f652b800514b603940528a490bf228e430f8661001629440e5845b01fe292c07d8023005a346c006839b0a26083c10b8a671bae1774397400b827a001452d818f14ce145c0528a490396116c01180e502d2002c68d418f841e063c526420f80f601f4529854b14b9063e1d980a51492072c0028a5b08b6008c07281630c0d03fe107818f14ce03fc5288027014e0ecc2f5818f14ce029452481c300f2001452d805b00460f6c1fe84030c222974531866106de116c1c9420f814a292407f8a510596295407f8a51000a296c1078a5707f236f426c43f994aa083c52b8e13031e299c0528a49038601e40028a5b0046039468d845308b6298c2018c86841f384c0c78a6701fe29440528a49038601e40028a5b00b6008c0108027014e083c30486c10cca114c22d8a630a5609ee44380c0841f001452d8021004e029c1ed83df0182297c06f84d8831f001452d80ff14a2145c0528a49031e0b2c0b4418f814a292407f8a510596001452d83ed014a29240e1802300f2016c30886610c1e18d407f8a510a2e004e1078013072905a60028a5b014a29240728021004e029c061893f0182297c1fa83f114c636dc52e40ff84f6063c0028a5b014a0084013802d014e05a410982c5055a03fc21a83f907b60fac060888714c50fe60528a49038601e401180e503332cec4c341698a26001452d80a5149203940108027005a029c061893f0182297c1fa83f10426298c52e82c51b6d04f605282cb1491001600282c5014a2924016821305962942002c00507fe298c0528a4907b6072c1f98a5f127e039401183f914ba01f44c3815b016a006c67a8d60800b006c0028a5f027a32544e4413d827a295401783a7044a2944292823f14c904f60028a5f004e029c3564005805e0e9c28983a5014a2924011893f0332298c2328a610c2a2724272813d02d2295430e8cb10c2618d42fb8a511a920014107461580de059452644e5805e0e940cc8a6308ca029409e8cb102d217dc2728ece833324fc01783a70a260e9421a8453014a292401180e503960f8468d80790016292c52880fb033113967098983047e29642728a648c2700b405386130c2904f60528a4901ca114c2328169027918560528a49004603940108027014e030454180c3139229340b081bd0272261c65880010bee3522309c3e9134a299a2fcc0a51d8117ae5418d9c8a570f6c200840307fa296c5318a5d09761b0a26cc22513910ece0108027014e030c49f80c107ee297a052c0a505b7294416cc21d044608a45278a551ade2722052c0f901ee029416d859a833314ac2cd40a5805a084a011c02d0332084c0528a670046296c0cc80ab01ca029c16282ad05b2144c2b78889114203e452484eb14c628e430f8661194d0b660cc827b805a0852052c199005a084c1398a5504fe295c2ae802314b6066405580a9014a039401682c505aa0b5c52482150a2614b413d89c9078a182c52f427b82ce36bc09c8a591962141c2fb8cd1149d008e0cc802d042609ec52e83f9005e0ab4011427b83320eb4017827b14ce14a46c8427b8aba1532137c51f048229920ccca5104ea294c13d8a5704de0c4c01780270042006c15782d9005a06645318c87086a3acc23a80fe8333294413a8a5304fa299c2a58a5d04f6295c137831314960c1c0108a4d0bd6297c05580a901ca00bc27984bb0332189c333868d076613641b784531e22296a137ca5104de2954053802705b209ec52b8021018209d4529802d04a20a341a642d9804229442f58a5f04f6295c13e8a67014a0394053840314c617e41a8834d058a0ab4526835309e622bc16c8c53149117e613e8a6707fa29742008a5b06de100c531827514a609ec52b80ab01ca0c1c1898a4b097606643138667076517ae13e8a67014e0fdc67f45758382325a291c05b00ba399c52443e987c60fb41f48a5f14b6297404286ac8023072402d893f02c2148c2b385f10bea33cc30a8afb0272114c00480110a02299c5708a5b07be1a7474f851317c9159e49f8d488a47072402d893f0002001c00180390272293c30f861919d21984289869d14b614a4533850187c609fc68843c581c232641e2846d9d7229421e2c0e11932007c6828a4f1bce3aa419f8a5b071f33f4524433b9d3e294a123c0cd02ea3522119c23303822932119c3ed04f201ec123833b0a2e08ca19dc07b04f20fb4123805f127e183c31a86110cc2198c2f880a70d3a329c1cc80071492114c6a48ec902b6294435d8156848f017c49f86110cc2198c2f880a70a261a746538399000e29242298d4902b6054c0ab82ad01f238120f4c93f00be369c5268a590382343a0eac353127e29340e08ced1aad064e14c82530aba0f7c1c783fb03aa29746aa86590cbe18dc332868b03d2148c1228a5304f23a4c2f58567048e0c1c19d819314ae292c1bccad71a9d091612e8dca83d3389410a8a5303d2088613c824483ab144c0ea89c9044208ce7648a50844336740eac0a7149a006407a8a5d07f62a0a0a0c0df07ea029c00c8655106a2942040c723072501be0538081003e088453280d101be01bc0a081d5030d034600f807114aa1b9c52680d106ee297403e837114b20de401780a714be0f641e283dd0466298427a840b0e1e19ac3318ea1037a06ec52b8a491496184c23981591c16))) (q (ReplayFast.packedGroup 6 0x15cc0688a510a82282a068c25307b600344e4821f149e097452981eb0c75020616d805d051e00645328a0b0a3e299c04080e514bd020602e801914ca00344e4819314c608cc1228a5280bb00645328299001a272416c8a511b961504674402180420174528800d1392020414a825d043e293a040c01914ca00840388a6700ba294428b8a5b0a2637cc2a840718b020a6a010c05d14a2144c00c8a65004216042c28a6714be09f428b8a5b014e0fa400689c900b201c46f983ff14ba298c03e81d480430a6402e8a510a2600344e4802114b6145c533821f149e097403ac57107fa154a010c0190a260174528802114be029c6f9807107fe01d42008a6680eb298c52e83dd00fa00344e4805904fa0752038c06700e20302010c513014e0084533851714b60fcc356807180560e9a02ec513001a3b244e4401983e60036771807114be24fc5268019149206f402d807514aa1b9c02e8a67001a296c28e8e771be6007c0688a5d00e6298c1f384f30c5238ba006ca4d003229240b1805d14ce01c452f8a4d01ea29741fe801914920014053800d08a6116c531808100f2292c74784c509c502065268019149201c452f893f00ea295437383df037a016c6888d0b0102091c6918a510436293a040c07514aa1b9c00c8a4900b629340de807114be24fc1ef86630c52003422d8a6308a6017453380f514ba0ff40538e2f09da13a2006ca4d003229240388a5f127e01d452a86e707be06f4502807514aa1b9c00c8a4900e2297c1ef8a4d037a24fc006808080df0f7c0de816508b201bc0068a0480bb01d452a86e700e2297c49f8a4d003229240de805b07c615dc02e8a5b028229840b28aa908b204ea0a0ca5b00e2297c1378e2280df0594164405d80e2297c1f1807514aa1b9c49f8a4d003229240de805b02c60d7c0378a6309e60174314866300f600241118a53188e29441628c2e80eb03746b78c99149e007c03a8eb114b501d61c780198032297c038cd05149e0f14761405d9c2638a200cc141149a00140538019038206fc0dd8a6314ae292c239847514b603d452e83fb1a3a0ef466f83111cb10066053805d14aa037400c807500e2298c1fd8e0e80eb293452e80f502ee296a038c05d14aa0064053827b14ce01d403883771d5211b203ac3e1099e017452a8da714b203741d5893f080a05042298a5b06da0e4c32e8d0b0d1219bc26d840f0abe158403a81e902fe141438c427b87fa2a0a0a0c005014e05640a9814114be09ec52d8a4d01ea29741d9805d067e29521d9ca4d014e07040dd8a6314960fec39684e2828309ec52d8005014e0564732817f14c2056c526814114c607042788455067e2954709835f03ca18b46858d7e867f0cfc6fe427b82b629340378a63038205dc5758a5e82ef017452a80dd1d6901761d586e70502293449f8405000a029c13d8a5b06be05dc0ad817f00de079453185050c520f8402e8cab02b229741f3852306c21c1a02eca4d06be056c0f286290dce0a040a5847708de0ecc331805d1cb629421d9c07b00f21c245298a4b0d960d820bbca4d127e101400280a702a611a42398a6114c614140bb83e10dc61b7c31943ab949a001427984f51a8a298a13dc27b02fe348c70c427b9c46293407a827b14b90b260de8459010109ee0428061000a08bc52781ed009200cc039837b19d639b40c3426f949a03d452e826f02fe292413d8d0b059229541d58a591ca20dba1d5c061000a012c1a581ed1c310dbe1ef8d20859335bc67e8a4e84f709bc0bf8a49149a03d452e8085014e09ec52a8a8301ba35bc6f38e03149e144c164860b14ad09ee3168a4d02fe29240de815b07be017c49f800504e60d7c7178d1103c213cc03c81a71c0e298a137c3df1b3e01cc1238a55003a197c1398577042a1a2c2898562848f0f7c730807314b200741b682150a260e52107c3ff038a0eac2388214838b00c410a418f82e603341628059000a029c0c78a55038a0fa40ccca67048208d45328a4f0a3e33a20c7c2811d3105a66d18a6281ff00e41238a4c81f737cc2a640e587e21532010c02114aa299407280df194103961fb8a551c46029c052c51f1ca900865328021078a147c73d89c88047107c261842080430fdc532857f0ae1004e10982d51492059c0098a5b042a144c053826f14ce0fa46d780cd1499004e6c28a651ad207ca005c9c900262a440538d650015004e0328e7a8017328452a4005814e009c010802f000a296c07f8a4b00160f6c1f583e507be298c52e8a5f077a1044748400b8016298c07d801301fe292c0028a5b014a292401180e50036008401380a702d229546b88a5f149a06f434f89c9150603741fd8cf514ba056c03e860682d3063c71140138016298c07d80a5149205a40528a49031e294416580a51492114c01180e50026299c10781988027063c528800514b60294524805b0046145c13d8d111a1618c4009427b8016298c0108027014e01f452e83fb04f5063e07f8a4b01fa00bc00d8021004e00b410988db042905a60de8a4c827b141c53240fb8042009c05380c3127e03041fa8a5e801700b40058a5101f60b1410940fb8016294409e80a51492072c0028a5b08b603fc52580fd01f6008c072802d1472187c33081691a3600341cd8513042e0b5c2cd4169805a05a209ec00b14a200b452b85f9027a) (q (ReplayFast.packedGroup 6 0x31a1f2c5591e6d082e175820a87bb0fac653406f81a601ba1edc165157103962d68efa81ab0f8c06a40c58b7a039201bc0c5006d0f5624f8d2c87a316f45de41718b8a05c20e6c07714fd06960e681a481b7036c1ea43c5855a22ba1d9c59d1d3505c62d281708763170426f427584ea3daa1d7c2ab1c090eae4a9896309aa25720b1c1bd02c60792063c0c71b6106c60e880ef0362067a1c9c5951d0d0e3e26a8ce4826b04d45b74377832238c219fcce90a150cf6330836e8283155c0a0433b842207e218ece430b910c360c886bc85b70d5c35342d9839e068216bc4a11c6d0b362a18e6e85931564793427d8b7a11fa13dcbdb0236334a12dc32f011218fc12d42778ae2153213ac2750922125c4a442758f0612243c2426f8f4a3d444a54259937a2772123c055089a32e4096405985520d0402c8ee6848b387417142399ec60af2119c599085e10c4647850f088e0b020fac55f03e908c615088e4841f0d041548dd081a3052c67180d110f61c320b3c6831b1d05860b3816084170bb43a541f599ce17920f9ccd703d71b343238685097e0c320f4c1e90f6e0c743da41e9864e0c843e941d580ce20ea0e0c59f1bd5067651a83c3146506665aa8b5a832f065c3b182ed0ed9065e17f82ef114d064e6cb83a4831f0074016812882f30fac22d839a82ef0ccc19c890882eb03cc76941738aa609a41fe83d082d31e9c4dc4167845627aa0b0c9eb0452087450a415f806209420a8c24d04d105062038578827b081c6f0413b8a8e1c2c6f64127851e163207fc895058103d66108d8e81cb0e8429640d180a601240c440cb85423362056c2a111ca3aea053c02f003e049a052c105020e1f1a040c08115ba05bc4fa408182be059c4f3407183a23d62035c5950b320b82034c87705f21e6202ec8f11d9a26ba02cc5bb199e0b84349819a8073019402e403593ee05e2010c32f0ab6096200cc55d0a9d00562158592802709342a9400787c2032c1e184bb032e189c31286670c020ebc003808c802312ec4be400d81a63632005cceb03da33a414c8f0b00ae334c104400580a20d2a001c31319bd000600689c91cf6000400689c9000601a452b4003800202ac00689c9000600146e540018016295400689c9044a29440058a55000200344e480111735002e0008019001a27240708a5f1cf6002c52d83e107c6298c5338529041d002e00683df07d6297c0058a62802307b400689c9042a004452a823f14ca2ec428f8ed714b5004600c80a701c20fa452f8a6707be14a452d4005803207b410a85bf016202bc00689c9000a0b3c51d823b14b2004c52a4001803202c4057800d1392001400082d914a2000c16782d7047608d452a8a4f03da01740098a58800700845248019018600344e48213043233ac52782310472295453280e10a4a297c5268a5b002a1a7a000c02114920064061800d1392016452b81c9149a05840008a51059a08b410f8a650006293a000c01114aa000452b800d139233ac5278039003200845248a4d02c2038452f81c9018601646178a531d3e17d42b34011800200344e48231044a004452781ed14a1004600689c9044a084c528400194ae00d452880110012000416280211492072400c80c3001a2724526816119de3522008c2c5004229240e48019018600344e480590cc6344431486190022008452481c90032030c00689c900b200140538a5f01c2293452a8ccb06b61934525819d163501760f68a3a802300344e4802114920b140088a4c8007017433189870be2000c6a4405d8032008452480c3001a272400481390a0e32c452c85f7130500d6010820b05b9008600689c9149a05cc16d8035058a01743248a4d001a272416a8d5914ae0d640108307067a01a613f8198804300344e48021149a00d416a8a57031e294c70a8dca806b00d400689c900d2294476485bd00e101a6053800502a200d4006806900ba33cc00c8021149a038452f803508a6030c00689c9000a0f7c70f8ad314ce29742a58a5304ea01ac0e0816880e301746798019004200d4229800d13923b242898e5b08de296c611839880d306342348a5a80bb00d400689c905b2294476485bd00ba298423181f50426006401080e114be293401a805d14c2119c53184f305b2294431480c3001a272416a81731ab202b452b405d806a006400689c905b2294476485bd0be2293406180b1015e00140ba80ff1306293c52c8ceb03da0b4c51d4035801a272474c8005014e056400689c9006a295c16a8e7a806b0064526805d14b60014053815902a63a540ad80c3001a272402c81bf006a294410f8a4f00d2145c28a8a6714ca141c52c8ea5130629742fa854b067501a600c80c3001a272410f8a4f1b5e08b409e8a58806b006452681bf00ba296c00689c901c2297c00280a702b2054c74a815b058a030c02c8ec90a260d646d7806914b2297401a82770be217d453386490762140202ec005014e05640a98e9502b6006405a800d1392359c02e80e31d4a39d202ec005014e056400c80b5001a324c4e440218042295200cc019004300346504019801a272452a801914ca008416c8a510a4a3b22010c021014e01c4529808300b901c612180710042006453280a705b22944052855480e30084053808500bb195416d402194b6008400c8a6500ba0204038829b14ce) (ReplayFast.packedGroup 6 0x29bc5b181810aee2b6c4cf835f0c82180a09fcd2302b635bc3068d1702f605fc15b8b17158a31345e681af114500f669181ed04260b146b7860d007a17fc0458253027e09b40ca8d1702fe31341388c2c84db09b41398ac718da2f446da8181163109b66168bab15660604280413f9ade00f42ff8049193233a403080af03da084c741808b01be02d40598485027e04cc2ca85430406153404284eb0a0a09b413f8273183509b6634845718dd04fe67481ed04263a0c2a1813e832b2da41398b46827f121401e8049193233a403080af03da084c2df80df016a02cc2a6808501560b4c5b4827f169d02ae242859b0ace181a042c1ed042633a42df8d231a2e0b3c04281868153121405782a90b36159c047cc5b1d2e221c282403d99d207b41098e83007a02a404586011ade348c302860b02fe023a054c04903da32646748d2304263a0c2df803d1a7a3354283815b01be030c0598d6f0c1a04cc2a88d4f1906022c30080a904f209cc5c48aab181e2e9460581ab032a28ba054c08f0302334a047cc4304da3062045c04903da084c69e82a119d216fc1ca8ba2807b02ac0548049193233a469181ed04263a0c289815b058a037c6b7860d04a600f4045808f04e204fc271831117ba060457b850701ce2f2419e81388623183469180491932037c0f68213058a094c2718ce90b7e144c188818118b20b3c1ca4311858a141c1888db502ba2b0419ec33d0c3d0c460008b1306220dba271cc7917ae2b3c0c08db5164104fe05580a902b604fa047cbb309c61842045c03d19d2348c0f682130152144c0ad82c501161164272408b84e600f46748d2303da084c12985bf058a35bc306808b059e023c1ca8562811f012464c80af03da018467482131d0616fc6a78c5b059e159c05a8543095e130c25e854c811709cc13f8aaf174e307c6da818115fd00f66918253015235bc045827f04e6023c01e8d1702fe307a01ec049193233a40308d23015e07b41098e830b7e056c6b7860d16962d0c5978a6b03020b3c6a78ad90ace316c2a1803d035e12bc2768daa811f022c139827f19d2348c0f6821304a616fc6b78485011e2d0c1678187072b02142a6408f84e609fc0548d2302b6012464c80df1ade183468b817b155e30745d38aff09ea00f40d78daa811701840248c9919d2348c05781ed04263a0c2df8d6f01162d345d98d1702fe0b4c638814b184a310c2cd83590729022e0308049193233a469180af03da084c7418253015602a42df8d6f0c1a09c40458613011e345c1698c7102962efc2cd835f072b150c62d85ef120d023e0248c9919d2348c05781ed042616fc28980df018618345b98a7916ae0b3c6a7818708e602141b5837516da06641ca808f16c1022e0ad817f03022ce453c8adf007a06bc1af808a8c272de468b8c588c23310c55d8bb3030236d4586460b9ade1814305460199d207b410985131a46056c6b786010c0a1824305cb4104da2d32304c4850092326467481ed042616fc06f80b5016602bc691806105a6052c2cd85430c0f13ac62d85051d2d18166b7827f04f209cc59e8d171811180605580a9027f0b1422c8b7d027d17fe2ff8c3104f230322ffc26d04e630522fcc1c31a9d1396272813e87bb072c22d8cb307b917de0de81c9177101e603c8d06810b02142cd837b08e517c62f285eb00de318c1e48ad48bd731741e48ac68bcb2f241e48a9c838732246fa40d387c6016c03c81c301d603a44c380d3175517763fc87f509ae1fc2008cc2d185230fc6198c37171e0f04008459d86be314a2b2c3e304e615dc2b2439798d20e5c62f45958b8211fc2cc856687030e0430b44ef98ca15dc616445788ae13bc43e82fb1345164e1418289104915e61b685608ae72b2c58e8db517a5159e41888ac8ac72adc5d68db5160d13ce2798bb28ac3017c1f68d0c8aab11cc0c345518b7e0a84170452b88562452291c1a71d1d145e042827b0a2b0dec327419996aa066453883c916d50e562ff86051a1619c41ca840b16ca13d45994165837a059409c45019b6a2c0a063cc2d17562e3455984f5018d13ce0378c3086b713cc22c835b185513ce5a884591895103e1f18577081d13961f68b7c89c70f6c22c8b7c80db05ec076806d02a5137e0d78cf089b7111c65244d993ba289c28744bf8b76391a25dc3d71b75128600983fd1b85125e191831f0f910bde482897105ee218a248c5d50bb223da1fbc3f70376070c59643f78e3a2ca219ac24b0a9d0716754852503890c466dc8da081c3073c188889e8047161407083f70045041619a81050fad11de26984d112b511ce03080471a8506b618f87b481d30f8c6b940c9807a032412a80e88217074c1b28d3a81d303a40d6810a834b06940db4471945a06da236c59b057e03cc51d407b80f609b4688442181c21082232c4531166259c247878e889b01ec03b8aac886322cc4ac441f855a35b2200c24b03f10fe619b88ea83e7134c0f940db81b609aa097c02f003e04ba0f9c19103e50fd642087d7021223ba19ac7cb020b0cd408287de87d732e4513410586721f32081c3eb0f3e0414081887687d71e6439f81090eb90cd619a83330fa10fa676c889887cf0f9c42882f90ef50f9e17982ff0eb5077e39d87d903be1f8215cc67b057103de07b8d6a823b1e9c4d941118222047401940c78376))))) (q (q (q (ReplayFast.packedGroup 6 0x1c82020c15b168e309c0bd83c913f62c0a007c00d03da084c6b78ce91d06141c2a18f0b008206fc0078577168e345c60d404180e2012464c8ce900c202bc0f682130b7e037c05a80b316660b4c055400f801a01c40f6821319d23a0c28384f5037e003c5ac8d171891003e1e4894309862592006c07700e2121402481ed0426348c6b78c9919d216fc7418507007a056c16280c300b604cc0068bd117562f041f18577079201042068d5101a619b40e48b830bfa2edc0468d4f034e070c0c3400d80b601dc0388485009218340f682131a4635bc64c8ce90b7e3a0c283803d02b60b1406181bd09ea01f400785f109e6317458c804101e20d7c2ce89d901d618ac3148b950bfa0034046852318dd003e30680491932030c0f68213058a348c0ad803d1ade33a4741850700fa01c427a81bd0266016c03b83e3130e01e4331860f001e17ec314866b0c7230ec4ec81a700f6103c581407b83da084c6b78ce91d06141c03d808b04a636841af8c2680f7012430681ed1ade01ec133820880f7348c038848519d207b410985bf02b635bc30685510bf22e2c0638255044101c601e80491932348c06f80c31ade1834042805b00e201ec0648181158a30b45e68c6d00ee06f41af84ef07c633ec12982550116304a064c07b00e20214024860d03da084c6918d6f193233a47418507007a056c16280df0186150c78580c9152a2b1c5598001037a315c2bb80e702ba261c398861d089a0c042f4808b04a60a2a064c07b00e2021401e80491932018469180af03da084c0ad82c5018601dc0648af117a2039c1f189870392072c5db8139179d032603d8071010a016c024860d03da084c6918d6f193233a47418507007a056c16280c3037a01f458c8b0f16060f8c1e48041195e094c12a808b15f901f60de807701ce28c44c383e30bd501ee03880850092326469181ed04260b1406f8d6f0c1a30ac5618c651796060458a8db504a609540458c1080e3012464c8ce91a4607b41098e830c1a35bc06180df058a16fc01e8507010a01ec064851302b6035455a8abd152e2b3c000836d037a0fb41af80e702ba01e44c38c470c3e2a1403e84ed0cc22b241cd817908a601c456640d58092326467480611a4602bc0f682131d0618346b780c301be0b142df803d0a0e021403d80c902b601dc06a8af317ae039c1f68987039617dc5ea8139859e159c44340d580ee348c0ad81ed0092084c1628c9901be030c6b781bd01aa30f458283ed154d035603b8d2302b607b40248213058a326406f80c3016a02cc30680d507da138c12982550116305a06ac1bd00b63404331898708a6116c31480e7027e2c7a064c05b02b6060461b8c7917a62b2c07883ed06be06f403b866300f234043148b9708b607842918c7480f70f7c042805b007a012464c8ce91a4607b41098e830a26056c16280c31ade18340fd80c902c6079c1b783dd0cba197c6858cb10c5e17a4345866f0272060456a8a991382270c1af857701aa06f40f0828b00f6008209cc5370a26056c16280010a863c2c073815d02722a740e485770aca1b244b841e782c607b430680490426348c6b78c99018633a4289803d010a0324741815b058a02d40598abf15822a4c0c085770a863c2c0f3873105f6334c37a416383da183402482131a4635bc64c80c319d2144c01e808501920f7c05785bf02b60b1405a80b300ee06540b1818103ce2bbc07389870392072c5da8bc71a9e118444341e787be016c0de8d010cc6261c229845b0c52039c09f8b1082c70f7c099805b02b60b140308595178a06f4680866308b618a4630813f89d213b41af8162819303240c08c43175a2adc61481bd00ee15e2064c15b058a03240008a8f15620cf40ae40c987be01dc0ca8ba9160206f45534085807a012464c8ce91a4607b41098e830a26037c6b7860d019204fc0428b2f14d62d245a5818115b2141c0d78b45145e36e41b740858092326467481ed04263a0c01e80c9027e144c06f860d0a0e02145b9819994f22d840cac3c900820db4329836e810b01840248c9919d2348c05781ed04263a0c01e80c9010a06042a18507027e017c2df815b01be030c05a860d07da065459a8a7315ba01dc0d7835f19e22d441678d4f0ace316c25784ed0986079c25e8198832b032467481ed04263a0c01e80850a0e3c2c2a1813f1ade15dc0ca855106c20bda0cac0610092326467480af03da084c74185071e16150c01e80c9027e16fc06f80b50c1a0b3c6a7856718b612bc26184bd0332250a042c13f00be012464c8ce903da084c2df80df018602d405980af1a4618340308a7516f22dbc59b807707da15dc0c3847306be065416780851a260f640cc88f91de2250a0cac55116a608240df825319f504fe02f8049193233a40f682131a46056c06f80c3016a02cc6b7860d1a2e05ec0bf8c7102960adc2838f0b09d604fc138827904da2b2c0ca8ad484f32c9c0ca8b1c84e32f4c0ca8bdc84db01dc02f81af04da31fc62c8c7907c233c2136c05f07da06546788c50832b15dc482413f98862eb455b8c37183e2c1c1f1807709bd03266b78d2301922d1c0bf8c2c8193348c0f6821302b6183409f82531a7a022c15a8cd5032a05ec0bf8ec5162e2b1460980c9172506565378255167d04fe01e80491932037c0618d230c1a04fc5b28b691666) (q (ReplayFast.packedGroup 6 0xcce79d888a862310cc78441eb998e03bc09440a9815224ea0c8c32306721a64269819103d507ce19181f285ef0eac26984d712a90b0646282ed120d09a62b780c082ef09a4453826902ee2352134c3f906660cdc46340b784d202dc41b42b98f520bcc17f874c856f0bc41828762855f0bbc462428b823e334a030c061139a0f041e489d684ff0be4177882a84d30c7c195880a84cb099413480d9053509ee0c782c084f303640504025804a1652138c0250acd09b6012851684ab00942364111804a0442119c0250465034601280d08463009413d40ad804a02b207fc02501fd05d60128174844300945f441e7804a35f2002c0250009078e012865683c3009446d41cb804a25fa0e4c02517b50716012834a837f00943b341bd804a08c20ddc0251b0506be012888e833b009444a4199804a10420bdc02510f505e60128ef082cb00941574163804a196a083c0250d65037e0128c8e81a7009464840c1804a0302019c0250065032e0128c5a8193066c17040c78c361f64197880c817b0bec42f40bb8852041c15c8f02816f0c8418f87fe81630c143b640a9929e252a047c02d1ead02362ea85d712c5000608484d90001019e0518e4b009e143a032c46508610066121801880c306744ea4025817602340128061011e281c6568aec80c30094033806500c202c471e80a8816301840328067004a02c47a0849d015102c605b8203004a023405885471c7d02de03386ef00c3019401280611c7a1c4a030c025140e1024030872881531bec17786dc80cb02a4229806481530094064808f011a02c41018e3e811f019c36d82f90de1019e01280c7199a019638b802480c7163c2c889a680c3133c05440258e4a0c1436d82f10df2023403289ad00c2018c0c1806706ca0da405e80251b1e0d0470a84c3077a154a033c4c513c1019636d806700c6018403284af0315019636d82f10df20bec03280cb0de1019e0b18067011e1b7406982fb01be1b52047c08f0e520bc408f8cd30df5023e24f86d880cf02dc0b1806700c61b7404780d282c7058c05b86da82c71b6c229806300c21ca408f8182827f2fb4520821f180104e611a822917c5039e5b38a2481bf01940318393116103564d88a4081a70bc437f83050dad03262a389df0a11031e25689ac816f12a44d640ab93c606bc4ed4099813209aa054c06700ca018c1c98dda811f170424d408d811a1c141808724811b0194031868f07263c1c449408b85520d32042c48917f901f62b8854e80bf047c161805f06ca334c65f849f01ee0da403dcd6f030501e62cb85991cb614ca02fc11f19a60b0c6608e5700be02bc05b8d030311017e08f82c3197e16642288057054e017c639407783ee154a038c2f10f9d01be470840711cd017e1528cbe80b707b4285401180221c02020c7f30fda135c3fb4011951606bc0d48a7a801f130421b400d894a328a004c061009207b464c8213015e02d400481c50a120dc443d8567074900260f680490426326467485bf0a26348c0ad82c501be02cc0578d6f0c1a0184004851f001e01041508cd50ace166c641800d110e38cc02d8cc708da145c0c083d9002208f45bb8c6b07ba31f202dc049193222a42a8401180222d2a006c1ed042601040068d2280830024674851f03da084c7378061009207b41098c99015e33a40048d6f0a3e142402085bf00b6365416783610871016e030804903da084c64c80af19d2002428f85090082348c2df803d070621ec2398567030e130c2574041870a2112007c061009207b41098c99015e12146918ce90b7e002428f800f0a1200f42ca80411a261552020c48510f60ab46518187114a27742628e96807b052c5ba400f890a16fc06f80af00c20a842b3859b1946023a006c17b19a500260f680490426326467485131a46056c06f80c3016a02cc0578d6f0c1a0184741803d0a0e01c424286090b2a002402f800d001e06640208b45166229b42bb80770aea13ac5af404186de06546858a6b14d219bc27a840e801f0f7c162806f08b20f741cc8d0b0cde0104205800f0bc9010624284ed09d22a6c0ca8e1a801f103c2058ba907922a3a006c0af090a16542df851302b60b1406180b50166003459a8bc3152e2f5c22c836d00ee0fb41ee85610dd62f542fb8b8509d2353c4c780a915ad003605784850b2a16fc289815b058a030c05a80b3001e0034274898f0152010422c83db0c3e19841cb83ed0e223402020c51316e629cc5ae80770af206fc0dd8b5106f22caa006c4850a0a003422a8954801f0b1427684f109d200365b88c7b159a11641f680771a010026030804903da084c64c80af00e212146748e830c12165406f80b5016600245e5800d09da13c42748c66801b012464c80df001231a40308ce9015e07b41098e8300e218242428595016a02cc00683ef09d6319a006c049193233a469181ed04263a0c038860901be00245b18bcb037a1834561807700b600f42df815b058a030c6b78d010cc6261c03c862901ce2e440f189d9162a069c2fc835a8013012464c8ce903da084c74180710c1218346b7803d058a037c061800d14de2a545638ab300b606f427a8c57081e19bc33586190cc600240b2400d809232646748d2303da084c74180710c1235bc283803d01be00345ac83c916662da4007807709ea01042bb80e90b16) (ReplayFast.packedGroup 6 0x80c07f811b1cd60e0c22640ff84063cac07f44538202114c21f40ff8406392475180fe88b3216c244885888af18346d3826a88233d14208445386fe39aa228c0fd01be142a12bccad1b7e07ec12b444d833a0af2223c4b91b110f1e1c2819c86430ca419387ba83db07b44c6427386420f1a110c37509b503de16880f682e705cc2a741cf8b820882001c1cf0005071e15086e881d309cc0744007838e001a21bc2a111c5073638f81cc84672a4411941bf837e048221ac0551b0110c6603890f02a90e9633a83a4885f203c19787da882b16f420a819c8857166c6898447124110561d08534882314ac4894125885e0492186c42b09ae0c32207c365081b2e1c0e9818a87db0fb43d983210f7d102e0c680ed031510260758622826328dc53e8a8d16fd038607081cf02620afa1fcc10b06ca075c2414121857a0b0c090819c87df075c0e9847a84f70a9413d43ed865e0c8c3fd43e1870a0a9409243db833a049415f43d38b0e39e429843c7865e0cac3df4343868605e21d8ca910a6e2294284852f042201d21d7ce810f190e6607881288523072c1b341158a660dc42974039885a2a441d78038818b10d408a4039807201d61c280c480b701d42a7400b8016016c148436f81660a62148c5c512da14f44b5424f82162eba02dc05b0542093c2df8e050072344c26d8cd2849f016c5488185837a363a062c38b0791016e00582fb0a7d002e00584c1001614dc02d888509863724062858d052206a41028b0b007232e406dc1c50aa50316005805b0b8a005c29b84c31b922a4420c80c50b12036c1018d0300720fac0f385030309036e06d8510818b002c20c805b1b92160c0d48b0b0a9d016e0058537018a093c45a839900b600c4017801f042a142c2848def06fe15342b583c70aa6233c4a684930412160c69d82951a5213ac713836f06622e8c2428e390202272a02dc3990a6e016a1cdc4190826362a1ccc4c30015093e7858ebb049e0dd43278ce2849f14dc261805a818b002c062814b0732093a062c00b152214dc1cc850b037a14dc28585c103e203121ccc53707b614dc2e083e11522105420c8dd500b603041d083b0870f242c2ad880e83bf2b445cc81ab17b106be2b58e5c83131764477414d868a0e6a0a2c34506c9049e0788188822b17040a6405b8a1235e4285400b8016016c180864480b72a4429b8145114a016c03fcd8f19a6045406f405b801601fc02d81df024e05140d78dc90a6e142428581f1137a394c0a980bf1cba1cca173c42d0b3506be29b823102d6113c28441458b8a005c03f84cc824f016c00585c5097212dc2e08537114a2a446e4812708ce11a40d4803900ae06ba093c0c50a160a840f8405b8b8e0b9c29b800b035200e40a28dc900b6138445a82f7024d0de66ae836485cf171429b800b1b92016c25780d78892142202dc16701ae016a03fc07f0016093e18281de8463348c730851083bf14f43c540fd8706142206bc1f10a1501fe548803907060e2403f85c5098e12bc00b8537035203f406b814301be13640a285c5095e063206bca910352061c06b810f01bd035e0c384c704b2062c64c80d71ade002405982dd04ce09341a641a98a6e142a07ec0390a6e03f40a2cce11ade163207ec5c5002e00e4548838301fa372403f84c7095e09640c641278482290207ec2010461031619f82e280ff2a4401c8383071205ec005853700b7238c01ec05b19b100e629b850880172a4429b85bf1e163aec02b8039024e00e42e280171e163aec03f803d001614dc6ea864f1cf900f602b85bf152214dc09380570b7e2a4429b8f2d071a12bc1b8853300121b1401e818880ff00e42e2800b1e163aec02b85bf002e2a4429b8387070612bc74b852f02f60844004803309c203c47028b7501fa01fc1cc8bd916462e640d481de80ff3c2c75d805707062a442df8537007214bc10880330b8a0e1c257800901e22dd40c440398b8a3c2c75d8057152214dc01c807f0a6e16fc7858ebb00ae2a440a580c5114a10b424f8d1f02f63d540eb8dd0818b052c2e280390a6e002c7858ebb00ae005c1c68dd507a20e84705800904fa0c941738dd907d6060a005cf0b1d76015c2df8a910a6e002c0628127914a14bc10883c8818b03147858ebb00ae16fc29b838d1baa0dc42998e050c9e0b3c6e281f0818b3c2c75d80570b7e2a4429b83830a5e084401980f119a608241e9812680173c2c75d8057002e2a4429b8039001601fe03f88a5085a078203fc5bf071a375425c83d1018a0e841bc847880173c2c75d80570b7e2a4429b82210422002400588a5028a00ca005cebb0b7e2a4478580570a6e08841f0838d1baa0e846ee807f0b1a049c14986c5001501fe12784e680732a447858ebb00ae0e0c0bd85370b7e381414e803900fe0b8a1f1c42709aa117c33b81010266060a1cac35909f107a60f4839506460cbc404419b83360b721f0c56d074614b21efc3cb05fa21b21eec0b3016a139a1edc5690b0d0f2606581e08783379436643a586fe2ff21cdc14705b90e6665285b107950e5e171835b8542054c07682be824b04941ad40c98552032418b4395865207a21bcc52904fa053c693436f9d0a10642c6407f88de01fa1b6c0ef03450d7e15483411d8e3b9a12dc55b04b50d6e08a803286970ab4455433d878a105a19cc17b0b35))) (q (ReplayFast.packedGroup 6 0x15a446c40c398ee02463c68781080e1e2203fc011043e04c2003c00700be136c03f850b0586001c54883e10a1d01fe003807f00ae113c6698cc7057e2e041e3407f8a1201fc003809100be130425b80651e1633a406140a39956385c2a640918a8e01fe003807f0146015c04840a38a12141c003805f00fe10c457480f70a9208cc100820701460f6c1be83b9075a130425b8065006a03ba07bc07f0406001c02f8431098e33ac03384c101ee173c65482f7006a1d143b1878114ee1cea07bc00700fe080c2a18ae90402081c1ed823300be130425e83a906fa0eb42638431090a112c0b680ef8f1a1e043c4878519021e1a03fc00701de2a441c2807e81df001c0778509054215241198e0481df0a846698ccf0b76110c2cd40eb8dca2582073c2b701ce1e3a048cae90121039e15b82ae81c334541b440db995a1182066c40708e5030e27082f701a90246100838507b5020e057829880fb036c2874015844a30e2003c00709b613ac003c07d0a160da4003828f00fa005427883650662020c2ae8569012212d413a80351e4902460618f4117ee130c1914083800e01f400a85870106153c70a8cc7119e33ac07b85c303ca1422041cf410a06174a03ec01500fa09ec0038dc906d232b401f407d802a001c1b4858100fa331c086407d8526014c09485470a82056407780f11c2a3b9c2e14015802a142c00380150076043c1b4836500fa15ac041855307561422041c0830686385203ec54f010611440484077948a08a46024015800e005415e8cad054a37241b4803f8b020aca00ac03b06d20d9402985810a9e020c0f78e1503920d0c1dd854c800f005400384350a1d001e00a850b002a0af41538d8f000e13cc0c54007807e2a4400a82bd0b2e166465682a50586046c153850f038a01dc2a4854d0ade363c1b481cb037211dc04e82530a3e103c0ad84af02fa0d9427e80e10592001c114823517c22a7c1e18bde807f0054161811b057a0a941538cad1b1e12745c0850f00660e0c2664007800e039a01bc21d1449001e01b821d141e27bc4fe8a01139e001c5084037941a280c4e889ff007e288200ac01500fa00dc06184b50546331c2788053025200d40778e271b9e0cc41bd40c3998e3d042618061925a142200ac03700fa1ae4663810f002a14241b880de802b01f4066836905021ae4663810f006e0a8c0fd82010406142422882550756168c2a9854d01860a6428980610a4e02cc2068d7b090a12bc1b2831309fa0c1c00a8241045628944f889ff143e102450e4015811a005416482f1102a1f944a8859f04b5001e07581ab000d033603e8cc7021e00dc65e83690187080c2848299075602d413b40a3995614742a6403780fa331c08080cd006e13c425a8537006a1e3c3c887850d6e1e0a01bc07d019a15240308203006e1032030ccc70c9e070c7734037819a152403e82a3040e1ae410081c904da331c277815b0a0e080c29b8485095e05f427684c306d20d9428184fd0146233c109813701860c4c28982a306a600dc16480610a9612242d18195002a0bc4165896112b225d426b89f8802b22f445d88c7118a00542e4419594362744510819514390b264a282f1116d00de11483f7006e2e7c5d08f0f1739033603e8cc7040e080c2a1805b0486033427883990b960b221bdc78d0e8a156427142c983f600d4046878d0e8a1cec3c18559065e390416440cd8a8611b203ec0cd06f60f4c27880351a6e0334284837f00fa09d4046878d0e8a1cec3c287830ab20cbc75b43d386d20dec20580cd1c2a2a44228832286f7033403e84af09860da470a83239bde154a03eccbd1cde0d941b48d191c2a01f2136c5530a9e0dec24c41598406361c2a740cd86d2056470a826d096a152413a8203040e153c25482990a3602cc1cc81570b620332136c26d199e080c230426d86ca03840ac84f11a2a172c1918ceb040e150c1cc816d0e761e2c3b1820d026105661b48e1502b215242a98201040609b4230415986ca150c0ac41e580aa0e6207bc58307a61422066c78f05e21d8a01dc0f706c900de06681e50c5a17d401b8d4900762a9211dc23b044608a4515423b944608ec5f940479c66011a27ac20304710c8e66982a105c6063c2a18214861b0c8c18644ef8576043c27244eb9c660b0c08d84ea88ef0b0c08d82bd054a32b46c784ee881b103423b836089e735ac1b244f188620a842374397854216fc16f8345054216fc1cb40478586011c275cc551931103e6c784eb081d13be287838317020722275c503095d139629081939b2e02e40c944778316042c5c343ab8402078a17bc2f7075611dc4b4449b92ca126c3f140f7857e03dc0c144e38e761e443c187850e8a1e1c197859f1db911b61b4836502b30564667840c82b308041038203053202bc0e4802f0166351c68a849d0a0e172c236815903060aec2cd84cd06f60f620f2c0cd03c9137e02a80570585136e6928d23058512f605a8e3e8953334c0e385bf01e112761b4898f095a08e46b7840e884310841b4449b91ce25cc461819112bd124e23b83aa891314d46a78ceb1c8911ce79e857c88df0af415f8053193d11b66c78cd308cf0a84100817d042a0b8a1f0c50707c20af2232ce6b040610d621a82c288c30da41b2836f06a1116e0bd8e52889b169c2d4892486af0d5c2bd40ff9c92) (q (ReplayFast.packedGroup 6 0x23420acc2851025055610b8e891a7d02163ce80850f2d054e2538cce829304d42874137817e068209acd13150d04a616c82dc8243066c18b411d83ce153a08ccd310b4e16a422683030f41042e201827681b717542eb89b2815b02b440980ad01b5020e3be80830fb903d617a81b11e7103c618a89e5069d039e6f98d390a9903862cc837c81b70ca43de40d3864210ba061c99710320a1c48c40ad865e0c9c3ee408383ba076c4984079838a2272030c51f0a9d014e70a805a808f094402d4029876a0df2013c7a702d2047426889a8800f011c0298027000e371c00b400780a6363c1018053000e363c01481bc80a7009c0038061040639ac72480d3107a32b416182bd02420dc42cb805280c3009c003806113da005a030cae9004e001c069846119920a8c2cd85b901cd014e1b286210906075c576402780a6009c00384c100c2128c5fc40618b82020a029c36900a62ba41498027000e0d9403084a303160e6c6c584dd0a09018600380271c7a039a029c07904060da40298cc708c1014e03c8ae9004e001c15d80530532130426180d302320184251818b1d0a11d42cd40619c7a15240304079804e036c15e800706ca13042328e6b1c92128c0af83ef0185009e0038027199a16e466e80790107334c07a839880f3009c09b8027000e333466e846515d2034c2dc81590b3501361dc8552804f009c6c78203009901c654880f6809b001c01380f519a6363c02685c105421a0c1738398809b009c003804d06ca0cc41a080710159013601382a101ea363c00381190053020c1b4402786d20384014802715d203c46f9804d05860afc68a815f02520f62026c0f101c20a3c0138029009a01e408581298b0a03f46c9410b9be60f64283813480f300a4574807881e303841478ae9005203c400383a3020e042c09482c3057e054c1b2412981c22ba400385bd033a001c2de828f195a0af42cc81f709f503860148027029204a40aa8df301c20dc41d382030979038607083d882ab152457482bd02be14220a4cae90052001c1d081950052001c0a48079857a057c287402986d22ba403c800702aa331c15f85990b2e00a414783f9020d05560788079004e2ba4147816702aa043c147816700a608040e484510b0239c20aac2bb000e12e40aa836507de34d4083419d8576034c2cd4167800e32b416182bd0b32165c153844700560d941fc816680f32ba403c8549004e06ac0ce82be83572ba403c8549004e114408780e6833b0a9c22841679a32139a03cc00701e2009c0b38079057e05260298201029101e601380f102ce001c15380df00f2141c1dc883282cf001c2de82bd0b320a9c23b844682930aec0ba8f0881e3131c01340718e4e1c0c376871b0e2a07cc3954027804e363c0038a910379017e0f2823504522f82013c027000e3374266402b8356120a013c369004e00ac02f82c3198e0afc1538e1500e20eac2a9405f86d200ac013805f01ce043c10181230ae201c41d5854c80e31524284405f8a920752015c05f06d2009c00385bd00560b0c15f8599054e0a940e1807100f206340038469030501c616182bf000e345467582070406020c20a8d87016636a403e80710fc901f633e8229026100ae1b48027000e00ac02982bb0402080c04180f68057017c00382bd005614340b389208057001c15e8cad01ce046c01583a117020672015c369000e009c02f85bd057a166472d80e7023614dc1528cad01e20a0429a855d00fa24840e2802b113a0a341348149090611fc267848509360b242ab857b0d461aac33a869508a63a344a541e594220874510407d82360af41528599195a16f40788e6b00f9075615e8161054a084a02fc05f01cd070e00384b91b120e841038ae9006501f62de81f700f906ae0be847882cf0e8403c413793da001a014cd1906c9009e003813719a603d415085c1035636540138399015a059a013c029004e071c785843683570a84729419585860afc15380de82ab12e4237847a82a7075c03d84b908f904de266800715d2017c09b80bf06ca0d440618cc700a60d240a9839d07b637d465b415382aa054c201854c82ab0fec0a9413786d2001c2168293051e2ba406081370586331c15f8e150b2e0fe40aa8e150aa5057e26f81d482ab13ec6f94137826e0d920a9c44b08f504de1b4828f05262ba406080070376054c09b81b30aa6057c1d34137826e001a0a9c481026f112c1f7413586e234e41d38587024702d414c407f80fe19f2055c0ab0f71046610080f7883a0c44019403b9cba09da003c0071c6a00ea003c03b000e046469240c39b1e32b41a8403b800e1314003803b0186035626484b08187001c09b80c30472333c2e784c50862165c15f812304de33ac654803507960352061c007099606540d58007026e03dc26482751972070c1018dd5098a106c09a864f02a600d41d780c282a7093c0a94135800e06ac26480f7026e09d42628cb902aa04d20e1c1ab000e132465c813704ea03dc6c78155098a04d615b841b026906ae0ca8508826b04d43c74195800e04dc07b80e71b1e334c07a82a1040608040898549072e139428f85bf06ca0d0446c41598546118209ac959118a043409a413782320632094c3f3084104364b88945080e259a07bc007007603dc2a384c9098a3d0207bc017000d00ee08c803a81df) (ReplayFast.packedGroup 6 0x4ac191425f99c6235c67483bd029a02d45fb811c821304243438376838f071c75d825e85b71e4c17c886a85330d044024131935e0f7c2114031806204c46e3835282630b340468031066604c41e0829905e6219c3ff88610ab214ec16d4299811a242440689030ab214ec2af8e2b1e95095626981f789ee37dc75e4131897e0ae4018c2cd0061018664580608063371c01888cf17ee016a091c05306d1023e03e873a8063371c0184011802208740984041842a0b5400e802d0dc100c62dd8145006233347238369024613a4541808f065d00c601880590082132c06cc2550a1d01062648030806f0ebc2874031999e16ec0188ccd1c8e0d7c467836902460d9414c8a8301b213a40d081f702fa0b5403f8037092601020fbc5bb00b6023c1c981f68063016425e8030865f0bdc01b4139850a3cd2018c50f04ee0f3c0184037865e04e401b408f842a023c70e43c18b3e168442c43b587060e240bd43af999e0ce62dd838b08820e1419c43ad8f320bfc48e43ab844631121d4c79305fe24421d3c8131046209c410835910390e8e17f8931127224a4041848f15110dbe40982ff0e8d03b62df80ec86bf0dbc5d7434185e6204a0e2c341038a16fc1af40ef8b7e03ba064c2a9019237e41a085bf1c4a04821cdc89905f21eba1ccc86505f21e3a14fc89105f21eaa05dc29f01750df61be82f905e61dc2186c5db07320c3443c82f90f350e663cb82f910e10c361cc82f90f8a20e4186886e87331da439e830d0f290e5e1cb82f905e61dd21cbc84b05fe1d521cac4670b9d0d6633b835919890b9e24382e6871f190c42f435d924e0bcc43f435591360bcc49b42e785ce0d541ae437d908e0bfc3a841c1863e07021bdc35705fe1d621bcc75305fe21221adc82d0ebe0bfc42a43578ef20be4427435390c60bcc482434999d2105a1a1c34305fe0bcc3a043438e861ff20c7c18f067b08547578416867716ac2d68988866b16ec016821507890cbe09c8a128653118c6ae4325855a234a191c027164500c62b8854d077a00c4023432189c2009c20d810d00ca12dc63a431d821a31da170c6a30d9a0b8218cc56f1abd0c5671d83e48623125c41f832d0fa90c1e43b831f11d906262ea818886070f0407242f58d221b3417a42db8b56157c18482db19190bd626a83950bc50b862af82e085cf16b426a85d51e8e2a22170c3571d3904a60a18129083d0b6617d83050e8103b677b80ed082d0b2e15582c9842233620d9c00b0bc613541988f61035503be0d98cab01dd071e68f83d507fe127c4f4887300122fe2079c5bf0542071c23780f31dee0b8428f85251a9d0b162d285a9060224aa161c6f70876194215ec55d0a3a349c77f869a81930d0406442bb809a09741b441bb8f5a176a085c10b0a9905e605a8178812b09346e084a1012a06ea078c24d01e10ade26a87ea85670a8c1268dcf03de2794017819e855f0c043b742a786020c1439c42a585f61d32049c09306d1031601780c483a7074c15242918aae33da057c0af05210a961ad8bfa852716b41c74287952234d40e541ef802612841de4075870a07bc03a427b8296330c6ed84a307b909ce0b4805d0ec106be2a981af0a9d09b617d888284cb0e2c1c2845a84bf347c1ea88df070a143a11cc2fb08b108ce51e823517d5024e0a580930946326c0c54213866206c636489ae835b0634551818283530fb4139832d035904fe155833a8127128c0a5818680bb08cc049850f070a2a441c5817b1ca6017409f816905f6084a0b9c0170a9104fe09f82330a1e024c1c28a91071611140f0413f812608e40b4805d0466142c2e2850f012615241c28a91071605ec72981731b4e16046b182fb09c221b409f41738a16171428785490362162c2ae81a906c20cc434d816912dd024e02e850f046617140b980931b4e08a6242849517f23a5a049c5c50452005c049823283bb35740c540938a1e142c2a4836101260d0413641c59bf23b9c7128ec505b905ce02e850f0a1608cc0b485c504ca094c22b8dc90a9208a418c809302e6097c0ee8cb91e5a2a4413d84af0972052c0c1805502ea0714192854d1a6a27a428f887284f732e41628287109a069413d4287831a062c5fc822106f1024e049850f152209ac6f8854d175e09a213dc41b02da02442b98b6e8453133402ec4c100ba1214262850f02d20da46d383eb031a23c40a8c2fb0fd1029617d822880bb130402e408591e226bc72786b10cea336c21f80a501090176132850f098a0da4146850b1b4e08cc5488dc902a20dfc0b481a90b8a0fac2a485bf03ba0d941a282690a6a353c6ad842503060172132c2330b8a0994467850f04da142a132c50b131a0992136c5491e5a0acc2b78e5d113909961b488cf007d09567968046845308a4401855b10d1093e17d882a84731124287423382d20bec178882a8453155c2ac8800843f0c143a74217842e0cb41958734842f1d04197873684273c8442f41f3849a05ca0f7c24b066a154c2b783bc82a335dc028815083cb389413241dd8a3a12042a641db84223bdc3ab81d5828e0d320b4cd8f02d1072618083050efd070e2c08d62836315fc1e6854c835716a418e419d84220cf20cdca9101be143a0acc593126a164c0ac4195821e046c0194169800e23320b3c16712f2156c40d41678ab2155c40b415f85da)))) (q (q (ReplayFast.packedGroup 6 0x24402f407582163b7a031c17b04e100a60318031002201d41668029059601d475182cd014210cc1d0812f04f632640d640a19d4605ec038402980223a8c25c802903fe0aac108840080530a7407b80330b320ed41d0802904fa3b2c0a784e680eb01d46668ea30a92221407e817b11c501d603a8549097203f406280a080eb170466780730556026c1eb8a0b1df20ca417140739d46085400c803307060ee4419839d04ed018e0188063099901ae20d827308ae0434119406380c616fc1668031002212bc035807300ea07fc155814880eb00440318031059a12bc03580731d4600cc1c182bb0a1d00860d5802080e716fc0a1834b024e002422b850e80d70b342578e9700223a8c2df807300ea05ec0ce806a80eb00f409583bf06d603f429b84e1006e01d41918b23148204c40b780cf0be501ae16684af1d2e004475181e1006603e403584e1006e0cc4191800b0361018e01884cd00c60e0c28788cf024501e626982b680c7018c018801100f20292042c549010902962a484af0142050c2858e33031502864428033010b0814285407980c600c426680111d4616ec008817b00f2026c03dc033042a0d2a03cce6f0a0e16ec19a814880c700c403140759bd212cc270832300160212031c12b096209bc667854900c6040c4178b2480c7333c01e800b045d00c6008803100c6366421681e100c60e141d08833077600ea031ccdd0073152444288a51b3200cc10a8018806300e4008803100c601d4287809b00f20d9471981dc80eb131c03a4063802200c42df80630556026c220859a80c700e401880110896018a00aca3f002a2ffa014c39f0051018e03c8d9907920e14287836506d2357403d403b86ca0da41a281ca806300c4008803900c600ea04dc1ff0a1d01e66cc80ca8077152444288a50222229444284c70a1200ec6cc8cf9030d018e0188011038a00e42a48885114a131c08888a5110a142410a803b1b32110409480b8807300c400884e1006e00e42df84b700ca0ec463e80631ba609cc19040639b32141c0ff83c9014e397a01cc031006e00e4270854900ca131c63e800b064100f6111829e807300c425b403787be009a018c01106d20b3401b825d00b500662e08324802300443b080310032024c01e81f1007200441398031119e097a01ec019098a006446781a90022002c2608239007202941d9826d0b5234c42ec818907ea018a018c019098a004401c803d135e0b6400580310b4a175469882fb0ab6087a01ec305042d00c6008801902a213044784011807a004400c80311c7a036c04d8e7d0532005c251814b01a213241f48765030e027c44085590852040435f8679087a0dfc2874031803200c44c78011087100c60088e7d06b60d0c2dd85cd1b8e14dc2a183e7006201e405084d7072d02861bc82f905e61dca03cc55f0ab23af436885ed1e9500f60088019007a263c21c403d8f8239f41ad83430b7617340a98dc70baa14dc2a1837d07ce156457a86a3027200c61ab82f306f5004600c84c5003200f40498019007a0044260803906d200c4287836519c626f46b78259001e01766ae8182806316fc65c83eb1b4e060c1b282d10269004600c80390982004412c83eb0a1d004600c803d00ba00e426080bd029a02844678031034201e468180110fc901e646784c1017a05340d08078817b07b410a40b79a063694287407980fa1f92030c98d1dca143c017807880bb017400c803d098200c401c8e3f0a920da406e806104b20d94020816080c3233c2a4806106d203743f281831b5a0cfc03e406184f20da202ec0b302f100f61cc80318032263c02c8dc7059a38f42dd8039007a00c41558046807b263c0a98dc7059a016406c403989860062018c9bd069100660188439003200e400580bd060a0a94107896f007a005c0e381c31c9e1ac434282fb0f86216441b837710b900f6018843900720c14152835f0032083c4b7805d014a01842a4803c80bb00e4018843900320c14152820f016e002c1d9848501a2017426382fb1cc500e601884390032259c4328399041e23a401c81c7002e25d40e189510fca04244b04039806210e400c8399102a219419581fd0b4202344b88559050a0c2435485ed0486153c2ae8f4b0a6e20bc01c82088033006401080bd0b52002c24685c90d5e3214697896e80430bec42d401980622054432823501de259c4ba80170fca0cac0fe85a112b2023426389450ab6342400c8020846b00c440a8865065607f42d0895912ce02344b882850ab2179c35486cd0486153c2ae80e512e908be0b880650b921abc64289af045e0bf4431885b1e7e2182117c7850f1a3cfc3c5422385f63a9a030c14b0016131c104806119b20e4c43982ab0662094415e854e807b0294285803d0a11082628587330a1200f46f741f18b7e3c2c2a08ebb022a015c5f341c3890a1254068814b1d76031426c8186807b0e241da8507007a0822077c2f30062005c01384e1095e3a5c077829910a607f4591825917d903be07781c30b7e3c2c2a08ebb197207c409a41c381de00c400b84e1095e3a5c19181c5004e070c12f8bec81df00c400b84e1095e3a5c19181c5004e03ba0e1c4e1004e08bc11a821d187e29043258c0081df03bc0e18ce911ae053460083b70446041c61f41c38a162fb4117821d187e070c60043238206) (q (ReplayFast.packedGroup 6 0x141c139839b05b6040c18885570d7e19e4034843d0852258200ac003002a39bc00485bf0022142408a850b040a39f426084c31b2a0b3c1b240158006131400485431cfa004400181bb019215042df84c104ea12d409584c3002a143c1028019063200ea00cc50f1a4639f41b28369068a0b5404e81a102d626ec65d4015813e0dfc283827307360b6c3a483110aae2b941864009800600440048e3d1cfa00544428dc9042a021400c80330a1210cc1b885c106ca357424184fd08fd005671e8014801300440018009110a39bc73e8dc90192085426082310a1639bc13a84b500a608ea004c011001239f400acdc90a91002600184c50572000c6e3801100b20024091850e801301640a9812b0b7639842618f2d197208540d18365082e0b440b68369051a36ec0474003805a000c008802b004200a400a84390a1608140e78009110a13240d6806302ea0e8476f814500e20a1c1678360805b005421c800300420044015888511c6166400a8029099214242e0850b040a01ec1b88edf014e37bc6e4810a805700c4015850f002a004400180210136081421c814b0b82018c1d08145005900ae01880030052008400a80110a0e115c21c850706fe150428984c90b8206b410782290202045c2658e21071a09cc1d080db021a00ac2678037130223d44db89951122155c0e04037813e13dc3488675087e2664183829112f500c6014801502e500860088021110a005473e8dc9000600a401b85090996099401840378042004444280151cfa37240018085007212e4284850b018a078c019843306e201d2010c011002a000c01480170042143c1028d230996106c01b806b0972125414e8a3d025a2c740b78078806f0244182810c8043005401480170a92000c26582651e5a00c200ac0030b8217340018ccd057200542a1803700421e2201bc0030022026c10a801900b2143c1028033086633747068cb503f6371c66780730836121401b83651aba02043c687910f0e09543c54037812201bc4ce80a9006e0c7c05d40379e46218a016c433106639cc24140158572000c0148cdd0a0e132c2a18f2d199e091c7308dc7002a0d92010c2f910bd005610a832902da0282001c02108720b3401084391cde00a40b985bb0b9e371c01b83310a6e00b40108029090a12ac00182811cfe132c020838e80070044014802d0b7601f401b809b042a0d2c29b80150c1a06041338003036d00562dd802d0022026c014850f040a01ec01084cb002a098401e8011013616ec016850f040a01ec7758552807b0b4401e40159b8e106c2dd809b042a0d2c25584850662038c1338087145a11c40be80a3072609144f980e106a6152c1dd81cd02c606e40eb85db07820e3c76d82f70082237400a829101d1021e15483131c5a0b8a03ec011005200b42558dc70b7600dc010850703ca115c1a5807d053602cc045813480fb16ec04c826b1e5a025c03d83751aba00f60da8182806f00a40b9802d0042004401485bb006e173c28785bb007a0b74745817d034a0984043403d8136085201bc02d004200442838457199e371c0f28af9065d00b615c8021805a0044014803d0b7e01ac25780370996008428585091baa08141c6811506e20024741818b05a62222010c02106d2369c6b7850e804314dc014802d002e01ac2578e97006e132c20d818b02660d946ae842509c20bdc63a8021021900de016806b095e00f42df8029099600dc28482311baa045470282d3006a01e201bc029005a01ac2658e970a6e005c1b2803704260c8203cc2a50f1d01ae2648028807b00a40168011002e152426484af1d2e00f41b485091b4e005c2a484cb1baa142c0ad81a704a6062c4178d5d0d6a098c1b0403d9d2e12bc00b8549007a132c20d882f045e0c72016c01100520b346e38e6f199e14dc242802d09920da41b288cf09960a041468331016e01044b4806b0b3e25944a0855700f20bdc0fa40799342223447989ab063e3b72035c9910ed625dc4c9855703e90106020897305ee01ac4a3404180820f8c4ab82f7127a01ae2ab80cc8083261419d80a919c900b606a8cce805300a40168dc7087100b602082ab00222214014802d00d639f4164854880d71704155888503fe150c0f281f905c60b7c124814f069900b60088041055607fc016802900d616fc108813f082e0b8c16f824903a901ae0208011110a15242dd85cf002201044428549013601ac19c8f2c80d700440208885055607fc0168d750a9216ec0a44041808216fc014806b0ba210e2035c02900f201ac252843880f301042df80790ba200a421c407980f2010416684ae80f301ac01484bf0871010603580290022029402088e3055a136421c814b094a061a020c029087201ac00880a5099a333c03585bb014e004401480a51d46143c03d812f0082060c0048d0305c60b7415488a8808300a403585bb00220294751807b025e029c28784850266051c0bf80b905523c1c775842519060c5c18d8331008209841ec8405071e01e41ae829306a901e603e87e700f2117c0fb87ee8173051c05c80a30772038205cc5bb042a0d3416f40a787060e2403d40a5897e15246cc88a5006604440a180d7030d01ae15c8029802237240144031897212542e08011197201ac10285071b2a00cc6ea83a107a20b4c23f4029805200c426640a18836) (ReplayFast.packedGroup 6 0xbac29b8003011a230446380210d9a1b442f68019117e131426084c30f9e22e445b832d0aae2bd200cc55f028222dc00c84c71171008675e84d711790036010800d00bf000c17c82eb0ec50086006800b000e000c41582ef0e99003600585cd0b7201742e98485197a001c0318dcd1bfe0034433886110b2217c2af890d060500366ff8dcd0b9a16e402e85d3090a32f400180630a120dfc0068bfd0ce6321417588c711823cfc45f400d80060bac45c400b8016003400182f305d6229a006c84300060bb4415400b800601ac463800300d601b445f819700c6229c46688c50042201c00585590a6e14ec4608f15001a12ac02e88b90b3e0b9a010c003117e018c73580ff0406115c20d88b7186a055402f400b800601ac03688bf114e018c1448197119a23140468807052e0c9c2ac802111823c542a18485094a271c005805c8043156419380030abe16ac010406d800601ac45380630512065c46688c5095a1a0446385d30b2e168c2db85371a56230427a80c70abe201c2ac8021862a0b841988021066d01ae1768003032e2334483806300d62404036880d1cd603fc10188f9083630d40aa845700bf101c02f406d80062334483819700de129402e85b500da3afc481406d80da2422037c003119a241c48485af1e2a240c036c55f0a762424142855904a6000c0cb80690d461a8431e8c850bc20cc40bb8cc9018e095a035c003119a241c0cb808d095a3afc48485d30b9e240c29b85970abe34ac27a880d018e01a42ac86a315ea130447d40698ab23d2a026cea3049a370c009804d02ca354c6e7809513ca03c464181e080c7000c4618063120a001c175886280cb07cc287406380c60ba44314063800e241400182ed1185017602e885b00060bac45d405d8006001c47e82ed117501664e789d30436274201bc059006e151c02dc2fb0077000c01d4059806e151c029c86505e2011e001882a8087000c01e40418b0209742a7403d806e151c1b2882880772314175886480730ef40f78136806f00dc2c383fd1cba142201ace150b1100461b38011006900de28483f11cb900d643a8035047e08b45f840359452089c50c40338066143c6708da70b1500ce6828d6f0b1500c60018a46805b000c2e1402980063ce2013c0031199008631e82568033109c2d584d5090e039418185df0d9a1b3c36986750cfe1a546fd845d09f2010c0ae8391070100562618eeb0779004605581048017179c17a40039522000a004c4c11dc9000e00181850016000c15080091e16381411082be8013002c00182a1002a00440048e050042065408f801901fa3752010c2a1040232b40ed40198a6e0024001800b0b7e004400a810f023e0a84699811b19aa008414b8195032614546c781fb00323bdc16f8535028e05f403683310aba09a44438027006208ea013c29701b608ec74b8975120e14140cc802d1316266c40e85ad0629006628f854c802b002c00182a10022005470282210a11005600182a100160044076851f0422381409280f3037e14542a6400b80060a8400a8cd51b1e334c08983490b76005c0138003002a33546c782a119a6044c1a485bb177600240df800b06020c2a005c2a119aa2eec6698d8f02260d242d185bb0042002c00c81c9020207ec674802902420cc402d82430b921ac433a863d0baa0b0c0b38d31018614e448d40299b1e08040108046804f000c00a8cd51b1e0a846698113069216ec00b8003002a33546c782a119a6044c1a485bb177609d4001801519aa363c1508cd302260d242dd800900422eec0ac8297096a152401440198a9203f200ac003004200cc0088101000e009c00a800b02e200c400c85c90d6219d4161401981a60c041c383b3123d00560138003000e008400a803303f6006406d8907005a2542013c003000e008400a80331dda00441008019023e009c15784c1000e047c0e4800b1a460a8403284b7006e0854090833103a61b2401a83ca806f13842ea82a703d20db408c81df0ab6207c1808810804f080401084c1000e02b408f8d231dda0a8401b8065096e0854090834703a637d42708027006a077c39f40338986000c00a8201002200642638033000e0b1400581011d2e172435886af0cea321410a82c30602245c48f8913082206ca019c0030032004400a8201098e001c08080210066043c0ca84510a92130c1d384af1d2e241c1418e7109c2009c2c08c3e8067001c08082a108de12d469184c30065009601c8024806f12441b78065096e0ea42ad803700730bfc3c740378efa020c4e283a280670eb401a87ab0f621e8c1ac877c80630c042f7402d8b3e2514015c7e5102a0a0c12d4029905e3102012c0b1120d00861018d8e8033000c00885bb00320a840c783951b1d00662dd82a10516334c19e82011b1d00566c780028023334c0014009800e000e0018009131e10e400184c50022000c0048365002a130c1b4803b0982024c00c850f04ba15bc2a740198b7e369c1f5818305aa0c6200ac369051a0d946e484c1131e152404285091932130c6ea83eb00b9002600180150022002400c850b040a2214031843307420f44010802505a601c200cc003098a002400180151c7a150473e80110376071426084c30032026c287820500c610cc1d080211c9a137401d40219c7a39f427e83650652376a00cc09f06fe))) (q (q (ReplayFast.packedGroup 5 0x1604004854f003a006c1288003001e010c187848a8013004c002828f16f600340044015800a01b4014400d8b02153c0208d40800b004c0088a91098a00a42a385410b02358c0038cab002a007400d801f0046066c006800500aa04f401f80391bc62b8c72e82a11a3207646278a810bb9005601485810a9e004400980070a8e1504019824d0546290c0168014806700a42c0854f00263854287837309820e32014c013098237ba009ca910aa615342b585810a16142470a825d0026041c39982a3098232e46948028802715342c0850b0aa609740598733000e0a52008c04d002201bc019854d00261604399403380de0044262804d05ae2a4403880b5017e104c250856b09ba047402184c100660c3c017850508d61364251816d00f101c61de8e5d16f63534020850e80df013416b803586d210e2017c01b005e26f4772401180060b5c02684390022143c0268035017e372401ec8d719c60ef201ac0110a1e01345488351007a153446b856b015e079a008c4c1035e00444c68251009a0b5c01a828f087100d60d78011131a094402682d7002e09ac25d800301660d446e284388023141c01a856b00de039c16b8017009a2a440d78bf70496385410a82610b1a36cc260841919c213fc1f58dd5018239341f78010809b0b5c0388a91037a001c026407180e6143c03882a10b82394c21581af131a377c1284073800e0b5c13982c080e3001c65682a304022a4410380f7037a01c403a807300f6389a039c07100ea081c26084c51d8a01cc23d84810a9a15fc282407b9cd201ec23d85050afe03ea03dc2d7094600c2038c20115220a8c10380f7037a1314159850900e2039c7138f391eca0a546d983ee80eb2a4415181bd000e03d46634073894607aa038c007098a3b1415984c10a1232e4073819f1a7607446d9847a806b00d42a7406f85620b92036c547087101ae00188c480d301a403c4063800e018a034c063000e000c13f40638006065a02dc2190cd1013601382c0808b1314022402381be05a200cc017124636ec735400d803200344994019800e225c00182eb11a10036001815e8017002c003800d00b60034005800700a5003675f800b000e000c00c882b001a14dc031886104fe1d34666805d009a217c25688670abe008c261836910ae0a046cd40238abe08342d985370d4a1a8434b8c850a323a7475e84550662133c10c83610a0a008c601404d8016001c00c8003001a09fc3a68ccd00ba20ac29b8063000e218437988670abe3cfc36885ed00d205043ff885709961f0c026885d032220da00cc01900ba333402f40199d7e0062010c00305d622fa00cc063001a) (ReplayFast.packedGroup 4 0x1c00a8017800622f200ac2ed11fd004e03b8c051ade0eaa008c069000e0092007c5d3001b151c0054009800e1d32002c2b50006002c00082fb05d600ec02f80210a8e174c77a8dcd118e121402e88b91dde0e9428440018986002400080570a12007c00289b5077a15342bf800f0276012402782071522038c0f3800d0871000600282e5001204ec139801d042a143c02580170fca0e2c0288055001e006c03f81a3027a0002007c005001208142878051027624bc491843880130014004800f008a00444918547006900460078005001213042a38017008a00440008007002a07ec65680608003251440a87e501122544017800110c900461398027000e285a007c0090a8e00440098011001207ec0028547098a003c0038067004e00560468945102a1f944838089050626fc0154013800e09cc48382ed00d5004600780090a8e0014172801700ce00dc2a98e251a8209cc4a2881510ca1f9404481fd00b22a7c1128aa0801f00242a38005001e10642bf8019006e1532007cdc90012003c101806c801f00142c5855d098a004402e854704e601943f288e901d625d2006c9b5000e0d8c01e4009800a0da400180050a12163426285030ba613041c6850b05ca00442e186c5006233840c64005800a004c0088015051e2dec01485470a82)) (q (ReplayFast.packedGroup 3 0x15142a385cd043234dc2dc877f0a121dcc73084d500b6290c69d8157069e13a4163400580260bbc0028009000e0032009c01500d60c0400188a7000e004a00ac0170006231c00a800a802f018c00940158002151c45f8ef500ba13540074013800a011a007c0030a8a151c2e9821915f2004a006c00d001e005417d8052802b0034007803a801b005c0068015094a005e01d82f10006093a00ac003002e093c00a803a802f005417582f110c9005600a8003095a2be400b801310da0bac46584d309ae2322009c019045608740098bee8033301411b8241047a2f8c5128d6f17e9005e65e80030431005600b82eb10ba) (ReplayFast.packedGroup 1 0xb00260bb400082f1000a241a000c003000a000400982ed0a8e3bd400789091e262402001c0050002004c17882ef05da000c008820b0eee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23533 : (runProg 6 (evenMask 217) (s23533,get4 s23533 0) p23533).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 43] [57] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h36 h46 h64 h80 h84 h87 h94 h100 h109 h114 h117 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u110 := (R (R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126) u128 128)
  have good : Claims4 f s23533 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5197,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u114 Z899 114),(R Z6779 u80 80),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u71 Z2022 71),Z7627,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3376⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z5388,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1182,Z6923,Z1182,Z1182⟩,Z2240,Z3722⟩,⟨⟨Z440,(R (R Z5591 u36 36) u100 100),Z440,Z440⟩,⟨(R u28 (R u20 Z1412 20) 28),Z7120,(R u28 (R u20 Z1412 20) 28),(R u28 (R u20 Z1412 20) 28)⟩,Z2485,Z4364⟩,⟨⟨Z587,Z5736,Z587,Z587⟩,⟨(R (R Z1735 u36 36) u50 50),(R Z7298 u80 80),(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,Z2911,(R (R Z4838 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z5283,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z974 20),Z6813,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z2081 u100 100),Z7702,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3441⟩,⟨⟨Z297,(R Z5423 u109 109),Z297,Z297⟩,⟨(R u121 Z1265 121),Z6948,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2274,Z3826⟩,⟨⟨Z483,(R Z5617 u109 109),Z483,Z483⟩,⟨(R u62 Z1509 62),Z7166,(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2647,(R (R Z4501 u36 36) u100 100)⟩,⟨⟨(R Z649 u109 109),Z5797,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1805,(R Z7420 u80 80),Z1805,Z1805⟩,(R u62 (R u57 Z2972 57) 62),Z4871⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5339 u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u28 (R u20 Z990 20) 28),Z6878,(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,⟨Z2164,Z7728,Z2164,Z2164⟩,Z3550⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z5449 u36 36) u100 100),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R (R Z1339 u94 94) u122 122),Z7015,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,(R u126 (R u110 Z2386 110) 126),Z3875⟩,⟨⟨Z519,(R (R Z5656 u36 36) u100 100),Z519,Z519⟩,⟨Z1580,Z7237,Z1580,Z1580⟩,(R u114 Z2693 114),Z4768⟩,⟨⟨(R u7 Z714 7),Z6085,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1925,(R Z7461 u80 80),Z1925,Z1925⟩,(R u121 Z3060 121),Z4939⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5358 u36 36) u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1108,Z6897,Z1108,Z1108⟩,⟨Z2216,Z7812,Z2216,Z2216⟩,Z3651⟩,⟨⟨(R u71 Z370 71),(R (R Z5521 u36 36) u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1390 u92 92),Z7054,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R (R Z2448 u109 109) u127 127),Z4022⟩,⟨⟨Z551,(R (R (R Z5685 u36 36) u100 100) u109 109),Z551,Z551⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),Z7271,(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,Z2834,Z4800⟩,⟨⟨Z779,(R Z6733 u80 80),Z779,Z779⟩,⟨(R u7 Z1986 7),Z7496,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R Z3233 u64 64),(R (R Z4995 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5222,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z911 u84 84),(R Z6789 u80 80),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z2050,Z7634,Z2050,Z2050⟩,Z3384⟩,⟨⟨Z267,(R Z5395 u109 109),Z267,Z267⟩,⟨(R u20 Z1200 20),Z6931,(R u20 Z1200 20),(R u20 Z1200 20)⟩,Z2245,Z3754⟩,⟨⟨Z459,(R (R (R Z5597 u36 36) u100 100) u127 127),Z459,Z459⟩,⟨Z1461,Z7125,Z1461,Z1461⟩,(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),Z4443⟩,⟨⟨(R Z596 u92 92),Z5756,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u114 Z1757 114),Z7332,(R u114 Z1757 114),(R u114 Z1757 114)⟩,(R (R Z2926 u118 118) u128 128),(R (R Z4842 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5314,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u28 (R u20 Z978 20) 28),Z6830,(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,⟨(R u57 Z2089 57),Z7708,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3469⟩,⟨⟨(R u7 Z314 7),Z5433,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1274 121),Z6969,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2281,Z3830⟩,⟨⟨Z488,Z5623,Z488,Z488⟩,⟨(R u62 Z1516 62),Z7175,(R u62 Z1516 62),(R u62 Z1516 62)⟩,Z2658,(R (R (R Z4510 u36 36) u100 100) u127 127)⟩,⟨⟨Z653,(R Z5816 u127 127),Z653,Z653⟩,⟨(R Z1816 u100 100),(R Z7436 u80 80),(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R u57 Z3021 57),(R (R Z4882 u109 109) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5343,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1054,Z6884,Z1054,Z1054⟩,⟨(R u110 Z2173 110),Z7769,(R u110 Z2173 110),(R u110 Z2173 110)⟩,Z3606⟩,⟨⟨(R u7 Z337 7),Z5474,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u28 Z1347 28),Z7022,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R u126 (R u110 Z2393 110) 126),Z3880⟩,⟨⟨Z526,(R (R Z5663 u36 36) u100 100),Z526,Z526⟩,⟨(R Z1600 u87 87),Z7243,(R Z1600 u87 87),(R Z1600 u87 87)⟩,(R (R Z2717 u84 84) u100 100),Z4785⟩,⟨⟨(R u7 Z722 7),Z6713,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1937,(R Z7467 u80 80),Z1937,Z1937⟩,(R Z3092 u64 64),Z4950⟩⟩,⟨⟨⟨Z141,Z5370,Z141,Z141⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z6902 u80 80),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2224,Z7826,Z2224,Z2224⟩,Z3677⟩,⟨⟨(R u1 Z392 1),(R (R Z5530 u36 36) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 Z1395 28),(R Z7068 u80 80),(R u28 Z1395 28),(R u28 Z1395 28)⟩,(R Z2452 u127 127),(R Z4046 u127 127)⟩,⟨⟨Z555,(R (R (R Z5692 u36 36) u100 100) u127 127),Z555,Z555⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),Z7277,(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,(R u117 Z2852 117),Z4816⟩,⟨⟨Z811,Z6744,Z811,Z811⟩,⟨(R u7 Z1993 7),Z7536,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3326,Z5019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5240,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z958,Z6801,Z958,Z958⟩,⟨Z2058,Z7668,Z2058,Z2058⟩,Z3390⟩,⟨⟨Z271,Z5401,Z271,Z271⟩,⟨Z1224,(R Z6937 u80 80),Z1224,Z1224⟩,Z2252,Z3759⟩,⟨⟨Z470,Z5606,Z470,Z470⟩,⟨Z1485,Z7149,Z1485,Z1485⟩,(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R Z4474 u36 36) u100 100)⟩,⟨⟨Z609,Z5769,Z609,Z609⟩,⟨Z1779,Z7378,Z1779,Z1779⟩,(R u57 Z2943 57),(R (R (R Z4848 u36 36) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5322,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z982 20),Z6854,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u121 Z2119 121),Z7717,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3501⟩,⟨⟨(R u71 Z319 71),Z5440,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1280 121),Z6984,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2290 u100 100),Z3859⟩,⟨⟨Z492,Z5636,Z492,Z492⟩,⟨Z1553,(R Z7194 u80 80),Z1553,Z1553⟩,(R Z2662 u113 113),Z4723⟩,⟨⟨(R u110 Z685 110),(R Z5835 u109 109),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨(R Z1894 u53 53),(R Z7442 u80 80),(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u57 Z3032 57),(R Z4903 u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5349,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1070 u87 87),Z6888,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R Z2186 u122 122),Z7787,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3620⟩,⟨⟨(R u7 Z342 7),Z5501,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1379,Z7031,Z1379,Z1379⟩,Z2402,Z3884⟩,⟨⟨Z540,(R (R Z5670 u36 36) u100 100),Z540,Z540⟩,⟨(R (R Z1605 u87 87) u127 127),Z7260,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),Z4789⟩,⟨⟨(R u71 Z746 71),Z6718,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1957,(R Z7473 u80 80),Z1957,Z1957⟩,(R (R Z3121 u92 92) u122 122),(R Z4965 u127 127)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z5374 u109 109),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u7 Z1137 7),Z6911,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2232,Z7834,Z2232,Z2232⟩,Z3696⟩,⟨⟨(R u65 Z421 65),(R (R Z5565 u109 109) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 (R u20 Z1403 20) 28),(R Z7075 u80 80),(R u28 (R u20 Z1403 20) 28),(R u28 (R u20 Z1403 20) 28)⟩,Z2461,(R (R Z4266 u36 36) u100 100)⟩,⟨⟨(R u28 Z562 28),(R (R Z5705 u36 36) u100 100),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u65 Z1689 65),Z7284,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2876 u87 87) u127 127),Z4828⟩,⟨⟨(R u65 Z845 65),Z6751,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2007 71),Z7579,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3351,Z5027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5272,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z968 u84 84) u87 87),Z6809,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z2076,Z7684,Z2076,Z2076⟩,Z3425⟩,⟨⟨Z293,Z5415,Z293,Z293⟩,⟨(R (R Z1231 u84 84) u87 87),(R Z6942 u80 80),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,Z2261,Z3787⟩,⟨⟨Z478,Z5612,Z478,Z478⟩,⟨(R (R Z1497 u94 94) u125 125),Z7157,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2638,(R (R Z4487 u36 36) u100 100)⟩,⟨⟨Z625,Z5781,Z625,Z625⟩,⟨(R Z1790 u36 36),Z7392,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u121 Z2963 121),Z4866⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5330,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z986 20),Z6866,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z2157 u46 46),Z7724,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3524⟩,⟨⟨(R u71 Z326 71),(R (R Z5444 u36 36) u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1313,Z6990,Z1313,Z1313⟩,(R Z2294 u100 100),Z3866⟩,⟨⟨Z514,(R Z5652 u127 127),Z514,Z514⟩,⟨Z1566,(R Z7201 u80 80),Z1566,Z1566⟩,Z2671,Z4738⟩,⟨⟨Z705,(R Z5852 u127 127),Z705,Z705⟩,⟨(R u117 Z1903 117),(R Z7456 u80 80),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u121 Z3047 121),(R (R Z4925 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5353 u36 36) u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1101,Z6893,Z1101,Z1101⟩,⟨Z2198,Z7793,Z2198,Z2198⟩,Z3644⟩,⟨⟨(R u71 Z363 71),(R Z5513 u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1386,Z7042,Z1386,Z1386⟩,Z2423,Z3998⟩,⟨⟨Z545,(R (R Z5678 u36 36) u100 100),Z545,Z545⟩,⟨(R u28 Z1612 28),Z7265,(R u28 Z1612 28),(R u28 Z1612 28)⟩,(R u62 Z2787 62),Z4794⟩,⟨⟨(R Z754 u80 80),Z6726,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z1973 u118 118),(R Z7483 u80 80),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z4979 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5381 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1145 7),Z6916,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2236,Z7845,Z2236,Z2236⟩,Z3713⟩,⟨⟨(R u65 Z428 65),(R (R Z5587 u36 36) u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 (R u20 Z1408 20) 28),Z7096,(R u28 (R u20 Z1408 20) 28),(R u28 (R u20 Z1408 20) 28)⟩,(R (R Z2477 u46 46) u64 64),(R (R Z4322 u36 36) u100 100)⟩,⟨⟨(R u28 Z566 28),Z5714,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u65 Z1700 65),Z7289,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2899 u64 64),Z4833⟩,⟨⟨(R Z859 u113 113),Z6761,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u71 Z2016 71),Z7602,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3359,(R Z5056 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5205,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u114 Z908 114),(R Z6780 u80 80),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u71 Z2023 71),Z7629,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3378⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5389 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u20 Z1193 20),Z6925,(R u20 Z1193 20),(R u20 Z1193 20)⟩,Z2241,Z3733⟩,⟨⟨Z452,(R (R Z5593 u36 36) u100 100),Z452,Z452⟩,⟨(R u28 Z1413 28),Z7121,(R u28 Z1413 28),(R u28 Z1413 28)⟩,(R u110 Z2491 110),(R (R Z4376 u36 36) u100 100)⟩,⟨⟨(R (R Z593 u80 80) u92 92),(R Z5752 u127 127),(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨(R u114 Z1744 114),(R Z7300 u80 80),(R u114 Z1744 114),(R u114 Z1744 114)⟩,Z2914,(R (R Z4839 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z5296,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u28 (R u20 Z975 20) 28),Z6814,(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,⟨(R Z2082 u100 100),Z7703,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3443⟩,⟨⟨Z298,Z5424,Z298,Z298⟩,⟨(R u121 Z1268 121),Z6960,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2275,Z3827⟩,⟨⟨Z485,Z5618,Z485,Z485⟩,⟨(R u62 Z1510 62),Z7167,(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2648,(R (R Z4502 u36 36) u100 100)⟩,⟨⟨(R Z650 u109 109),Z5800,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1808,(R Z7421 u80 80),Z1808,Z1808⟩,Z3018,Z4874⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5340 u36 36) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,Z6879,Z1023,Z1023⟩,⟨Z2166,Z7729,Z2166,Z2166⟩,Z3563⟩,⟨⟨Z334,(R (R Z5451 u36 36) u100 100),Z334,Z334⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z7017,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,(R u126 (R u110 Z2388 110) 126),Z3877⟩,⟨⟨Z522,(R (R Z5660 u36 36) u100 100),Z522,Z522⟩,⟨Z1582,Z7239,Z1582,Z1582⟩,(R u114 Z2694 114),Z4771⟩,⟨⟨(R u7 Z716 7),Z6087,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1928,(R Z7463 u80 80),Z1928,Z1928⟩,(R Z3069 u127 127),(R (R Z4940 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5360 u36 36) u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1114,Z6898,Z1114,Z1114⟩,⟨Z2219,Z7814,Z2219,Z2219⟩,Z3661⟩,⟨⟨(R Z386 u80 80),(R (R Z5523 u36 36) u100 100),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R Z1391 u92 92),Z7055,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R Z2449 u109 109),Z4023⟩,⟨⟨(R u28 Z552 28),(R (R (R (R Z5686 u36 36) u100 100) u109 109) u127 127),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z7273,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,(R Z2848 u53 53),(R (R Z4801 u36 36) u100 100)⟩,⟨⟨Z780,Z6735,Z780,Z780⟩,⟨(R u7 Z1987 7),Z7498,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R Z3234 u64 64),(R (R Z4999 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5223 u36 36) u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z917,(R Z6791 u80 80),Z917,Z917⟩,⟨(R Z2052 u36 36),Z7635,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3385⟩,⟨⟨Z268,(R (R Z5396 u109 109) u127 127),Z268,Z268⟩,⟨Z1206,(R Z6932 u80 80),Z1206,Z1206⟩,Z2246,Z3756⟩,⟨⟨Z461,Z5598,Z461,Z461⟩,⟨Z1469,Z7126,Z1469,Z1469⟩,(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),Z4464⟩,⟨⟨(R (R Z597 u80 80) u92 92),Z5759,(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,⟨(R u114 Z1758 114),Z7336,(R u114 Z1758 114),(R u114 Z1758 114)⟩,(R (R Z2928 u118 118) u128 128),(R (R Z4844 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5315 u36 36) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u28 (R u20 Z979 20) 28),Z6835,(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,⟨(R u57 Z2095 57),Z7713,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3470⟩,⟨⟨(R u7 Z316 7),(R Z5435 u109 109),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1276 121),Z6971,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2284,Z3831⟩,⟨⟨Z489,(R Z5624 u127 127),Z489,Z489⟩,⟨(R u62 Z1518 62),Z7183,(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2659,(R (R (R Z4512 u36 36) u100 100) u127 127)⟩,⟨⟨Z654,(R Z5818 u109 109),Z654,Z654⟩,⟨Z1817,(R Z7437 u80 80),Z1817,Z1817⟩,(R u57 Z3029 57),Z4887⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5344 u109 109),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u117 Z1056 117),Z6885,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u110 Z2175 110),Z7777,(R u110 Z2175 110),(R u110 Z2175 110)⟩,Z3610⟩,⟨⟨(R u7 Z338 7),(R Z5480 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u28 Z1349 28),Z7027,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u126 (R u110 Z2394 110) 126),Z3881⟩,⟨⟨Z529,(R (R Z5665 u36 36) u100 100),Z529,Z529⟩,⟨(R (R Z1601 u87 87) u127 127),Z7244,(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,(R u117 Z2761 117),Z4786⟩,⟨⟨(R u7 Z723 7),Z6715,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1948 u46 46),(R Z7469 u80 80),(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z3105,Z4952⟩⟩,⟨⟨⟨(R Z163 u36 36),Z5371,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z1128 u94 94) u118 118),Z6906,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2225,Z7828,Z2225,Z2225⟩,Z3689⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5531 u36 36) u100 100) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 (R u20 Z1396 20) 28),(R Z7069 u80 80),(R u28 (R u20 Z1396 20) 28),(R u28 (R u20 Z1396 20) 28)⟩,(R (R Z2453 u109 109) u127 127),(R (R Z4074 u36 36) u100 100)⟩,⟨⟨(R u28 Z556 28),(R (R Z5699 u36 36) u100 100),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1659,Z7278,Z1659,Z1659⟩,(R u117 Z2854 117),Z4824⟩,⟨⟨(R u1 Z823 1),Z6746,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1995 7),Z7557,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3328,(R Z5021 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5245,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z964 u84 84) u87 87),Z6803,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z2064,Z7669,Z2064,Z2064⟩,Z3415⟩,⟨⟨Z287,(R Z5402 u127 127),Z287,Z287⟩,⟨Z1228,(R Z6938 u80 80),Z1228,Z1228⟩,Z2254,Z3760⟩,⟨⟨Z472,Z5608,Z472,Z472⟩,⟨Z1487,Z7151,Z1487,Z1487⟩,Z2613,(R (R Z4478 u36 36) u100 100)⟩,⟨⟨Z615,Z5771,Z615,Z615⟩,⟨(R Z1787 u36 36),Z7379,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u57 Z2947 57),Z4857⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5324,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z983 20),Z6857,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u121 Z2123 121),Z7719,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3503⟩,⟨⟨(R u71 Z320 71),Z5441,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1282,Z6985,Z1282,Z1282⟩,Z2291,Z3860⟩,⟨⟨Z493,Z5645,Z493,Z493⟩,⟨Z1554,(R Z7195 u80 80),Z1554,Z1554⟩,(R Z2663 u113 113),(R Z4730 u127 127)⟩,⟨⟨(R u110 Z687 110),(R (R Z5837 u109 109) u127 127),(R u110 Z687 110),(R u110 Z687 110)⟩,⟨(R Z1897 u53 53),(R Z7443 u80 80),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u57 Z3033 57),Z4921⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5350,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1076,Z6889,Z1076,Z1076⟩,⟨Z2189,Z7788,Z2189,Z2189⟩,Z3632⟩,⟨⟨(R u7 Z343 7),(R Z5508 u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1381,Z7032,Z1381,Z1381⟩,Z2404,Z3885⟩,⟨⟨Z541,(R (R (R Z5672 u36 36) u100 100) u109 109),Z541,Z541⟩,⟨Z1606,Z7261,Z1606,Z1606⟩,(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),Z4790⟩,⟨⟨(R u71 Z748 71),Z6720,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u110 Z1961 110),(R Z7479 u80 80),(R u110 Z1961 110),(R u110 Z1961 110)⟩,(R (R (R Z3123 u92 92) u122 122) u128 128),Z4966⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z5377,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u7 Z1139 7),Z6912,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2233,Z7838,Z2233,Z2233⟩,Z3707⟩,⟨⟨(R u65 Z422 65),Z5567,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 (R u20 Z1405 20) 28),(R Z7077 u80 80),(R u28 (R u20 Z1405 20) 28),(R u28 (R u20 Z1405 20) 28)⟩,Z2463,(R (R Z4268 u36 36) u100 100)⟩,⟨⟨(R u28 Z563 28),(R (R (R Z5706 u36 36) u100 100) u127 127),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u65 Z1692 65),Z7286,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2878,Z4829⟩,⟨⟨(R u65 Z849 65),Z6757,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2010 71),Z7584,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3352,(R Z5029 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5274,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z971 20),Z6810,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z2077 u100 100),Z7698,(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3427⟩,⟨⟨Z294,(R Z5416 u127 127),Z294,Z294⟩,⟨(R (R Z1233 u84 84) u87 87),(R Z6943 u80 80),(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,Z2269,Z3823⟩,⟨⟨Z480,Z5614,Z480,Z480⟩,⟨(R (R Z1498 u94 94) u125 125),Z7158,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2644,(R (R Z4488 u36 36) u100 100)⟩,⟨⟨Z628,Z5786,Z628,Z628⟩,⟨Z1791,(R Z7412 u80 80),Z1791,Z1791⟩,(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R Z4867 u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5333,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 (R u20 Z987 20) 28),Z6869,(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,⟨(R Z2159 u46 46),Z7725,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3525⟩,⟨⟨(R u71 Z327 71),(R (R Z5445 u36 36) u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1322,Z6991,Z1322,Z1322⟩,Z2310,Z3868⟩,⟨⟨Z515,(R (R Z5653 u36 36) u100 100),Z515,Z515⟩,⟨Z1569,Z7224,Z1569,Z1569⟩,(R u20 Z2673 20),(R (R Z4739 u36 36) u100 100)⟩,⟨⟨(R u7 Z707 7),(R Z5868 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u117 Z1909 117),(R Z7457 u80 80),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u121 Z3048 121),Z4927⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5354 u36 36) u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1102,Z6894,Z1102,Z1102⟩,⟨Z2207,Z7795,Z2207,Z2207⟩,Z3645⟩,⟨⟨(R u71 Z364 71),Z5514,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1387,Z7046,Z1387,Z1387⟩,Z2426,(R (R Z4002 u36 36) u100 100)⟩,⟨⟨Z546,(R (R (R Z5679 u36 36) u100 100) u127 127),Z546,Z546⟩,⟨Z1614,Z7266,Z1614,Z1614⟩,(R u62 Z2792 62),Z4796⟩,⟨⟨Z770,Z6729,Z770,Z770⟩,⟨Z1977,(R Z7484 u80 80),Z1977,Z1977⟩,(R (R u62 (R Z3194 u46 46) 62) u64 64),Z4981⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5382 u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1146 7),Z6918,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2237,Z7847,Z2237,Z2237⟩,Z3715⟩,⟨⟨(R u65 Z430 65),(R (R Z5588 u36 36) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 (R u20 Z1409 20) 28),Z7105,(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,(R (R Z2480 u46 46) u64 64),Z4334⟩,⟨⟨Z574,Z5715,Z574,Z574⟩,⟨(R u65 Z1703 65),Z7290,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2900 u64 64),Z4835⟩,⟨⟨Z864,(R Z6764 u80 80),Z864,Z864⟩,⟨(R u71 Z2018 71),Z7603,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3372,Z5194⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5206,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u114 Z909 114),(R Z6782 u80 80),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z2030,Z7630,Z2030,Z2030⟩,Z3380⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5392 u109 109),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u20 Z1195 20),Z6927,(R u20 Z1195 20),(R u20 Z1195 20)⟩,Z2242,Z3735⟩,⟨⟨Z453,(R (R Z5595 u36 36) u100 100),Z453,Z453⟩,⟨(R u28 (R u20 Z1414 20) 28),Z7123,(R u28 (R u20 Z1414 20) 28),(R u28 (R u20 Z1414 20) 28)⟩,(R (R Z2505 u80 80) u128 128),(R (R Z4422 u36 36) u100 100)⟩,⟨⟨(R Z594 u80 80),(R Z5753 u109 109),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R u114 Z1746 114),(R Z7302 u80 80),(R u114 Z1746 114),(R u114 Z1746 114)⟩,Z2923,(R (R Z4840 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z5310,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z976 20),Z6815,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2083,Z7704,Z2083,Z2083⟩,Z3446⟩,⟨⟨(R u7 Z305 7),Z5429,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1270 121),Z6963,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2278,Z3828⟩,⟨⟨Z486,Z5620,Z486,Z486⟩,⟨(R u62 Z1513 62),Z7168,(R u62 Z1513 62),(R u62 Z1513 62)⟩,Z2649,(R (R Z4506 u36 36) u100 100)⟩,⟨⟨(R Z651 u109 109),Z5809,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R Z1813 u100 100),(R Z7423 u80 80),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u57 Z3019 57),(R Z4875 u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5341,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1046 u53 53),Z6881,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u110 Z2167 110),Z7730,(R u110 Z2167 110),(R u110 Z2167 110)⟩,Z3570⟩,⟨⟨(R u7 Z335 7),(R (R Z5452 u36 36) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1341,Z7018,Z1341,Z1341⟩,(R u126 (R u110 Z2390 110) 126),Z3878⟩,⟨⟨Z523,(R (R Z5661 u36 36) u100 100),Z523,Z523⟩,⟨Z1585,Z7240,Z1585,Z1585⟩,Z2697,(R (R Z4772 u36 36) u100 100)⟩,⟨⟨(R u7 Z719 7),(R Z6333 u80 80),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1931,(R Z7464 u80 80),Z1931,Z1931⟩,Z3071,Z4942⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5361 u36 36) u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1124 u94 94) u118 118),Z6899,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2220,Z7823,Z2220,Z2220⟩,Z3663⟩,⟨⟨Z387,(R (R (R Z5524 u36 36) u100 100) u109 109),Z387,Z387⟩,⟨(R Z1392 u92 92),Z7059,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R (R Z2450 u109 109) u127 127),Z4030⟩,⟨⟨Z553,(R (R Z5690 u36 36) u100 100),Z553,Z553⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),Z7274,(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,Z2850,Z4811⟩,⟨⟨Z783,Z6737,Z783,Z783⟩,⟨(R u7 Z1990 7),Z7499,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z3235 u64 64),(R (R Z5000 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5235 u36 36) u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z926 20),Z6793,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z2053 u36 36),Z7636,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z3386⟩,⟨⟨Z269,Z5398,Z269,Z269⟩,⟨Z1222,(R Z6933 u80 80),Z1222,Z1222⟩,Z2248,Z3757⟩,⟨⟨Z467,Z5599,Z467,Z467⟩,⟨Z1470,Z7127,Z1470,Z1470⟩,(R (R u114 (R Z2610 u113 113) 114) u122 122),(R Z4466 u127 127)⟩,⟨⟨(R (R Z598 u80 80) u92 92),(R Z5761 u109 109),(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨(R Z1760 u100 100),Z7346,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R (R Z2930 u118 118) u128 128),(R (R Z4846 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5316,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z980 20),Z6837,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u121 Z2112 121),Z7714,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3471⟩,⟨⟨(R u7 Z317 7),Z5436,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1277 121),Z6975,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2287,Z3854⟩,⟨⟨Z490,(R Z5630 u109 109),Z490,Z490⟩,⟨(R u62 Z1519 62),(R Z7189 u80 80),(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R Z2660 u113 113),(R Z4590 u109 109)⟩,⟨⟨Z657,(R Z5821 u109 109),Z657,Z657⟩,⟨Z1871,(R Z7440 u80 80),Z1871,Z1871⟩,(R u57 Z3030 57),(R Z4888 u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5345,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u117 Z1058 117),(R Z6886 u80 80),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2177,Z7778,Z2177,Z2177⟩,Z3611⟩,⟨⟨(R u7 Z339 7),(R Z5486 u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1358,Z7028,Z1358,Z1358⟩,(R u110 (R Z2396 u109 109) 110),Z3882⟩,⟨⟨Z535,(R (R Z5667 u36 36) u100 100),Z535,Z535⟩,⟨(R (R Z1603 u87 87) u127 127),Z7247,(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R Z4787 u36 36) u100 100)⟩,⟨⟨(R u71 Z742 71),(R Z6716 u80 80),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1951,(R Z7470 u80 80),Z1951,Z1951⟩,(R (R (R Z3119 u92 92) u122 122) u128 128),Z4953⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z5372 u127 127),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u7 Z1132 7),Z6909,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2226,Z7829,Z2226,Z2226⟩,Z3690⟩,⟨⟨(R u65 Z415 65),Z5549,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 (R u20 Z1399 20) 28),(R Z7073 u80 80),(R u28 (R u20 Z1399 20) 28),(R u28 (R u20 Z1399 20) 28)⟩,Z2454,(R (R Z4076 u36 36) u100 100)⟩,⟨⟨(R u28 Z558 28),(R (R Z5700 u36 36) u100 100),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u1 Z1663 1),Z7282,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2857,(R (R Z4826 u36 36) u100 100)⟩,⟨⟨(R u65 Z840 65),(R Z6749 u80 80),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1996 7),Z7561,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3335,Z5022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5256 u36 36) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z966 u84 84) u87 87),Z6804,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z2070,Z7672,Z2070,Z2070⟩,Z3422⟩,⟨⟨Z289,Z5409,Z289,Z289⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z6939 u80 80),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,Z2255,Z3762⟩,⟨⟨Z476,(R Z5609 u109 109),Z476,Z476⟩,⟨(R (R Z1495 u94 94) u125 125),Z7153,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2623,(R (R (R Z4484 u36 36) u100 100) u109 109)⟩,⟨⟨Z620,Z5772,Z620,Z620⟩,⟨(R Z1788 u36 36),Z7382,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u121 Z2956 121),Z4859⟩⟩,⟨⟨⟨Z35,Z5325,Z35,Z35⟩,⟨(R u28 (R u20 Z984 20) 28),Z6858,(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,⟨(R u121 Z2125 121),Z7721,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3505⟩,⟨⟨(R u71 Z322 71),(R Z5442 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1288,Z6987,Z1288,Z1288⟩,(R Z2292 u100 100),Z3861⟩,⟨⟨Z503,Z5650,Z503,Z503⟩,⟨Z1557,(R Z7197 u80 80),Z1557,Z1557⟩,(R Z2665 u113 113),Z4734⟩,⟨⟨(R u110 Z696 110),Z5845,(R u110 Z696 110),(R u110 Z696 110)⟩,⟨Z1898,(R Z7453 u80 80),Z1898,Z1898⟩,(R u57 Z3034 57),Z4923⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5351 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1079,Z6890,Z1079,Z1079⟩,⟨Z2194,Z7791,Z2194,Z2194⟩,Z3633⟩,⟨⟨(R u7 Z344 7),(R (R Z5509 u36 36) u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1384,Z7033,Z1384,Z1384⟩,Z2407,Z3986⟩,⟨⟨Z543,(R (R Z5673 u36 36) u100 100),Z543,Z543⟩,⟨(R u28 Z1607 28),Z7262,(R u28 Z1607 28),(R u28 Z1607 28)⟩,(R (R u117 (R Z2771 u113 113) 117) u125 125),(R Z4791 u109 109)⟩,⟨⟨(R u71 Z749 71),Z6723,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1963,(R Z7480 u80 80),Z1963,Z1963⟩,(R u62 (R u57 Z3125 57) 62),Z4977⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z5379,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R u7 Z1141 7),Z6913,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2234,Z7843,Z2234,Z2234⟩,Z3708⟩,⟨⟨(R u65 Z424 65),Z5570,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1406 28),(R Z7078 u80 80),(R u28 Z1406 28),(R u28 Z1406 28)⟩,Z2472,Z4303⟩,⟨⟨Z564,(R (R (R Z5707 u36 36) u100 100) u127 127),Z564,Z564⟩,⟨(R u65 Z1694 65),Z7287,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2884,(R Z4830 u109 109)⟩,⟨⟨(R u65 Z851 65),Z6759,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2012 71),Z7585,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3353,(R Z5034 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5275,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u28 (R u20 Z972 20) 28),Z6811,(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨(R Z2078 u100 100),Z7700,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3428⟩,⟨⟨Z295,(R Z5417 u127 127),Z295,Z295⟩,⟨Z1235,(R Z6945 u80 80),Z1235,Z1235⟩,Z2271,Z3824⟩,⟨⟨Z481,Z5615,Z481,Z481⟩,⟨(R u62 Z1504 62),Z7163,(R u62 Z1504 62),(R u62 Z1504 62)⟩,Z2645,(R (R Z4494 u36 36) u100 100)⟩,⟨⟨Z646,(R Z5788 u127 127),Z646,Z646⟩,⟨Z1802,(R Z7415 u80 80),Z1802,Z1802⟩,(R u62 (R u57 Z2966 57) 62),(R Z4868 u109 109)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5337,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u28 (R u20 Z988 20) 28),Z6874,(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,⟨(R Z2161 u46 46),Z7726,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3528⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5446 u36 36) u100 100) u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z7011,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,(R Z2316 u46 46),Z3873⟩,⟨⟨Z517,(R (R Z5654 u36 36) u100 100),Z517,Z517⟩,⟨Z1574,Z7227,Z1574,Z1574⟩,(R u20 Z2675 20),Z4741⟩,⟨⟨(R u7 Z710 7),(R Z5872 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1919 u109 109),(R Z7458 u80 80),(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u121 Z3058 121),Z4935⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5355 u36 36) u100 100) u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1103,Z6895,Z1103,Z1103⟩,⟨Z2210,Z7802,Z2210,Z2210⟩,Z3647⟩,⟨⟨(R u71 Z366 71),Z5519,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1388 u92 92),Z7048,(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2432,Z4014⟩,⟨⟨Z547,(R (R (R Z5680 u36 36) u100 100) u109 109),Z547,Z547⟩,⟨(R u28 Z1618 28),Z7267,(R u28 Z1618 28),(R u28 Z1618 28)⟩,Z2825,Z4797⟩,⟨⟨Z771,Z6731,Z771,Z771⟩,⟨(R u7 Z1981 7),(R Z7485 u80 80),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3231,Z4989⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5383,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1148 7),Z6919,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2238,Z7849,Z2238,Z2238⟩,Z3716⟩,⟨⟨(R u65 Z431 65),(R (R Z5589 u36 36) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1410 28),Z7111,(R u28 Z1410 28),(R u28 Z1410 28)⟩,(R u110 Z2481 110),Z4350⟩,⟨⟨Z576,(R Z5717 u109 109),Z576,Z576⟩,⟨(R Z1706 u113 113),(R Z7293 u80 80),(R Z1706 u113 113),(R Z1706 u113 113)⟩,(R Z2904 u64 64),Z4836⟩,⟨⟨(R u20 Z875 20),Z6765,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u71 Z2019 71),Z7615,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3373,Z5195⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5210 u36 36) u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u114 Z910 114),(R Z6788 u80 80),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z2044,Z7631,Z2044,Z2044⟩,Z3382⟩,⟨⟨Z247,(R Z5394 u109 109),Z247,Z247⟩,⟨Z1197,Z6928,Z1197,Z1197⟩,Z2243,Z3737⟩,⟨⟨Z456,(R (R Z5596 u36 36) u100 100),Z456,Z456⟩,⟨Z1447,Z7124,Z1447,Z1447⟩,(R u114 Z2602 114),Z4441⟩,⟨⟨(R (R Z595 u80 80) u92 92),Z5754,(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨(R u114 Z1755 114),(R Z7303 u80 80),(R u114 Z1755 114),(R u114 Z1755 114)⟩,(R (R Z2925 u118 118) u128 128),(R (R (R Z4841 u36 36) u100 100) u109 109)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5312 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z977 20),Z6816,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u57 Z2086 57),Z7705,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3449⟩,⟨⟨(R u7 Z309 7),(R (R Z5431 u36 36) u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1271 121),Z6968,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2280,Z3829⟩,⟨⟨Z487,Z5622,Z487,Z487⟩,⟨(R u62 Z1515 62),Z7169,(R u62 Z1515 62),(R u62 Z1515 62)⟩,Z2657,(R (R Z4508 u36 36) u100 100)⟩,⟨⟨Z652,(R Z5810 u127 127),Z652,Z652⟩,⟨(R Z1814 u100 100),(R Z7435 u80 80),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u57 Z3020 57),(R Z4876 u109 109)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5342,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1047 u53 53),Z6882,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z2171,Z7731,Z2171,Z2171⟩,Z3591⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5453 u36 36) u100 100) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u28 Z1346 28),Z7021,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R u126 (R u110 Z2391 110) 126),Z3879⟩,⟨⟨Z525,(R (R (R Z5662 u36 36) u100 100) u127 127),Z525,Z525⟩,⟨Z1591,Z7241,Z1591,Z1591⟩,(R u114 Z2703 114),Z4782⟩,⟨⟨(R u7 Z720 7),Z6525,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1934,(R Z7465 u80 80),Z1934,Z1934⟩,(R u28 Z3091 28),(R Z4944 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5362 u36 36) u100 100) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z6900,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2222,Z7824,Z2222,Z2222⟩,Z3670⟩,⟨⟨(R u1 Z389 1),(R (R Z5529 u36 36) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1393,Z7064,Z1393,Z1393⟩,(R (R Z2451 u109 109) u127 127),Z4038⟩,⟨⟨(R u28 Z554 28),(R (R Z5691 u36 36) u100 100),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z7275,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,(R Z2851 u53 53),(R Z4812 u127 127)⟩,⟨⟨Z784,Z6743,Z784,Z784⟩,⟨(R u7 Z1992 7),Z7519,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3319,(R (R (R Z5001 u36 36) u100 100) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5237,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z943,Z6800,Z943,Z943⟩,⟨(R Z2055 u36 36),Z7638,(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z3388⟩,⟨⟨Z270,Z5400,Z270,Z270⟩,⟨Z1223,(R Z6935 u80 80),Z1223,Z1223⟩,Z2249,Z3758⟩,⟨⟨Z469,Z5601,Z469,Z469⟩,⟨Z1484,Z7145,Z1484,Z1484⟩,(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R Z4469 u36 36) u100 100)⟩,⟨⟨Z599,(R Z5766 u109 109),Z599,Z599⟩,⟨Z1765,Z7349,Z1765,Z1765⟩,(R u57 Z2938 57),(R (R Z4847 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5318,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u28 (R u20 Z981 20) 28),Z6853,(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,⟨(R u121 Z2117 121),Z7716,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3472⟩,⟨⟨(R u71 Z318 71),Z5438,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1279 121),Z6983,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2289 u100 100),Z3858⟩,⟨⟨Z491,Z5635,Z491,Z491⟩,⟨(R u62 Z1520 62),(R Z7191 u80 80),(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R Z2661 u113 113),(R Z4619 u127 127)⟩,⟨⟨Z663,(R Z5830 u109 109),Z663,Z663⟩,⟨Z1893,(R Z7441 u80 80),Z1893,Z1893⟩,(R u57 Z3031 57),Z4901⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5347,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u117 Z1067 117),Z6887,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u110 Z2180 110),Z7779,(R u110 Z2180 110),(R u110 Z2180 110)⟩,Z3613⟩,⟨⟨(R u7 Z341 7),(R Z5493 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1378,Z7030,Z1378,Z1378⟩,Z2401,Z3883⟩,⟨⟨Z538,(R (R Z5669 u36 36) u100 100),Z538,Z538⟩,⟨(R (R Z1604 u87 87) u127 127),Z7258,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),Z4788⟩,⟨⟨(R u71 Z745 71),Z6717,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u110 Z1955 110),(R Z7471 u80 80),(R u110 Z1955 110),(R u110 Z1955 110)⟩,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R Z4954 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z5373,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u7 Z1135 7),Z6910,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2230,Z7831,Z2230,Z2230⟩,Z3691⟩,⟨⟨(R u65 Z418 65),(R Z5550 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 (R u20 Z1402 20) 28),(R Z7074 u80 80),(R u28 (R u20 Z1402 20) 28),(R u28 (R u20 Z1402 20) 28)⟩,Z2459,Z4254⟩,⟨⟨(R u28 Z560 28),(R (R (R Z5701 u36 36) u100 100) u127 127),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u1 Z1672 1),Z7283,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u117 Z2863 117),Z4827⟩,⟨⟨(R u65 Z843 65),Z6750,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1997 7),Z7564,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3337,Z5024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5258,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z967 u84 84),Z6807,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2071,Z7681,Z2071,Z2071⟩,Z3424⟩,⟨⟨Z290,Z5410,Z290,Z290⟩,⟨(R (R Z1230 u84 84) u87 87),(R Z6941 u80 80),(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,Z2258,Z3763⟩,⟨⟨Z477,Z5610,Z477,Z477⟩,⟨(R (R Z1496 u94 94) u125 125),Z7154,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2632,(R (R Z4486 u36 36) u100 100)⟩,⟨⟨Z621,Z5780,Z621,Z621⟩,⟨(R Z1789 u36 36),Z7388,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u121 Z2957 121),(R Z4860 u109 109)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5328 u36 36) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u28 (R u20 Z985 20) 28),Z6860,(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,⟨(R Z2131 u109 109),Z7723,(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z3519⟩,⟨⟨(R u71 Z324 71),(R (R Z5443 u36 36) u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u28 Z1302 28),Z6988,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R Z2293 u100 100),Z3863⟩,⟨⟨Z506,(R Z5651 u127 127),Z506,Z506⟩,⟨Z1560,(R Z7198 u80 80),Z1560,Z1560⟩,Z2666,Z4735⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5850,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u117 Z1900 117),(R Z7454 u80 80),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u121 Z3046 121),Z4924⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5352 u36 36) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1098,Z6892,Z1098,Z1098⟩,⟨Z2196,Z7792,Z2196,Z2196⟩,Z3642⟩,⟨⟨(R u71 Z361 71),Z5511,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1385,(R Z7038 u80 80),Z1385,Z1385⟩,Z2413,Z3990⟩,⟨⟨Z544,(R (R Z5677 u36 36) u100 100),Z544,Z544⟩,⟨(R u28 Z1611 28),Z7264,(R u28 Z1611 28),(R u28 Z1611 28)⟩,(R u62 Z2786 62),Z4792⟩,⟨⟨(R u71 Z751 71),Z6725,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u110 Z1968 110),(R Z7482 u80 80),(R u110 Z1968 110),(R u110 Z1968 110)⟩,(R u62 (R u57 Z3130 57) 62),(R Z4978 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5380,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1143 7),Z6914,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2235,Z7844,Z2235,Z2235⟩,Z3710⟩,⟨⟨(R u65 Z427 65),(R Z5586 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1407 28),(R Z7081 u80 80),(R u28 Z1407 28),(R u28 Z1407 28)⟩,(R (R Z2475 u46 46) u64 64),Z4320⟩,⟨⟨(R u28 Z565 28),Z5710,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u65 Z1698 65),Z7288,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2888,Z4831⟩,⟨⟨(R u65 Z854 65),Z6760,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2013 71),Z7586,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3355,(R Z5041 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5277 u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z973 20),Z6812,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z2079 u100 100),Z7701,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3430⟩,⟨⟨Z296,(R (R Z5419 u36 36) u100 100),Z296,Z296⟩,⟨(R u57 Z1242 57),Z6946,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2272,Z3825⟩,⟨⟨Z482,(R Z5616 u127 127),Z482,Z482⟩,⟨(R u62 Z1507 62),Z7164,(R u62 Z1507 62),(R u62 Z1507 62)⟩,Z2646,(R (R Z4495 u36 36) u100 100)⟩,⟨⟨(R Z647 u109 109),(R Z5794 u109 109),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1803,(R Z7416 u80 80),Z1803,Z1803⟩,(R u62 (R u57 Z2971 57) 62),Z4869⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5338,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z989 20),Z6875,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z2162 u46 46),Z7727,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3531⟩,⟨⟨(R u71 Z331 71),(R (R Z5447 u36 36) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z7012,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,(R Z2318 u46 46),Z3874⟩,⟨⟨Z518,(R (R (R Z5655 u36 36) u100 100) u109 109),Z518,Z518⟩,⟨Z1578,Z7231,Z1578,Z1578⟩,(R u20 Z2684 20),Z4749⟩,⟨⟨(R u7 Z713 7),Z6057,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1924,(R Z7460 u80 80),Z1924,Z1924⟩,(R u121 Z3059 121),Z4938⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5356 u36 36) u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1105,Z6896,Z1105,Z1105⟩,⟨Z2212,Z7811,Z2212,Z2212⟩,Z3649⟩,⟨⟨(R u71 Z367 71),(R Z5520 u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1389 u92 92),Z7052,(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2434,Z4021⟩,⟨⟨(R u28 Z549 28),(R (R (R Z5684 u36 36) u100 100) u109 109),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 Z1623 28),Z7269,(R u28 Z1623 28),(R u28 Z1623 28)⟩,Z2830,(R Z4798 u127 127)⟩,⟨⟨Z777,Z6732,Z777,Z777⟩,⟨(R u7 Z1984 7),Z7495,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R Z3232 u64 64),(R Z4990 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5387,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1149 7),Z6920,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2239,Z7850,Z2239,Z2239⟩,Z3719⟩,⟨⟨Z436,(R (R (R Z5590 u36 36) u100 100) u109 109),Z436,Z436⟩,⟨(R u28 (R u20 Z1411 20) 28),Z7119,(R u28 (R u20 Z1411 20) 28),(R u28 (R u20 Z1411 20) 28)⟩,(R u110 Z2482 110),Z4362⟩,⟨⟨Z581,(R Z5730 u109 109),Z581,Z581⟩,⟨Z1712,(R Z7294 u80 80),Z1712,Z1712⟩,Z2910,(R Z4837 u127 127)⟩,⟨⟨(R u114 Z897 114),Z6766,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u71 Z2021 71),Z7624,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3375,(R (R Z5196 u36 36) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23533 ok23533)
