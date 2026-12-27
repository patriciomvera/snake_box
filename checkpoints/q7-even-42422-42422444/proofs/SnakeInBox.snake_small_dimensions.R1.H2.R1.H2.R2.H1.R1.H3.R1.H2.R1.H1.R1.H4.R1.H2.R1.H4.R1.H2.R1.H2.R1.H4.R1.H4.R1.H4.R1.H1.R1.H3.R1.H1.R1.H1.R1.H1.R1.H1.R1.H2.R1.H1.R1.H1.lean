import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s35697 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 12214255627) (lf 972885277557784644) (lf 90117)) (node (lf 125355869642914) (lf 116560312827956) (lf 125355869642914) (lf 125355869642914)) (node (lf 48933166948361) (lf 6124949611188743929864) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407411994831) (lf 693636810684973078) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 139275) (lf 109955994943512) (lf 139275) (lf 139275)) (node (lf 97318390292621) (lf 17047175226) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839167571) (lf 7969741112153366380552) (lf 5839167571) (lf 5839167571)) (node (lf 3326221) (lf 720660608143589402) (lf 3326221) (lf 3326221))) (node (node (lf 47832447000599) (lf 1035913683047612444) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002839869819446395028) (lf 2031856) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311374647496) (lf 6789095450437302304780) (lf 119311374647496) (lf 119311374647496)) (node (lf 3522875) (lf 882793494874718240) (lf 3522875) (lf 3522875))) (node (node (lf 121506840682651) (lf 14630469672) (lf 121506840682651) (lf 121506840682651)) (node (lf 1564735) (lf 134699301781512) (lf 1564735) (lf 1564735)) (node (lf 15504007331) (lf 7969669061156398088212) (lf 15504007331) (lf 15504007331)) (node (lf 3539307) (lf 7969822193439333613606) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1597603) (lf 14362001419) (lf 130849266532432) (lf 1597603)) (node (lf 126456052375686) (lf 8486457135990288580660) (lf 126456052375686) (lf 126456052375686)) (node (lf 58829979623499) (lf 666607516339306504) (lf 58829979623499) (lf 58829979623499)) (node (lf 679987) (lf 6125057705276382412822) (lf 679987) (lf 679987))) (node (node (lf 3288473613) (lf 900818886352863256) (lf 3288473613) (lf 3288473613)) (node (lf 7449485359) (lf 125357748158536) (lf 7449485359) (lf 7449485359)) (node (lf 48933972254741) (lf 855758702970912776) (lf 48933972254741) (lf 48933972254741)) (node (lf 3424537) (lf 765696606027989018) (lf 3424537) (lf 3424537))) (node (node (lf 31338296188951) (lf 102265050841116) (lf 31338296188951) (lf 31338296188951)) (node (lf 105015777091735) (lf 136355549610056) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610245066955) (lf 720652911562194956) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195211) (lf 1071944679627227168) (lf 3195211) (lf 3195211))) (node (node (lf 8117414155484147122316) (lf 139651667558440) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15235326147) (lf 134699570495500) (lf 15235326147) (lf 15235326147)) (node (lf 61029942616135) (lf 7231844334202947633172) (lf 61029942616135) (lf 61029942616135)) (node (lf 3416479) (lf 792726999885283370) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1122439) (lf 954873081225707592) (lf 1122439) (lf 1122439)) (node (lf 57728185999397) (lf 1116994974383554614) (lf 57728185999397) (lf 57728185999397)) (node (lf 1679437) (lf 675614717875765256) (lf 1679437) (lf 1679437)) (node (lf 16712106200) (lf 7453277321781414592534) (lf 16712106200) (lf 16712106200))) (node (node (lf 1543675923) (lf 15435874328) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 119860995244116) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406036) (lf 972852293282758664) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3195173) (lf 6493992592248802672672) (lf 3195173) (lf 3195173))) (node (node (lf 84628054252200188107210772) (lf 1080980469271134236) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12416630964) (lf 136355549708372) (lf 12416630964) (lf 12416630964)) (node (lf 1826911) (lf 7969759128750899150860) (lf 1826911) (lf 1826911)) (node (lf 3490133) (lf 792723699739787300) (lf 3490133) (lf 3490133))) (node (node (lf 10805805200) (lf 16644964392) (lf 10805805200) (lf 10805805200)) (node (lf 125908377182403) (lf 134700912476192) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731139051561) (lf 6494019607249497178132) (lf 57731139051561) (lf 57731139051561)) (node (lf 126452897726488) (lf 972874282441424944) (lf 126452897726488) (lf 126452897726488)))) (node (node (node (lf 221195) (lf 774704900767711256) (lf 221195) (lf 221195)) (node (lf 102266125508770) (lf 8486457137089800208438) (lf 102266125508770) (lf 102266125508770)) (node (lf 5436465223) (lf 720650714149552136) (lf 5436465223) (lf 5436465223)) (node (lf 3293443) (lf 82470351978518) (lf 3293443) (lf 3293443))) (node (node (lf 46732801155093) (lf 1026938369496236056) (lf 46732801155093) (lf 46732801155093)) (node (lf 1387139475112869908) (lf 128657491050586) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 122060220809366) (lf 8191020978444014092300) (lf 122060220809366) (lf 122060220809366)) (node (lf 3522861) (lf 792721500045443104) (lf 3522861) (lf 3522861))) (node (node (lf 119857237680274) (lf 12080021544) (lf 119857237680274) (lf 119857237680274)) (node (lf 105015911276715) (lf 1080990369707769956) (lf 105015911276715) (lf 105015911276715)) (node (lf 778321) (lf 909804095509413900) (lf 778321) (lf 778321)) (node (lf 3375461) (lf 90166933454884) (lf 3375461) (lf 3375461))) (node (node (lf 15235113123) (lf 16107536428) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821735768159698950) (lf 1103486374658949176) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130857655943338) (lf 81369229738004) (lf 130857655943338) (lf 130857655943338)) (node (lf 116557292929064) (lf 7969903268128231079992) (lf 116557292929064) (lf 116557292929064))))) (node (node (node (node (lf 155659) (lf 12482723851) (lf 111057654333510) (lf 155659)) (node (lf 56627600613411) (lf 126455917625396) (lf 56627600613411) (lf 56627600613411)) (node (lf 57729796874249) (lf 630578719320277000) (lf 57729796874249) (lf 57729796874249)) (node (lf 1080995317913796814) (lf 6051252714582900473878) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 647179) (lf 126450682626072) (lf 647179) (lf 647179)) (node (lf 103915728511141) (lf 1117010367815008314) (lf 103915728511141) (lf 103915728511141)) (node (lf 14430150867) (lf 765686710423339016) (lf 14430150867) (lf 14430150867)) (node (lf 3260687) (lf 6789140494130157486106) (lf 3260687) (lf 3260687))) (node (node (lf 84023517546408279848181766) (lf 94568469331996) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 34638441930791) (lf 8043699260418551283784) (lf 34638441930791) (lf 34638441930791)) (node (lf 136354006204616) (lf 7453178237092054122508) (lf 136354006204616) (lf 136354006204616)) (node (lf 3350935) (lf 999887084515278880) (lf 3350935) (lf 3350935))) (node (node (lf 103914386186381) (lf 1966120) (lf 103914386186381) (lf 103914386186381)) (node (lf 140200551866551) (lf 1103464381473275916) (lf 140200551866551) (lf 140200551866551)) (node (lf 1876069) (lf 6125012668180596998164) (lf 1876069) (lf 1876069)) (node (lf 3342703) (lf 855775195645329446) (lf 3342703) (lf 3342703)))) (node (node (node (lf 2483101701) (lf 15436144742) (lf 2483101701) (lf 2483101701)) (node (lf 22542605918217) (lf 1144030865664933940) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410416455883) (lf 666607518621007880) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007219) (lf 7010501420816051503126) (lf 2007219) (lf 2007219))) (node (node (lf 5435957257) (lf 136351521865752) (lf 5435957257) (lf 5435957257)) (node (lf 4228243495) (lf 16644636744) (lf 4228243495) (lf 4228243495)) (node (lf 1531270608053633044) (lf 7969876220142187741192) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3195163) (lf 7969786158045244817434) (lf 3195163) (lf 3195163))) (node (node (lf 48932092846103) (lf 117658213859356) (lf 48932092846103) (lf 48932092846103)) (node (lf 100617327796375) (lf 1117010369022967884) (lf 100617327796375) (lf 100617327796375)) (node (lf 999920078253867210) (lf 738667310071709708) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3440973) (lf 7231871364596804927524) (lf 3440973) (lf 3440973))) (node (node (lf 4228128799) (lf 981902372551442472) (lf 4228128799) (lf 4228128799)) (node (lf 1613893) (lf 1103483073708097556) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798918) (lf 7969714097152671875092) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 17046757387) (lf 93465468256298) (lf 17046757387) (lf 17046757387)))) (node (node (node (lf 40133852209157) (lf 139651399606344) (lf 40133852209157) (lf 40133852209157)) (node (lf 57727649128457) (lf 117659958689846) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535388872717) (lf 693629114774667272) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007229) (lf 792716004769005590) (lf 2007229) (lf 2007229))) (node (node (lf 10403094675) (lf 2080792) (lf 10403094675) (lf 10403094675)) (node (lf 12282405043) (lf 16107864148) (lf 12282405043) (lf 12282405043)) (node (lf 1761367) (lf 5903624713299868942348) (lf 1761367) (lf 1761367)) (node (lf 3211559) (lf 738678306798600224) (lf 3211559) (lf 3211559))) (node (node (lf 50031738724379) (lf 1117018062383251484) (lf 50031738724379) (lf 50031738724379)) (node (lf 16644513974) (lf 1117018066275565654) (lf 16644513974) (lf 16644513974)) (node (lf 122610245099727) (lf 7010555458514021908492) (lf 122610245099727) (lf 122610245099727)) (node (lf 3424599) (lf 7010591500505180471332) (lf 3424599) (lf 3424599))) (node (node (lf 1335331) (lf 8043591158634331406380) (lf 1335331) (lf 1335331)) (node (lf 125908377247941) (lf 1103486373316771876) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925227) (lf 792714903646765076) (lf 1925227) (lf 1925227)) (node (lf 85770966990876) (lf 96764003221552) (lf 85770966990876) (lf 85770966990876)))) (node (node (node (lf 42334217805837) (lf 918820090991050776) (lf 42334217805837) (lf 42334217805837)) (node (lf 128655344099490) (lf 1117019163639726134) (lf 128655344099490) (lf 128655344099490)) (node (lf 6375989323) (lf 6789140484234552836104) (lf 6375989323) (lf 6375989323)) (node (lf 3383707) (lf 972859988790345750) (lf 3383707) (lf 3383707))) (node (node (lf 99516339626131) (lf 1035953265466703896) (lf 99516339626131) (lf 99516339626131)) (node (lf 103916265447603) (lf 126459138850916) (lf 103916265447603) (lf 103916265447603)) (node (lf 48934106603545) (lf 6051207673089068548108) (lf 48934106603545) (lf 48934106603545)) (node (lf 3375413) (lf 7231952427191074488352) (lf 3375413) (lf 3375413))) (node (node (lf 1286173) (lf 1035926877187244072) (lf 1286173) (lf 1286173)) (node (lf 855787295844221098) (lf 139654084722788) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 5973352481) (lf 7969903243938975268876) (lf 5973352481) (lf 5973352481)) (node (lf 3506533) (lf 765703203097755686) (lf 3506533) (lf 3506533))) (node (node (lf 55528357437477) (lf 8634058105779951190060) (lf 55528357437477) (lf 55528357437477)) (node (lf 57729259987013) (lf 1103503966845255736) (lf 57729259987013) (lf 57729259987013)) (node (lf 1648378493627318350) (lf 909808493958610964) (lf 1648378493627318350) (lf 1648378493627318350)) (node (lf 11543085067) (lf 972878681561825336) (lf 11543085067) (lf 11543085067))))) (node (node (node (node (lf 548883) (lf 13422878792) (lf 6979977286) (lf 548883)) (node (lf 88859811084653856798556166) (lf 17047126068) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 119310502109321) (lf 5534689829625983565832) (lf 119310502109321) (lf 119310502109321)) (node (lf 1974510) (lf 7010483406417541988374) (lf 1974510) (lf 1974510))) (node (node (lf 81605370723245044590002182) (lf 810742494416699416) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 846773498580123812) (lf 1117019163908161594) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14698602707) (lf 7969786148149640167432) (lf 14698602707) (lf 14698602707)) (node (lf 3227925) (lf 6789149501329412243482) (lf 3227925) (lf 3227925))) (node (node (lf 117657878806662) (lf 98966515908636) (lf 117657878806662) (lf 117657878806662)) (node (lf 30239992635415) (lf 1117009269242888264) (lf 30239992635415) (lf 30239992635415)) (node (lf 1558297154224275482) (lf 8781343810401557757964) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211591) (lf 7969903254934091546656) (lf 3211591) (lf 3211591))) (node (node (lf 121506840682645) (lf 954873077803057192) (lf 121506840682645) (lf 121506840682645)) (node (lf 139650796044470) (lf 1103473177566429196) (lf 139650796044470) (lf 139650796044470)) (node (lf 13134550210374361710628) (lf 693635711844433940) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3424627) (lf 91266445000742) (lf 3424627) (lf 3424627)))) (node (node (node (lf 4630618117) (lf 1966215) (lf 4630618117) (lf 4630618117)) (node (lf 57727649128487) (lf 8486484157588052852788) (lf 57727649128487) (lf 57727649128487)) (node (lf 120410416439491) (lf 6493929528659879837704) (lf 120410416439491) (lf 120410416439491)) (node (lf 134155586912434) (lf 6789149499130388987926) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 9731940489) (lf 12482723864) (lf 9731940489) (lf 9731940489)) (node (lf 11215841098488869093392) (lf 119860458373196) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311307530389) (lf 972852292208869384) (lf 119311307530389) (lf 119311307530389)) (node (lf 3326235) (lf 882790196339834906) (lf 3326235) (lf 3326235))) (node (node (lf 31337759285257) (lf 128653330300956) (lf 31337759285257) (lf 31337759285257)) (node (lf 828762948696850582) (lf 136355549642828) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 999919527894007962) (lf 6494001588452941152268) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211601) (lf 8191102056431446442020) (lf 3211601) (lf 3211601))) (node (node (lf 6375596059) (lf 136354072313896) (lf 6375596059) (lf 6375596059)) (node (lf 55531042054213) (lf 1103503964429336596) (lf 55531042054213) (lf 55531042054213)) (node (lf 15973802210) (lf 6493992585651732906004) (lf 15973802210) (lf 15973802210)) (node (lf 98965106622488) (lf 7969822198936891752496) (lf 98965106622488) (lf 98965106622488)))) (node (node (node (lf 79791760605864921497911300) (lf 1026937269984591883) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 58827831877675) (lf 16107618358) (lf 58827831877675) (lf 58827831877675)) (node (lf 112713566560397) (lf 6272613635771236352008) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114710238) (lf 855766399552307222) (lf 17114710238) (lf 17114710238))) (node (node (lf 12013723795) (lf 136352864206872) (lf 12013723795) (lf 12013723795)) (node (lf 12550856883) (lf 125358687682646) (lf 12550856883) (lf 12550856883)) (node (lf 103367511405016791359471638) (lf 6493920523659648335884) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3326247) (lf 7453232291282698944544) (lf 3326247) (lf 3326247))) (node (node (lf 85232590957989897477251082) (lf 1144042958682406940) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1414164371814629418) (lf 139654084608086) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122610177982670) (lf 792710507210866700) (lf 122610177982670) (lf 122610177982670)) (node (lf 3440987) (lf 8191183121224739258404) (lf 3440987) (lf 3440987))) (node (node (lf 11208532131) (lf 109962706092076) (lf 11208532131) (lf 11208532131)) (node (lf 1026937276964839618) (lf 134701180911652) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1630363545428901930) (lf 7969822183543728963604) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 10469212171) (lf 882806687403638840) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 95118293082253) (lf 1035913683047514136) (lf 95118293082253) (lf 95118293082253)) (node (lf 24741897609229) (lf 116560715481146) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972619) (lf 8191093033839028895752) (lf 14966972619) (lf 14966972619)) (node (lf 3260681) (lf 999881587628425238) (lf 3260681) (lf 3260681))) (node (node (lf 98966516703378) (lf 136354877718552) (lf 98966516703378) (lf 98966516703378)) (node (lf 103915996995733) (lf 17047519332) (lf 103915996995733) (lf 103915996995733)) (node (lf 5973385241) (lf 7231799293808627335180) (lf 5973385241) (lf 5973385241)) (node (lf 3506485) (lf 8191183119025716002848) (lf 3506485) (lf 3506485))) (node (node (lf 18143888187405) (lf 954863182198259752) (lf 18143888187405) (lf 18143888187405)) (node (lf 855786745484361882) (lf 139654084771946) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7181475939) (lf 8191327223218675843084) (lf 7181475939) (lf 7181475939)) (node (lf 3178857) (lf 7969786164642314584102) (lf 3178857) (lf 3178857))) (node (node (lf 88253503491431971867082756) (lf 139654621134892) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535120453641) (lf 134703328395332) (lf 44535120453641) (lf 44535120453641)) (node (lf 13503516619794991923246) (lf 81370840432660) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 12080021515) (lf 972881979022901310) (lf 12080021515) (lf 12080021515))))) (node (node (node (node (lf 1335431) (lf 14228185172) (lf 111057654382666) (lf 1335431)) (node (lf 127005875298467) (lf 8043699249423435006004) (lf 127005875298467) (lf 127005875298467)) (node (lf 118760746287240) (lf 6124985639985762959368) (lf 118760746287240) (lf 118760746287240)) (node (lf 1974448) (lf 7969714098252183502870) (lf 1974448) (lf 1974448))) (node (node (lf 13825605766) (lf 1026915279751708696) (lf 13825605766) (lf 13825605766)) (node (lf 846773498580074636) (lf 112163608428616) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14698569875) (lf 828737103596027912) (lf 14698569875) (lf 14698569875)) (node (lf 3277079) (lf 6494019610548032061466) (lf 3277079) (lf 3277079))) (node (node (lf 13745439023113) (lf 8633886960198017777692) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015777091763) (lf 1144034165542043720) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610379350219) (lf 7010483400919983849484) (lf 122610379350219) (lf 122610379350219)) (node (lf 3342663) (lf 8191327234213792120864) (lf 3342663) (lf 3342663))) (node (node (lf 6936696433977169445004) (lf 981896874993221672) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 5570601027) (lf 134699570216972) (lf 5570601027) (lf 5570601027)) (node (lf 134155788370084) (lf 6125039689778361270292) (lf 134155788370084) (lf 134155788370084)) (node (lf 3252619) (lf 972868785957175334) (lf 3252619) (lf 3252619)))) (node (node (node (lf 73735) (lf 2031627) (lf 73735) (lf 73735)) (node (lf 31339370061861) (lf 1080990366486544436) (lf 31339370061861) (lf 31339370061861)) (node (lf 1053955576194228418) (lf 675614715594063880) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 2007221) (lf 8191102048734865047574) (lf 2007221) (lf 2007221))) (node (node (lf 11879456905) (lf 14227767320) (lf 11879456905) (lf 11879456905)) (node (lf 132503030833297) (lf 16107798604) (lf 132503030833297) (lf 132503030833297)) (node (lf 121510599237781) (lf 909801898499457032) (lf 121510599237781) (lf 121510599237781)) (node (lf 3490077) (lf 909811794104107034) (lf 3490077) (lf 3490077))) (node (node (lf 48930482233353) (lf 7822320292945868685340) (lf 48930482233353) (lf 48930482233353)) (node (lf 31339772813337) (lf 1117018066141347924) (lf 31339772813337) (lf 31339772813337)) (node (lf 14832804045) (lf 747674510937079820) (lf 14832804045) (lf 14832804045)) (node (lf 3375445) (lf 7969759141945038684196) (lf 3375445) (lf 3375445))) (node (node (lf 1318945) (lf 131956831207464) (lf 1318945) (lf 1318945)) (node (lf 117111478853827) (lf 134700509741082) (lf 117111478853827) (lf 117111478853827)) (node (lf 130857387704486) (lf 6494001592850987663380) (lf 130857387704486) (lf 130857387704486)) (node (lf 112155286503435) (lf 7969849220534656024624) (lf 112155286503435) (lf 112155286503435)))) (node (node (node (lf 109960827576454) (lf 1035945571099918422) (lf 109960827576454) (lf 109960827576454)) (node (lf 102815948431523) (lf 7822320307239519846454) (lf 102815948431523) (lf 102815948431523)) (node (lf 120960038027404) (lf 720650711867850760) (lf 120960038027404) (lf 120960038027404)) (node (lf 3187075) (lf 882787997316579350) (lf 3187075) (lf 3187075))) (node (node (lf 7748434236364146507923) (lf 1053958868151468056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824083) (lf 16644751446) (lf 12550824083) (lf 12550824083)) (node (lf 122609976631447) (lf 666609715362562060) (lf 122609976631447) (lf 122609976631447)) (node (lf 3244331) (lf 747685506053357600) (lf 3244331) (lf 3244331))) (node (node (lf 120407060603027) (lf 954857684640038952) (lf 120407060603027) (lf 120407060603027)) (node (lf 105016045559963) (lf 1117019166055645274) (lf 105016045559963) (lf 105016045559963)) (node (lf 1144036915530088654) (lf 7969822179145682452492) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3277151) (lf 90166933372964) (lf 3277151) (lf 3277151))) (node (node (lf 11476983971) (lf 119858310889516) (lf 11476983971) (lf 11476983971)) (node (lf 98530627489893313900199942) (lf 1103512761596231716) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407411765419) (lf 7453367392674450538516) (lf 131407411765419) (lf 131407411765419)) (node (lf 100059182333963) (lf 972878680487936056) (lf 100059182333963) (lf 100059182333963)))) (node (node (node (lf 94568470151309) (lf 139648445939736) (lf 94568470151309) (lf 94568470151309)) (node (lf 1351104630041640972) (lf 126456320278586) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5436448841) (lf 6789149491433807593480) (lf 5436448841) (lf 5436448841)) (node (lf 3195149) (lf 6789122479731647971354) (lf 3195149) (lf 3195149))) (node (node (lf 116560313417877) (lf 810733698323644444) (lf 116560313417877) (lf 116560313417877)) (node (lf 101716973625493) (lf 17047535718) (lf 101716973625493) (lf 101716973625493)) (node (lf 136903762043093) (lf 675616916899020812) (lf 136903762043093) (lf 136903762043093)) (node (lf 3359035) (lf 8191210140623480274976) (lf 3359035) (lf 3359035))) (node (node (lf 1279039888305586188) (lf 13422362664) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12685058221) (lf 1103473177297993736) (lf 12685058221) (lf 12685058221)) (node (lf 15369789635) (lf 6124994653782087483412) (lf 15369789635) (lf 15369789635)) (node (lf 3391851) (lf 7231952430489609371686) (lf 3391851) (lf 3391851))) (node (node (lf 125905692565667) (lf 102266661453876) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933703852101) (lf 16442523728) (lf 48933703852101) (lf 48933703852101)) (node (lf 140203907735783) (lf 5903651740395191353366) (lf 140203907735783) (lf 140203907735783)) (node (lf 1035926879402246196) (lf 107757508804676) (lf 1035926879402246196) (lf 1035926879402246196)))))) (node (node (node (node (node (lf 155653) (lf 954863185621057590) (lf 107759119499332) (lf 155653)) (node (lf 125356406513826) (lf 117659824472116) (lf 125356406513826) (lf 125356406513826)) (node (lf 57729259970569) (lf 6272523563778688778248) (lf 57729259970569) (lf 57729259970569)) (node (lf 140203773485263) (lf 693636811356061718) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 385041) (lf 112155286634520) (lf 385041) (lf 385041)) (node (lf 103915460059301) (lf 1117002671233499194) (lf 103915460059301) (lf 103915460059301)) (node (lf 6107603027) (lf 8191102041038283653128) (lf 6107603027) (lf 6107603027)) (node (lf 3162383) (lf 7969714100451206758426) (lf 3162383) (lf 3162383))) (node (node (lf 84022336846697872777953286) (lf 131951864643612) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9002857884217955877012) (lf 2081008) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136354006221012) (lf 7010456379322219577356) (lf 136354006221012) (lf 136354006221012)) (node (lf 3244351) (lf 909815090625691680) (lf 3244351) (lf 3244351))) (node (node (lf 86322065875085) (lf 15301640232) (lf 86322065875085) (lf 86322065875085)) (node (lf 11732412989545260630046) (lf 134699301863432) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15772442819) (lf 8191029990041315360788) (lf 15772442819) (lf 15772442819)) (node (lf 3162479) (lf 8191183122324250886182) (lf 3162479) (lf 3162479)))) (node (node (node (lf 106663500726406) (lf 14630838362) (lf 999917871512141912) (lf 106663500726406)) (node (lf 1035927981061849222) (lf 8634031088580233429044) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99739700883462732043010058) (lf 666607517010395144) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1666396739890462770) (lf 6272631657866327261206) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5435957261) (lf 1026919677798285336) (lf 5435957261) (lf 5435957261)) (node (lf 3154468903) (lf 126457259802696) (lf 3154468903) (lf 3154468903)) (node (lf 1531272257522516036) (lf 882780298453483528) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3490073) (lf 792718201510559770) (lf 3490073) (lf 3490073))) (node (node (lf 48930482233367) (lf 109961632350236) (lf 48930482233367) (lf 48930482233367)) (node (lf 101717107859607) (lf 139654084493384) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245066907) (lf 7969714092754625363980) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260747) (lf 6494001601647080685604) (lf 3260747) (lf 3260747))) (node (node (lf 8117414157133615890572) (lf 963886874261880872) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14161633475) (lf 1103512759985618956) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616103) (lf 720657308937617428) (lf 61029942616103) (lf 61029942616103)) (node (lf 3383707) (lf 7969849217236121141290) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1237127) (lf 963880280480464968) (lf 1237127) (lf 1237127)) (node (lf 57727112224777) (lf 109963377180726) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535388921925) (lf 5903651732698609958920) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712106168) (lf 792716003158392854) (lf 16712106168) (lf 16712106168))) (node (node (lf 1812111379) (lf 15704342552) (lf 1812111379) (lf 1812111379)) (node (lf 3691421747) (lf 125358553464916) (lf 3691421747) (lf 3691421747)) (node (lf 9002984002601856041108) (lf 999873891047030792) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3227941) (lf 6789140497428692369440) (lf 3227941) (lf 3227941))) (node (node (lf 84628054252200188107210760) (lf 1144030864054321180) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 136351858475188) (lf 139654084591700) (lf 136351858475188) (lf 136351858475188)) (node (lf 6376087639) (lf 8191120057635816423436) (lf 6376087639) (lf 6376087639)) (node (lf 3539285) (lf 7969786163542802956324) (lf 3539285) (lf 3539285))) (node (node (lf 1319068) (lf 17047617576) (lf 1319068) (lf 1319068)) (node (lf 117111747322053) (lf 1103473179177041956) (lf 117111747322053) (lf 117111747322053)) (node (lf 13282128667113555558440) (lf 765693307493105684) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 128649974185995) (lf 7969903263730184568880) (lf 128649974185995) (lf 128649974185995)))) (node (node (node (lf 352267) (lf 819740897712504856) (lf 352267) (lf 352267)) (node (lf 128654404575394) (lf 1117009268034928694) (lf 128654404575394) (lf 128654404575394)) (node (lf 6376005711) (lf 6125057697579801018376) (lf 6376005711) (lf 6376005711)) (node (lf 3318163) (lf 909809593470238742) (lf 3318163) (lf 3318163))) (node (node (lf 46732801187861) (lf 136353803845656) (lf 46732801187861) (lf 46732801187861)) (node (lf 11363446580124630417428) (lf 16107913306) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1777753) (lf 666609717644263436) (lf 1777753) (lf 1777753)) (node (lf 3178801) (lf 792721500716531744) (lf 3178801) (lf 3178801))) (node (node (lf 119859250954395) (lf 954862082686615592) (lf 119859250954395) (lf 119859250954395)) (node (lf 105015911276699) (lf 1117019166726733924) (lf 105015911276699) (lf 105015911276699)) (node (lf 6376005665) (lf 76971183226892) (lf 6376005665) (lf 6376005665)) (node (lf 3391845) (lf 972867686445547556) (lf 3391845) (lf 3391845))) (node (node (lf 8338730055520019054755) (lf 16644407340) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646665) (lf 1103489673193881656) (lf 1646665) (lf 1646665)) (node (lf 129207784521898) (lf 999880487445512212) (lf 129207784521898) (lf 129207784521898)) (node (lf 117656804573224) (lf 972878680488017976) (lf 117656804573224) (lf 117656804573224))))) (node (node (node (node (lf 286731) (lf 954865384644313146) (lf 1071967769371164742) (lf 286731)) (node (lf 56628540153895) (lf 128654940913716) (lf 56628540153895) (lf 56628540153895)) (node (lf 57730333745161) (lf 7453115184498247565320) (lf 57730333745161) (lf 57730333745161)) (node (lf 1144046262788374734) (lf 6125039690877872898070) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 385031) (lf 16106455064) (lf 385031) (lf 385031)) (node (lf 97318390243469) (lf 1117012566838296634) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698586323) (lf 6789194527430081380360) (lf 14698586323) (lf 14698586323)) (node (lf 3293455) (lf 7453223280784909303834) (lf 3293455) (lf 3293455))) (node (node (lf 84023517546408279781031942) (lf 7822194192156302082076) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638441930775) (lf 8633995070778330677320) (lf 34638441930775) (lf 34638441930775)) (node (lf 1794139) (lf 693631313797922828) (lf 1794139) (lf 1794139)) (node (lf 3547567) (lf 87967910117408) (lf 3547567) (lf 3547567))) (node (node (lf 121506572230797) (lf 2031656) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819316918) (lf 1103466580496564236) (lf 12819316918) (lf 12819316918)) (node (lf 57731139018789) (lf 7010456383720266088468) (lf 57731139018789) (lf 57731139018789)) (node (lf 3482023) (lf 882796791127900198) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630585349) (lf 15435874315) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241189) (lf 8043744285419708792884) (lf 57727112241189) (lf 57727112241189)) (node (lf 120410282221763) (lf 5903633718300100444168) (lf 120410282221763) (lf 120410282221763)) (node (lf 1859795) (lf 738672807629848598) (lf 1859795) (lf 1859795))) (node (node (lf 3288604689) (lf 139650056749080) (lf 3288604689) (lf 3288604689)) (node (lf 7449468967) (lf 17047289928) (lf 7449468967) (lf 7449468967)) (node (lf 1531272257522401300) (lf 882780300735184904) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3244315) (lf 792718203792261146) (lf 3244315) (lf 3244315))) (node (node (lf 18143619751945) (lf 119857237147676) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015642742935) (lf 8486484170782192386124) (lf 105015642742935) (lf 105015642742935)) (node (lf 999920078253867162) (lf 7969732107153134878732) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3457357) (lf 747687702794911780) (lf 3457357) (lf 3457357))) (node (node (lf 6375612447) (lf 136353803845672) (lf 6375612447) (lf 6375612447)) (node (lf 55530236715075) (lf 1103486372243030036) (lf 55530236715075) (lf 55530236715075)) (node (lf 108203214782563847118798886) (lf 8191075026037589147668) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 85770966892568) (lf 909820590197129258) (lf 85770966892568) (lf 85770966892568)))) (node (node (node (lf 40134926082057) (lf 1026932874287022156) (lf 40134926082057) (lf 40134926082057)) (node (lf 57728185999369) (lf 119858981978166) (lf 57728185999369) (lf 57728185999369)) (node (lf 1495239061920104516) (lf 693629116385280008) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1810621) (lf 828744800177422358) (lf 1810621) (lf 1810621))) (node (node (lf 12013707411) (lf 954873077803057176) (lf 12013707411) (lf 12013707411)) (node (lf 12550840499) (lf 16644735060) (lf 12550840499) (lf 12550840499)) (node (lf 48934106488855) (lf 6051198665889813790732) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227943) (lf 6272640670563140157472) (lf 3227943) (lf 3227943))) (node (node (lf 50031738740763) (lf 1144039660147474460) (lf 50031738740763) (lf 50031738740763)) (node (lf 16644513972) (lf 1117019165787209814) (lf 16644513972) (lf 16644513972)) (node (lf 140202699612375) (lf 792710504929165324) (lf 140202699612375) (lf 140202699612375)) (node (lf 3490135) (lf 828752496087728164) (lf 3490135) (lf 3490135))) (node (node (lf 2617548835) (lf 8633886968994110799916) (lf 2617548835) (lf 2617548835)) (node (lf 954875284611965122) (lf 1103489671851704356) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 61030076604459) (lf 7969786154746709934100) (lf 61030076604459) (lf 61030076604459)) (node (lf 774704906874748956) (lf 8191327243009885143088) (lf 774704906874748956) (lf 774704906874748956)))) (node (node (node (lf 80999653353768227677749252) (lf 954848888546885656) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 1117021362663014454) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 738665110377365512) (lf 7449731147) (lf 7449731147)) (node (lf 3178761) (lf 82470352060438) (lf 3178761) (lf 3178761))) (node (node (lf 117108525670547) (lf 136354743484440) (lf 117108525670547) (lf 117108525670547)) (node (lf 101716973740197) (lf 128658162139236) (lf 101716973740197) (lf 101716973740197)) (node (lf 5973401673) (lf 6124994649384040972300) (lf 5973401673) (lf 5973401673)) (node (lf 3391797) (lf 7453313356075991760928) (lf 3391797) (lf 3391797))) (node (node (lf 18143888236565) (lf 1053941275965161512) (lf 18143888236565) (lf 18143888236565)) (node (lf 855787295844221082) (lf 1117021365884239974) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 663585) (lf 8191264172823892541452) (lf 663585) (lf 663585)) (node (lf 3539301) (lf 6789194543922755797030) (lf 3539301) (lf 3539301))) (node (node (lf 55528894308389) (lf 1117018063456993324) (lf 55528894308389) (lf 55528894308389)) (node (lf 40136939708425) (lf 134702523285560) (lf 40136939708425) (lf 40136939708425)) (node (lf 13503516619794991923246) (lf 909808495569223700) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 900814492534374444) (lf 1071957873766760504) (lf 900814492534374444) (lf 900814492534374444))))) (node (node (node (node (lf 548899) (lf 13422362635) (lf 130849266335814) (lf 548899)) (node (lf 88859811120682653817520134) (lf 7822320306140008218676) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14497161412) (lf 5682263782215928414216) (lf 14497161412) (lf 14497161412)) (node (lf 16175186096) (lf 7231844335302459260950) (lf 16175186096) (lf 16175186096))) (node (node (lf 1187975) (lf 11543085080) (lf 1187975) (lf 1187975)) (node (lf 792728653582860428) (lf 1117021362931449914) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430134467) (lf 8191147077034557440008) (lf 14430134467) (lf 14430134467)) (node (lf 3162391) (lf 747682205236772890) (lf 3162391) (lf 3162391))) (node (node (lf 963870385950048390) (lf 7379508363183486566428) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 34638307581975) (lf 1117010368754532424) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558297154224209946) (lf 6051252709085342334988) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227975) (lf 909815092638990368) (lf 3227975) (lf 3227975))) (node (node (lf 103914654638221) (lf 1026930672914726952) (lf 103914654638221) (lf 103914654638221)) (node (lf 1597507) (lf 1103483073171226636) (lf 1597507) (lf 1597507)) (node (lf 1603336999258325028) (lf 7969687075554907602964) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3473779) (lf 999890383050244134) (lf 3473779) (lf 3473779)))) (node (node (node (lf 2483200005) (lf 1966091) (lf 2483200005) (lf 2483200005)) (node (lf 31338833174537) (lf 8634103146174271488052) (lf 31338833174537) (lf 31338833174537)) (node (lf 129206509461699) (lf 6789077433839769534472) (lf 129206509461699) (lf 129206509461699)) (node (lf 2040053) (lf 7453232285785140805654) (lf 2040053) (lf 2040053))) (node (node (lf 10805715085) (lf 136351924568088) (lf 10805715085) (lf 10805715085)) (node (lf 11215841098488869093392) (lf 125358016593996) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 121510330785941) (lf 999873890375745544) (lf 121510330785941) (lf 121510330785941)) (node (lf 3375389) (lf 909811792090808346) (lf 3375389) (lf 3375389))) (node (node (lf 48929945329673) (lf 16107405340) (lf 48929945329673) (lf 48929945329673)) (node (lf 855784546461073558) (lf 1117010369559838804) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14832853205) (lf 6789149493632830849036) (lf 14832853205) (lf 14832853205)) (node (lf 3244369) (lf 747687705076613156) (lf 3244369) (lf 3244369))) (node (node (lf 4228112407) (lf 139652607197224) (lf 4228112407) (lf 4228112407)) (node (lf 55531042086981) (lf 1103483073842315286) (lf 55531042086981) (lf 55531042086981)) (node (lf 130857387704486) (lf 738671708118220820) (lf 130857387704486) (lf 130857387704486)) (node (lf 102263641554968) (lf 828759095439196208) (lf 102263641554968) (lf 102263641554968)))) (node (node (node (lf 79791760605869320014209030) (lf 1035944471588290644) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 90067113590792198824411146) (lf 16644489270) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121509793800333) (lf 6493974564656153624584) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114710206) (lf 882787995034877974) (lf 17114710206) (lf 17114710206))) (node (node (lf 14161207443) (lf 131955086163992) (lf 14161207443) (lf 14161207443)) (node (lf 12282388643) (lf 126458199326806) (lf 12282388643) (lf 12282388643)) (node (lf 122610110882003) (lf 6789068428839538032652) (lf 122610110882003) (lf 122610110882003)) (node (lf 3408169) (lf 747685504442744864) (lf 3408169) (lf 3408169))) (node (node (lf 85232590957988797898440714) (lf 136355549249564) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1414164371814629402) (lf 139654621478998) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 139652943790294) (lf 7231952416195958210572) (lf 139652943790294) (lf 139652943790294)) (node (lf 3473755) (lf 828752498369429540) (lf 3473755) (lf 3473755))) (node (node (lf 11476967587) (lf 112161729380396) (lf 11476967587) (lf 11476967587)) (node (lf 1026937276964864197) (lf 1103500666968145956) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1630361895557480490) (lf 828743702276407316) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 954848891969896476) (lf 7969876246530466807864) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 112710479126669) (lf 1053928081825431576) (lf 112710479126669) (lf 112710479126669)) (node (lf 26941055082509) (lf 117660227125306) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714443) (lf 738665112659066888) (lf 16040714443) (lf 16040714443)) (node (lf 3293449) (lf 6051252716781923729434) (lf 3293449) (lf 3293449))) (node (node (lf 116558702747794) (lf 136355146186776) (lf 116558702747794) (lf 116558702747794)) (node (lf 99517816152213) (lf 128658296356966) (lf 99517816152213) (lf 99517816152213)) (node (lf 48933972287513) (lf 7453160222693544607756) (lf 48933972287513) (lf 48933972287513)) (node (lf 3522869) (lf 828750299346173984) (lf 3522869) (lf 3522869))) (node (node (lf 1279039888305635348) (lf 136351656099880) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12685107381) (lf 1103458883646619656) (lf 12685107381) (lf 12685107381)) (node (lf 7181492323) (lf 972854492306014220) (lf 7181492323) (lf 7181492323)) (node (lf 3309929) (lf 8191147093527231856678) (lf 3309929) (lf 3309929))) (node (node (lf 88255274378863047984037892) (lf 100067638165556) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57730333745223) (lf 134703328591940) (lf 57730333745223) (lf 57730333745223)) (node (lf 132507192090855) (lf 8191327227616722354196) (lf 132507192090855) (lf 132507192090855)) (node (lf 954862086109429812) (lf 999903577189777470) (lf 954862086109429812) (lf 954862086109429812))))) (node (node (node (node (lf 1597575) (lf 14227767307) (lf 972888577166475338) (lf 1597575)) (node (lf 100066766635142) (lf 8633995059783214399540) (lf 100066766635142) (lf 100066766635142)) (node (lf 14497161352) (lf 6493920521460625080328) (lf 14497161352) (lf 14497161352)) (node (lf 974931) (lf 8191075027137100775446) (lf 974931) (lf 974931))) (node (node (lf 1187857) (lf 1035922479140667416) (lf 1187857) (lf 1187857)) (node (lf 3288719403) (lf 116561655005256) (lf 3288719403) (lf 3288719403)) (node (lf 8043744303020015894674) (lf 7969822176946659196936) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3293463) (lf 6789167515727921758234) (lf 3293463) (lf 3293463))) (node (node (lf 31337759301653) (lf 1080962877084827676) (lf 31337759301653) (lf 31337759301653)) (node (lf 101717107957927) (lf 1117018065336041544) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610379350171) (lf 7231844329804901122060) (lf 122610379350171) (lf 122610379350171)) (node (lf 3408201) (lf 972865487422292000) (lf 3408201) (lf 3408201))) (node (node (lf 8117288054694580748428) (lf 1026932871938015272) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 5033746499) (lf 1103492968776024076) (lf 5033746499) (lf 5033746499)) (node (lf 1099004218327990436) (lf 6493974571253223391252) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3449251) (lf 999890383721447462) (lf 3449251) (lf 3449251)))) (node (node (node (lf 188423) (lf 2080903) (lf 188423) (lf 188423)) (node (lf 26940786647049) (lf 1117019163505508404) (lf 26940786647049) (lf 26940786647049)) (node (lf 1053962173398221003) (lf 675614716265152520) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 7986798679) (lf 747680008495218710) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879587985) (lf 14362001432) (lf 11879587985) (lf 11879587985)) (node (lf 11879678096) (lf 16644669516) (lf 11879678096) (lf 11879678096)) (node (lf 119311307415701) (lf 972852292208951304) (lf 119311307415701) (lf 119311307415701)) (node (lf 3522845) (lf 84669375315994) (lf 3522845) (lf 3522845))) (node (node (lf 48932092911641) (lf 1117002669220233244) (lf 48932092911641) (lf 48932092911641)) (node (lf 31339772715033) (lf 1080990368634028116) (lf 31339772715033) (lf 31339772715033)) (node (lf 14832803997) (lf 6789167508031340363788) (lf 14832803997) (lf 14832803997)) (node (lf 3391829) (lf 765702103586127908) (lf 3391829) (lf 3391829))) (node (node (lf 2214830105) (lf 136354877718568) (lf 2214830105) (lf 2214830105)) (node (lf 125907571876035) (lf 1103472079396962336) (lf 125907571876035) (lf 125907571876035)) (node (lf 57731273498697) (lf 6789149498030877360148) (lf 57731273498697) (lf 57731273498697)) (node (lf 116557292929048) (lf 855780693203468336) (lf 116557292929048) (lf 116557292929048)))) (node (node (node (lf 13422895238) (lf 136353804247126) (lf 13422895238) (lf 13422895238)) (node (lf 129204227498147) (lf 1117002670965063734) (lf 129204227498147) (lf 129204227498147)) (node (lf 120960037978252) (lf 720650712538939400) (lf 120960037978252) (lf 120960037978252)) (node (lf 3195139) (lf 82468741365782) (lf 3195139) (lf 3195139))) (node (node (lf 1220629) (lf 131955623100440) (lf 1220629) (lf 1220629)) (node (lf 6863008549520194945170) (lf 17047404630) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 122060287959250) (lf 7453151215494289850380) (lf 122060287959250) (lf 122060287959250)) (node (lf 3309867) (lf 7010528447911373914144) (lf 3309867) (lf 3309867))) (node (node (lf 120409073885339) (lf 981879282806915112) (lf 120409073885339) (lf 120409073885339)) (node (lf 103916399648939) (lf 136355549757530) (lf 103916399648939) (lf 103916399648939)) (node (lf 6376071249) (lf 828739304229896204) (lf 6376071249) (lf 6376071249)) (node (lf 3318163) (lf 7969903257133114802212) (lf 3318163) (lf 3318163))) (node (node (lf 12013854883) (lf 125355869110316) (lf 12013854883) (lf 12013854883)) (node (lf 98531217785703672605851654) (lf 1103483074916057126) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 129207851638955) (lf 882786896194338836) (lf 129207851638955) (lf 129207851638955)) (node (lf 1105960) (lf 101162049650744) (lf 1105960) (lf 1105960)))) (node (node (node (lf 112160656195725) (lf 94560953106456) (lf 112160656195725) (lf 112160656195725)) (node (lf 1351106279510409228) (lf 128655343566906) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5436416017) (lf 7010510420318724866056) (lf 5436416017) (lf 5436416017)) (node (lf 3244301) (lf 7010483408616565243930) (lf 3244301) (lf 3244301))) (node (node (lf 1237015) (lf 10469310492) (lf 1237015) (lf 1237015)) (node (lf 103915996881045) (lf 16108044394) (lf 103915996881045) (lf 103915996881045)) (node (lf 136903762043081) (lf 6051225687487578062860) (lf 136903762043081) (lf 136903762043081)) (node (lf 3440955) (lf 855771897110446112) (lf 3440955) (lf 3440955))) (node (node (lf 88521223397525) (lf 13690830888) (lf 88521223397525) (lf 88521223397525)) (node (lf 12685058205) (lf 1103483072902791176) (lf 12685058205) (lf 12685058205)) (node (lf 15369789603) (lf 6493929535256949604372) (lf 15369789603) (lf 15369789603)) (node (lf 3441003) (lf 828753595599355942) (lf 3441003) (lf 3441003))) (node (node (lf 125906229436579) (lf 1116994974249336884) (lf 125906229436579) (lf 125906229436579)) (node (lf 57729796874309) (lf 5460866824533992112136) (lf 57729796874309) (lf 57729796874309)) (node (lf 132507192058063) (lf 6272586621870053474326) (lf 132507192058063) (lf 132507192058063)) (node (lf 1053941277911760948) (lf 972885277557702724) (lf 1053941277911760948) (lf 1053941277911760948)))))) (node (node (node (node (node (lf 286725) (lf 1035927978913873974) (lf 972885278631592004) (lf 286725)) (node (lf 1026919682631049378) (lf 119858847760436) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57730333810761) (lf 6493884492663606050824) (lf 57730333810761) (lf 57730333810761)) (node (lf 140203773452495) (lf 7969687076654419230742) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 253963) (lf 117653515862040) (lf 253963) (lf 253963)) (node (lf 95119232770189) (lf 1117004870256787514) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107619411) (lf 747672311913824264) (lf 6107619411) (lf 6107619411)) (node (lf 3211535) (lf 8191075029336124031002) (lf 3211535) (lf 3211535))) (node (node (lf 84023517438318590189256710) (lf 136349911154716) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002857885867424645268) (lf 2081016) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1117012018962530504) (lf 7231817308207136849932) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3277119) (lf 87966299504672) (lf 3277119) (lf 3277119))) (node (node (lf 103914386186389) (lf 15435874344) (lf 103914386186389) (lf 103914386186389)) (node (lf 1432179320012783646) (lf 134699302060040) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 15772442787) (lf 675621314945531924) (lf 15772442787) (lf 15772442787)) (node (lf 3285391) (lf 828753597881057318) (lf 3285391) (lf 3285391)))) (node (node (node (lf 872488965) (lf 14630469643) (lf 1071975465952804952) (lf 872488965)) (node (lf 26940786663461) (lf 1080980470881746996) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291179273090748661770) (lf 7969660047360073564168) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007267) (lf 6493992586751244533782) (lf 2007267) (lf 2007267))) (node (node (lf 2214731785) (lf 1053941275965161496) (lf 2214731785) (lf 2214731785)) (node (lf 4228243499) (lf 128656283091016) (lf 4228243499) (lf 4228243499)) (node (lf 1531272257522515988) (lf 7453367386077380771848) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3522841) (lf 7453277323980437848090) (lf 3522841) (lf 3522841))) (node (node (lf 31337759301641) (lf 112160655638556) (lf 31337759301641) (lf 31337759301641)) (node (lf 105015642841255) (lf 139654621364296) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245001371) (lf 720652913172807692) (lf 122610245001371) (lf 122610245001371)) (node (lf 3342667) (lf 6789149506826970382372) (lf 3342667) (lf 3342667))) (node (node (lf 2214846491) (lf 1026937269984591912) (lf 2214846491) (lf 2214846491)) (node (lf 15235375299) (lf 1103472078591655956) (lf 15235375299) (lf 15235375299)) (node (lf 57731273252903) (lf 7453205263087864905748) (lf 57731273252903) (lf 57731273252903)) (node (lf 9059893259) (lf 882798992432857130) (lf 9059893259) (lf 9059893259)))) (node (node (node (lf 1368199) (lf 1026930675263766600) (lf 1368199) (lf 1368199)) (node (lf 31339370061833) (lf 112162400469046) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535388921869) (lf 6272586614173472079880) (lf 44535388921869) (lf 44535388921869)) (node (lf 136905573990584) (lf 7969786155846221561878) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1812127763) (lf 1966104) (lf 1812127763) (lf 1812127763)) (node (lf 3959857203) (lf 126458065109076) (lf 3959857203) (lf 3959857203)) (node (lf 9003002017000365523092) (lf 5534689831825006821388) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3309861) (lf 738678305187987488) (lf 3309861) (lf 3309861))) (node (node (lf 84628054252200188107194376) (lf 1080981568782778396) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 136351858475188) (lf 8634058128869695373398) (lf 136351858475188) (lf 136351858475188)) (node (lf 6376054863) (lf 765688909446594572) (lf 6376054863) (lf 6376054863)) (node (lf 3359063) (lf 8191147092427720228900) (lf 3359063) (lf 3359063))) (node (node (lf 10805805200) (lf 98967589650476) (lf 10805805200) (lf 10805805200)) (node (lf 125907840344261) (lf 1103475378200330276) (lf 125907840344261) (lf 125907840344261)) (node (lf 1621353597059530792) (lf 7010555462912068419604) (lf 1621353597059530792) (lf 1621353597059530792)) (node (lf 16644104216) (lf 972874282441506864) (lf 16644104216) (lf 16644104216)))) (node (node (node (lf 614411) (lf 10469212184) (lf 614411) (lf 614411)) (node (lf 128655344107691) (lf 1117010367546572854) (lf 128655344107691) (lf 128655344107691)) (node (lf 7449747535) (lf 6272631650169745866760) (lf 7449747535) (lf 7449747535)) (node (lf 3350935) (lf 7969903249436533407766) (lf 3350935) (lf 3350935))) (node (node (lf 83417800140907063963435012) (lf 139652338728984) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1387137825643986964) (lf 16644784218) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 5973401685) (lf 8781316788803793485836) (lf 5973401685) (lf 5973401685)) (node (lf 3244337) (lf 7969786161343779700768) (lf 3244337) (lf 3244337))) (node (node (lf 981886983818403986) (lf 963869282075574312) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 105015911211163) (lf 1117021365750022244) (lf 105015911211163) (lf 105015911211163)) (node (lf 778273) (lf 76972793839628) (lf 778273) (lf 778273)) (node (lf 3424613) (lf 999889284209819684) (lf 3424613) (lf 3424613))) (node (node (lf 1351717) (lf 17047060524) (lf 1351717) (lf 1351717)) (node (lf 44535120453701) (lf 134702523088952) (lf 44535120453701) (lf 44535120453701)) (node (lf 1957999) (lf 81370840350740) (lf 1957999) (lf 1957999)) (node (lf 126452897726504) (lf 101162049732664) (lf 126452897726504) (lf 126452897726504))))) (node (node (node (node (lf 548875) (lf 954865381221548043) (lf 118753162035270) (lf 548875)) (node (lf 56628540203047) (lf 16107601972) (lf 56628540203047) (lf 56628540203047)) (node (lf 99135754527527676485877828) (lf 630578719991365640) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1144046262788341966) (lf 6493974572352735019030) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 385055) (lf 16643325976) (lf 385055) (lf 385055)) (node (lf 103915728511117) (lf 1117018064396517434) (lf 103915728511117) (lf 103915728511117)) (node (lf 14295916739) (lf 7010555456314998652936) (lf 14295916739) (lf 14295916739)) (node (lf 3326223) (lf 738675006653104154) (lf 3326223) (lf 3326223))) (node (node (lf 118209782145171) (lf 1116987276057215004) (lf 118209782145171) (lf 118209782145171)) (node (lf 31339772698647) (lf 1117004871196311624) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232909840411) (lf 7969687071156861091852) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195205) (lf 1071944679626948640) (lf 3195205) (lf 3195205))) (node (node (lf 88521223348365) (lf 2080808) (lf 88521223348365) (lf 88521223348365)) (node (lf 17047216314) (lf 1103469879031496716) (lf 17047216314) (lf 17047216314)) (node (lf 1603338648727339076) (lf 7231817312605183361044) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3359091) (lf 7453367402570055188518) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1409392645) (lf 15704580202) (lf 1409392645) (lf 1409392645)) (node (lf 31339370061863) (lf 8634040095779488186420) (lf 31339370061863) (lf 31339370061863)) (node (lf 129206375243971) (lf 6051207670890045292552) (lf 129206375243971) (lf 129206375243971)) (node (lf 1859763) (lf 738672809240461334) (lf 1859763) (lf 1859763))) (node (node (lf 5436088337) (lf 12214255640) (lf 5436088337) (lf 5436088337)) (node (lf 7449600047) (lf 116561923440716) (lf 7449600047) (lf 7449600047)) (node (lf 121510599237843) (lf 909801896486158344) (lf 121510599237843) (lf 121510599237843)) (node (lf 3277083) (lf 7969849208440028119066) (lf 3277083) (lf 3277083))) (node (node (lf 31338296188949) (lf 125354795368476) (lf 31338296188949) (lf 31338296188949)) (node (lf 855785096552530086) (lf 1117018065604477004) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 999920078253801626) (lf 738667311682322444) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3490125) (lf 747687703466000420) (lf 3490125) (lf 3490125))) (node (node (lf 2080595991) (lf 1035947767908483112) (lf 2080595991) (lf 2080595991)) (node (lf 46734412161093) (lf 1103489670777962516) (lf 46734412161093) (lf 46734412161093)) (node (lf 108203214782563297027211302) (lf 720657311219318804) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 9060024344) (lf 93465468338218) (lf 9060024344) (lf 9060024344)))) (node (node (node (lf 79790579942186610048679940) (lf 963886877550231636) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 89464347826474012186542088) (lf 125356540198966) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1495237412451287052) (lf 6051252706886319079432) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16376365244) (lf 7969822184643240591382) (lf 16376365244) (lf 16376365244))) (node (node (lf 14161191059) (lf 1053952271081603096) (lf 14161191059) (lf 14161191059)) (node (lf 12148170915) (lf 17047388244) (lf 12148170915) (lf 12148170915)) (node (lf 52232641372183) (lf 6124985642184786214924) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260711) (lf 6494001599448057430048) (lf 3260711) (lf 3260711))) (node (node (lf 85231410240267290920763402) (lf 1117019161894895644) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1531963) (lf 1117021364810498134) (lf 1531963) (lf 1531963)) (node (lf 140202699612367) (lf 792710505600253964) (lf 140202699612367) (lf 140202699612367)) (node (lf 3359067) (lf 828752496758816804) (lf 3359067) (lf 3359067))) (node (node (lf 2885984291) (lf 1116991675177533484) (lf 2885984291) (lf 2885984291)) (node (lf 1026932878649893058) (lf 134701180829732) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1630363545429098570) (lf 792714905257377812) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 810733703893778460) (lf 972874283515314224) (lf 810733703893778460) (lf 810733703893778460)))) (node (node (node (lf 81000833945388945089052676) (lf 963856087935844376) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055131685) (lf 136355549462582) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989319) (lf 738665111048454152) (lf 6375989319) (lf 6375989319)) (node (lf 3211529) (lf 8191327228716233981974) (lf 3211529) (lf 3211529))) (node (node (lf 117110136283283) (lf 1053968763756265496) (lf 117110136283283) (lf 117110136283283)) (node (lf 101716973740181) (lf 16107995236) (lf 101716973740181) (lf 101716973740181)) (node (lf 5973401625) (lf 6272568601973985820684) (lf 5973401625) (lf 5973401625)) (node (lf 3424565) (lf 828750297735561248) (lf 3424565) (lf 3424565))) (node (node (lf 18143888236557) (lf 136351521865768) (lf 18143888236557) (lf 18143888236557)) (node (lf 855787295844155546) (lf 136355549855846) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1859683) (lf 8781559983183671934988) (lf 1859683) (lf 1859683)) (node (lf 3408231) (lf 7010555472807673069606) (lf 3408231) (lf 3408231))) (node (node (lf 55528894341157) (lf 1117021361991925804) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933703852103) (lf 1103512762938409016) (lf 48933703852103) (lf 48933703852103)) (node (lf 1648378493627121710) (lf 972858889278717972) (lf 1648378493627121710) (lf 1648378493627121710)) (node (lf 837768495797583924) (lf 104458973921342) (lf 837768495797583924) (lf 837768495797583924))))) (node (node (node (node (lf 77978150488493595035746308) (lf 13691314252) (lf 118754235842630) (lf 77978150488493595035746308)) (node (lf 88859811120685952419553286) (lf 8633977045384704884788) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 118760746287240) (lf 5903624711100845686792) (lf 118760746287240) (lf 118760746287240)) (node (lf 16175186096) (lf 720658408449245206) (lf 16175186096) (lf 16175186096))) (node (node (lf 1695889) (lf 954857684640038936) (lf 1695889) (lf 1695889)) (node (lf 846773498580123788) (lf 136355549495354) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14430134419) (lf 792708308187611144) (lf 14430134419) (lf 14430134419)) (node (lf 3211543) (lf 7453232287984164061210) (lf 3211543) (lf 3211543))) (node (node (lf 117659959222406) (lf 8412526031313100505116) (lf 117659959222406) (lf 117659959222406)) (node (lf 93696104730989123407855654) (lf 1144031966518755400) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1558295504352788506) (lf 6125039685380314759180) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260743) (lf 972865486348484640) (lf 3260743) (lf 3260743))) (node (node (lf 121506840682637) (lf 136352864206888) (lf 121506840682637) (lf 121506840682637)) (node (lf 4765294659) (lf 1103486371706159116) (lf 4765294659) (lf 4765294659)) (node (lf 125909316706469) (lf 693635713455046676) (lf 125909316706469) (lf 125909316706469)) (node (lf 3506547) (lf 91266445082662) (lf 3506547) (lf 3506547)))) (node (node (node (lf 4630683653) (lf 2031623) (lf 4630683653) (lf 4630683653)) (node (lf 57728185999399) (lf 1117018063993864244) (lf 57728185999399) (lf 57728185999399)) (node (lf 129207314768067) (lf 7010438362724686807048) (lf 129207314768067) (lf 129207314768067)) (node (lf 2007269) (lf 747680006884605974) (lf 2007269) (lf 2007269))) (node (node (lf 11879456909) (lf 13422362648) (lf 11879456909) (lf 11879456909)) (node (lf 1369121227842879504) (lf 126457528238156) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 117112149942421) (lf 74773770584072) (lf 117112149942421) (lf 117112149942421)) (node (lf 3440925) (lf 84667764621338) (lf 3440925) (lf 3440925))) (node (node (lf 48932092846101) (lf 16644276252) (lf 48932092846101) (lf 48932092846101)) (node (lf 1515577) (lf 1144031967324061780) (lf 1515577) (lf 1515577)) (node (lf 14832853197) (lf 7453232280287582666764) (lf 14832853197) (lf 14832853197)) (node (lf 3293521) (lf 6789167521225479897124) (lf 3293521) (lf 3293521))) (node (node (lf 6375596055) (lf 131956696973352) (lf 6375596055) (lf 6375596055)) (node (lf 97926090784102505085681668) (lf 1103472078994309146) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15503999142) (lf 8191093040436098662420) (lf 15503999142) (lf 15503999142)) (node (lf 1105944) (lf 855780690921766960) (lf 1105944) (lf 1105944)))) (node (node (node (lf 9664798854) (lf 1053958868151468043) (lf 9664798854) (lf 9664798854)) (node (lf 90068884478223274941366282) (lf 17047142454) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120960038027460) (lf 6789122469836043321352) (lf 120960038027460) (lf 120960038027460)) (node (lf 17114579134) (lf 7453367393773962166294) (lf 17114579134) (lf 17114579134))) (node (node (lf 12013756563) (lf 136353132675096) (lf 12013756563) (lf 12013756563)) (node (lf 12282388627) (lf 128657222615126) (lf 12282388627) (lf 12282388627)) (node (lf 119311441748119) (lf 7010429357724455305228) (lf 119311441748119) (lf 119311441748119)) (node (lf 3162411) (lf 7969741125347505913888) (lf 3162411) (lf 3162411))) (node (node (lf 85232590957989897410068490) (lf 139654084132892) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1414162721943142426) (lf 1117018066544001114) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 139652943790286) (lf 7453313345080875483148) (lf 139652943790286) (lf 139652943790286)) (node (lf 3490139) (lf 855774094523088932) (lf 3490139) (lf 3490139))) (node (node (lf 12013838499) (lf 116559775957036) (lf 12013838499) (lf 12013838499)) (node (lf 56630687899719) (lf 1103503965503078436) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407411962059) (lf 7969849205141493235732) (lf 131407411962059) (lf 131407411962059)) (node (lf 1053928081825431563) (lf 882806689014251576) (lf 1053928081825431563) (lf 1053928081825431563)))) (node (node (node (lf 112711552868493) (lf 131951864545304) (lf 112711552868493) (lf 112711552868493)) (node (lf 1351106279510458404) (lf 119859250413626) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16040845519) (lf 6272640657369000624136) (lf 16040845519) (lf 16040845519)) (node (lf 3326217) (lf 6125039693076896153626) (lf 3326217) (lf 3326217))) (node (node (lf 116560313360530) (lf 16644964376) (lf 116560313360530) (lf 116560313360530)) (node (lf 103916265447589) (lf 16108011622) (lf 103916265447589) (lf 103916265447589)) (node (lf 5973286937) (lf 675616915288408076) (lf 5973286937) (lf 5973286937)) (node (lf 3359031) (lf 855771895499833376) (lf 3359031) (lf 3359031))) (node (node (lf 1279039888305635340) (lf 12482723880) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12685107373) (lf 1103463281693196296) (lf 12685107373) (lf 12685107373)) (node (lf 15504023779) (lf 999876090070286348) (lf 15504023779) (lf 15504023779)) (node (lf 3342697) (lf 792724800862027814) (lf 3342697) (lf 3342697))) (node (node (lf 88255274414891845003001860) (lf 7822239241346715402292) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 48933166964745) (lf 16442327110) (lf 48933166964745) (lf 48933166964745)) (node (lf 140203907735787) (lf 972858890352525332) (lf 140203907735787) (lf 140203907735787)) (node (lf 963869285364187188) (lf 104460584615998) (lf 963869285364187188) (lf 963869285364187188))))) (node (node (node (node (lf 1335443) (lf 14362001415) (lf 118754235842640) (lf 1335443)) (node (lf 126455045701766) (lf 7896161325630509187124) (lf 126455045701766) (lf 126455045701766)) (node (lf 118760746287240) (lf 6789068426640514777096) (lf 118760746287240) (lf 118760746287240)) (node (lf 811091) (lf 720658410730946582) (lf 811091) (lf 811091))) (node (node (lf 1140957193) (lf 136350984929304) (lf 1140957193) (lf 1140957193)) (node (lf 3288719399) (lf 117661166649416) (lf 3288719399) (lf 3288719399)) (node (lf 1744981) (lf 828737105206640648) (lf 1744981) (lf 1744981)) (node (lf 3326231) (lf 7453250302382673575962) (lf 3326231) (lf 3326231))) (node (node (lf 48929945346069) (lf 1144013271868014620) (lf 48929945346069) (lf 48929945346069)) (node (lf 101717107957911) (lf 1117019164847685704) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439179) (lf 720652910891106316) (lf 121510733439179) (lf 121510733439179)) (node (lf 3490121) (lf 8781623044573571514400) (lf 3490121) (lf 3490121))) (node (node (lf 8117414157133615939732) (lf 131955086164008) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13624713411) (lf 134699570298892) (lf 13624713411) (lf 13624713411)) (node (lf 134155788124324) (lf 6789122476433113088020) (lf 134155788124324) (lf 134155788124324)) (node (lf 3187075) (lf 792726997603581994) (lf 3187075) (lf 3187075)))) (node (node (node (lf 319495) (lf 2080779) (lf 319495) (lf 319495)) (node (lf 57727649128485) (lf 1117021362528796724) (lf 57727649128485) (lf 57727649128485)) (node (lf 1053962173263995074) (lf 7969669054559328321544) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 7986798647) (lf 6494019608349008805910) (lf 7986798647) (lf 7986798647))) (node (node (lf 792721505079361672) (lf 14630469656) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 16107577516) (lf 17047322700) (lf 16107577516) (lf 16107577516)) (node (lf 121510330671253) (lf 999873890375827464) (lf 121510330671253) (lf 121510330671253)) (node (lf 3211553) (lf 972862188887408666) (lf 3211553) (lf 3211553))) (node (node (lf 48932092846089) (lf 1144026466007744540) (lf 48932092846089) (lf 48932092846089)) (node (lf 31339638497305) (lf 1117019165652992084) (lf 31339638497305) (lf 31339638497305)) (node (lf 14832738461) (lf 765688907164893196) (lf 14832738461) (lf 14832738461)) (node (lf 3424597) (lf 6789194542823244169252) (lf 3424597) (lf 3424597))) (node (node (lf 10625473221738958618640) (lf 136355146186792) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 117111747289283) (lf 1103483074513403936) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731273498665) (lf 747678907372978196) (lf 57731273498665) (lf 57731273498665)) (node (lf 117656804573208) (lf 882802290967740464) (lf 117656804573208) (lf 117656804573208)))) (node (node (node (lf 13422952585) (lf 16644964487) (lf 13422952585) (lf 13422952585)) (node (lf 129205167038635) (lf 1117004869988352054) (lf 129205167038635) (lf 129205167038635)) (node (lf 1695823) (lf 7969714090555602108424) (lf 1695823) (lf 1695823)) (node (lf 3227907) (lf 972859988790263830) (lf 3227907) (lf 3227907))) (node (node (lf 29139004497941) (lf 136353669611544) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482805) (lf 125358956118106) (lf 1482805) (lf 1482805)) (node (lf 999917878962176150) (lf 666609716033650700) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3375405) (lf 765699902952259616) (lf 3375405) (lf 3375405))) (node (node (lf 120409073868947) (lf 1053936877918584872) (lf 120409073868947) (lf 120409073868947)) (node (lf 103916399648923) (lf 139654084640858) (lf 103916399648923) (lf 103916399648923)) (node (lf 778329) (lf 7969849200743446724620) (lf 778329) (lf 778329)) (node (lf 3342687) (lf 8191264186018032074788) (lf 3342687) (lf 3342687))) (node (node (lf 15235080355) (lf 126455380754476) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821732469624815622) (lf 1103483075184492586) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 130857656139978) (lf 882786897804951572) (lf 130857656139978) (lf 130857656139978)) (node (lf 327691) (lf 1071957873766481976) (lf 327691) (lf 327691)))) (node (node (node (lf 112161729937549) (lf 98959536488472) (lf 112161729937549) (lf 112161729937549)) (node (lf 97318390292645) (lf 16107651130) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396576851988690042896) (lf 747672309632122888) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3260685) (lf 7231844337501482516506) (lf 3260685) (lf 3260685))) (node (node (lf 30238650343447) (lf 963856087935942684) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002857885867424759972) (lf 16644915306) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 136903762026697) (lf 6125012663782550487052) (lf 136903762026697) (lf 136903762026697)) (node (lf 3473723) (lf 882793492593016864) (lf 3473723) (lf 3473723))) (node (node (lf 88521223397517) (lf 14227767336) (lf 88521223397517) (lf 88521223397517)) (node (lf 12684992669) (lf 1103486371437723656) (lf 12684992669) (lf 12684992669)) (node (lf 15772475619) (lf 6789077440436839301140) (lf 15772475619) (lf 15772475619)) (node (lf 3457387) (lf 7453313359374526644262) (lf 3457387) (lf 3457387))) (node (node (lf 125906229502117) (lf 109963242962996) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120437257) (lf 5682227753418909384712) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203907735759) (lf 6493947550754970746902) (lf 140203907735759) (lf 140203907735759)) (node (lf 1053941275965161483) (lf 107759119417412) (lf 1053941275965161483) (lf 1053941275965161483)))))) (node (node (node (node (node (lf 548869) (lf 12483354682) (lf 972888576092618822) (lf 548869)) (node (lf 125356406571173) (lf 125356405981236) (lf 125356406571173) (lf 125356406571173)) (node (lf 48933703852041) (lf 7231754255613330292744) (lf 48933703852041) (lf 48933703852041)) (node (lf 1144046262788374758) (lf 693636812966674454) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 385035) (lf 125351036780568) (lf 385035) (lf 385035)) (node (lf 103915460059277) (lf 1117009268303364154) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107586579) (lf 765686708141637640) (lf 6107586579) (lf 6107586579)) (node (lf 3244303) (lf 720660609754202138) (lf 3244303) (lf 3244303))) (node (node (lf 84023517546404981246148614) (lf 6641602571436743295004) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1499191) (lf 7896125307828606435400) (lf 1499191) (lf 1499191)) (node (lf 136354006221000) (lf 693631313126834188) (lf 136354006221000) (lf 136354006221000)) (node (lf 3309887) (lf 972865486348402720) (lf 3309887) (lf 3309887))) (node (node (lf 121506572230805) (lf 15704342568) (lf 121506572230805) (lf 121506572230805)) (node (lf 11732412989545260630046) (lf 1103463281961631756) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 8634112179769926238370) (lf 6051225691885624573972) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3309935) (lf 8781478932684030279718) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1409359877) (lf 15301927012) (lf 1409359877) (lf 1409359877)) (node (lf 31338833174565) (lf 1117009267900710964) (lf 31338833174565) (lf 31338833174565)) (node (lf 99740291233317385788735498) (lf 8191020976244990836744) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007251) (lf 6789140491931134230550) (lf 2007251) (lf 2007251))) (node (node (lf 3288473609) (lf 131953475354648) (lf 3288473609) (lf 3288473609)) (node (lf 7449468971) (lf 16107765832) (lf 7449468971) (lf 7449468971)) (node (lf 12544182333624451366932) (lf 882780299124572168) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3162395) (lf 792718202181648410) (lf 3162395) (lf 3162395))) (node (node (lf 48929945346057) (lf 116558702215196) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015642841239) (lf 1117009269511323724) (lf 105015642841239) (lf 105015642841239)) (node (lf 120410684874907) (lf 6125057699778824273932) (lf 120410684874907) (lf 120410684874907)) (node (lf 3375437) (lf 7010510435711887654948) (lf 3375437) (lf 3375437))) (node (node (lf 2214846487) (lf 136353669611560) (lf 2214846487) (lf 2214846487)) (node (lf 1017928978064244931) (lf 1103473178103300116) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 61029808136231) (lf 720657309608706068) (lf 61029808136231) (lf 61029808136231)) (node (lf 9060024331) (lf 93463857643562) (lf 9060024331) (lf 9060024331)))) (node (node (node (lf 1122313) (lf 1035937874518523976) (lf 1122313) (lf 1122313)) (node (lf 57728186064937) (lf 116560447045686) (lf 57728186064937) (lf 57728186064937)) (node (lf 42336231399437) (lf 693629114103578632) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007261) (lf 8191147084731138834454) (lf 2007261) (lf 2007261))) (node (node (lf 10134659219) (lf 2031640) (lf 10134659219) (lf 10134659219)) (node (lf 3959873587) (lf 128657088397396) (lf 3959873587) (lf 3959873587)) (node (lf 9003002018649834291348) (lf 5682263784414951669772) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3162407) (lf 7969732118148251156512) (lf 3162407) (lf 3162407))) (node (node (lf 1269787) (lf 1080983767806066716) (lf 1269787) (lf 1269787)) (node (lf 136351858475188) (lf 1117012568717344854) (lf 136351858475188) (lf 136351858475188)) (node (lf 12913148743045081579550) (lf 8781415867995595816972) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3408215) (lf 792723701350400036) (lf 3408215) (lf 3408215))) (node (node (lf 1319056) (lf 7822230229749414133804) (lf 1319056) (lf 1319056)) (node (lf 125908377215173) (lf 1103483074781839396) (lf 125908377215173) (lf 125908377215173)) (node (lf 1621353596925313064) (lf 792714902975676436) (lf 1621353596925313064) (lf 1621353596925313064)) (node (lf 17046757400) (lf 999895880608383024) (lf 17046757400) (lf 17046757400)))) (node (node (node (lf 1155085) (lf 900805692213133336) (lf 1155085) (lf 1155085)) (node (lf 1053944578930204834) (lf 1117018064128081974) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 5302214727) (lf 6493992579054663139336) (lf 5302214727) (lf 5302214727)) (node (lf 3514795) (lf 909809595080851478) (lf 3514795) (lf 3514795))) (node (node (lf 83418980732527781374738436) (lf 136354072313880) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1387139475112755220) (lf 17047437402) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 48934106603593) (lf 5903633720499123699724) (lf 48934106603593) (lf 48934106603593)) (node (lf 3309873) (lf 792721502327144480) (lf 3309873) (lf 3309873))) (node (node (lf 119859250946194) (lf 981883680853491752) (lf 119859250946194) (lf 119859250946194)) (node (lf 102816351084699) (lf 136355549839460) (lf 102816351084699) (lf 102816351084699)) (node (lf 729169) (lf 1071933684510670860) (lf 729169) (lf 729169)) (node (lf 3457381) (lf 6789167522324991524902) (lf 3457381) (lf 3457381))) (node (node (lf 29140078370853) (lf 1117009267363840044) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933166964805) (lf 1103500668310323256) (lf 48933166964805) (lf 48933166964805)) (node (lf 61030076833839) (lf 1071938082557181972) (lf 61030076833839) (lf 61030076833839)) (node (lf 16644104232) (lf 8191327247407931654200) (lf 16644104232) (lf 16644104232))))) (node (node (node (node (lf 286739) (lf 1053944574500093963) (lf 122052099571782) (lf 286739)) (node (lf 88858040197222780681601030) (lf 16644472884) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99135754527527676485861384) (lf 630578721601978376) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1144045712696983758) (lf 6789122477532624715798) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 647215) (lf 17045979160) (lf 647215) (lf 647215)) (node (lf 103915460010125) (lf 1080990366889197626) (lf 103915460010125) (lf 103915460010125)) (node (lf 14295916691) (lf 792708306576998408) (lf 14295916691) (lf 14295916691)) (node (lf 3195157) (lf 6272640667264605274138) (lf 3195157) (lf 3195157))) (node (node (lf 100065692762246) (lf 1144008873821437980) (lf 100065692762246) (lf 100065692762246)) (node (lf 34638307680295) (lf 7896161336625625464904) (lf 34638307680295) (lf 34638307680295)) (node (lf 1558297154224275530) (lf 693631315408535564) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162439) (lf 909815091028377632) (lf 3162439) (lf 3162439))) (node (node (lf 103914654638229) (lf 918844280247222312) (lf 103914654638229) (lf 103914654638229)) (node (lf 17047216310) (lf 1103472078054785036) (lf 17047216310) (lf 17047216310)) (node (lf 1603338648727339044) (lf 693635711173345300) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3391859) (lf 91264834388006) (lf 3391859) (lf 3391859)))) (node (node (node (lf 2483134469) (lf 15704342539) (lf 2483134469) (lf 2483134469)) (node (lf 26940786663433) (lf 1117010367412355124) (lf 26940786663433) (lf 26940786663433)) (node (lf 129207314784459) (lf 6124994647185017716744) (lf 129207314784459) (lf 129207314784459)) (node (lf 1728691) (lf 6272640665065582018582) (lf 1728691) (lf 1728691))) (node (node (lf 5436219409) (lf 136351656099864) (lf 5436219409) (lf 5436219409)) (node (lf 1450033) (lf 117661435084876) (lf 1450033) (lf 1450033)) (node (lf 119311307530437) (lf 74772159971336) (lf 119311307530437) (lf 119311307530437)) (node (lf 3293467) (lf 882790194058133530) (lf 3293467) (lf 3293467))) (node (node (lf 48930482233365) (lf 126454307012636) (lf 48930482233365) (lf 48930482233365)) (node (lf 855785096552530070) (lf 1117019165116121164) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 990912328639266970) (lf 6272640659568023879692) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3178833) (lf 7969741127546529169444) (lf 3178833) (lf 3178833))) (node (node (lf 4228112411) (lf 1053962166686400552) (lf 4228112411) (lf 4228112411)) (node (lf 55530505183301) (lf 134700107169812) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143526567) (lf 6272631656766815633428) (lf 131407143526567) (lf 131407143526567)) (node (lf 94560952975371) (lf 972870984980430890) (lf 94560952975371) (lf 94560952975371)))) (node (node (node (lf 79791760533807327459983364) (lf 981901276059746388) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1400875) (lf 128655075131446) (lf 1400875) (lf 1400875)) (node (lf 121509793849541) (lf 6125039683181291503624) (lf 121509793849541) (lf 121509793849541)) (node (lf 140203773386943) (lf 828744801788035094) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10403111059) (lf 131954817695768) (lf 10403111059) (lf 10403111059)) (node (lf 12148170899) (lf 119861129461846) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151126) (lf 6272559594774731063308) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3309863) (lf 6789149504627947126816) (lf 3309863) (lf 3309863))) (node (node (lf 85232590831888008332066826) (lf 1117021360918183964) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576050203) (lf 136355549724758) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202699579599) (lf 7969786150348663422988) (lf 140202699579599) (lf 140202699579599)) (node (lf 3391835) (lf 7969822192339821985828) (lf 3391835) (lf 3391835))) (node (node (lf 2886000675) (lf 102266124582956) (lf 2886000675) (lf 2886000675)) (node (lf 1026937276696404162) (lf 1103492970386636836) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1630363545429098538) (lf 828743700665794580) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 819740903148535836) (lf 7453367412465659838520) (lf 819740903148535836) (lf 819740903148535836)))) (node (node (node (lf 81000834017446539126980612) (lf 1026906483658555416) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055131661) (lf 109963645616186) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731143) (lf 7969732104954111623176) (lf 7449731143) (lf 7449731143)) (node (lf 3227913) (lf 972859989864153110) (lf 3227913) (lf 3227913))) (node (node (lf 117110136348821) (lf 131956831207448) (lf 117110136348821) (lf 117110136348821)) (node (lf 103915996995749) (lf 16644866148) (lf 103915996995749) (lf 103915996995749)) (node (lf 5973385289) (lf 6493929530858903093260) (lf 5973385289) (lf 5973385289)) (node (lf 3473717) (lf 7969822190140798730272) (lf 3473717) (lf 3473717))) (node (node (lf 15944730714125) (lf 12214255656) (lf 15944730714125) (lf 15944730714125)) (node (lf 846779546229620890) (lf 139654084739174) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6913040483) (lf 76972793921548) (lf 6913040483) (lf 6913040483)) (node (lf 3424615) (lf 792724799251415078) (lf 3424615) (lf 3424615))) (node (node (lf 55528894275589) (lf 136355549380652) (lf 55528894275589) (lf 55528894275589)) (node (lf 57729796874311) (lf 134703328313412) (lf 57729796874311) (lf 57729796874311)) (node (lf 1648378493358686254) (lf 999880487445594132) (lf 1648378493358686254) (lf 1648378493358686254)) (node (lf 12080701492) (lf 104460584534078) (lf 12080701492) (lf 12080701492))))) (node (node (node (node (lf 1204359) (lf 13690830859) (lf 122052770775110) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 1117002670830846004) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490487432) (lf 6051198663690790535176) (lf 13490487432) (lf 13490487432)) (node (lf 16175186096) (lf 720658409120333846) (lf 16175186096) (lf 16175186096))) (node (node (lf 1695879) (lf 963864884028997656) (lf 1695879) (lf 1695879)) (node (lf 846771849111306380) (lf 139654084378682) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14698569923) (lf 828737102924939272) (lf 14698569923) (lf 14698569923)) (node (lf 3227927) (lf 747682207518474266) (lf 3227927) (lf 3227927))) (node (node (lf 18143619768341) (lf 8486313007608072929308) (lf 18143619768341) (lf 18143619768341)) (node (lf 93696104730989123407855638) (lf 1117012567777820744) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610379350227) (lf 6272613637970259607564) (lf 122610379350227) (lf 122610379350227)) (node (lf 3293511) (lf 87967910199328) (lf 3293511) (lf 3293511))) (node (node (lf 121506572181645) (lf 954875276826345512) (lf 121506572181645) (lf 121506572181645)) (node (lf 5033730115) (lf 1103489670241091596) (lf 5033730115) (lf 5033730115)) (node (lf 134155788370116) (lf 6051252713483388846100) (lf 134155788370116) (lf 134155788370116)) (node (lf 3539315) (lf 1071947978161913894) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1105927) (lf 2031751) (lf 1105927) (lf 1105927)) (node (lf 57727112241161) (lf 8634112153373526245428) (lf 57727112241161) (lf 57727112241161)) (node (lf 981897982156300482) (lf 7231799291609604079624) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 2007253) (lf 7969741119849947774998) (lf 2007253) (lf 2007253))) (node (node (lf 10805715081) (lf 13690830872) (lf 10805715081) (lf 10805715081)) (node (lf 1369121227842846736) (lf 128656551526476) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 121510599237829) (lf 909801896888844296) (lf 121510599237829) (lf 121510599237829)) (node (lf 3473693) (lf 84669375234074) (lf 3473693) (lf 3473693))) (node (node (lf 31338296188937) (lf 17046929436) (lf 31338296188937) (lf 31338296188937)) (node (lf 31339772813353) (lf 1117012568583127124) (lf 31339772813353) (lf 31339772813353)) (node (lf 14832853149) (lf 747674509326467084) (lf 14832853149) (lf 14832853149)) (node (lf 3342673) (lf 765702101975515172) (lf 3342673) (lf 3342673))) (node (node (lf 6375858207) (lf 136354743484456) (lf 6375858207) (lf 6375858207)) (node (lf 97926681079912863791333380) (lf 1103483074110750746) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15973802150) (lf 738671709728833556) (lf 15973802150) (lf 15973802150)) (node (lf 196619) (lf 855780691592855600) (lf 196619) (lf 196619)))) (node (node (node (lf 109960827576454) (lf 136353670029396) (lf 109960827576454) (lf 109960827576454)) (node (lf 90068884532267569981440010) (lf 7527172402059630149686) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 112713499443340) (lf 7231844327605877866504) (lf 112713499443340) (lf 112713499443340)) (node (lf 140203706269886) (lf 882787995705966614) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 14161240211) (lf 963886874261880856) (lf 14161240211) (lf 14161240211)) (node (lf 12550824099) (lf 16107880534) (lf 12550824099) (lf 12550824099)) (node (lf 122610110881943) (lf 7231790286609372577804) (lf 122610110881943) (lf 122610110881943)) (node (lf 3195179) (lf 8191102054232423186464) (lf 3195179) (lf 3195179))) (node (node (lf 102814874558611) (lf 11543085096) (lf 102814874558611) (lf 102814874558611)) (node (lf 105016045559979) (lf 8634112174264247173210) (lf 105016045559979) (lf 105016045559979)) (node (lf 139652943757518) (lf 828739302619283468) (lf 139652943757518) (lf 139652943757518)) (node (lf 3539291) (lf 90165322760228) (lf 3539291) (lf 3539291))) (node (node (lf 15235063971) (lf 117659287601196) (lf 15235063971) (lf 15235063971)) (node (lf 56630687883331) (lf 134701181108260) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407411962027) (lf 855765300040679444) (lf 131407411962027) (lf 131407411962027)) (node (lf 100064618266664) (lf 101160439038008) (lf 100064618266664) (lf 100064618266664)))) (node (node (node (lf 112711552966797) (lf 136349911056408) (lf 112711552966797) (lf 112711552966797)) (node (lf 1351106279510458380) (lf 125356808634426) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5436465225) (lf 6494001586253917896712) (lf 5436465225) (lf 5436465225)) (node (lf 3178765) (lf 6272613645666841002010) (lf 3178765) (lf 3178765))) (node (node (lf 954862087519248530) (lf 17047683096) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 103916265447573) (lf 16644882534) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441764553) (lf 7969669056758351577100) (lf 119311441764553) (lf 119311441764553)) (node (lf 3408183) (lf 7969849211738563002400) (lf 3408183) (lf 3408183))) (node (node (lf 1279038238836817932) (lf 136351924568104) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12685107357) (lf 1103464381204840456) (lf 12685107357) (lf 12685107357)) (node (lf 15772459235) (lf 5903633724897170210836) (lf 15772459235) (lf 15772459235)) (node (lf 3359083) (lf 7010591501604692099110) (lf 3359083) (lf 3359083))) (node (node (lf 99517413499043) (lf 8633895980591412068404) (lf 99517413499043) (lf 99517413499043)) (node (lf 57729259986953) (lf 16442523718) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507192090831) (lf 999880488116797460) (lf 132507192090831) (lf 132507192090831)) (node (lf 1026919680147488820) (lf 8191327250706466537534) (lf 1026919680147488820) (lf 1026919680147488820))))) (node (node (node (node (lf 1597587) (lf 14362402902) (lf 122052770775120) (lf 1597587)) (node (lf 1035927981061849222) (lf 8412670159695316156468) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663051) (lf 7231790284410349322248) (lf 1663051) (lf 1663051)) (node (lf 811059) (lf 8781370837496880168982) (lf 811059) (lf 811059))) (node (node (lf 2214731789) (lf 12080021528) (lf 2214731789) (lf 2214731789)) (node (lf 4228259887) (lf 119860189937736) (lf 4228259887) (lf 4228259887)) (node (lf 48933972369429) (lf 8191210127429340741640) (lf 48933972369429) (lf 48933972369429)) (node (lf 3408153) (lf 7969759136447480545306) (lf 3408153) (lf 3408153))) (node (node (lf 18143619768329) (lf 100066027552796) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015777091751) (lf 1117021363870974024) (lf 105015777091751) (lf 105015777091751)) (node (lf 121510733373595) (lf 7453205258689818394636) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162443) (lf 999887085186564128) (lf 3162443) (lf 3162443))) (node (node (lf 8117414157133615939724) (lf 136353132675112) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14161584323) (lf 1103503963892465676) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 7010483405318030360596) (lf 1892455) (lf 1892455)) (node (lf 3219847) (lf 7969786166841337839658) (lf 3219847) (lf 3219847)))) (node (node (node (lf 581639) (lf 918844284206678088) (lf 581639) (lf 581639)) (node (lf 31338833158153) (lf 136355549446196) (lf 31338833158153) (lf 31338833158153)) (node (lf 1053962173398212802) (lf 8191029983444245594120) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7986667575) (lf 765694407004733462) (lf 7986667575) (lf 7986667575))) (node (node (lf 1204243) (lf 15301640216) (lf 1204243) (lf 1204243)) (node (lf 16107577488) (lf 117661971955796) (lf 16107577488) (lf 16107577488)) (node (lf 9003002018649834406084) (lf 74773770665992) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3244321) (lf 6125057710773940551712) (lf 3244321) (lf 3244321))) (node (node (lf 84626873552489231146975240) (lf 8634031075386093895708) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 136901614297269) (lf 1117021364676280404) (lf 136901614297269) (lf 136901614297269)) (node (lf 995415378645057692) (lf 7453250294686092181516) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3473749) (lf 792723699068698660) (lf 3473749) (lf 3473749))) (node (node (lf 10805805200) (lf 139653681070120) (lf 10805805200) (lf 10805805200)) (node (lf 125907840311491) (lf 1103489671583268896) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273269289) (lf 747678908983590932) (lf 57731273269289) (lf 57731273269289)) (node (lf 119852807421963) (lf 96762392526896) (lf 119852807421963) (lf 119852807421963)))) (node (node (node (lf 106507) (lf 85764591550488) (lf 106507) (lf 106507)) (node (lf 129205167022243) (lf 7896161326730020814902) (lf 129205167022243) (lf 129205167022243)) (node (lf 5436465227) (lf 8191075019440519381000) (lf 5436465227) (lf 5436465227)) (node (lf 3252619) (lf 999881586957139990) (lf 3252619) (lf 3252619))) (node (node (lf 46731190542357) (lf 139652204494872) (lf 46731190542357) (lf 46731190542357)) (node (lf 1387139475112869924) (lf 126458467762266) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 118761685926038) (lf 7969660049559096819724) (lf 118761685926038) (lf 118761685926038)) (node (lf 3457325) (lf 7969759139746015428640) (lf 3457325) (lf 3457325))) (node (node (lf 102265051635858) (lf 136350984929320) (lf 102265051635858) (lf 102265051635858)) (node (lf 103916399583387) (lf 139654621511770) (lf 103916399583387) (lf 103916399583387)) (node (lf 6376071201) (lf 882782499758440460) (lf 6376071201) (lf 6376071201)) (node (lf 3514795) (lf 909817291662245924) (lf 3514795) (lf 3514795))) (node (node (lf 12013887651) (lf 128654404042796) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768226848774) (lf 1103483075587145776) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 130857656139946) (lf 909808493555925012) (lf 130857656139946) (lf 130857656139946)) (node (lf 109960223064104) (lf 909828285167910968) (lf 109960223064104) (lf 109960223064104)))) (node (node (node (lf 112161730035853) (lf 327704) (lf 112161730035853) (lf 112161730035853)) (node (lf 103915728511147) (lf 16644522042) (lf 103915728511147) (lf 103915728511147)) (node (lf 1728595) (lf 747672310303211528) (lf 1728595) (lf 1728595)) (node (lf 3293453) (lf 720660607472500762) (lf 3293453) (lf 3293453))) (node (node (lf 47830836387863) (lf 1026906483658653724) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002857885867424759956) (lf 17047568490) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1117012018962530504) (lf 6272586616372495335436) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3506491) (lf 882793493264105504) (lf 3506491) (lf 3506491))) (node (node (lf 103914654638235) (lf 14362001448) (lf 103914654638235) (lf 103914654638235)) (node (lf 851282596235411612) (lf 1103489669972656136) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 15504007363) (lf 675621313334919188) (lf 15504007363) (lf 15504007363)) (node (lf 3506539) (lf 828753596270444582) (lf 3506539) (lf 3506539))) (node (node (lf 98967590576290) (lf 112162266251316) (lf 98967590576290) (lf 98967590576290)) (node (lf 57730333745221) (lf 5903588682303826657288) (lf 57730333745221) (lf 57730333745221)) (node (lf 140203773485287) (lf 7010456384819777716246) (lf 140203773485287) (lf 140203773485287)) (node (lf 12214919222) (lf 909834883848290372) (lf 12214919222) (lf 12214919222)))))))
set_option maxRecDepth 524288 in
private def p35697 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43fe37786df8f161b7a0e0c0a721fd066e05981c08333066c32581988c8313ec32042b1853e02ac158511d835e00f4189911ca30f0b740ff47a18f420e1a381d0f30e051c1e3ad8706a30b0c3486a47258e121c92353c79d0d4d460e00b801d04351b3e02f80a104e600bc0354661802a1984367518185f20d028bfc0c1022e040a8bec01f07a145ee0648022821f0114191810ea2f300841e8517783a208028bac0950aa91b5e36b825680b3010402c46898166071a048c68901211b3602086cc80ab02e400c80548ccb1994037517387c60172343c039012200e43434b518a862d4234bc3f108f91a1e10d8687060e1a5a8b8c70f0cd51a0e04886830f3a1cba331c03900ca198c8ab478f8d521c423b6c78f0ed943be8778090a1870a8c86147218f3e1c828b7c0bb013145b615c8098a2d702540e350f1812243c4082516986560e428b3c045013145860d7806122c1459604a82baa2c70c4c86a5161818a0c4c881515f812a0afa8aec02500dd456e2d385ee8db319bc36c515788be00e41cd9156a2b300e48abc3f107b5453e8a780908e5f1cbc23e5155803209a28a9c0b50c3145460598098a29f1a1c33780508d1b1a34048514d897614028a5c4bb0a11452601c811f0209451e33787328d2f1e6434b5115823e445289dc68301210e161a78384a18f431c10847a1a27602423c7c7a10f1e188a8a2c039045200a40265143869e0e0a8a0c66f0dc944fe08f80a5045e0a7486ac03921ea1d6c367820f001e001486a50f5807219cc34d90f4a1df43bc10a513d8b6a183a89dc6890e0b1e143825139a1e61aaa36dc75b0db544de02184d7022144d60e98294a267031c86447198e121c62898c7070eb61aba332c665012144be142912d83a607fa342c685012143661a7809121b20532895c0b5057544a61dd903aa1cb0744872512783a207fa892c0c72247010c087512180720274035804f223f19bc33d511d818a040a129c34f04a5446e24285430a2144660318252a22f17ec2d85115807202940d381bd020643cc35f51138e6e1c24340467f8db61d6c33f5111816a0a2c15d510f85f20d2a49fc0b5051601e246cc0bb038d229646c88a51446037c48c48d991b20374070893e91b3236407188728cc31d6c330474f8f421d3a345c68b01211cee3d0873aa21b0b14170510b858a0d4a884c2c505bd441e23a8554a20b02c403c50c980864322880c2f903fd435e16291008daf024486b86d68dab1e7436a46cb8f321b2a337c7990cdd43fe01e822f21fd440e01d809121e2042a880c2df213e0d4a37cc7a30df143fe013804c8cf31e7c33c50cd8c4643343b050fb8f3e1b5a877d0ef0d9543ae01e90fa8d8f024403686658d061e7433b46638e320244332868c8cb31b1c36786590cc619ac38b90eaa1fb1a1c04850eba1d60142389c7990e2543ee0e78210a1f30e6c26683e0a1ef007413446978d2e040a32fc03b014e091409280910d061a1c32c865f0cd61a5c87ac04d0006040a876d0ed012143ce3cc8696a1e31a5c877c7990d0d43b6344905d02051b9e33186e6a1d7001c1ed46938f3a1a4a874c03b0052029408f90e7809a42f604890bd0cd54396022831f04351ab63c286aca1c7076413450d1a1a21b1a870c1ad0205437e3ce86c68d531e7c35450dd8532436e0e982688e1f1e7438750d98d52435e3cf86848e471ab43c287228d9b02c402a46998d321e1436650d582060134869c69321a31e7433550cf837a039435e868f8f3e1a3a866c7a30f19432e33186ce8ef31e843bc50c98642043a863c6cf0122198c34550c58822016a861c1cf041d43060678166a17f0ac404886e3217b1e7434150bb808a074410d405b8082016a85cc4bb01e942de02281d1043942d601081fea16717e432950b18c6e0f0c29c84bea13f427c37c46458c6e13e432250af83b6077431850ad8c6613f432050ab80e6116a854c14902e51bae3d086eaa14b18e485250a786f61932852c2c905fd428e82b8022a14318cc24484f901de130237ac7a30de9427e3d186e8a13b120c25247918f22188a3a6c6b50e7b1e6c39e46a38e9a1e8c35946438c66190a333c6670d4519a6334874d0a1d426e288835321331d543af86fea12f1ce484ac7a30e99424e05d82baa12318cc320508f8a22423631187510f361e42845c7390e8b1e8c3a2508986d60db416b8262a10f420c31850858d6a1bb63cd86eca107007400f8586a1030784131507f8c7e13b408084cea0fb14e41e48454a0f714d42178454a0f3139c83bc481094541d600f83caa0e707540e9836ea0e30dbc837c1d304c541b60e9828304c141ae02080b900a941a617980cb01e1419e8338cbb07de32c2833d061197e0fcc6575065803a080a831c37506dd418620283ed1969417e38a905d8f0a1a6282dc37305960bf282cc0970045415e0ea81d70c614156238843ea0a71844828c4750131413e066849aa09b18ac26e504b816e4126020805480af02dc020841100ad411e06380f2a08b27941ba8a80a087278c1ba8a7ea08318cc322503f808202e402c503d81760afa81dc1fb004540e631390378a7a0df432650358a7a1932819c1d904c140c621085d08ec71e843b1502f88421452816c0d702c140ae315821b0b6940a6246848f0045088e0ec8222a04f150c242850e881b13ac23c83d50819) (ReplayFast.packedGroup 6 0xf7a33fc26f0cfd4a8614d829d1a5d19fe035867f22314a7e0d680c50299451e8a3847ca53b09bc0e0911f00d5071614781fe832b06540e2529b81aa059a878c03b21e144e6060816f035a053489c81048db31b6488c5299839e446294bc57f0c614a5604a864f0c154a4e03a8294a5230a6c0e6826d04a94a3e23785a107b54a360678112a5170b241bd82fea5130d941c5528786ca0982942c33f20814a0e05a807ca50314f403b81a2a4ff15bc2c7527d89021394252527b892214aa93cc0c902bd49de24584bea4eb1634939c7650ef549c62bd81f90b3149be228926d873a0f2a935c2c324d31bcc16f52678c5a166a932c53309161302931c73b0ec6163430e84a2a4c3122c262525f83fa0c0a92ec4890985496e39e84a2a4b318ac2cb839f0795495e24484c0a4ab0b2418046dd8eee1b72929c3c90b35494612e9062a49f15dc2ee524d8a6a10bc294524b82b614aa924c57b0045491e0308065244a120c922c7510e7a1292921c57b0af2008a920c48b0a5148fe1ba864ca47b03bc181523b81c605da91cc3590c9948de37c86b2a46b09742ef52338aee1662918c25d06d148be3958752a45b0b141aa522b80ca018c91352298eaa4892913c5710ba548962418514a44700f438b8713219643f40058210a443192c22a521f8a6a14ba3b6c76d0b551af60de86bd00d5487617c8202a43702a404e80a71a9948661cd83f7242f0f6c90ad17100a1352615082ad1a91484e01d84cd0f32417c085520f805a00ec04f920f0f2a48463498676a41f05c40354383853e0e0a906c6390c6a080a905c02b014e09242018050a41315f42ee47a1853e1e82903c02b07d60f6c902d171009d35b66b685a71ac1480e06791228a931524900c4910a5147fe067815ea3fb148c81651fb8b4217aa8fcc4d50a5147de064817b02bd47d6103837b040e080416682fea3e7028c018844900dd47c60af816301ae14a28c4c585231147be2c38630a3db14ec326428d851a19328f5c71907b1436603182a521b147a61bd82fc8daf018c152834f0dad4476189911d0d32083a8d0d1a106a1479e89d83caa3cb1e0c3a8850ea3c742441a551e18bfa1942868d0d1041d477e16482fca3bb00941fe8449009e447c03651db8c0619428ecc64f0aad475e2bb8596a3ab0c841c551d38bea17828e6c38d071e0ddc8e651d1808602628e7c34f035e05328e6c2d106dd472e1be8296a39303cc07c80cb05f9471e27b8489216147161ca83d8a38717dc04c51c1818e044a35ec6790d7946fe89d83cea37b0c3487051b788ea46da8ddc3270c611a462bb85e281cb01ac07286910cf546e634780e6a36f193c30651b5858a0d428d9c307071546c629c84c0a27f09bc89f51af8042080a8d6c021079946a63af868d0cd61c648d451aba0ae08028d4c051234f001c1ec51a58c6619328d1c4cd021546863808622a33f0074102519d820a44e40a7519b8eb617b28ccc64f0ab1465e29c864ca32b415c10250f9814e101c87c519388c23c0a8c8c5a5231f0e541ed517f8d961cca8b0c64f071d45763a58792a2b31a4c8705149869a0e2a89fc06b0cfe09520c9c193032a193289dc3a1073e18c2890c04d21a6438287cc46508f91bd637a86e8a1df047c87050e984d64402863c16903851a1e02286868ccb017c3325061807a431a3d1c03d21dd1a5e05786968cc7119c3314659807e19623cfc1a721d1094e03182528f3b0a7c15b479b855245823ccc46921f11e5e02f91208f2b069c8bf4791834e45223c5c1a7227d1e2623091588f0f017c8ae4785880e4182028c03900a1013601c804c809f00e402740538072014a0a6c0610299083e01e820e80df017c037425580c609520a7c061029d0556030815487bb00fc1ee43db807e0f6a035c05f00d51096032842487b300fc1ec43e1807e0f821efc03f07bd05460308150842700f41094217807a085a108c03d0421085601e8214821700ec085410580760412083c03b020d042601d8108820700ec081442380ca108a036c05f00d9095e0318256884f0194213415380c2054a320c6330c811e0e3cd87908edf1e6c3b747498f361d22350c79b0d411d963cd8764802b1e6400a46c38f321b0a348c7990d211d7e3ce913a8e3f1e743c1470b8f3a1c7a380c70b0e011bce38586f28dc31c2c37046bb8e161aea352c70b0d491d563af87548e971d7c3a547418ebe1d02396c75f0e591c763af871c8d731d7c35c477d8f161df2395c78b0e551d9e3c587668cbb1e8c32e47778f461dda384c7090f111dd638487748ebb1c243ae47378e121cda3adc75b0f0d1dce3ad87728d8b1d6c36247598f0a1d6232dc79f0cb51c363cf870c8d831e7c36046238f2e188a3c9c7950c451e363c986228cbb1e3431140158cba005232dc65b002946361a781af054a0e0a861c03d21854386062803b21c1462e0d2918aa14314ec85045998c6a1662180c63906010c0e31c83028437011410d421f808a087a10ec045043908860228220898318dc260411580860452089c0430225044602181108b2f18d42cb459d8c6a16722cdc6350b35131e31b84c6898718dc26144bf8c6e12fa262c63709890bfe31c82fe860b18e418242fd8c720bf282dc63920b5088e0228222833706340cd428f851e19328c3c26b230d462e03080c302d605328c4c5830045)) (q (ReplayFast.packedGroup 6 0x1f7c09b811f025635f23efc7df1b3a04946bb47df823204c470747d78f8e1f0464f880b107e4dac04b855709f21f7c3eb4699842e1a6408547d7808601043eb8c5b1b0730ec08b8c228fbf005c17b80f48faf397c78b8f050fae1f7a41fc0970aaa155c27c863326d620fc420c5350c9920fe022801b0796360c72f8f171e0a3bfc769938f0b4a2104423935f107d397e021811f271220426c1c041197e32bc6c18ca69c7312e43264d8387d22042405cc9f0f8e01049b58cbd1b06047c4058f1f1e121f7e1fb87de9b07010c7388e5f07ee204264fc7c70f82025c04984fb09fa155c3218c27038e4e62613c0970aae005c61380f5067e327a613c0430082360c61f8117184d360e0218ed70256360a64fc0970aae38e41c787ff193e4e6c3ed4c9f8086010461f8313193d4e6e71c80431dae08dc73853998086010462f8ed71c354dae04981c69daf024c00b8119023e071c4058dab01ea0cfc9b54e39812601140218041190638e408f81c71dad1f1e3e087c6a72f089464a528186fa4a029cac53702b606729c9c3131df54e4608f812b1afd4e3e77f938d88063c5a9c5c045104f17e42db47c18f82209a9c4ce5b270f0fdc7354827904e1f6a9c2c04507ee08dc7c7482790221ed40258045008232bc65f882718fd319e1188c66904f16942e0882926be209a9c1cc5b1e0a0fdc78b538186e6193281ac37b20691f0632184e309fa1f029bfcc4f0462314a9bec23704923b32405c04500821ece76b8c5f046e3c7a3d8c7b122121eca3e9c7cd0fa51fb640587ed01c21eca9bdc5370c994de6022804125b54dde6e68c1b046e36e29bac81f0f6a1fbc403937181c24d649b7d2d322194d6e022804307120b4419947c18c82024c0208017082e1f0419f81c701ea1f6c3eb88190f6a010c02087ef01c235fc08f8c228faf01140208c5b1da608dc78b47c187521f043f187e10fae4dac31f84812117133c84584a28f8318cc049936f0f824d6c30c834103fa0aea9adc01b002e00641e8935b0406193417586110a6a17d42fc849b23dd1f06049804500824dc43e08cbf1f2a08bc15f8fc88f834d7c022804300824dd46578c3b18fe169442c87c1020220129bac093008a092411b82bf1edd4dc69b78633012e024c020801b07a24d6c15f864d0a6a154465e8fc70492407a9b7c04500824dbc9b893739e5a08dc6365371808a0104115824318fd4dbe0228041197e3e541148f60a6db012c62a536b8f5a1f8c08087d6a6d308bc1148f3ca6cf07f493382fca6cb011402182c906614d8e3da87db067a1fba9b0c229197d4d7e022935d8aea16d29adc01904060de4100535981c249f2968c64925a14d5e338871507e20f64003804ea6ab17642ed85b0870706a41c15185824a46129a9c65904214d461348263269f0b449a6c37506d54d2e29b81a2a6930e541f383d8a68f0aac108534581ea03c429d84bea6873b9c1178ed8a683193c307533f873a10da357c2a1014243f233fc52302cd094e857821a801f0d3c1378253029a000c007867e84a71abc35686db0cfa094c002806aa67b01e403e933b86ee40d299cc50d02a919fe14d867ea66f06b4062810aa66b00ec0da868aa667124c998c3a50c614cbe1518216a65b0f341e884bb08354cae0d9810a8a9314d42148548a33b06b4062816b022e4672994c0b100b14c9e318932588e617541d28438a6471df42e653218efa1d4a98fc7770dd14c7608883328fa71eac3dd80e30f611f3698e87cd01c21f4a98ec0df01ba1fca847c2c70292423a0bac5110d4605d298dc5f90ca14c662448630a16313f4858531787624c562b8858ca627124427053118aea165a987c72d0ed149b69368596a4eb15c493a85cca61b0b3c0768302a6170df403b8294a6130eec01152698ae2163c934876aa60f00943324f278bf21842185c30b1e4d1d1639c8745099d4c1606f92dca6070e04329530181b6129272bc4fb208133c672b8cf5088633c272bc445088e395a97fc2a30ebd4bf61d992fb8f264be63a084a2a5ef1d043c952f58a7a1162979c6370c994bc62c792ef8ece1bba976c2c305c14bae2f7875b0d154ba66cb816d19953da663a82431ed14b9e2b8858ea5cb15c412885cea5c7108428752e189e2427296fc4f921214b7624084e909494b6e6cc8c15046e36b296cc57104a210842e952d7890613c407084a525ab0b84969c6f30e854b4690682968dfb1df437e52cb8ece163290cc1e924fd3a7e23392189b3f094474f4d198922152c2984d039a064b2c6cf816f1a31340e6818e7aa59f124429752cd804a013c88f87869a1705c40b58d0a9b1717d430a4d039b1605c468152cb82d605b466a52c982de348a963c1d90439269620182430b16264a4cbd0d3020526464d28997075e2642962c1df03c218c2961c63103c20dba960c5a707bd4afe06290f0a57b10e421f853524f54aee12492ad1f094ae615481b721f907c611481cb03e14ade1939122a56b0d940af52b384fa4ac60e9826087af03140d6803b0d0a43f4881865b0d960f5c10b52af803e4a5c81480f2a55b4ab464a82331ee94ab6123822d048a3212425c491249521162b88592907f211441f83b1109521161d983ad10894aae222844319ad481690283d8a553337c0938cc4a54f02cc66e521588c20fc490a83dea54b111403652a387e2) (q (ReplayFast.packedGroup 6 0xddc183831307163fb23e5d3890f964a7623b8d629e7f11dc7eb47cb8cb205c49ba801708ee4a740af837506be1f2c79f8fa6a53b01147c7809300320ddc1be82611f4e4a7415d8fbea53b05c409580a5004e4a729c4c093002e06249cd80789e7f09bc138939527123cfa9cac01905ea07fa9c4c09305754dd6020936b18b232bc23bc56308ed4afe0b892be8cb7018c0e7865aa57f027c03641c580320bd40e252178b2e394e31584c4982714e424484c48cb319646098e529f17315c62d83e518b1394e0208e7f1ca6328a73fcc432711394e65783fb1969310e1f78e7e9827304c20183fd18864042037c27300dd32c69ca8ff89827196462180451f16010c7298ffd046e1eb408f8c1298871964429c3eb07e20fdc801465999620f8c00d885318860f2c25d92bf00820f8c00d83cb09761962621ccb118864dd4429921727610a36049828d05754ec60208c22a6eb214c02083f107de30a2429c04126ea214c6f0537599620f8c9ba53af80864eb631584e0a6eb12ec9ba53ab86ee05829d4c7430de60b9a9d3c3f107ee3f929afc62f09c132c67848c27273a0104657855b1961309e613935ea74b029c117829d0ebe43c4335800300993f8e1f88fe2a747101c7eb539d8082309c9ce4bef97ea0ff45f753a1839e4182875c2a321d54e7e1449100a73b419c660804120ce0fb465f539b86ea057a9ccc01b0c6e18d41e74c438976310a606ccb7088e30329cbc15b05a20daa9cac4091ff93bfe77e83f11dfd4dd600d9374a06b18d481a538999560f9465f4c2787e20fdc613537598860f2a9b2ccb11ff6100c80a535fa6be101c2049014a6bf4034205901090a7214c61052bf87e2485e1fb8df08cb31964611519d8e2a1c4c82e90fd00120412784c30f106d39fe1f48ca69cbf15d42cc4c9f8c56137a648d3971909310e00b80f501e630fe31c9034986b0aa48b14c2787ea4072609d36b1df9304629c925697fb069c662485d899213fa42cc4b70c99200e4018e7f02de3472401c17102d6341a3a2c693020511de3a283fd080e11dc1f1830f0086200c42c936b193e452c729811f1df921664018745081211dc02188590232398242cc4770e8a214e2048de4900b385408c8da290070c3c3e2474588ee0104049856b038e316223dc07708b511de187885d08ee11e423d830f1e12200c02083ef07da0fc466083e519560f8c9c7914b185203042648045190a025c308936b26ca069c08b8745100a0aa42aa864f194120161f783f100820c3c1f183ed19820f94655914b18524e3c7848805108f4dac9b24805834e142c060919d020a312c34a85250e421fe465c480380820fbc1f883ed19820f8c28347f98736108a3f0c1ad257d1f0600b81612676059a3d2c74b182a2fec0b68c128e971d2c5ff816f18851d2e0b8816b17f91d163d290f0861f42443e087b5061e13ec27c88110e8a024c0e3938926ca4e3c09081170cb21e4c3a587da8f27010464b83ef19391d2e00b80f30c66010400d834105f21d2c65a83e5195640d41e5474b808a01041f78c6b045631f232cc0410cb11d1604981c70082005c64880f510224e249b2938f022e196661483ef18410c3e848935f061e13f4408430f8cb21ed440f8101061e046408f81250126071c00b87451006324407a93790fc11d163ff8c9110764d6c9ba4659861e4d7c04987b5038e424427187c100821d2c32c8811025613f420b88190752207c253c63f09021d1425346598152025c02280431c36387470a8e0b0aae08dc23085a50cb21f943c982108fcb004c00292168e971f0418780a926be024c3da81c72122025c02280430e96386c70e8e151c16155c11b84610b4a196410a879385560aa470f864f1c211d2e0228043002e204409587ff09fa324407a8d851af208dc3ed430fa6be024c3da81c72122138c04b80450086010400b87e5188230fc61785511022207c27e841710320ea4240830f0ffe324407a87db182208c411587cd186230b429b82bb051244440d1430f808601046208c39008a30bc2d28097187e155c183863f10b2133c2da85b70e9615b43278793061e30d23f2c7b50fca040440f47e5a6be024c3da81c72122025c0208c2718be155c0208c6118b2011462785a500861f942da85b70c5a193c19987fe8fcb005c42388050fca13f4648885301ea1fe40709378984f4d7c04987b5038e42440228041002e204408b87ff09fa324407a8e5f185230646108c270b4a1f6c1188c1b057e4e2c414535f81261ed40e387c1012e01140218f090aae4e2440f938f02021ffc9af85b50b6e18b43278332a71f010c0208c4107de30e29c4c04308120fc4730811f1e154d960208c6107de31629afc0410fb6207c414804b0b7e0f5465a520788123c2a8a0c3772729422e22083d0876f00ac02783b70e1a19b272fc0430082397a42cc80510a62164240810121153c260208e5d202e10246594e5d87e20fbc6614d7d81c212aa64fc04307e2397408f8f06841b4514335820d0ebd324619f9364907f0e54903480b844a08a464847d7a2820aca3e3c2c303d615bc93f863d21991f068488097008601043e087c7193e202c2ab84f9107e4dac3eb8d7d1cbf1f7c72f8f09183a3c7e0908c109e13010c020812d1daf045c6194e5f80861f7c0208c2b182a046c62a4d7d802e03cc1bd80f48fbf) (ReplayFast.packedGroup 6 0xb142e985b30ef62be431d87828c2714d487184290c9a09fc89e8612a4b72eac92d841f0a6a49ec12786550ca20e042f285d10ef61e0439e8701236a29cc49080e324f9496e29a852b0c4e2834326827f0c31468601b8bab0a6a14ac93d8aff141618ac313847f0a6a093c32686550ca20a0c1c08afb0bf2166453d8ad515d62bcc5d8c2c50c7615bc8d04bab8a6a2e9e2958627247d2e661e28416972b024c0114b898f061dea5bec1bb117d2de607184ab0e9a05ca5bbd3a9095500de01b87f696eb13bc2728a9c96e74b1413447f784d200740af47f389de139458947cf8032026201bd3470a4e14d4215824f04d60dd40ae836706ca09643268023083e010c02280f7066613840228043008200dc319844108b60ea49cc83e30fe61fdc5b987cd0f9e038c42b47cf808a010c02087970f9e2df45bc831316ed2dce5d88baf17562e9c5ba8463014606dc15493068fef2e545b98b8717322e745cf8b89172206dc08c80a908da030426682a921e11fce31a86330fe61fdc9a187fb0fea15c42e9848124b61dea9a3c42900ea0a049b486550c32182c9a35369a56a005c04c53578c6a19326f9cda91bda158c6f953478c2a195c581534389ca28ba007c29f001d4aee02392baa27f028489f50d9835e436236bc1af0dad4ce60549356a30b08cc8c252b9a6fa4d0a357c05f0d5d0ade05782b6a53b00f495c521581524852909c1b52425450e1529142a3f711bc8fd511d8552447234bc4650d2d198e054866280df18b494e402f805e01ba98cc23326d1196e01e865a98870fdc62152c183624ce295fc637263107c601481f0a53311bc96051dd814647723cec0ab0f391e6601f87988f2f00943cb522b8a664d1a0edc1db2531211e22f8846a10300b495f447b8a7a11ea425c53710951e5601d87948f0f02743c3476385961d8a428c5d72101203642a8851101a4d9c37e922aa72b4d4c03e538f887610e42459389873a1312925c43b087200841d1924b04cd4e1e2d390bca70b056c9bac52b0c5e0dba9b3c06100c648b29a9c0951a23098c01084389a0f34446838cfd0b4e16e4415534983da09e29a3c15b1cfd4cbe168832ca43313dc25f476386e60da2369c5bd243109362de81e9049a49fc3b186d2a59300741b88369215e0ddc2488160a53b0dac1b8837521014a6618d821ea40f1d7c00683d88fcb1f9410951b9814e42f28b1c2cb06e60daa158c26d056142f63f29352a0db11d43278554a0cf073c9974fed8922152c26d4fbf8a9649ea7d3c3b310891e9e3d392c91d053e761f881c09eaf15d42d84c27984e419a79fc0b9057d3abe1b7827d20e11e166138cbf0f0a33024c7c3b30762263a597cb3d07662cba33fc0d70cfd3a8e0e582a9041d3a4e0e982009cff122c2954e018c6244ec686c5810045211e1cb844308451f4e0ec82628f83035c29381668f7719441c647b188e214942aa4793819e4322386c37926cd1b66063831d224519662728aca8a8b074410f447784ba0a420fac1cb041e07d436086c8876b0fe4224803108c20e5427693490e221c3427883b4838b169c9a340e7808601040e280e708ee30ec0e2938e88ef010c1f89386838b039c23b83eb07e20fdc0e2900288ef071407380411cfd0a3624184a2838b11dc32c8041038a1ed408c936b18b5071632c81170f8a196408b81b907c64e641d486d909c6039c021801b061e150426687bd09f24ebc27083cf07961eec2cc847f0922128c3e087430de60a343268545038a1e4a146c1e5051a196417a87d306ee1ec223bc47701ce0fc44234cb18a1615425f7c52502c12ee61ab906c90bb07fc2cd4853860e4a2235ec09f0d79071607383f707e21b6432c80c107c6214c25b8545177207143c8830f10b92ee600d83cb0882009c34a8679257e35ba429c85301cd1f261f590028f57126c31847a782e205ac686479381b601043a581990f551b669ce80e68d1f18bc199428d80820a343c98c988a8b006c2298bb8851b4e9c07341c5836a133408240e7a6d6039a0e0ccb107fa100c80840e7a6ea039c9038f0481cf071414693750cb204ac1f18045008611dc7c78e5b1f7e03040e0822f053a19ac349879109d640343d380e6851b11dc14681c526ea196406d80431cb6030409580a5004e0f8c049801b05764a048088403270a3fe402683cb0cda12748dc428d838a4dd432c812b0f55039e0d380c10256029401380370cd619b4349875f0d1e1e4407384c9093a151418784fe838b4dd432c812b014a024c0228043002e05a40b8816b038a3e3c72d8d631d6a069c03c815f04d60d34146893f05023d5c7d3914503960a8c36c428d802e057c1a680431cb601147c78fbf0f92070411791630cd63fb436a92b525323e9a0e2c65902d24dd41fe8409051a05c40e28d64977312dc1e547cb8a6a11620e2c1c526ea1f2c049807b002e058429a845117de19323e5c09300f6005c0b0853507c611549cc864c8f93005c14e82a905463ed495a8f9c851b05ac0b4812b014a024c0228043006e2ee44018e931c023abc03d81a708a61144759828d00ca117c75181c1053a42f20e2d3750cb2036c79f87cb038a019c0b8819908ee01147c787c9271208bc9ca82891f7d071679f929d0f96192c32493750cb2071423b938982560294013804500863e3c72d8eb51eae05ac11487c92242)))) (q (q (ReplayFast.packedGroup 6 0x2e624f8c7290a6a27c45d389369fdb03844334ba786ee056c9de427b8ae221141d4845b0c22186403385e5055e173436e827a96d301cc5b449f193e22bfa50dd37d05c927c618a8729142214d457880e3083e27c40f68b05174e15c450d4ba7921e0b9a4f8c34d13e241148d24a1b94361bba51ed2d526b125a63a186a50289254608089258e861a940a0472d8b8225a2394c3150e5a4f343948925158e1ff420f8ac313aa291c0f682c3147a1bbc4a5c2df066e25f2492c315279a2804394c3150e5a25443948ba71262254420f892d121224942b881ed1f4e252c3b04ba79222254629b938523c2492a394c72d26360c5420f872912a22adc4ef8aeb15e60ecc0f680690ade1134987859292a30c54396872901c61ff420f8951174e0ecc51e86ef0e7e12ac25484e30c4212047f682e503da275a5d3c571148a274c16181ed0ca20b942f293230ddd28f62b88a1b8efa2e9a4a8c41f062a1cb43fe872926362ba42b986510bca17343bd86ed01c62bbc526890f25d91ca698d841f12a2286c4e58a33146e0ecc034856f089a1ca43b2873d0b1a16ec51e8a152122190427190771459254620f8a070ae227fc1d989c500d21134393894b8eee4e7249ec6f50871243e19a86428e5b1cb4566480d81720aea396c72d270a20344a88315279a0c543969385101a247420f890f127a252c2b881ed1f4e1d843bb8ba7974e17329c2c53706ee4e12406c80d15fd4cc61d19330901b0c549e693cf083e284455e8069101a2bc29e7c31513c920360f683b310194f3628f8439279711cc308451f8042147a37ac0950de94ef629593b98c4e1932688c1ed05860b9242ec47f09491cb618a93531a221bd615d86128a3f0e941ce885c862b0dd401b872d062a469428f836d06de0b441c791e10872006c8b68618862b2b2c2e88b050caa1ff41c08a0f126a4c6c0718a5315ee0b0c31e898b04160cdc18a86f525d94e762e685e50ca14e260f5898aa46f1da43b586f30e820b9431084a8974f179430849558e8212aa406cfa7261e1132396c03706ea1cb4565880d15991cb601b85d106ea25544068ba715fe093c20f8a1115e2489c3bd877f0e7a1cb491b536985a24da292dc3a50b0d48de49b8abd01c60ecc91b495595fa496c01b825912aa174420f824f160a283c3fe893501c62bdc52985730ba61dec37692ed25270cdc4c5525b849e00dc2e8841f15fa283c55d925b01c624d292dcaef244e0ecc3bd877f0e7a1cb491bc4ab1757159c2254ba78c3209f45cac599264a18424aac9551cbe007c13e8613087125562ba8597073a416421c485589320574295480f83d649fa406c6330caa469432883610a3a4c9a3fec3890ca91fde1d990768fab0b4494b45d18a6e056c5d34037806e174404b83750faa18422e8c0370a6a0dd48d28429106e17423eac4730ba11ea60b090628ba345b49498098806f25542e887a9275e00dc41e80370f521f543f8880d12aa1fdc92d47a992aa10a4215803704b22eac0ae8365172a19543d480988fab018402f87fd0faa2154407923b246e4d9a351c6a3244948a61d180d720b210fa8bdc095273943de01180f127112df65be892ca13312fc260839d22f541e600f843e96e30e745a1c4c5019203c201bc03712ab255429e837d00ee2d0c87b816716d303d40d04b43968614f41be864d0c662c125a1d3cd279d255683c93b9277a2d0c83c93b9277a093c20f8b71275e255254bd09906a925564aa8b5d152e2da40a49229244d4ef69de9079a7962b3483c8acaa7974f2c58193cfa0f22c029e5d3cb279a4f3a9ebc4a527ab138c84853d381c6425a9e7c0f9279d4f466d183e51b4d4f3e0e1893710f223240dd8dab0ac2369a9e6c09723c2195421f836107460e941ce86310132191c03a845aa797284483c8a0ea793007c07a40978036025a9e3c62b0b614f162498022a7870d2c5e353c18c420b7a04bc097087d4efe1d2843ea77b4edc30853bb8e821da29dcd3b70f76195a9dbc47327394ed69908514a7670e949d8c39d0b2d48a6914877ea75f09a49d3c1e103a616629cec269004210fa9cdc62b09b54e660678160a6fb18842525097a04e425c93e5333a66610fa9b4c6330c614d1e824841490f3038c0708878a6870e8c00f863309c24ccc1689122a0f318cc3288473087e0e8c1d29078a45b413c31851a180460b64613c4950c611e166138784a2ab120c9129097094544f624a810d09c1437607180e110c92c8e4c1892d15ba293456880e3066e4bb45919026a13f412420b50798c620d8432a4b6f815e1a0a591c6ed0ea11a8e351923a8c2711cc30a4037806e174603b861306fa437483c84290a6a01dc309909f028e45545b7824f083e026405d928108b6036c1d48afb1606195432883810bca17443bd87810e7a1c049168b23095212ac24084e31fda29ca84fc37d034214ac24c80f4a0f328345b7c4290c2601dc1be8b6f04d140e6916909f22112dbe00c81d322da0a62309c53502b640e42954037806e184c5d5841f159a093c32a8651070217945638a01164717443c08701236a29c2309c0371756438c29a852b0c56189c23f927b0852107c8d0925b1422184c305913d04d2074c2cd83a9078a16e456d8a9716462dbc16290790ae618ec97b513d849e09ac89e864ca60f1e0c3bd85d2a27b2bc48228adb0ae2) (ReplayFast.packedGroup 6 0x2ac29e7d34320e216629e6c6350aea18c27fbc57b0af23fda425c54b10954ef61df859aa70b13c498b537d89de296a9a1c62d0af6287a991c0f525254c5e46884ef11b94c3e2388556a5f343dc1b447f38fe623742768b329cb70f5472d52d5887623e623888f8a5270ddc3445239a1ee0daa7fbc37721ee008c7f9c157143d3be604a85508abf157c7f985691df1157e2af855b1de93fc677b8ff10ac63fda87bc2d705b2008a858c377211142ae0e3819ea08b4a4c5294689833a1a240d04db586824102510c2d1071228841994d118aa211d43294b8986d22de6428863096e314ec5a3c37726ad2d0e25790909647165c5bc859c9617122427c84be94c318d499d4a5fa0ae07fa48ac2d106ee0da41b587d302ae4c7242ac2d107120daa3f5c2d107120da23aad105082d1d263a8874920fd09ee1ce843c812f1d243a840378eaa00dc13d843b23c22bfa01bc755012e00da3bfc1bb02e51d563aa80370a66122c295827b234a0d6432a8afe8eab09ec57e4405a76610e213dc03704f6245404bc0970c6e14e499d8405087e008400f83a321ed09ee01b8637091614cc295877f006e14cc915848b0a562dc431b827b080a10e237ac10119cd101691f86f484f7284401b84052456122c299852b0eaa18dc326835d247e42c442a841f15e2297c32183351686184470085e501ce09ec3f54a5f8852246630786108eab14cc24583c91685101648c8755080925562b98b628eab283c48c8037160a18dc29c864d247e255420f8aef069a1d548214a59803e03c251bc5810c6128b605a80789447012c0a24a218fa60da250fc26306dd28761688a5492b707b44ad44058876478458243ff880a0ffc1f98ff8942b18b41b443118dda1d9417283110b25246601b8533091614ac31b8b050eff48e432a47558ca2179413d43118752036c2624037806e2b1c48c8a15006e0c443aa931b15991d5637a843f083e28742f29343158a15cc2e6877f0eaa2b048138abe943b19445664a15806e2b2a48bc2d106e100de01b89170622107c50a863323c210fc21d93432676282c5708ad527a624c250ac03715f927de4e5931493e70ec498b89cba5f21da24b1c3b309a11e0e2408b46806f00dc48b831123c2258c4aa4037922e1ff4188841f139600dc3c1863323c24cec328843f0bca0e8c1d2863105824d0c4f98b230ae217343bd86ed13ea243c16f49f583da07ac4ab49f3a636107c5018a07141227cc5028481204e15c431e908c8f070c4448b87fd0f06478421f801f07461fea3c1ca0f122e1ff498d841f0ca217943c149f18a7a42aa4e5c9170622478421d497187660ec4585492d81c2129248bcb050c6624b448b933b126d25ae19b82de92c700dc21d492d92320c4449689558a3e1bd421f492d9232284418881690dea10fc010801f040a03dc0718af113ca07b46da85611b6524661888037122922ae06f88aa922f0c4448ad3cb087523e623986508ff7448c2704729849e489a2d4d2d50955139e240865c89a3038c91b8844862b25543b44311862a1ca429a89f10ca2179418884d10c6a41143268915158e1ff498d841f09ce2b1454d8abf0ae618f41ea85cd0ef61dbc2d485bf12f9139e20f8a6114be29642b9863b07aa17343bd876f0b5216fc4b844d18e5214d44f884d1062219442f28315083e2b0c56389d504f715c40f685cd24e609ea268c31113e21ca429a86510bca1ff498d8315083e271c5118a2113ea15cc31e85cd0ef61d943b784d1143e18d4822864d1426245450e83d50b5216fc4b144d1a63628843698962862327c43948535174e2154214831511f218d4822864d122a0c44273893109a22bf2273d31b1232285451687fb146e0f5432a835901ee026430c80b522de245c4b543118a6a18d432689150ca217945d387fd2636107c188892d125224bc273891e925b18d432689150ca217943fe931b09a21e0e5298af7058615cc31e85cd0ef61e0c2d6c48115b1139e2b9863d058612045c444d181c618d432686550c8642441ac833509c614ac31585990b2e07941d48b76862314d431a864d122a19442f287fd2636107c50489f3140627f42b9863d09020f5427385cd0ef61d243b7878309a20c442d64917900616fc6f249159f7e0d6432a48f98e5214d44f88ba7062a272c49885350ca217945d3841f11f224542b885cd0ef61d9448481ed04f524565d3892c91f34c6c20f8915120e245c2b885cd0ef61d9436988f8939727c439487fd26360c5420f89cb01c627dc57589df15e6293c0f6856f0c7a0b0c17286ef0dd21d9c32e927f090216ec56a8aa50c822bf24fbc0e30a6a19442f287fd263627dc32a91a506b214ac23f8d1115d229342b9863d05862e265c485cc9a2315c42e6877b0e7a4f5a519c2c30c7a19724fbc0e315de15c42e6877b0dda278c6888a5293971ff498d930f146e27dc4e58a33040e25ac11081e90b7a082c799530fa636107c32885e5140e271450485710b9a1dec3b286d312c14926924859893e327c45664b6985860b7a4f8c729062a27c449b83770a6a2154214815b270a098c3e7cb690f9d411629a83c5208a165c2ce837702b62de6316907093e30c54394853513e205a48228a1101c605a455584ef261e49ec0a380f903862de4464530fa4962c125bcc1bb27a22de2925c501212141161e2845b220a)) (q (ReplayFast.packedGroup 6 0x2bc448a8a4d117e2b44080863f09da0ddc1658ac309022ab456e8a5b0a86051c04b4971a5de2112207c63306ee47b4207444ba45e112a46bc63f090a4232334c6690ec1103e2078aad11ae511c1bb897115ce28444649435282628724b8c40f155a235c319891512e2293c4618a0b28262b824b8c633122a103c55688d7288e25c472b84ef13962d1c52293e9116a504c52149cb949622f45028339272925c646b9447155a103c319891512e20ddca228643066a272c9fe836327bd272e9e789fe92e32ac45258acf13b222f450283b309ca25c2207caad11ae511c319881506ee0b2ca1a891513962adc320840e956f15c432084ef156e120c3948fff12f6170454c4ab7a82a2ac24e5c63314b6051c4e58ab715aa2b8427293ee93974f544e584830e524fc445b49cb95622b3ca0183b30902272c7d34fffa81227dc54c4aad8c66252e1bb937a91af511c3198acd158e2ab44ea8915148e235c50081ed05863ffc560894b08421bbc3748767212a211481383af157e190454d4fff91ae2886a238a2091af18cc5668915288e2ab4563881506ee0b2c46b8ac125aa1084855864115360f4c8aa83af1ffd42aea02814714b5235ea238acd158e15c4564850b2156235aa23c3772871506e210941a9fe70ddc00e8ff2a88b344432a54438a7603bc94953df8c660ddc52d82cb27bd4f5e1bb86330922056c96182d110964f5a4adc1eb12b5510629d848909f21304075943fa246137a38ec71d0ed150f627c9256a8774a34089801d05b2287a846d08d204d50e629e91a4a86f0cfc32153fda7fa1ca2a0ad415153d50d655e8ae715fe232456684f10e5150ce1d48592a86315c42e752c3a586287aa17d30f0a5d21f60f4887c849b082c12644ef89de50b627888b4a857173c2b8857315d15016a028ac0a8531bac34f54278ca6509623a8654a8471534214852ca843007407a541f820218fc88dc4850a86025e88d8097099d50762399331087d506e9129419a6421732a0bc02109354c5625493bb2629504e161833925ad50462dd927ea81b1084225540783da2da2931cab315424fa45754a45953222dc4e98a4509de0ec44b8c0e10672501a466cac328222b7238dcab308f22a82207c971119a2a944618ab7130e503423c804b24c61c6c20748d791ae2ab4a088ab091af504c1bb82cb075e11e4a0a815b0a6e212c50f9293004203bc1e588d70a024002a0ac479075e22f4a01898109ea164c02585c10ed21c74207541395362a7ca08c53301de503e0ad9292a81b2a942e08986919b13bc27888cca2ab2a6c2e0897c8e5310841d9828d22aa1cfc0a3877d0e520dbaa05d13b0799502627789f294430ddc0ad85371442287c16c80f50d11501e0f68b769caf0d0472b5405948e22e455f8749890a1d229f7caeb15aa0ecc9f7911aa80727640f4898094b7287c1b7801d14b542ae1bb82cb102a056c8b18a1f06de006401090ab07a2153432780990c2e02e420b53f1948a2abc3a4c5430e92446a84bc61916e341ac20b4a5b8042126c96249f7876627da510c01d27e1208e1a482fe902b2dc44118acd102a29844118a21212e296aa00c0e116ed425e5088aff15ce2af421093e91556190456d909727ff038446453df922a4f461a08642a79f22dc52282c325ad4e565258a05117a4f441618ff781c216a25a3c9fd27d227fa591c63b105b120497d4823902a296c3218635122a0d0240acb71102a2b3440a8b4714c22bfc573883b157a4fa45918aaa902b29845b88815159620649ef4815902a2d1c530883715fa2b9455d93e916462aa240ac37716e229841658b47279e051c9ef882d10463fdc40a4b0f91ae2c3c27688caa15714dc296939526a642aa510c37702b614dc5b88a2126460b649f853fd89e2139445d53f389ea2c429efc37705964f3c0ab8b2327e53fde9ef87530efa108484884e322aa0ea42cb856d1fee173418793fb8bca15043285129892640ea591c3771fee2c8c2cb91290b314fe6238843aa253055c89453f7892618c29fad0950a21235e27584f511ad4fce31a91a5030e496418186310af240ea9f8c0f503414fbe3a8873d051925ae16181e712d54d0e2a083810ca941fe242854320fd28860ad837714b614dc5b8934314424da29f6d3090b2d4fae18f8368a7cf1844307809527a70aec30c5323871e0daa51ec0e11479288624c9322922b0ddc168838914421fac3fe8653122a21449e953db83a216d252dcb4714b54f5e1c79088968f14dc5a3539d88e210e252dca5b141d2eae2a0939c94b72b945308a5b160a4f5c5d552e181c24b825d5cb7106ee2b2c55d8afd106e294c2418b2308420b0c0a3902f0ea61cac9ed83a9175645529edd31127b618f457b4b23a79e2c8c16b82d926114f962fe8610a7af0ddc31a93d6a7b72c8c2cb81470ada4234817537d8aea166a52dca0f27b629849f58ae516e22aec52d938509064df421093e515514df61618b1f13da0eb425187430de64df416f833911e54df60f389bc94b7120c5358a5b26fa4f9a9f5cb7115954fa6241842109de4f961d6847927c94f9e1d6847908424f96251844b0e561cfa9f1c0e111a14f862418510834306740d080b300f94f7e241902ea7bb00841e553db86ee18d49eccb0527af28843f58b0107120b443fe86530bfa21442a893d389b218c29e8ca9f075a) (q (ReplayFast.packedGroup 6 0x51ce28484daa8cb5194919547184a20d42a37d0b5079551b69fa82baa8d7074c133546983aa07faa33c2cb05fd51962bb926d28b5518e00e81fea8c30e740114d818c5a166261ec43d0af20e742cd4c25987a36a4612811f1b0131760608104987b317461e812b1c31317608b811918b9517e1e585790b31501605a9404a8bb0e8c21b544d82220cc2894c63528ae18d46139128a2870deca2651318186473c89891428fc313343f0545b8aee51662f181d32855515e1648630a45f10ac22a48cd8a6e12640ac88cd166f4e7429748cd8a6e48bc295843902b241623c1c8cd0f062cda309c6130875515607581572525514e4ca8479133d513681d9409289951467dd8630a89f44ac30c544d81d20bfaa25c2a90d054c66a1582669917322c63493191e4951260f39108a8870cc4a20c0d30c6150ee80b8e5d203d50d61f78409192d50ce2699056a85709842f154238b3218b42bc857b060650560748022a25b15dc2f1912d0b31504e1a482fca8130b341678022a7e70dec1e093f29f770b4c7dd5405a7ea1852a01c31d0c614ff626a8630a7eb025430753df892248ba645d3df19153eee16a80229f13183c30b4f739f7632841178f889927324c7b982491905324e118823719254e9601e93a4a7e703bc9f453f1860a0c0c1648348a70b4e149f99316a7df056429753e9a61a0c0c1668022a7bf08ec1128c78a7b303bc18253d7993a3ecc1178f84a79f125416a8630a76314ec814802301d613029cac07725e94dd6317832c961f2dd458753218a862392645cf6b2632322a980ca0f255b262c19e88c68677294c4c5833b118d4a7e956824b048e08d463b52638196033431850aba1563dac11b8c8aa45f14dc2945155838e066288dc0d109bd1b5e0e786d6a163126429550ab8462092463c50a186fa15dc12e85df2142056c29b937506da193c8e650a194c215dc12e85df0bc611cc9d88436a11b01c414a5045a08a2b2a844cb4111ea13a45a7504595b213a4463502f953a290c08088b49e97056c2974a6b94d62d3408088f29d1315c42e64bab8b762db251ec3892165133e2418481159d025e240863f0202025c26781470e8e067439d930092e302542ac48cd89061214599481581ce2042311c53b0981144e990902e849f093c311440f92e20b7a127c24f081e2bf21ccd3f90ff50c462e693210a25093e1278311147a0b4431482c10c5e103c5d590451f4e14ec16f86ef0ece21141d484bf09ee2aa499d83af15750c461278571147a0b4431482c1081e2eac56c89e314a64cec31f8abb062223345724311947a18bc29d82c10ae207b4188877b05a20b2c16c82d7081e20541a6815b0a5e107c08985cd208a14ec2b8816905be1bbc37487670cba4b9c4228399075212fc2838345040a0f8c7448e27253e1aac389928f1e952eae51e82cb17553ffe3188d0d8afe34327f9c3c308a9396e0ad836a956f0ef42624a458042080251ec24f156e142c31b840f06ee4f641278e5b09122adc29d8637081e28f41bb8a0f208a2bf458285712676278c9618abb03da051c2108ff30ea21dec5224ff38eca1bb417382df01b6187ca1984c49cb72adc285840f1cb62c145108b009cb7103c51e8ab71cb62bf27d3c1ed13c5396e5d5824f0c6e103c2b8933b15b2294c55d82c311992eae2078a0e968f41145074ab7849e103c572815b06ee18dc24592c2947b28f41274ab1a12a144a52dc4f724ad28f62078afd081e0ddc077830320e2056c0a381e505fe18e42b88b0516022b9499d8abb0842262c51e858f0ec242543bb8a459756144a51ec5bd15ee42cc2fc90e50b6d139e2738760849f103c1278b04943b0ecc18a8fa68e53124c94b424f849e188e40a840f15dd093e3948623147a2914241840f109620541bb8afd1602194c32a90b30bca150484481470a2228743a986290efa0da4127942a948b103c4258ae48e53103c4f1840f0c4628f43948389141e2bf45298b0103da0b0c52d92e7148a1daa52dcf27149f2bdc526c5bd131528762b88ae52676194c55d85e528351f3e2a786508e530b2c31c884b081e0ddc57e8ae52676120c55d872908420ecc2ae85670896143a32cc5e50b9d188e50e840f147a2bf45808a0f0ae22b644f18659090207b43e78a2114a60b0c31f8623148b1bcc82282de8f9f12041bb815b0f9e215455d8a5307660b0c31f92fa947b103c5654a2187121ff432985fd0aa11f3e99d862902b614dca1183771fe61f3c50f4a1d943a0b2c31c840f06ee2b2c99d8ae515b22bf455d86590e51025e31f8096943b0b2c1bb840f02b641c442a89d98692416a457c4f1115d24569fa86e8812f040404b48d7890215c497d48cd8842235a38dc2c3067228f224ed3bb1f4d103e3198815081e2bc448a8377287212749eb94411199127640a840f0c662bc448a8a4d093a281c161837715da50e45598aeb15a21c6c56e842111ae15b42b98ae9139717e42d8471b881e20545788ad1139642b4550837728721c6c3198915149a056c245922b258642c445f943b0c5a45842d881011cb62ba24e5c815081e1274503863315e224545268ac313962b74a0988be9397288424ec377081e2054a1c849d27ae4284466c64115ba498c561449d881e205445f863315e224545268ad109da18fc08089cb093a510c46681472235272e40a840f0c66) (ReplayFast.packedGroup 6 0x18e451780e111c5215e51a84e310ae18cc31c896d01c2223251ac4e310ae18cc31c8a350b7a17049f18a3b276a28fc07088f4a76b18942d8862709b611d426f93b523a128ee319863911e2038451d53e38c6618e49f18a16946b138c42b86350c6618e451a80e111d5215e31a86330c6e54fc59c86250c6618dc31385bd0b822cf442b8b112a7a2d02a9fc6330c6e269aa9ec5b109b611d404c93b58c3202e420d503186221084818861d27690c462108310aa77097412f8200aa7317d430855378b2e166417581fb0c6244ec24c8022880b23e420255358bfe177aa99c071053154c631b837d23d954be0f58337058649a2a96c3a30a4210faa95d263004554a62f29302aa4f16dc18f8252aa4b0b3417e552383fa397aa49d4930045548623a916eaa3f11d423892088b6717fc2d94a79892251724eec9dd15e6094453c41938c6a064a648cf75192231ca7bacf75045e08a47a34f759e6608ec7ba551da7e20d2aa8dc1ad036239c2a8cc1ad034a06c470d5517807200ec01f8c38aa2b074490e55138c6e14cc3264b99a0d62e62a88c64b052919a62418571076616342108668a5c71214971550f84ba0db41b4862d01aa2fbc2f1460b88ea182a6a0c57d1a811b9637282b2aa1b14ec262521989124862a85c5f3241106763248647033933f60b8816b19f954265a588f109d22cf2a83c13b118d54160e8832b04354e1e2379386a84b132c62e4fb3813a014279ec607284a1822116d5051e7a08b47d982251f093cf679e823d04563daa79ecf3d04623c92a82d505048e090411a8f22aa0b08b411382391ee9540e94f8c8a845b3d1c799822d1ea539f629c84c69a370ebc2c64d059a0a05bc0b58d1a9a0b34140b88e7ca9ff53fc66c4d899b1233326c9ccdf1b2605b46d455019b1a05b46d054ff9b4605b46c74d899b1205b46cc54f9a9f22702a7ec9b712da07b44af54fb83ce07a451a54f996ce16f45b654f7845e34e278fc0291e3d53d61248052a9e700a402754f1a15e0872082c0c5020953be82b921ca9db37c41f88de4a9d711c499f54e9823e3612a73cdf7099a3792a72c50b02c1538e96282609bff06a46ff4f1f84760132618c025009d306ea6e815e825b04b478f47e38fc630c460d4f1f83721f7c78f8c1ca9c3018c0308cfe840b165410254df91aa2ca40808a5ca9bb007c1e654db822e048466943099c4e0c247104ff18b2e080a2afc55f1fe153660ec821aa9af033c08854d5a4460f6ca69c00d00264182a68c8bb037624a2a67c8c9037624daa66d4bd0a5e14ac2cd94cb873a4e72a64c42f243d531e2998fbe8faf029c3eb8050a98b117c23e54c3843207faa60c373060552fe2bf85b4a97b18ac295852f074a4e72a5cc537234925a64b484aaa91b11c421b53df93ce13c444e53798a72116a9b1c64b09814d6e21a8528a423125426f51b9a2da4c2c03b837d0532074c01151a3a0aa136a8a7c54b27bd39fe2d385a31fb5216e14e91b8909f00e48a7484da15e087a421c1ff28ce0982408c027018605ac052814f291a013a403c46707360f623fac26504c207842ee47ef836a468a3f6d08124221e523f3c5d90c151f8e095811f1af51f362bb85de8f7b17d42ef46f78a6639fa18bd363062e216c18b87f501ce210c3de830f212252e427e884d01c24dac2b293790fc50c5e18b90910fcd0c5e403883b0fce1fbc3da8101061e150432a83810a8618fc07382c3062e1bdc375873b26b2204418394b909fa213c976830f0a82195404987cd22921fb40e391409e134434619d2d324f91f9e3f387c49033029c02847e7900e04041838045008601041a387e7186638c411b8e4e900f20ec78487b5297a1fbc40a87ff26b6201c41b84fd26e22062a5ec4ed012615940e380431c32133478354bb8afa48d2a5cc01709fa03d26d5cdab0232386aa07c537281d52de0ad94b586ee0daaa59c5d9087152c691f824ea95f0f1c2cb4e3b8922152c2704e0b8232045c630465d858a19726bcc045008601046178e3b1c16090c0958e2105f235e2a56c4cd0f2152ae0808e3aa95318dc31884b1060548c61ba92308ec709743b154a7a46a097450a54a5a58a4d42330c1cb0cc23a8a99cc46126710ade15082b698bb045c62e4f4b8a6e3d2a7f9c5391fe54ede2ec93b688ef0dd423b402f814200ba0cac0b3032942c629b90b0a8cf0dcca3352778a6649daa51c0c702214abe01092ae841b00f410643d780c20f5a964c2d7259143b601d90ec8f4306a43d0519d8076467262ec1a718b948161fe802b009d1e4608f933907e241743c8801100064812a50d07501e5527e1bc864ca10b42a4842910ca93b17f404c549b885214a23a6c48301be12943a690a8a933043464f5497821a137aa4ac10d0661524e7dd8c26a92301cc22c407d816201f2a47c5790782165a007c0a1001d517ea2f859c986304ac08b8c30a91b1aa433654558a765154011548b8a7a4d5aa44c1a3290f067c06480f4a90b0b540b354838af61662a40c02302ae48e2a3fc493074d51f67b18cc104523e6276bc269052d09d61288274983b1f7c62a8ed7183951ee1289449263f4c7c2e74f9f887645943094f39878212342624d418be6177a695cd2b1f3e353c1388f429a5734ac13682731a8134ae695826f1e7151e67dd9476a16305648585477892218c2a3ac51f0871))))) (q (q (q (ReplayFast.packedGroup 6 0x2f0a5c5c6330c722fb2408c1a50c6e18e44088a268c4b2f7401583a9134a191c32486370c72116c5d78b9d171e0ff413e8be116fe013c33a87370ac62e7c312847517462e6c21b850b0a4a2e2c0cf81a5102203dc5c34ba388865312312c6251746177c232939d08fa110c5cd4baf934a09ac02e8bae97db04dc9e14baf805618dc31c8be1009e1e5c336816902e219e407b91f3175d2f8631b8639025603d45c24bdd8c6618e45dbc34b26022ef25d4c6350c6e45e2513c0f5174926963198639069618e43199301144e26940548be4934b005c8b6845d134a031c5d980c9176e06b40308a270c7218d48328bc7017e007432386290c9218dc15c81c7177a047c5d480f9033e0a048318bdd239a0e2c2fe830717da0a9c8764ba9976618a41978be104362f6c11481cb2239269600b82b901322fcc51386390c664c041a5863520ca2f1c5f280a9003e18dc5d483cf17c626945f54bf3944e18e4319930106962e1415c811902562ecc5de916b23a12ea6513802908ba011c00f86350c6e0f8c02786750e6e11f42209316970b18cc31c834b26022ea224fc49f0269289e15c8b84893f18cc31b8639093e1394513449f8c6a18cc31b84e5093d2e168248b80970718cc31c804f00a204c412193c2841300e431986390e2619bc00a83db009e0144104859f026208741a58bda8f8b444c23e405d85720f8c3e28bf917ea0fdc02e8b82970318cc31c834b26022dea5bfc02125a11f161f187c507f60ff481f8b848f8b0f8c5bf93290f8a0fbc2048b8096ff0f8c15c8d3107c62fcc204805916fd34c632386350c6e0f4c22c839d079d3276878919d00220f62634cc691ea63e141148c9c98d334c411b822b18d134c6792824318f109061208f330496318a120c23f04823212602d0ab1a6230141188c009a6308dc1248d30a1573544a7b8c0ea1374a7c85593d6923b146c0b148aba5724dfc630487990f222ac48e500d98ce21fa6b1cd631d6b32446dccebf046e31326b1ce1d27263b62648c2430456313a63bc483248a143a633c1bb11f530ae17a834098334ddc60c8c29045e36fa60ec0d502bd30666dc823118311f7e64887df1e46319a604c96113ea260a3efcc91047a090c1158c768e47052484d40e781ce1c8a096c7df183a04b460a811b18551c8ea9c8aaa82a311043f640e781ce414c30c86110382190c07385f702a254e431982b9016a4cf4604415182a21c8c621888f20060fac65f488f87e20f9465541c1a07e1e120a8c15101ce18442fb86190e461e1465a81c122de3c2c2f9953922da4cf46b1954f1fb63e4409b8233111d358e99e8099016a18cc604cc09246615dc6b183cb1d6a07fc8969433085e25c275ad537220d358e89d82eb216930261e983cf073a1f2c2aa4723a07e18620a8c619207e0542143c3fb2019054630885f72a721e141438caf07f6328c2aa95390c3218442fb8caf01ce45bc62c81510c661c8c292916d20a6155c05a84f908b2190c1e985772a6e44b2391c723085e4c9499e926d07a51c8e29792cf168614020a8c5c9096e50ac656845f0aaa142c29b85350a360f4c62392330d22069449f92b3079630241a6839302da109c3918150850f039c30885f70c3245bc2f995390c6607042048f05050e193425b954f1f1e08dc2aa942b014a142c29b85350a3641d41e98eb524661a440d2893f2566358c1a6802502da0544355866f009a04ac0798de0a857113c28c94ea850f18442fb81c12a720a1c99ec4f90aad0a1e325861928ca0f4c1e783a1073a116401085e3050e0f4c31983cf07420e7422c942b016a4cf2a32c6192a7218cc91982892aa2186491982890c2207fc1b9945b28ca10bc8835551a46607ec9ee9433225a10bc2a9554fa16e48cc319864303b646fa424ccbd07ee403a073d5390c860cd40738848939718ac4e5554d80d2038c0bc4d938f4e364aaa5c3c7243155263048650a8331084a0c850eaa8f0a948764db9846e09246dc4db184e209bc6d855458c5a16c23bac0250b8e3ecc3ba8674a5d30fdc0e04d87a5d2361aaa1cd131ce605bc6cb4f23846e09241218f22a893512487fd0ff04e9550625d859caa7f05bc68a54ff900653fa91cc575247154f62ba85b52176397a9dac389122d319e6338c628f3312ec1e7478f8f321e3c960531787a2105a91cc21b0b69487e248853097332e6430c42db8042007c16d4e538a720f247299252a373007c24b815f243d450603a8375052e09640114bf786ea2fdc12c92f897ef008c0ae9238967315dc00f825d05b248d4348906308e6057421b447784ba0dd423b88f7852e02d403d48af8af607e492948a986ce18c242bc54b0ca11f165c28bf907e22fda250c5250aa1084e0e582290425127e59c81eb134d06768d783ce826b0674099812f026a18cc31c834b177a412c5bd419d90ae18cc31c88e3260218cc47a863301b6138c31b88dd0942127c31c88a901c621dc98b863511d622340f587c5276a23c42b785910ec21dac3799109116606741a5916b0c6a18dc31c8be3178e081c8328203004246e41e8419da12a18cc31a88eb0ade06748a0814711ce1444519854111ee1ff445750cda19a16329f1c45107a12c460549204947f074ca304a3b8c6618dc31c8b11142e038c49d4a358a9e4782517d5210c21215e42b8a2f0c6618dc5994a2f8c66) (ReplayFast.packedGroup 6 0x3d4c67285a1251e11f42e19157072a113439387770bd217bc15392269ea711d42b08ce09e67011419486312276034c814849a872f117c1cb84249a830e6c1ed46998012002c34c4d31834e06a4654ccc5065633525dec06319b200fc671809b012a32a45fd80b717ae33746648cd108c20a6c136823d217e06ac6708bbd0ad2337a654ccd919c6026c01483f704860144335867319521b9c6688ce9853609b41594ca999ba2fcc05d8cc919ba026c04a80290b3e018c5c38cd9242a132465482a5054e335467285af19d2331426691d919c133a6195811319770344a204ca980721e7c3af8cc5034a06a46638cd506564a325fccbf319b92fd666e8bf319b202ec66480b917f6047c0d380630072337404d809507e21e4426694f309923384335866f0ebe2f3c1538cd523b233925f9c46119b12fc608f8beda24633125f4c29b04da452488c4be7970e0354318801d0b5e08725f2c70f0d262f94183832b063e3314669812502112f961118cd90b3e0f7c5f1c3f719c52f8666f8cd3208204f44464bdd99a643946654bd98b9209a25ebc041017202625eac307063e0cac66294db21c12f461fb824b07b645c40294bcf80c60a9487e4bcd8496338a5e5d13b00452f260228b871e3e013466581d100562f1e011913b19ad2f1609e8bb69787334c1918cc497830c7c6694bbf815e0f943998ba2977b069c0d28cc5198e2eee26b94d6976f44dc66f4bb587b62ece2d28ce2975f02dc9538bfb00ae08ec0148bad815201425d4c2b520d6334202bc3f107da0f945fd8cdf00ae335a5d0c25d006e2e7e238952c973b018c9d04b9b999e4a246634b978462338a5c9c3e300b52e4605782ab045e0fc49c34b8f860e0e3a371d4d9199d0ade9638cce856b0a840578461007e0fbc37182b70492091c118823d17f6334c6668ccb209643946648cd503520ad49478393001a0e6c346868319b61c242b1844123f633842e4939c856b1b8c15b823d199609245fd824719a6412c6648231199a439466a81a9015e0a8415a826b08c200fc38b87130eb643f48fd80630b921f4c66746e38b420a8423086e30e3e17ba5c6c11509ae337c1f98ce29717118466e4153971a3324891801f017e033c5c58115198e334426481b1035e338466a84d7038e336466f9161012a02dc953838f07da33941c58bfb0a960d340e18169252614f421b8cdb100e1c4438b87130d521d6c39981530bda108434b4b8d834a480c6634b8ba406331c0d28b8591b233225c1c35717030df41304b7f86fa01c40d14b2fa93a185251dca3b19520fc48004a3b87ca0fac65d455b9c2e156c70d4a2797a22f2c2248b8e938f271c138826d19dd271e674826f1c492696565893501c6283a483c87911bd218643089a51216038448349a581ba037c4e34861912a2184071889090234aac6ed46818d0237a42238cdc8d0311242218cda8cb718d431c81d10405006600c906b1701127e5978b6288f7069c2658108841318e4319834a803318cc31c834b003105f6031954680330ae40e38019134a18dc31c805d177a03d45c2849f17ce2f940be86930412158c5f442098c6618dc2819137099231745d9417d814a00a4335817d17ce04e420394f282fb19ac05286330c6e140c28483e3009e158c08f8be909ae2eca02ec6330c724c0200cc05d0032082423d8019003609f45bf89a5057209ac340865b089218cc31c817c8cb702a431986370c72196a340c0a90c6a18cc31b863907a2110432dd2cd0f0e1a041a5930101ea2e1439b811908fa2ecc22e91d08c4b0274966447b8c6618e41a5930117c90826319863906964c045c9417d86964c045f1401b8c6618e41a59301178d0066312847b0516006402389a50c6e18e415c8bcd07e218445eb801b082e05f451d8a2682fb0a2c5e682b9134a006423d86250c222f5c00d8bcb072a00ac1f8846105022f1401c862902d205f40c68bb520c62e940618b8321b219b45e4865b071a2f0c2fe916680370fc4230828b05022f1403186350c6e20445e7839b17162ea41e8807b003605a40be818d2a422ed45d28bd50186009c28681b104121aac0a74b8b8c6e18e4220807708fa03dc3998ba50cde009c5c148118c6a18dc408462585162f4223dc28b01522f4200cc019014a02745dd91111719006602e847b134a18d431b826b00322f445f88bc1222209f45f08b9d16fe422c966401988f6269431b863904d618945c58019177e2e5c5f0879702d205c407b8bac803318cc31c8bb70c6a18e410181d1003218dc13e8b7f07a211044d2826b17c22e4407b92cd170e009c02786750e6e2e6a5c8c6350c6e2dfc1e8844104d605a43cb8b9117361ccc3378053046e2e825cdc47d08ba45b25c5c6370c722eec5c78b8b0f2e05a40b88a2781ee2e92312c47b0c6a18dc1458bcb0c4a20461ce93e28c4b11ec1458bcb17762e2c4d286370c722f3c312804f004e289a312c45f0cd619d4387873708fa11045d48bcd22ae2f5c2cf85a5043a2f0a23dc3a900562f74312828b17a20ff45c5804f0cde19d4399847b17462f3a23dc28b1716013c33586a717a20a045e289a50c6e18e438c87370ac62f5423888111736110423d847d01ee2fbc2328ba5176a2f648c5906d069e2f225cdcb9b17ad2046285852510222ed25cdc437087600841c98bcd1a82087423083db0b4a)) (q (ReplayFast.packedGroup 6 0x475483182ba838b336466e8ba1199a18040a98ccf038a3d4c67241c5839e11740678cc7002a07142d386d1173a1c640d8870519c20e6c2388cda82a711741c28cd5174233340678cc7002a0d5c0d881a519c2332423a904b19ca336466e8bfb0b4e015c85e823319a60c840a9435788ba0e1466a8ba1199a00f40678cc700c200545c380910d1643f434686ad0eb61c4c39282a719ca2f6466c8cdd0b4e1c141ca8cd706ae17248fd8ce286af02fc00f801d04d20d341ab81550a1610f4227864c8e0b117404a83db0f121c125ecc0cf198e018400a845d1742333401e80910d5a1a3439282a719ca43f4389809519b6336466e85a70736455c1ed8705a2e62fea153c45d017e007423a847319b2338466d850d25820e6c15346d7846208dc6688bd717f50e165ec8601019e331c00a81af1742333406880d317f2419c3828381003a1b5c5de8385199d1b5e01e8b870b9218c42eb86d6a23b10fc21c85350a551b5e36b8ccea0cf18040678cc7035e2e84666803d00c200545fc809097c717543184bd98c0233940678cc7035e2e84666803d00c2005488e90fd0e262f642648cd925320f8c02d8be317f52f6688e8cd9022a2e8466685a7007a033c6638061002a06bc34590cb0702034c068801d170e0c1c83382170f4618c466781cb172e4d446658cd10aee54ec9594bbd84d24d341314ba1819e331c03080d301a200545c39183060e0cac3188cd5035e336401f85e7233215f4672916921c611bc66786010d161c1c8c64601a51a3372153c42701070d345ec4015803a005410d82a719ca33640418015011e02fc5c3830705aa2e842cf85af0bfe18048cc8ce3184e034c24c8cc50ab233843f7869d0e3244641f78cdc974300542f3c01d04390a9e0418015003a1794153920904390a9e04182a7199e176c2f28015003a16c410e4083802a007410d8cd9003e005c00a808319ca0a9c66790e321ee0ab466a83650656036424c8357054233443e9827d0606179c66d843f1742457a2f3c01f002e00540418ce5054e333c87190f7055a33541b2832b01b2125424c8cc507120c1c66380bf0bce154c6704b45a572042a2f3c50d099a484c2f38b448107005405f801d010611d42398cdd19b2338466d8bbd043e0c1c5c99295198a13343f792b9a0be201a94ac01d002a2ef410f8b87019e034c1958cd5294a4ae25c9c3f117262fea8b4c2d5019e0cac5da4bbd810633642398cdb073611d46708cdd002a023c05f801f002e2e1c2cf8ce307de0f6c38886a9177a0d3487b92c12332035c6634bbd810618142cf847319b611d46708cd9002a02fc00e8269199e0a9466a839122d20c1c045d2131989020e00a808f0106007c00b801d170e02640458269199e0a6c1528cd119aa2f5c05d8bfb199208742cf85af177a338c66c8ccb21ca42ec669830728a20cac5e881370496035c66280072242331a045c017002a007c00e8b8721ee022c922c21d233316bc318408b803e005c87b834d002a02fc00e80d30932035c24a8cc5087e331c66d808b0b3e33645da878f233233825dad34d0fa60dc2045c21f0c1e0e249a88916802b005c00e8ccd05560aa414e82a319ca33546688ccf19ba00548b780991992022c131916d252a1dca045cccd0546333c1548cd50116007c00b80150556339400e8b870bae2ed467091a123b12ed666682a3199e0aac67285d919b617241548cd501160d94663834d011e02fc28692c10d621c94355c42707363362045cccd053a334400a8bd717f60aa466a801722de332466e82a3199e0aac672808f010600745c3826907160e3416a864f25a233840698cc5295a336200acccd05523354922838d055633942398cdb19b20e6c23a8ce1002e0a8c667829d19a20aa466a808f0116021c05f801f069a43dc1b28357198e143496086ab0d621c4c39284270b923abc66581cb002a00a45fd8b93176949161558ce508e6336c66c839b08ea338466e82a3199e0a7466882a919aa022c04380bf003a180c131826904fa0d341b28ccb198e072c96086ab002a00a45fd856324894b462eb86308eb3118c2a08b870f260c848648cc7022a034424a84c919b218c41f892d119b6143440387150eb2151a968d0c9003e0c8408a8793071e194495ec4730baa4af2967c1111989172e2e58ccea5730a946674011836619bc01d928d179e333c335870f001200443af82a9053e3334668906b17f64ae496342b7836600ec946811f259a4b3c335866f0e1e1a4c081801119b211843c48bcf0b3e0ada967d28d251e013a966c1b3000e000c014810319961a7485b87192573167c3c48cd8903308bc40c52ab88e22f5c20b529f808202e415f949d071d4a4e0528139009d46768ce83d8a51f1024671528d815202b48e65245a096332290ac23719c547161f291c4a3230f8c2088ce32322335a8f9c5a519b1474605580a7239b33248258bfa9e3f029c78f518b899633628bcc69d0e320f7a8b8cccb0486338a88ec46f19b1446626683dea227168466c5111801a333c1f0859f258d1e7e3cf90e1a9b2018c66750d9860e086a855c0a9109d422e14d8bf519a12f46195831f198a334c0928bd08fcb0fdc11b85a50fc91dce2b18ce08e4f0de485245e9975a090c1258ccb19a6170e19190ba889b11840148409175a19d439b86730ee619ac38f870f0152) (q (ReplayFast.packedGroup 6 0x35c5f3439199ba18040488cc701ae03540418cc5002a02fc00e8b8707222fec8258cc9034e1284672919904ae087c18390ec894333645d48ce28723020c66284c9037e33843008091198e005405f801d07221a1c0d98cd5042a336c00e821d19b20e6c300801d0b3e338c5e8821a884f11d48ec4391837e33840488cc700ca336c10ac471094106fe00e81bf199a43640df8ccd042a020c66281b519b213340488cc701ae035400a80bf170e1804881806300ca333c66d836521c6176c31843878b3e087210accd519b202fc0418cc5042a1fbc34e871921e606fc66681b5099a00ec00a860122062f3c8884215837e085466641bf810633140df8313070e33520dfccd9037e33942d38083198a06d42668015017e180434c9102870f06fc2a083070ca20e3a0dfc38719a2020c66281b519b213340488cc7002a02fc300825722060e4418383131992335405d838b02ae06fa12bc091198e007c00e806300ca333c12b8cda87230e1c6688601010633140da8cd9099a005405f90f12206047c183831317f64a7c66a4387810633140da8cd9099a00ec00a80bf23a20e1c5fd904b1992109c672839121e21a3409187190a8f337c8c8805a872300740318065199e336c1c885d904d1109e8e88083198a06d466c84cd002a169c5cb8154872302446638cd90106331405f834d06ca335418987ef0e060e0a1c3d1d1010633140da8cd9099a005411782a79766055212bc4730bb209a40ae843e82ab488ca6983e0812333640418cc50076005403081ad012233342a38cd104ae47442cf815519c21334236868d0e3244641f083e300264184117805b17f5055666c8b8b070e33941538cd50c9e151c668801723a2109c04c8083198a06b403081470076005405f801f0d0a1aa4345830707220d3487b815501b2142c24a89708d1701840488ccd010633140d6854719a2474412b859f002a2e5c3d142a78a8e33440488ccd0106331418982a68a8f0e1c6728091199a020c66281ad00c2336400a80bf002e1804213809917ae02ec5fd8cc919ba047c23087e121da338418386c8884f0e1c6728083198a06b40308cd90076005422e847308ea1a3466d8ce119ba1c642134257870e33940418cc5035a018466c803b002a33448e8868b0d1a1c6412b847308ea336c6708cdd084f0e6c2668b9307b1095e66891d1010633140d6801500c200ec345868d0eba1a1487d8091199a109c1898cd5060e0e1c672916119c21e246678091199a073c66c8083198a13340d68015003e151c285850d19b610fc2e4914904ad1e2666c8083198a0e1c6728cd1084e0c1c0488ccd062633548b08ce1099a47440d6801500c200ec345868d0eba007c2a3850b0a1a336c2ec843e8d17020c6628091199a109c1898cd5060e0e1c6728cd908da4584670442799b22e2c66882a719aa47441c38ce5010633140d6806119b2005405f9103099a338430c91b6854f47441c38ce5012233340418cc5035a018466c803b002a00745fc86850f361e245c686a90e4213242668ccf069a338415382690b92176466d839b1962109a1c3c601010633140488ccd19b211bc0d6801500c200ec345875b22b502462f3814719b2020c00b801d070e18040488cd104360c1c16a831f01b2126424a8b9d08ba11bc236809919ca33845d0c64f12e12e766698083198a06b40308015017e43b432f94db2399024600e821b00c2020c66281ad002a0e1c300803b19b23374230809120ba2f545c24387870e338a5c6c083198a01840d680bf002a00ec34286a90f4205348638cc88f13020c6628061035a02fc00a803b0d0a1aa48e7834f02d21e840e18cc8870f335466c8b8b0106051c3c486010b3e33140d6806119b200ec00a868b0d1a1c1c38c821519ba0fbc1ed839b19b646341c38ccf069a17648714789aa8a16c431580d88d930c4c8b08cd48d570d9466745f1823e3322234c14b19ad0e161178819000a083a10ac01d21b1054e5fd814ba416338a041ccd90106336c0a58ce50f12005c0a9809901362e84666803d019e331c03080d3002a007c2d3846f042a33240d2868b171a1d6c88e85c90be1020e0a58ce50f12005c0a9809901362e84666803d019e331c0308015017e00742358cd90b4e085466481a501221a2c5c68b9d0d5a1d6c6708ccf2582020c2f842158136412c95381c580ae4e1c5fd414b8f12005c0a9809901360e1466a8ba1199a00f40678cc700c2034c0688015170e071410a85c917c6336c5fc86310bae0e3c6678307039e430c36486cb21f61c8487e825702961aaa10ac1c50f12005c0a9809901360e1466a8ba1199a034c0678015003e183c2cf8cd919c611a466d911d087211048b08cdd060e11841f7847d22fe0852234c789002e054c04c809b070a33545d08ccd019e331c00a80bf08ce11a46708b8d034a332482592a700ae42f45fd4b8d80c21e8ca6a8307171911a601e806103621e8c04883070d5a0e441a692c0838b1e2400b81530132026c1c28cd51742333401e80cf198e018406980d1002a02fc00f801d170e193c3188ce10362071466d84690a1a0244345868d0d5a432c39292c1069a1aac1348ccf2366430a355c5c90d551e260a98ba10e0b33341abc6d719c507162ea911c82a70e1466a8ba1199a033c06880950c02054c0e28b9719a241ac5fd823319a6) (ReplayFast.packedGroup 6 0x2fec2cf839517c244dc670439588da1c3c021809b09422fec01c83df07c20fc400692a7072a1d7a021c04319b111be01583fd175911760d38cc8856312845fd8015027a448c18e8cd281fb0c1c00a80fd17d903fe00a84c901fe4b3a021ccdd00860ac4666829d09422fec11791d107e211845d990bc889b00e43af90fd109e46a433586cb000a014c080820e856b146c0b042b199ba011404c8ce319b2010c15a8ce508ea33842b181c71991010e668804319c5092e1f88bac838b2fc4664408b83e61b14339404389422fec021859f038a0ac48f9804389422fec0458045199a08dc0218cc509422fec2e287ac811712845fd8015170e022c11b8243049633346658cd322ce42ec0e8845d063618045e58cd719b220fc10b8b848117022c23785b708de022c8b38cd92a8a33742508bfb07ee00545c3844d199607445e58cd70b7200ac38c8675175911be2508bfb08de0ac666682b1216e332c66c844d89422fec2268cdc88df022c67284a117f60aac3008cd908de0fdc85e408b89422fec66e8099251a1174239847519b2336c670915700ca1c5c38990cb0116071474f8029199642dc666929d21d6151c66a8ccf0c064acc5dc836506c23aba0e2c4a117f608dc12181c51999022e66e84a117f611cc66d8cd922ae1c6433a871721961c4c032847519c21174204928d0c0a151c666808b0bd2013c66285c591b217c2045c4a117f600545c38003005600a466b8ccb217607445e583070652022a2a3c4a117f64a743f28b8f19a9128666e84a10d0e3394020854701311286250859f19b21a1c6728ce3008200545c380b919a2337423083ef0d1633342e2823d048e332c66990bb03a20c6c011919917960e4c1d18cd707b6336c3898bbe8b8b33742e285e719891716250868719ca1a2c66685af19ba02e4668809b012a167c66c8ce3209633245c3856319c2171414d829f199e3354a6c864f20da0c94a3b85568b8b069c1f78461007e1714387875f001a0f6a2e2c3ef0ee21712345ccd919c633741f784610172334404d80950942167c8258cc90dae0a7434c44a199b2338c8258cc90d1633342d284a1012a026c05c86d719a2337414e846107de1a662f38bfd29a912863438ce5209633240208cdd09420262345d04b1992088496390b71a62333c665904900c6336401f8ce3013602e46688cdd053609b411e8461217d1a1e671911319ba336467182b519a240fc3458cdf19b2338c15a8cd107de4a348258cc90822335c2dc85630e26338439992ab0d0d1a2e825856919911a1e5d18cda8cc70bac318425784ae057a2e5c461034e048c1f684cb0b96003464e45cb82460fb42e545eb802a04422f3d04b199200542b18569176e33822e5c1a7099646722dcc46107ca463a2a3d04b1992128623a8772872b06ac6644391836a06dc65442b1821e459a12bc34d0705085e08f81371785043e00a80bb19ba33240878bf1026e0424669410f844242dc66580290176332466e8039013634c40848cd3047e013433792c717e6333c5e78bf5195104261838323063e331415b8cd48107085c271801519a2095c1248cd30106043c9544083802a020c0878cc4810719ac36a839119aa42dc66586730dce1a4c0d98083060e462c08440838136020c1118bf3199e4a9c1588cc8872342dc665831f043e088c0e48be9199d095e668824909c60cd45f04217837e071685b8cca837f00a404d929300a2332411d80bb19a105562bb859a8123044489184d52805020e01c82230a8a333c6658063054a00a487340178436336410e83950b3e338c66e928d08c22f4200acb87003e33640488cc701aa035c00a845d08de11b42338ce519c2336c2928be3087d005666e8017002a332200bccd90722333402b801702aa33940df8ce12a423344041904b17f62ecc42d408382aa33941c88ccd037e338400b80151992412ca908bfb045e334200ac15519ca095c30082170722333466c8083198a00ec00a80bf034e1e4487890fd17f6048c389854682ab180410b8cd9010633142508cd119ba055466487910b7105560aa81bf19c2005c2508cd119ba085c1c88ccd002a33642d3904b22de015c5fd847122ca4a641148cdb0e2e332c3ad827d0b9617aa0aaccdd19b20e4466685a70c02085c0418cc5002a05540d38cc920960712250ccd9072233342d38601042e020c6628015172e05540d38cc920962fec5c88cdc842f180466c8083198a13241c88ccd037e338400b8217034e06cc6648cd52096109c5fd8ce519ba2e44668916b22dd085e10b82570942339210bc083198a0e446668217060e179c66a8cd9037e338401d80150d1a1c245d991610bde339210bccd9072233340df821719c1179e66c8083198a0e4466681bf19c20c4c10bc21719ca095c23a8bb3002a0e4466683570f45085e1c88ccd19b2020c662803b002a169c25090fd0f461c4c3658b97042e334400983db19ba0fc42dcd06b17f5128666c8391199a169c2f281bf19c20244663801f00c601944158ccf19b611c4292843f0bb616e21c8c091198e035c1c88be719c90e461c88cdd19b2020c66280bf003a12845fd83f10bce167c1ef871520ba086c183932b020e33540928bc0872333740df8ce10122331c66c8083198a005400e84c9072203fc3438ce509422fec10a8cdb070e198a343c091198e)))) (q (q (ReplayFast.packedGroup 6 0x2616594c08007004c662800308ba000c02b86730dce19ac3878013198a06b4663802b000a3334004814b19a20054024832519b203f466580ff199e076495a928717060a6207fc043013633a207ec043254e024c00a8b8703a206fc66b83870b71012600180570cd61b540098cc5035a331c0158005199a00240a58cd12512333c12281cd17d1000e0158005199a00240098cc50086026c2508bfb0072439c001802921da332c18390ba8013004c6628043013612845fd806300c202140008009199e331c02683650cd61a4c8d98102800b12845fd80051996072c021809b0056012407f866b21be083c18380fd0daa07146688be9199e08440098cc504ae4a2410681ad198d03f60028ccb0396012407f866b21be083c0158043013612845fd803901fa0ac43af40ff800a332c2508bfb005201240098cc50086026c0268051023e332494792a6800b01240098cc50086024c2508bfb002a0a9c08f8cc9254e0acc335846f19ae001436886cb0e3203fc0318065199e28fc66d40ff89422fec0218013198a047c66492a7013600e487e80ff19b20fc48d3824a800b01240218013198a12845fd82a7023e332495382b30cd6001410780fd0202085c66c400589422fec0028152856700ac2508bfb00263314153811f19920124021809b007200545c390df05621d7c07e81ad2186331c66792b51772060432642b180c601840058ccf198e214c10742a7838a3344024802b0026331402184a117f6095c15381ad036a069c6638ce119924a9c02b866b21be33645c88ce522c2193c183838d21861aaa02bc043002633140d38cc9254e026c2508bfb00a6015c66c42a7838a33440248013198a010c04d84a117f600e43af90fd21ce4e9433586cb000a014c10883d519b1095e0098cc50086026c2508bfb00c601840428ccf198e214c86a41c5809200ac0098cc50086026c2508bfb017633240d390d5060e052c03180611735052e0098cc5008602ec66481a719ba026c2508bfb00721d7c335810fa51e014a024c043012a0d5a015c013198a010c04d84a117f633540d9804919a202ec664811f0056043c666402b802633142508bfb0086012466880bb199200ac85d8ccb0f3e04de2508bfb217645c2024c02b09422fec024823b045e071466581d119990126021809b09422fec01c8013198a33540d9813721fa1b2c3af866b029633341898c35070a33740248152829700ac2508bfb029600a4122d0bb1995052e0158013198a33540d984a117f600e4021809b026e1d7c335801521ce2fc466492a7217609146654137805633540098cc50086024c00a806300ca00040058ccf19b604dc66581d328c2335c0e2814b0cd6437c12b90bb1999095e189820e838b12845fd822f043633320a5c043013612845fd801508de013495381c4826f00ac0098cc519aa12845fd823b026e333418987d8826f4384015ccd50056333409b814b19ae00540318ccf03b2019466d804301265182122c4a117f608ec0a9c04301364a3c028414b826e00240008307002633140d98043013612845fd814b19a202ec66e8cc907fa047c4cb804e829704dc0308cc700ca336c0318ccf00120c1c0098cc50366010c2508bfb002a052c9538cc9023e040c88a869b02d21c1c12b414b855e0c1c0098cc50086026c04a84a117f62e1c1fe80bd02961a4c081812519a60c6c0a986730cea1b9c39b8ce3049211f4159844104d6070c9a99033281e176ca2e863082a712840a9414b89422fec335814a826f004c66281b30086026c2508bfb00721d7c3358cdd026e09142348cd0848b004c66281b309422fec021809b060e024c00a8b87026e334432f8cd3063606fc665802904764a3c42741bf83a22f2a09bc04309422fec0098cc5060e02ec15b8cc88057004c6628cd50366010c04d84a117f600ac087d215186900ae1838013198a33540d98043013612845fd811f19924a9c05d8cd1045e33641f8844d0002002c8688818802700ac0098ccc80573364015870f19ba17ac26484a117f60fc42308bb307bd004e015870f0086004c66e85eb099212845fd810f0b3e33645fc92a28057010c0098cdd017633242f5802b19be135c3b9402b808612845fd80130056333433580bb1992337404d8093002a2e1c2038139037e48146658cd72176020e0e88329179500ae33584a117f6485402180130176332466e85eb0992026c2508bfb0056337c26b8cd919c20fc423081ab00a6085c09b82a919a61d6466a402b880e04e4029401399b233440418ccd053a12845fd822f0bd61324015866b0e1e437c1228bb30422004c1ee4245805619ac6688083199a0a742f584c909422fec1fa8cdf1766135c1ca8ce08057005489184a117f633440418ccd045e17ac26480430136024c00a8b87060e091467084d909ae337c1fa81bf00a2014c665802b0562415c5e34245853a12845fd822f008611b410b81ab19924a9c02b824b070a001c8f586d0842f010c04d82a6810733442f584c90086026c2508bfb00720054891832b06460ca466a8cd3053e091466c80830cd62f245e2821719c233242368391254e015c8d480010495020e66c84a117f6334400a91230646334c122832b19aa0a7c2f584c90086026c01c870f19c60fdc1f0808319be44dc670846d0722481a1f0c01522460c8c2f584c90942) (ReplayFast.packedGroup 6 0x26462939228931f081c10181d32a2104160d6810492830ddc5c04931873a11441e642b58192061c15a491b8a4a4152203c5d920dd06de0db92ea8803100451d83f507da0f9c6534401a6ca101c20083f9195d101e7fc84071945216e0758d0c90a70e2c859471d918606ec498440d8e3a103236cc4f90db21912421c537296120fe2a58fbf0caa1e4c9894819843a42dca4147ef8a9a47823f6c53b24311f961be91a48fc309641b747d98912136a3d4c3b30f521fda3d6c3c926211ea6965873e8f4716fc1058f908f3f122c8d5479b81c612aa3c8c0e712311c262c792ef0e111e262a691da8ee718cc53c86308ebb15f42c082688eb70de40fe93f08eb30f142cb4745945e1862392c18f038519f633e89c719d91c5e26f80c7287d16ae2f285aa88d304042344715897641d407a4709858a0b92382c37702b6287a381d4f106611bf67678e31023e31e2371c4210a26173236cc48924ae12fc1e683a109be1b6495f46d7859244a2368c491249911f6230847c8d97010c31594c88d9313943fb46c5840e44d410146c1a312178a11acdb71d9234b47168f5f1ec211143f64227846a089a189cf251e920c4c71346b188c21e42356c4d702291aae31682d505a64fb2354c0dd01c2249a34cc3c50b391a2e65384451949197e6788e548c03180432f899a8d0f4f241e7467d80ce271c71182731c7919c600e80f28cc700740109249079d197e4c88601075a264a303c0e91a19181617c80f48c03263c4c845f181c62dda2f5c45b0a6a10fc22b45e987161952152c2a505523b2a2f3cebf1a2a09c476545c5855208a48554591819a4f122a3c25d167242843d443518b9e1bf41a844a186f207f49f4446f81920582234c0dd06720504a1492ec88bb0cfc852410f83fa192c08792670605113631c86630c85112e24c84972075090631c94090c6108d663482350481109e2dd85bf136908ce5908bab16cd089e63482410466089c63943e18042098213fc1eb04fe0b9a1eec42f23a50e562c2804287230d9433f4387803a08021c2c25d06ea0a5a1abc3a508790ade29c91a485670acc15b8db906ae158c9b943579e6208dc63842b79922090c1158c830ac631fa159c2b31d923d942b18f6085670acc15b82291db2158c7cd42b798c2158c66142b3a6c23e52158c5f50ca50aae1bc940906050a9e1d9858c84ff4bbc2c84257863608646138bca848b07ac934423f86f2497a10bc2930532192c1ba93b708b1084622d8459073a10fa106d3ab06d107c60f880df01c2246a0f8c94101ba28920e5c4710131004e0098d511a5a09b46a2413189da13c4599411b823635fc72581311875046e08d8c23024a373a08dc11b023232620e2c2d12909054e317832e829f108422592e2829701140df413781c64dbc255410f878212f49f441098a6a03fe31c949e81270f0c73e408f86f648f2046d2332999015e28384c080a741ac30c404d84ba178a021c42f0bc500ae1bb863723d9005e0208411276100562d28210800f118c05184450a1a053c35886ad0e4a19f4211800700d9004e0098fa104e23d1a009c27304de3cea008c6070c1a11cc2f14005899a37ba001c005060e014c6668013198a000c02190bb1996422c371400580a633340098cc509422fec00b8cc9023e000c021809b002a0014668829b053e333c66a8cd919c607641fb94f500ae19ac8ac8cc6800b014c666800300263314021809309422fec00a8b87002233540158ccf2116332c85d81d1000900ae0088cd500a633340158013198a12845fd80171992047c021809b002a076402b8cc7224200a466590e504fa210a008c04319ba014c666802b002633142508bfb002e332408f8003011e023404d92cd009a19ac008874480af0d9495a928702ce14dc5bf40538056004c66284a117f6005c664811f00060234021809b002a0a7415582a90546334466e8ce519aa333c0298cd3061a43d48658057198e0d9495a8167256614dc6658b7f0426158c132859f19c20e342fa91b680af004c662805319a6010c66e802b09422fec00b8cc9023e026c8de905d0ce2043a029c057002633142508bfb002e332408f80430136014c66591450cda1b0401480030552335414e8cd10546333c0158015057a09ac13f81f105ba0d041839121198e0d9495a80fda696059a02bc0171992010c00182a3199e0aa466a82ab19ca337414e8cd1012a2e1c15c88510ac633848b0864f20da155c18c947680a7000c1548cd5053a33441518ccf055633940218cdd0056004c66284a117f6005c664811f01364acc13e81d306ca0af41318cc70bea338c1c78409060e014c86990ee8057010c04a802b0e09012613e82bc8057005c66484a117f6337409b8109179a334a00bc003008612845fd80bb19a20a7414f8ccd19aa00ac09b823b002e332a015c003008602ec668829f19aa0a6c66782a119ca0a74666808f011a004c66284a117f63364015866b17ca1324266842719c100ae02192a709422fec05d8cd119b20fc4001829f19aa0a746668013198a026c0298baf024a2f72001cbf90005005e02181d1012612845fd8015170e001619280168007010c04984a117f600545c3802b000a33340018137063e0c94669823f1996074400bc1bf002e335a001c005199a00ac0098cc509422fec001812519a60c7c872838b0682)) (q (ReplayFast.packedGroup 6 0x3a41014bb78cb60744020812102463fa490e8bb7216d0f6e4908c69010642ec20883e307b6172e2b4901487b702fc0d3830702061a7438c80ad019a032416a865b03a2118410e859f07be0f6c265800d0b964664812906b05423f3261dc3df1a82132c80d45cb834e11842e590ed018a3af2490c65b03a2010461d4083a176196c0208921018e020a490cc6908222482634d04b1e163c5c23084111e36196c0e8804120d642ec82486cd1dce0c1c04d8d25216e017c61d80bf05aa031c06480cd1c3a3a1c8cc84cb035a3c84150910298772f2c98482f3040530c67ab8411186216c42bf857d0c56074410182c922ee0de413583e3060e196c020904b214a41ac82486cd21ca170c04a829526a23804871815d017e0d3421f8c3b1df63c2c78d8e1d1e2606cc622c4cb168930ee61d8e6b1cc239447248cf908ca00fc02f80aa987730d49078d731ade35946a485ca986b375c6fa8df11bca373414f85ca98634094810904b0ad23c825dbce5f0aea2eda5fecf211e16169c76c407b88a601ea5fdc04d08e648d25fcc31f0ca52fd61ea94fe97e712ec07c4bf197e206b40d381b31cf52fc65f881a5035e38425f8cdff1bf12fa61ba825d052908361068370808b0114011821d09324f325f3c473043a4cfc24c919897cb11cca594bdda9b24b1c7dd935521c610f48b48bd982ba2dbe24c80d8962b0d8c60e4b139e6e34a41378f409503150c58a49278c6e465a186c03716fd0c2e186830a924339bc2b48e6a920f0104a9548a783e221d407188a6906b11945b7476f9b62000a384cfad1ade09bc7e446e3805a028413780e5818605bc07246618cc2066207ec0fd033119969e6821c8cc34d2c860461b80c60a6c87e45ab89da23422c6c06300be34f218ac90724e24c22153c3b3062a0a9a288c8e309ea2c4a243c07908b10eae24281490dc50d4ea8f8550862316ec2b78d1a83df058c5e341738ade07ac2de8708826f05cc09b837506fa2b9453a892b17ba19920b9cbd90a222b2c32581732a962aa4135904306fa2484332898b124e231a0b9cbd915de2f642888acb0c962a0457b81731552296c06d8a4d15022bdc2b7826b208619949c4870882e72a045ec8af70ade2c04325837d0a222484135904302922b2c41b81370cca16ec5828a3502e60ea42c687610df2442c1c0865305622f942f28afd293a0c445f38aba82e716ec2b78489029220d441c84c501b6231c38481bb124e07bc0b986b50d661bb43b2876f212a1be4886858d06a6442c19c83ab0c36121c1c086610b56194a5ecc51106ea0df496f866514e224844be8641153622e4493c1bb067a2f62490c92712691446332837d06ea09ac5f48bf112422fcc86e851097e7219419e88fa97e3038c84e87390e86425435d8bed2086038c84e87430d4a190453788b1037625d419e8a2297db0524854856527c12fa62719091179f13c4463474d837613c43a6466586fa0de433289f9913e06ec4884665979e04dc1bc837d06ea424496f84e3122219944fc4be780ea0846325821097cb15045f1c65516092a065408bd597a22c12540d3d515022f945ea8be30c962f9c06d80e301ba50f445c4be7921e144488686f10d7242a40dd92df11712a061ba8a7d1e4e2a025f2c37906ea27e45ea813706f24b7c84884e3113e06ec3324be397aa04dc1bc837514ea28145eec98117ba2f8619e88bc97bb190454f88bd03762f6606e910d2852288e27a8a2297ab04dc1be892b06fa0de41ba8921122224d4162891110ca23ec19e92d7124f4b7c4934bd19e4e2c025e7c379141d2f367dd80230b0a4afa514c92301ba22d24a1c473086d241e921859690f321e4483894301ba28a25e4c01f01ed2f1e316862b178b043406c4bb7a4c6428a5d1d27127d91996502889f0e9a28022a4c44508be1992028c3e300a114469b7909c86a70b140a483530a224d0c582413786ea0df45d6813716090c3e06c8d0c826f0df41ba8bad06ea0de41be813725be2b3450889371502038c3208643066a44343788741061e4f543cd430f95560eb455e413786fa0de41ba864125be190c848833509c60c3c5668a111556152449b8137150115261d483b126222bc2187c37d06ea19048488bb70c962e8c2a493130a820c3c581916d1f112f0e6d68c150492366a5e0cdad1c1638725dfc62d0e052ee660e908702bd2ede27c849106fa0dd432494c9183a18c42bb91bf20f509161628244976718b416a93ec8f173a6473b8e8f1bf61e2c6224baf863a137a5d6c4910c96152c7df91ff09c12eae248854b1f7e47fc26e4ba98a9617a2172d2d305c92e9e9898ba389ae47fc93d4b9d8bea215a5cdc6290c5e2dca5cbc15f0a5d053e2a18479029d0e961d292bc972711b488c45cb815a172a23dc12308f5223e1f7888e972310ac8dc4b8f86ea543a5c6cf231ee92e2e05394f4919b00744664b878c5616d2007c1af001d271e11789c68ff3119c3fc439788860e5a5c2c46123890cae195838a97070a147494ab78a722ada305c64f0c1516ce2be85b2840b075c102409d813a30c25c0c0251f651f9e23987e696ff14cc9204b2182f611ba51fc05f29c1025e274809694770deca114a2f86ee52023d0c2d5288507660ec92c8815702ac3d04a25835e44c24e3c2af257526d614d913e933714d491749978c72515a4c9c537174d) (q (ReplayFast.packedGroup 6 0x10448248ba120821b340cc859f20d60f8c072815102623f047e192131f9504c6098887681cb364c07294fe82a3104482086cd0332014c4a28947120642242a182471fcd048e1f18411209641ac85d9049012a01040e88153216e196c0df803b015616c49e783df0c62123c06b84990246003c05f81cb212241ac85d8307209242dc2cf90e501f6412c5f881bd0d9a07440a8935102fa449c16e90451dee3ab46ae8dd51f460a0e08b86e281cb0e0c07241bd9f723ed41c18dc482a317fc4b8855e8247027c87281038aa2157a055d0b720d6196c0e88041037e498c2ba85af243a185c8208b00807703ec02081d12176054c85b865b07020cbc0df803b24c615d4a8a403b8082074432d9049012a42dc85d8153070244ec0de8257037e02fc20880fb018206cc2cf809b060e1b34835904b07c6003c0a882830c56035c24c85b103324d442f985ff12e200eca7f80ab10ea045c08e8f068157000c6c78ddf000e378a01dc1b300760d34819826b02460e0c3d380ab1ad2484c6b840aba41e3a0c78880071e3100ee0cc81b301f600ec192805f02460e0c3d38103015625142668f18824706cc6f980e581ca132c0918548850700ec2cf83070cb651448cc93cd0eba45dc1a6826b05060c9402f847b241e02ac2b48dca88f706cc01d847b09960e0c2a4cb451b4911ee02f8f1d1dca3c44156844510690c960d98003064a348c1c1c11d01c90c960d981170f2a039434d8d4f0e0e0e0a141c03b050634746a58d6100ca02aa141c1b300760a0c7708da31e060a7c01685488507017c01d80ab241e371a12bd3550fa62ef44c88b7317ee10fa0a8d0b7001e06f432d90bb008207440a9913b037e0c1c366906b20961044232846103960f7c5ee8f0d1ace05446f341cb88be118480385691e0506f685d8381216e196c02081d102a606fc208906b0d9a03ec08385af24c60cbc0e5817d224e0bd48cc80d709320f14247904b0d9a06640d2c53f0c9905f60fe91e282a70b5416493090405041e0e895451eae0cbc8bb820305ea0a52081ce451d523f047e1878f1f9503960be8102815f05ac00340ad88c2119422f900a813f07448bb820306f20bfa007c0ad08220f8c825906b2176412436683070136066405780c3013e03945f8800f0f2a045c68590f30d7e06f2060c4df193e095c0a9400f97e203047408f151e0a3b8c6908ef502de0474265800f227221b45a28edd069a137c2488f0f26aa45ea072c3e3082202b4057904b20d61b34061809f0182066485d83070cb601048728325208206fc06c862b0b620f7c0728e811e2a3c1478781ad1889039608b8d0b10ed027e0e88e031cd233d470b81a5025e027a061d0bb0cb6074402085c3065206fc06993cd22ee1c9c10140afa0961b340cc90bb060e07440208d911bda369c001816d015e35fc2e18dcf2082541a057c1a51bc237b407d80c50996048c5a2886d1bd2137c24a9460815b02b48bb912703a2010498480d70776165412040ad8cb6074402090bb20d642dc05685af07b6080c16480ae815b185c7ab80ac815f18c406b81be815b0744101837908ba2c02041c41103a2010404180ad015e37c480e8e6b2096170c78b812f01863aec067930922ee080c1bc90a50435030e8258f172a0a3fd40d48df103a2027c3668d6e813f05ac061809f005a433c8c386bc815f02b404184110cb60744020906b08f6087485d80af22ee080c1358921050a0a0c16e82c9209641248528bcb2332026c2e180d71b0a39bc7038cf91c3a00b409780e4815f11ec85d81d1043a16bc2cf906b0b960f8c2088083015a041c230865b00820eec1e2855917664c249e7804507b63ccc6c28e671c92381c6a080af0e2219e43058cf9050a01f2305c02d02de4a922acc3bb08f642ec0e8821d0b5e41ac2e58411015a041c32d804117664c242ac80d328a1156698483bb043a16bc2cf8461007e0f8c7338e491c7e4f3c02283db00ca3504057829b1c0e1c4c87e951b035e11d42ac864f1ca111ee0e8847a8b9707441ef847b84360744384821c87bf0e7402081d128c2196c10e85af217651447dd849917ce50741e29355039724848bb4107a022405482585691e1502b685d80ad020e412c78b410783a20874056841107c601042cf847b08c2041c34e871918622e4c1ef84cb1e36408c05b81ca820f0c1c05680830822412c6d68f1b01820474265810688f702b48258f0a87b70eec98480d728a102b6041841107c6196c02083db21760c1c05692c70b3e1c242d7847b0f2a1a7438c85cb0b3e11846188b9307be0e742ec84cb28a22e7c811447b9bea3794230847b02fb132c8bc40ada0d642dc1f1841107b642ec38485af0b3e0c1c041865b03a201045db9177224e0f141648bcb017e2f9c2f180ad0c32182c0be869d0e3230c42e5417d834e1e54a73810a815b02b40d38c35022e1e5482f817c976f104485d90b7060e020c4909523176e41220becc311f523fbc804845f02f930c62308c3a976f09ac058909126020d2c6ad920f1ba524860e8820306f21b3414a4709810630c21edc1d104360f8c8088411203a132c0418df1284a1a7438c880720320c1c83586cd1ade42dc907826b0e124d543e94083882231a485d808301f6248400f80cd176e0f6c80e90110996032475d80cd05aa07443668d6f216e05b426f93cd10da) (ReplayFast.packedGroup 6 0xc5c8294945862e40ea04cc3170131008e18b802292430c5c81448a1862e40aa3dac5f504ba1ed2447c5f5246a097431691d320c6085432847b58b56194232cc0e301be22821eec58327ed0e96384923485cb0f7455382e515521fbc319888f0a6a1ed4248854b173a215c32a931b0cb214c41d284390ee6138400f92b6911f0f74172883b0f6b492c554478d8b7a27da32cc15f09322ee21eeca9b154e2aa417285370fca29bc55083dd111e30fc32c854b0caa17a498983210c8519664e88a9d154a27f479384810ae209441628aa30f6a18ec1c0878d0ca61df432c488f8c66492c248854b10ae453c32a85e9264a46ec98943dd85ca29bc5538aa90a6e2a843f28b9d106e0f747938a9913fa2a745518b7507660b14240863b0ade4bea41dc54b10751e2618b85f50f120f748b6861487bb17d421787f507b921d62fa865090772e9c5d548378c72429a40fc32102290b9654d82e514de2a7c491874d11691db62b782c70c7a082c2de908f27f61db2172caa90c66207c61f903714de2a8454f89fd13a207b416288b509e2120c07082e5125920d631682cd04c21ef2418c57325ed20b603b8296903f207c54c48298fea1f1ca71481f95362aa45538aa1102b54e454f87ff154916ae8e985ab0f791ffe21083b309064244271828d0e7e1ce43be90951d124fec287466988420ecc33493fb24e91f6e27085008f930074a0b47c7a8ba03048ed47b594de27f45518bb11539010e31a80428f4f18b416891610bbd1e5618b94c902ba10bc1b286c086b7097450a804c80870c5c2bb88410086097c1ad80168f1f0c5c007935b00451c8e3188709862e4622383c5ff297516ae2c1948c8a2316ac28846e38a961372345c31728290c4e65d811086171a2c603430986260c2c1848e288d7f07f414c45598ab20c0a35ec0ef011e18bca86469d81de023c31784c08cbf3b0c7a885631e99196e2b7882c8c1716f43e345ef8a6649822e5ceb51d92170e63082291db1167e1bb939687b311841ec455f8a1610da2adc0df1aed156631784c4875715bc1d5454981de0deca86862f05fd0c5e41b8643106220ec9c588290a92207c9b588370f6a0c5c3ed833f0ffe04041058d788a930cd440a8641106d132e11d8c80898f097c1b743678c620d9ca71447b890a1c8a1efc3df08f62d8c2e08b1c88f716fc2de8b1a87bf26544db85bb13750c961928cbf0f9240421edc62d0c5e094c2da4383a9c6178a1a6c41f204d0c967ce888f19690c3e963932e850f17fc7ab4257879214e490b42478a76131a0e5c57b03a216620dfc389056106f62228786836f14f422d41a7834e361a0d5c1ab02de05b46d341ab800605ac69041a7aa8605c40b58cfa82fb0664127816682a705446088e5f0799054672f83ce82630fa41434123a3ae54ea083d005202a0f9480e410395c6150c56b40e58f36038c1724007800e016a006cc9d001a4672061c05f00ca3422060c52108e2517205fc465054217ba057c6430a0502b61ba83688157018c02f80651a7d027e4628ac915f62b8c55c893301be108463b4083a0521312020d3f7292500ee2428ac0802f18c4007c499092e008a003c00f21760ca42e190b7000e196c0e880410076031ca5187290045003e85d90b7000e07440079437002d003e85b800703a2003c00bc2030aea3fc2007d0bb002e0c6c85b906b0cb6074402080832052003a041c09f2176005c18d90b720d6001c32d81d10082020c394802301ae003e8cc800e813f42ec00b831b216e001c32d81d1008202ac8cc84132052027c01187290a05027e00390b70156104c0e880410cb642ec00b831b233240a417c809f279e140a055c041216e42ec00b831b05f216c404fc62b061d0116678865f008a33ca041c5030825005e85d90b7000e196c0e88041002e16bc2098ff105924664814803b0b22140a022c4491cc500ee988809e802f41ac007c6171601001e32d81d100821044041904b20d642ec85b8153037e00ec00380c724c615d42d78c9f0406487430b80e901da4104055900d002e42247224007807642ec82490b70106196c02081d102a641ac0df80bf2276412c208800f0186001c820809f065e16547ab83db008a4f3c1ef8ba108220f1c366906b00a60664055900d002e391c0d580ae802f091c8448e4c800f412485b80c3001e00ec85d865b008207440a9906b037e0254366904b082243940608017015a001c072919909321542072c65b01823d5c8be87cb0aa102b682490b70186196c85d804103a2054c835913b012a1b341ef8257020d001e87280bf0cb602b48cc80d717e203942b48d931c0a33dc73280071cd902be6778e471c8237f40578d7a81cb156c70c40ada1ca07447ab86170cae45dc101917d067e4e54a6780aba112386200bc0410cb6104482490b72176030c04a90e50182003c01d81d102a641ac89d859f01361b3482580932052005c9329199267e154432980ad0abe533c6738e0d1c2a387c70d805f053e00fc0db403ba176412485b865b008207440a9906b22760254366904b082203ec01d80ab01ca15d42d78c9f22ee027c87281070eba2fdc08140e5a09242dc20880830082074485d815320d602ac00780fb0cb606fc05f8307209616c431893cf07be123c06b849902460cbc5d0813103960392098c0fb034e54640da8e8481cb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x378e31682cd059e2d142cb47558a720f0c3aa845a97b30b645ec4ddf85fe375e1dc8bb69bab18bc167943e9b9f2edc8f44dcb8692519a6e3c2fd05fe0e1c0794815859a20526e2d3db114136e61d98abc952f0b1c54b4d8780d2361a6d8c1fb12411a7629d80ef1e721a74260848f128936961e082cd19b1332e31b8cca994714e422c4c43a5d2310c65183fb195d363ea1a8c9907ee3f5a6c3c0df0005361624a89449a5b18d42ca8d2c9af74154328407da09601f40d14d798f9a1a446bbc603086d33a61c483730fd64b1c6744d73a4c603ca6b8c3210ca935be6ad932510ad359e24a949699eb0f0467a4d5d8792165a6adc54b2401355e06680f49aa703248384d45804235126a7c5790af633626a5d4a30e05352606383329a8b007c69e4cf58aea33d2250ccd90941286e06380c91435350631a8577279d34f65a28c350b2d34c6003935c9a5b12bc3184d29a73a00da574c62d15d1349631a8c351796165a691c3bf0b2d2bae4a285790dad2ba6a34859895672ba45618ad115d62acc56e84810ae65062690d08324c5347684193ce9a37441c3084d15801e14c2686c48909c1342637b847119f5338e27b8ce28feb1fd42f04c1b8bde306c37b4cfb891614cc5cb80c90a5d33e6490863092cf256c4b345f38be6184267bc637091618c267ac637124230ea678d32d082d33be09b829699d30b241998ce5a9ae458a671d049083533868df845499bf1a2c0d14cdd89162c9266dc0c902c9245648a910c99b303b40114c83a9ae0cca2cfc3890b3d2dbe10c85b482b305645b74b258c6e46523d0c7a128992a961ba94a68927124c6384aa3819203ca550c2cb24a2055c1d24a4381ca2c9228ac37d00ee14f40cf433d858e094428a4173a58a099a072caa9154e03940b9833d071242cc15892df05a20e2431b944509164da48418111145353c41994a1b976a0cca36cd39906650cf655480e50db236d427c80e502e60cf436cc0e502e62aa450d802b0c6e14cc91f837305961e7c15b830303861b648e089d1154225e481788b5124607a40dd8e0894372aa407292df02e6039450d833d80560cf250dca1b02e62aa455380e50c6e0dcc165802b062e320c83892c3001212c48484a1b9552039496f8aa702e6039479382210c6e48fc29c87b525aa045454f8aa312f2290c552902f1532082c2108e32867b290c66c892282e72a9c5548a2902e650dc550953919b629bc4fe8aa312f2286c55288b5058a16f419e926899b717e48598643063e16da514caa102e62a9c07286371452122c5d4879f022a214c4268aa312f2290c81789d1041607a47104a2990522aa496f80e4905317a41c58d108edb17d4414417381ca2a9c554953115423c9c3b6853301fe05ca3b6d5310eda3c9c0b9ca6f13fa2a8c4bc8a2902e5336654e89fd08d222d266bc5510bd11db6a9880ff06f214e4537876d08ba12e4942476d90a6335454f92d5124618dc551876d091221340e18a4312f2082c54c8aa5116a10840dd8ed08edb25e4521876d090a2a7266ac38b0561334e2a18485211d2a5e12893068a27052424285128a2b10842428149152e14521a9c3532635144e28992d899a3152c32a4829905216aa234c1bb09da11a2667c149283d24560a48914999b3cf432947778ec21ddca184ccb891231c2664cb890ca5331e1289226998b0bac5e54cbba71e2e5a2acc379098a1564654c48f091a07dc0114c9da9ba2f2a606c5ff0cad153e2a780988887327460684450886354a606cfcf08923552605d05704050c2e1858c0d088611246054c9d9aae3f7c2238fd0848f131464e8246994b0ddc16883891cb6511264ec4890a0d32462ff8264905b0df44164aad816a0afa50dc9f513f9223e32c8fec902b19c4181431782c211bc1c3800881cb039454d42e5942a1862072caa705ca2a845548633285a0c5c4fe80e515324cec79389231546038c4bc81eb0b7a49fc3b4876b0e821bcc50d40e587662054491879b0e7e1d9c4bc81eb0b26187c0724317954e2a84554942d05ca0dcc4bc88151246223c18b91a51e4e14d45518a9f0b7a427439f876724fe079482d833f1486088445a81c3041606ec76c431795520b945538aa1285a25e440a8923111e2a6418b89d103d254e450e8aa4911f037c45a431795320b945538aa1155225e440a83171e4e2a744478aa309021e3455248158c664cec55688151531320e2fa888f0ca21fee2a8809522ca2cba18bc2cb06e618cc8d28f270a7e152c5ce84910ffa18c484187fa81070c5c0414017862e005a007c317001d010618b8040979b0c5c5e64c81862e428a18ac31706292e8e18b8ba290b70c5c42d4745862e1d12360c3170d81128618b84a0821f0c5c08746ab862e1aaa155c3170555112e18b844a8cc70c5c3314591862e164263bc3171a1931c618b8ffe8c0f0c5c3034241862e0902634c31723852f2e18b8bca988b0c5ca304b2f862e2cba61dc31728a130d618b924298630c5c8a04c11862e4682603c31725f12fde18b949c945f0c5c5174a3b862e28ea5f3c31728a92f7618b9478977b0c5c8a146d7862e1b5a5dbc31728112ece18b93f297630c5c9f44bab862e3eea5d3c31721ed2e4e18b8e0096eb0c5c9244b63862e42625a2c31726112c7618b92ae96370c5c8b74a15862e45b24c8c31722a125c618b9050928f) (ReplayFast.packedGroup 6 0x192c6ef4b5f96be2cc277acea91d3e1da4565874120ee2b6271fc62b0b060f342624cfb9a124cc467d432f82220cba6bbc3791c7d202e4058d770bc53b863388bb69da32bbc4638a5315ee2aec5658a7f15ca0ecc2b7863d058e120c27892fa9d97039428484009d7712548434d879b0e231a757c6ad0bd13416682950100053ab629b815b06de52f412c80169d532aec1d98aca9d3f164c422856f16d5360e2b7848125f9339e9c88d828deb070c4f1893514a62aec56c8b1f00d21bd25ffc00317fe0464673433d93c624d45298abb15b229fc572833d15f9361e4f189351576361c5654e9993c624d455d8ae514fe05240348d0e9d1f03fc0cb82989d0f46b489d85869c1b14249c28c249c0f0e2c6664a679d0a5282475cb55169223ac3a48a6698a70bb470345e18bbe17842c18436986f125426c90c90ca91f8e3f18d9b18a6046470648cf822e30da09ec13d119d092e014824a9d0b0f0466c4daf8ede36ba3d5d13b0f553a0e28184189cfb106420080e49cf7161c91641219fd22a8c72381c31d7a048478d816d10c939be63485de8d83008c21a86c09cbb14643284e51a6c642925c8cb910b0e51da725c5512a9138760f793ce877b0ef499892208bff17fc705c38b0ca520ee299883a8edb17d45ce876c983717d43b6c76d0ca12f06a768c28976f11bc50f4b3f8e1233da58fc8c7037624d21fecf8b1dfe0ff49c64b0d87864de24f3cb1f161a108458b4955a4064c8a1b4d06f06170e3c1b440458d020c2c08c804491ef0ee466c48f5823e3942471c4bb0c1910b621688f490932f047058c288c1b310c1e7427ba4061ab437b413b95e20ec4566412984f6532c60d4121824204a409d8e1c87ff056c29b8497086a14ba1fccb3f13ce2a1a1f6c62f1c950f9e04a860c852f0a5c0cb80fe84cf176413341319092102472e8cb2820f041c1ff83e720060fb47fe4107820e04c480083ef1ff50f9e1fc83e72021227647b829088632adc299889d172e10c49c748b38a624f2c88e41219cde04847f4442d94da04045a743e185962edc1f0842c913b007c2998435172d144e479887711c6239c45988eb11aa144c44e47cf8c061f3a216c62d085a2eda008c2610021173674489550b9910b621685e29cef50bc2954b5f87662d025a9cb5f0a862d4a090c1211e3539d67e48f95044a3d82736d48f128939a60fe8a3a9ccf52d40c388369bb350fc00f91a287330e6400f843c9b4708fc0fe8d809b1b12eca5048d391a61e925aecb5d137932e62868cb89b0b3c5c1f88f0a97832f0409594e8984f18e431893f71b092046a7f87a507d634140018da302da3632249cc270926008a340c681102237626d1cda107d6368a732c01f079d267623c899c9cab14ec29e83d291a303644688181184938de13482949c5f207c06c4e0b9c163102675c92707992cce4468b3312e533962bd859a91a7069c1148cfc87eb0fd472a451199ca31e2275c4eb0a2104f623c88d2824b04947c081271c61049609e81251c6d09c67108e2f04e233aa731ce630b4616947ee4e639ef616847c34e5b9d26202a72acfd91fc6326a672cf7b07e23dfa008c0110bbd31be40f8ce490171c242ef44cb8996202c637822f1e85132e7b884cb1e5d394e20088d098fb31f41f78c7e9b8b415c3188c810af2080264cca45079d310e00f80f290bb18e406d82ed10b9300631c82cb002d2c661388c0095032a0458c4027804e0094001432598860c9264bc62b1b8913ae27a84eb11c50fd61fa8c9907da325a1fac3f52745392e31683a6966704044d54a63966604045314b5d933e10844d849e784a2279a5a8cb5116b920c693e84810c7e0b1c4184e47a08e0bfa722cfdd1f0e16947f54e41843a0cc26c7cd8f1c1138fe0fe91c9060938f661a8bab257d22be1e485391e72116c04188af00f2025421f907c9c674a5c63b8c3a9c0b499470285ee9097212c5d446e389221b8a30ec61d09510aae0fe8303055618b49de42ab83fa0aaa714c1372a25389e31a937a899f2854a9980988077133c01d4e23879217ba087c10f047e3ce45db4e1f85ae09646d2c46f06dd2cde2458b370ded1c366d2870c93370efc4cd4b9b8a922e6a70dc1eb16d136966d282fc9c331424a1f45498a920f045de4db186e636c416594671546287a70ac3c1176d380e82a80368d53437435488b89b9f065c76b40eb81d630d25cdce0301de47d24fac2b917360a424e2c9f5181207a44e248a79a4203ca0f8c8a703e2236a447c659111e244a6a7c07101311ac69298d4f1ca51286a4792710941029605286b096eb348c5ba4bb397661af26abc4b51aad0d6e1ba835a919b007c4664d238af2348a061c06101852ade2468ab68323064425c80f88b8b00a42e2479f8c6e1e7a5decbbd1b9d38460dd891e9c133f547ed83e51fc92afe31782ed157d342667d843924f234226ebd13b07a12ec631c940a97270ee498686391bae2ec425a8b929c0f18c489d84b5079538161e1850699f331dc67c4e0386f64f62700c62f157f2adc5db403b80762afa6ffc4890e2e497242ec85d0c6136c60fd88148d7b03bc35e8db12a1937f614592829bf7008445047d989ee1f626fcd1fd0c6137ce27b925c9b130f1c2ce452d806e14b21edc62907b533f66c48cfd2a7e39d26f4c699078a1d6430c893f0af217aa6f3c1d31029)) (q (ReplayFast.packedGroup 6 0x2d542108b648eef07dc02b82cb0c7249440ab80230e124cc4026412380ae048c090474d8832041a182c05706e60b2c090941303fa048e5809539049d048634e805702460dcc4938305059636943a689d905f22e0c13e898b05960dcc6d294d90a06411419d8fb11f02356411881208eb72b2c57e931515dd0c16091805706e6249c182874d80ae0dcc091892705961a747708669aa722c02083c0e509fe041a091c05706e6048c334869d1c3e1d3429f80fe8e9b0b2c31c80ed19f11c363bb92e68cd3048c02b82cb06e61a746d286691d261bd64ec80568cd3015c33489d88d3b372c02b466980ae42ec16583730c7215d40fd86310b6640b450f431785960dcc18b836e885b2aec57e81a588422b92091c05705960dcc1a4905b28ce369409181a5056b09f430c42aba69a0ad432a41a580ae0d2482d82cb06e6519c6d281d32a722eda091c0570692519c8e0905b024607f4a7c833b085a393a091c0570692416ca3382cb06e6369474981d3176e0aac31c812311ee0692155c1d314ce048a02bc2ab187e015a32dd05723dd180e30180988c7f0b1c1d988d689cf18e40fb82eb002d0aae02b82ab09ce14dc07f44e78556015c42584e70c7e196c281904506920cec5658aef1576278c4c583b303d23f4c7a78a4507a1196e155805706f603bc3cf8b9289cf015c1558349173618fc42584e68c7f015c155853706f64d5a19ec63f067915265b58b64893f3c8c24f441592ee257c5ae89bd04a23eaa177ca8515222a1c5458a8d05de2a4a17fcbb30a921a7435e82eb1a590aae580885300ae30fc155834905fe3b42155c05706922c0417f8c3f0a8a0dec9ab8f27177a1054010801f1a7a4e14284805b05561d6c0fe8dce85570cec1a48c9b1f020aac11b8fe885ff54c45cd405780ae2ea417f463d9bce09a22a2ccd516010bfe0b18349067629fc49a81c3163e39e40a48ae485e72c9c27888d485e32d644788b3d0e9a2532155c9bb12e625dc4de89a713622d744af863d0ae6120c54b405780ae214c580410fa332194a02bca5300ae0bcc087898b05e2042415588eb05fe29fa155c05705e6043c4c582f106f220c415542f1860a0bc42a245ad890213944fb454595222a245498a8d150e2a1424084e50f190c161a48d76821f015c07f8533021e0c1220ac21f0a8a5492087c379021e07f41a4870c85e7015c17986690cb61e2420a8a7f14a60bc617882c715de1bd4565878316520ecca84856f0b7a16b4866478385e22b2c7548af7058e15bc2d692fa8deb26ec4d589a71e42360c4cf465b85e6422454a82f100ae19a4179841514da04241638b4116ce2db45a78b5f0cb519a617980572a7210544758a950f06254c5368b4f05e22d6c2a1908f0ade2db220ac1fd24650f8610594aa85e7015c1bc951300ae0bcc182c30511d50cf68ae907e860b29fc52982ff926a0bc45728af715b215bc66942f386f207f41a482ff05f90bc61788a650c7629a2178c63d0c7e2d2a177c5bd0cd1015e02b82ef05e6139c49382f11c010bce1778057067a2c0420a87ef09ce0b3c3178533172e1bd49c742ef80ae0b3c1828d8105de0bcc1f083ed16024d5c29a81651b3d0fb671188ae860b18e402b862f109a0c1403f833d16020fb417982eb1bc61fcc27f833b10450fb617782cf2a263e7c4a28e1507d90cf602b883516010c1602b82cf0c5a18bc91989051602166c19e891f172e192c182883181b620c2182c3490609247e1ce893c920b18b470a859a85ff38540aa405785fe139c17f805701b62c0477a883194a62bdc56c8a7f159620c457e47a383f634f217fc2ff0692015c8e081c30f462bbc19d89e30dea249c17d890503d22c7c76149058676070c8068b331c1d1bd68e0807f0dea231a3d1c0ed186a33da17fc2ff09ce0bfc580805701b610543d180830fe62b94565909d0e721d0c84a86bb126a2fb453f47a38aee1ef43388260882b247c58042ff96020d2402b863905fe249c17d86b106761e8c1e18b0d0d9a28b420a822109c6322c48248eb91d62d54546814912912416482888c9d3f3b24716811f18e5127e0f4849f1d3d3c8e93992d8893f1b4c24f4d9f81061fcc27f946b126a2b944f18a7f15fa05246cf44e79596278c577898b14a62bdc56c8a7f058e18f42b784e70da53c864d584e5134d3c762008aa89deb17d43e68de9a562520c1304b2989ca2ca23d1ca430442262c5298af715b20f561ea87a2923f18e417fcc1b0679020e9f28de880af020c1a482ff0602192c0f28b0100ae0e1c522891f06762bbc77a8e050a06411478e4ef59dea396e2458b9727ca10e248fc5f5123d333e6c98934923f0e1c72d405785fe0c0432580571e41208e0e18d591f023744777900d02e2247c105892e8107020c4114b6b96d616f44de4905936226ac4b98905199e25da041c3490602020c790c503208a0cec78eceff1ba1020e1a4864b1e3a2c04a9c833b00ae0cf4041850709d60f7c7f440839fe63c842fe843e80af07ec0418921078e015a790cb0d127e185278ecf3914893c662fc8b0091af18fc46b4b93a4ca17bc5c985069e2b18e42458e05146e3362789c63f0ae24bda786cc7729513c1e43788e917ea2382531ca6311b939ee62186711cf53c0e29a8bad0c993bfe49a88c701be2b2a77ad0451de93bde19280e49bbf13dc2448a5b0986) (q (ReplayFast.packedGroup 6 0x16748f3861920d6106a0a4ca8508422a2a091c0571602020c164863901da048c29c86b1124e03fc17b83bd289a0cbc195814926363c543fd41498c7214e407f80570592249c17b8703096212d422d91051cf9048e04180ed00ae2c04164863907da33ec0a4931b163a048c10c88348293020c31c805705922c041f68cfb19b6048c10e90af096612d407f8ce50291048e02b808316020b241f680ed289a0bdc246863919f6336c0918148891b18e407f889d09662dca0a4caef038629fc4f1893513162c7c57281e9029239ca091c63900ae0b2407693570966048a1f6c0ed0c722cfc3848c1b01fe12cc31841f58aee35ca0b5c057059218e4091cc350c61043e31c91aa8107015c087808306e61faa049c28b00ea2cba041c1231602272c580808327ca2f5c30c40838c72048c3158083062607d482281c3184a231a041c083024612340fa81c30916024c0b1805b09d60f7c78d8df51d7a33040b5812b10ed020e02b81230c56043c58087bd091a07d40e182c90c72020c1f693850ab242dc02d87a105ea193429a81630626383424b84531b261e1443344979c1a394a246c48d1602272c091448d83ea048c0878057059212341bc823f060632a407f853f0d3a125c1e8874c891b1234247c07f1b0d123624681f5024618ac087848b091e2c043de807f0b22144c2768ad88b2305940e18cce891b048c246844b0ab31064091448d824618ac02b82c90c72123429f859926ae42dc17a87a0891b048c246848f128a1066315859883eb048c31584190246140c25684af0ab2048c281848f095e122c24685070c5652bc2c8875502ca070c03f843d1d322bbc55d81f50d0224d457b85a11005164608781230c561ef458044c38c560b2431c821d0f41106678c85b08757192c366845a83eb29fc56c893515ee2aec57e83ab15c9048e02b82c90c72130c47b8a37252e07d43938b010bf2042409141f580ae07d447b8639059228dc1008057059218e447b8a370832130c8d8810f27e20de42c88f27208a0af437a89048b23015c16485910eed23de20c84c3236207d431c8057059218c408788f720ae080439383790d3a2c04084891f0cb644ec3a6491f8b0617d409148f7883207d408793f10c960de426088f1208a247c406861911ed247e31c8057059218c40fa93f106f2106432584c111e2043c82288f72a72420c0e1890505762ee408880b5184a364c4324905a08a070c265900d12be3b1c76f826d1dc923dea7c82bd1ec63ebc7e68f9904da08944af48f18c7253c2475cc251b2621da429c2bb165d130e0fa863900ae0b24087885320ae130c10083790d3a235e6eb81079d06041a457c5f51cba474a261c0570c72214c82b841903ea0b240878e5109860bd489d83cd0402106c34ec6cd0d39214e02b93f10c720b240fa84190c9613046eb88318826041a20cc4190a051a7683582948b2318e4922441980ae0b2431c8591215e1a74262864b214a0c7c20c469d80ae18e42c890af03ea0b2425b821d23321a743bbc05717f249522c8c777098a192c4188590824719440918835a0b21542418c507021e20c45b8829490631b3420b4823866644dc32a45918b2207d45e880570c72291416486690cb51dde31c859120ae07d425b869d81fe08022c8c50727e2192c1bc84c5218a0f0c2c885b70d3a17e415e459180ae4fc41bc864b098a18e4164913b038607d4318859121061a7415e91651cb61544382c2b313151a7630c8b008b231644a9c82bc8833491432941f58c72015c1648631279a15ec10e80570c720b24318869d03ea165438284191e391c16209805a8067070c16e900d1b523b1c76a80331dbd07d602b8639059218c434e81f5047e043c38280530eed1e0e05c86188eef1a7420d878515511c1682282bd1382132c37ac6cd1a5627ba0fac4c30982165432593f080670a8c01981f48d3b140c28383c70e090486473842111a9043e090837900ae1a7442a8389021e47f432a410f80ae0b24090869d07121c9c637833319d218e4087469d8242015c16483790606074c134812100ae0b241bc830304fa16466c58b008247194c0b18e2e8243015c164863902420dcc674838910aa535c19987d30afa37e460641218cd2099202bc05706e6048c16581210d3a0dbc0c386390c99048637a812300ae048434e82590b220b2c31c868b01d203bc70c913b0e0b425c58041238242015c1658373024612442a5870506de480c270412380ae0b2c1b981230e0b1a7402b870504b209740908639224a2c0407f83490b22416c0fe8f27114e12e426f470580ae0b2c1b986390dea0dbc1a4905b28ce36940648aa30916371237ac12100ae0d2416583730c72416ca3381d30b223a4c3188dc50aee354a26ed02d27321372091cda51b95048602b82cb06e618e409081232826056c1b79073002e003c7a585db26763ab438241238246184e580833ba7ca0b92182c2bd0fbd048e091830500ae0dcc16583491b8d0c1609081230f3e1bd2091c05702421bd41b981fd0246544c1a48db08247015c165863902421bd422585770c61048602b82cb06e618e4090941303ca0c14091877716024ceca98882304fa184c1a481150a06411419d8fe128ce39343c180db29be29ac50e8a62904704840918b0101fe015c1b982cb06de062c3c6c2950f134f9450a4783965a) (ReplayFast.packedGroup 6 0x16aa0c1c1670341052602b803306f60b24181814910aa1fac674818702f6060c0d280ff049d07be1c48ccc834b0dec31c825f07ba337a0a4c03306f6015c1648303011e18e40d2814916023a3c07f8297057214dc1348b730f92078e51a8098829300cc1bd863926f600cc1bd805705920c0c07481a50e120bec31c814907ba010412d882d10150696019837b00ae0b2418180db011e18e41588c3f05f6375c0f1862b29e207bc29b8d6f034907be1ab81ef27be0bcc4c582ef15fa2b9424f8aee83df07bc2a48acb15ca2bbc55d8ea9143a10844c5822b1f1907be0768acb09062b920f1c639006630fc02b82c9011e0bec6eb81e328ee07ba0f1c63900ae0b24318847f05f600cc0478c3f056209941bd830301b603b431c8057059218c40198c3f011e375c8f483df029201040f1831f0caa134c20942fb80660dec02b82c9060603a461a8598856300cc31c8b01187e20dc29b8c1a83df015c01982c9011e0696281883082ab223427889a68293015c01982c9011e140c1bd830301d218e43d58830827f2d245aa8b6525c62cb2079d13b0cb503b65778ea90eb5024e2be9534810730d400b403380ae0b24041803306e60e2442a87eb160242cc32a92c70a961b62019cbd1006642dc049803301da0de440a821c81db015c0498033258e020c164863901da2c0451a821d03ba19c4857881528ee1ef43bb92550c96507418f865509a6123c1088ce1220a106a076c033083223c2049c0330106015c16492bf03ba0872019c08300ae0b240198b01146a024c17d82f9065a0cc40868e47257e122407680ff097228540d2939a81db18e46e240938066024c3348639114e00cc0498057010603b434c85090b32526407940ed8066024c621866901062c0493c8a35087205249ab8d190a7d024e33480830c7212245b9809306f2249c44e409380ae020c0e186390cd22c042448b73146a20ec16492bf277e00cc0a491df124e04fc5eb80932266231c58f80ed1d6a262a076c4150b863a7a049c08300ae2c0451a82c9012604fc5eb803301da208c3c2841b01c904fe334805701060b2495f809316020524493803323be070c31c848916e628d441d93bf027e44cc58f815507be13dc82681a58c9e185a09fc05705920ccc041883b1602194c2f280fb006603b441186690126052449391df066a070c31c848916e628d495f93bf01b6231c58f8abb02aa0f7c2a4841b008e04fc34f8779034a17320aac4151dce3b641128ec882932c040418a3500660bdc30c8bd70247089c4c5409380ae020c01980ed059230d495f40338106015c1648639024600cc1bc823f060607dc58080ff02aa3aec049947717220ef2049c155146a14fc99981492276024c22b415587ba2e740a4c02303de0102019c12300ae020c1648639160200cc0f282b107da052452295390cb611fc577815507f22f3c56543f995fa4b9c3b48acb0e823bfc25243aba6ea30dc19942b180ae2c0401981e50106048c164863902922914a9c865b0922134c32885e505622bbc57e8a7f0e1a0bc612889e2829300cc0418057059218e40a494770a963c0c89e83bc8293015c1d580828067020c9f88bad160228d40199539289e0842019c1230066020c9f88bad160218e43b6814885632bbc0aaca7f131616f4178414995de2bf453f898b1576278c24f8ae48067020c02b8b0127e22eb40b192550246162424b81c302921a649c28033056217d40aa924f0642016c22888ea8067015c04193f1175a28d418382650422441489580328293015c9f88083175a18e4580876d187a048c6f48497091a231c57e81c3163e36a476f8f1107f2052406f825112191236a41848d2709125e041805727e22eb409194830a1212362cc81ef168a16721f6cbad0a961b8c6b890a4877b152c42b932502be487a1d5caeb03de1b5a0fad0c5075500ce26580328247020c02b82c9257e20ec09181ef03e90cbe02d8ef683eb015c04182c9257e0de418181d70c720cbc0fa8bcb18250cbe1648379060608fc244883b257e18e492e913b0cb6058c5e38bcc83eb08fc27b805b17623bda091c0831076015c16492bf0246058c5e381f503ae0804575805683eb015c24482c924aa4fc4325925710460c84270816b8c9e1842091c0831076015c16492bf0246075c100808300ae0b2495f8163178e39b2091c057057a020c0e1883b059218e492a93f10c96387492b8a5b1046016c1908d0d0fbe193c806812329f221245fe88888247020c02b84890c7220ec70e816a810718e402b808302460b246748b1d07120dcc42a94d70666086406480228247020c02b82c90c722c0409182fb05f207d40798e47019a3c9c38141f585f20bec164863901da249ca2683ed216e074467d931b163a20d2091cb010106048c33881f506573c9c10e41f596023c9c091808300ae2c04164863906560cbc08481f52a7239ea0fac32b1602020c091832f06f203fc28186710c721a640fa805b1dae01d403d8f1c865f03fc29f87ef065e28546c5432f86f218f444e432b8106048c580863906560cbc34c9539114d0cbe02b81c30a06020c164863900b6528c19882f70c9a14d43fd878505662652195c0570592020c091867104c22c0431c832b077a1ef4197862b05ee352a1dec0830c72229a197cc1b115e1932195cb010246015c16485030c72)))) (q (q (ReplayFast.packedGroup 6 0x52414b81db0e9a087c64c474d85d618e40fb90371939076e0a48171052e39541bd83490e9a222418182cf022603fc0ed476f91b2068a0edc37b00b6222418181db06d20af43ef90910a022afc4ce8cbf1cd62f0408c876f110d222631c82ed01de46fa0a4c1710c720a5c0a482eb237e052414b82f510c6016c31c88590f09087e31c8b43235505260b8886306d20a5c02d88890292198c10f8e650226070c424888b161e1404a3e414986d2070c473837906064c3455f81db0226212409e8cbf1ec23e540a48f1691cf0af40e18221022a22463ef884910fd22261a488e32121218e0b886bd81ca2aaa213d331086d0da61b484270b822d821b4c42713710a5e0b8832f16050166366829700b105c635e836902e222148a685011b463854696923327cd0f561ea88628d7b0da402d81710d7a39a481a82ff057a4f7483a821f11221f7c4e148818c72314a35ec369110a45346d18369110a0af4280805b0c7238541e484af1a5a070c42687df201a25e44ce938286d30da435e87498a0222121b4c749110205c444291d70b3a0bd417585970c5630d428085ef022a03641b48162910b42441a44171869208840b89090910308fc0fe926690bf2204442888917ea217a0b8c05b02e10f5643883d510d9095e4b7810112fd05c60b8832504ad23763f18849183222ac1248231022e30ba12bc50105fe095c3a4c2f90b39095e25091d7022a095c2f7859d25aa07ec1758e6d00fe248406c8147116a011452b8b090e922c1a0b8c349022a18e428082ff094212dc5a18e15079212ec0e1807f0c6234b42bd8577186a002413480d9080a47c40b882bd0fbe403443f8979133a23566d38c5b0232385a0b8c1c30c22458446a8171116a212475a88d78376248a46ac1c3201a21fc5ff88fb12f601a44ab4171838622bc4688bc110ca22b44608d63041605c469c48d18b7e2302457c1c30096212463e85bf0456277463248a78f4a06ac1f894fe912318e4662488d81b21c8a441d43700651b5e0fd88670dad21f61e380eb0b2d21ee68294ff07ca06ae0d58e810356342c6c8487797560102433c6350c5615e41fc483ba4e2008a1fccbab07f2008a2cdc57b03f2166a41ac389160920c63199036905b150ca0c465d85aa1972405ce5f29864d72401d2b11cdd099e13285d704ce4c62098c13128751fee5d58d2c8f8f08743e494f08f4f0efc5d547a1921e01f43c7479f86ea215223dc2c508f50c3e51e830e8f2b1be42f2930323691e3e48793008ef326045f08a04817b01d405e476d941607ac3b6477792ce256c0f489c88edf221444488810622220a3b6ca0b03da25723b4c0030ede09cc6e046bf8d7e21ec0f588908eb70b54a4a46d98626420c08841a18a66068436c92791c7d1d5652c8ab6881b535c36c4311875e103418841ef8dea07ba3a6c0e516051c9e53f86f515f91b6629986d88e1b4b1444e47038a66122c3f78cba8deb0b441c4923088ab14e422a46e3837e306a36cc48b1ced1afe0f6887c8d6316244e2465d892a2f1231eca3505c9183e2b78af28b9b0e2499745c38c5e01022d8cc690c2116ae03b837d0a7a521c940459182ae0dba282c53d06ee4ee428245598a6e42c43c7454989161534a4d4513a0f2059a282c42f1e950d6e217804d06b618ac3ca4503826e0dfa254c3b309510aae1c482d12432140c155925c8a0718dc1c482d1091248643258cc889d715f461d44cb8066283a261c63327ed12e62998b3689670cdc70d449f8592375224bc3790d7d123e04a8ce2891b0b6450d436186c21e9a20ccb8f0ca910560268bfb086d104e1658e668803122c61d43f9821a1c0a1f6c2d119060daa187c37507120c3c3f543bd89021972180c6310f8e1772075c62b01d6543217dc62b177d0bce1e08e3c8343122c29981a119ed06960d285ee85df0eec51742b186fa389a14bc0b90531069652c8d088343307473b4197892a446c31841838c1e285430b414984524032087c2691139041e36c934c81db4b1c9f5407d80662c1202bc349060100ce5e8805700660dec0a481a100fa1fac127827d0c3207ba03ec033187e06840a4805700660b2458090b700fa03a417c944d146a03b40fb80ff04d2065c50a951081db18e403e803301de015c16481071bae052485b82f901d2513419880db0342043c23f84d501da104c1ef410780ae052403e803301d2069203ec057006605240d0837b0c720a5c03e801d1a3a0e1c13495310d3a45f4083407d852e015c019814903422c041bd82c90c7201f429d818303ee09a434e88d7146a28548468098830700cc03e853b0a6e0a5c0a481a1160229141e88183212e3b2a0c1c6cd209605f203ec29700ae00cc0a481a106f60b2431c80ff030629143cf865b07a201f42488106852f00cc02b814903422c041bd863905fe07f49ab85371f3e0a5c15893cf021a16545e381470316014c2b686110bca0bbc0228aba85df237447388d5283623ca158c057059200cc0a48b0105fe014c14b837b26ae14dc0fe928b0ff6195419090450a06106c83a92590802234214bc057029200cc0fd82ff059218e45e58d3d15d6141402d8f1c84bf0c9420b80e4834b0be40fd81fd059218e457584c31b89068602b803306f60b2431c81a107121fac674825f07ba28ba0d0c14900662c0461f88370bea14dc3288d8b2566) (ReplayFast.packedGroup 6 0x38c20dececf11ce31e20d8c5111efe026c8a388f081773dec04a8f7f1f06158c76789911a6602dc63c802501763dac28881bd1efa0a6c220844903623de47c3839d267e0a8421c82b7138e1f5a15bcf6b04e609bc0348f251ece074c2ac909b0c2e240a14dc1bd1efa02547bf85631d9e264469980b718f202ec7b58463053609ac139826f1e4a3d9c203906f1f0e1724150869723361cd214dc0951efe158c76789911a6602dc63c80bb1ed60956288878711fe19ea0decf7f0ac63b3c05d8f6b012a264469980b718f2118c288839b088a09540de867b0cee1c4c38588070a86108a12acf7f088a144404d826b04e609bc7928f6720de1724212870b0e5d06c605d8f6b016e31e402f803f1efe118c288809b012a2f6c220844911ee4c947bc8f67073a4cfc14d84390b92095487d86db0d0a4cd40d88e311d22033c28c425584de0a6c01f82550392311447f82b7036206d474880cf1c6123fe33788f091ef11042248be5073a3de2125cc792a06092c79248f1938e2e02475cdbb11d63df2288c3e300b61442475c16902da3a440648bee91cf1bf409584d7294636ea471d0ff2211234697791089197003c9f780228a0b141412747e186fa056c16587e11801230631993110aea1e9c318801703962e1a45bc95509c122be6db8c29045236fa456c40d1189223e2be88c0911718d481b46c182ba1b02444c5930c3b1d0430e46599112244c32c8a129113223c49c80dd119521ce292948c81b318ac31680d890c714d441f482d890a20b23b4c7691b5d0906120886307ee0fbc62d48639e0a102462c45538a16154a42fd4fd10be53ec7d389cc90bf26dca7d89ea8f931f2c8ba477387b6124a170c6eb0e760b823a6c33f00fd1d2632180328e0703740dd908485c30b84310892c8cfb094498f910c8caf0b4407683ec8b630dd4938821d07d9149e31a8cf505a2479a28ec1e72891063e0c7837e80ab4ecc02a843d086e112e04a85b080ab015430c41f983f2008a120cd8518c101565ca80550a4e18d4308932501aa165a046c62d1451015628e85990a3a165c9d986570c6a09043258611011a11cc5f286f70a560dc4936862f08961264007814b0cfa1a3c9ba80550122106a33ec2891bfa07941d4809917ae02ec20d93d106fe138c5a3819901b619f228ed3b30c5615dc9ce88b2848318442398a15276618d4326851d0e060904a3147038c6a320228cc11117ba448a046c5250182146404693570c224c942cb839d04821c0a1b8cba706e11c0e14484710cae155ca34877316091b761bf946906e10356318905701aa3112358cf730d62092411b8f6c8d6332341188c7a8cfb2b345bb8a108caf54e49d98439273a11cc32b461ba9e2466418d83da8bff194c30b8b028bef1ac46048a0703ce276a2bfc64b1e7e0a622bec1bb125d10360dd893283eb07d479388c483eb00cc2be8f270c964244321857f218a07d48568b0b00fd07d600480330c8642442be83791e4e15fc0fa86cd1cbe17fc174837b0c72016c32085f70c3618c4206826521223abc0e182bd15da26244f080130cfa07a46d781171d8208c475f461b8d9a12640af8aed1312070c4f081e9034e24ca2fbc5ff2122138c04fc103013d15fe2be8379057a00cc1bd80092122070c75788490fc62624124823d189a30b408b8c168afb0f6c18142ef8fbe21fa133c8b9117e22b445b88bb11861b242408f1282e3074c0b882671d261d642bb826284cf3a4c0b884c323ae074c2be82ef2566099c30b457d898605c40e991d707764a1c30885f70c3237f458d81990d1607fa261c24f28d505c60b892b1049e11f6a9c8b0482e318cc74992b12676093c015857723ae49649b4926d0796542c85a82cb098605c4321416582ca0fa42018c58889b0c9455543d584a209d436e943085ff4944316804c856f028430d42978162115a10fc3e508f905261b1929a8253018c97f41138f92415a047c6391bad01fe1a4807f0226023c17f857502520a5a047c21f0692044c03f8749011e05243a6820122ee075c2da4149aa1a18ac094408f87b6023a089c34900fe044c17a81290aea15fc3a48ceb069201fc08981290aea0522094cc970899044e442807f0c721d2402d81130b3a4d74257825282271d24442821f00fe0f6c09484af06060de400486390c6215f40b981c30d7a0adc15e83d5022a10343ef8112881b16bc70543d586f215f41ea840d00120af431c817303861c0c089c11311151c0e15e863904a61f7a1eac55316a204c215bc6390c621604793821b0b6e17ec2ab898d03860aca14bc59d26ba198c10d421f85ee0be4176807f110a14049868f0c834325f44c1897b130e1ffc4c041659dfa0fdc62b407f80fe0bac17a8171069218e40a4913b237e0adc1e6414980b604a619286bc80ff0d243a4807f06f614ec8d2411390921f8c4ab811319ce3b741368ec4822710241f78c8704da31aa03fc05b110a070c3a48863029205c431c821f00120c941d484b7095e03fc426807f157e186430886310bca538c89581151946107c2ea8bb9114e059442f8f0710e6234493a407f864a00240e1863929ba01fc08981292a721c0c0b18b73114e05941ea885e82cb070c42488af11fe16ec4804129864a01fca6e8165172e06840944165838605944538936843f238c19241db8ae22c8a0a4c1710692)) (q (ReplayFast.packedGroup 6 0x13f41e841978c561654262416d94f2136a0aacceb079d052665088f51df504ce7938220820b226445181e7110d015e02b810526ba02ec36b875b0c6a30d45d190b517560cc49fe841a820b18d408285750176074491c93cf168a4c42082d0b7017702ec3208b04817704142cc857b1cbe015c3208033043a02ea092c03306810416320898a81770d2c11340b7871a0cca02bc0b70c8218d42ce85991cbe3624208862b0c5a327c8258c352932031c0678057109a0d1c3669049033202e44d2822d260205546e840b781761e0c05d80b7186a2e8c9e940bb816e30d42cb80b720920eec4a28b4503a607541e28c35012a001c9ae86410c6a1e841a5810528ee35e430480ba820b190482480b7077625141a587a1000e4d741f380bb81762bda05bc635016e16542088196817702ec00640d59f2a40842d39010817f3e5c2d29012817739fc72240b7800e02dc3ad91d7003e4d7432086cd209202542f584390d9a1e8457b800d0886267c1058a5c816f190405b810d069102de3209049003e001c1a4910f069644f45d5803322ea0ccc5ec838c816711d49a040af8bb20992052c50b087d003614d800c8073118422483e50071028e56985bd15a10276284853b048d0036767800d038d00fe06390b88073028c3e2806c805f1a7c0a2400d8176003414d8ece801b003401f862d17b602dc63c80a51ef200bc1898e31024a04646dd84bb015d00be0528f79012a2c6c7b589911a6602dc63c803f0c5e14447bf8bdb013a19ac36a802f088211147be839d10e64e7474885c900721e5c0b78dbb0196008c64081df1e4a4a447b34039807e09ac139826f1e4a3d9c0ea8ba704c100be288809d0cda19e4012803f0c5e026c5ed8625005e01b4135826f00723c940b48f671d2207548d5826102de2e9c1e082cb179236ea052c09516363dac4c88d33016e31e401f862f0a223dfc04d8bdb0892029474880b323ba18940b7826b04e636ec79280cb190246ac1c98589076d02ce04a89911a6602dc63c8b1b1ed6003401f862d0c5e2f6c1898e31023236ec77c80cb016609ac139826f1e4a3d9c0ea8c8120d209841ff84c281673dfc2248254814b02544c88d331efe112458d8f6b016e31e400680390f0e19dc3858ef9042a142c05f4039807e18b43178bdb04d609bc01c400d9efe13240068f79014a02cc63c8b110cd61c3c5c28f7a817f211c7be40a5814a02ce7bd800d1ef202c469980311efe11242648b850e221c8433c816c814b00347bc8f7f1ef6029426b8f81076a02cc69940a5899200347bc8f7f18f23dec5c287110cf2025437e89911a6611241cd400d9efe06a4006403986ce3d9a006c4c9007e3dfc00680391f02135c7bd8e31014a431463c933920ba041474883630292152c1c640a5a18a00fc63c81191b76032c25d80f505960b241c54039801a138c01f862f09be00fc317832701a250fa006c4c9007e18b431785111efe02545ed8f77016634cc0528ecf016e2c6c63c8f6b053e00347c08039035e06cc7488e311ef602fc04e866b0e1e0f6440383931efa21cc06a8441049502fe09992031b760b448fb403998f200947b5805f0a22026c4e3884e801b3ddc04a80a51d9e2c6c7b5829f016634cc05b8c79004a00e402f84c9007e144404d84d71ef638c40d9800d0d1a213c08c87192a0636ec40381d5019631147be40a5814a31e405f90c51f0102960528f7e81673dfc05880b318f23b3c052c1bd014a3dea0d4c4611ef500fe0d88d33007e3e0405981a8836300fc7c08f7f03623de410f83b51ef5087e0d88f790542025415b8ecf16363dac10f8c79007e3e042888f7f013a1894335867504d609cc137870b0e6e3c947b390f920de3e1c2e485d9072e3df20d8c2a1012a0adc7678b1b1ed6087c63c803f1f0214447bf8407013a189433a826b04e609bc39b8f251ece43e48378f870bb206c422f8f7c880f0a8404a80bb056e3b3c58d821f18f200fc7c08f7f17b604940998dbb2946031c26c913b1902092c7bd42a1812a02ec15b8ecf16363dac10f8c790a223dfc220844508923df47bc839d299653ac2e484231f0e11941508407013a19ac38f85ec880f087c63c803f1f022f6c09281331b76101c06387088847110405d8f7f088a3df40608bdb264d101e0638518856f00fc05f8f80843f3dfc05b8ecf007e06f62b48f8082db02c469980b71d9e42046dd809b00da06f40b4816d0a1611bc74841a99d9e02fe2b48f7e807f02ec7bf809b1ef600fc23080bf1a660adc05b8ecf080e3de4224803103523ddc7c2821f0e661cc438987210cf22e142dc81bd0992398c2858ba0835302dc76780b91ed6017c2888f7f01360a7c0d48682880f431415bc0bf1a663dfc7bd8461012a31e414d8ecf16363dac15b81b08737009404d90c700d9092e7b58f250496447c01742b7812a02fc14d8ecf16363dac63c8d330a2223fc22080bb017e34cc7bf84451efa11247bc839d10e63a44a6580c1012a3dec14d8ecf16363dac230803f056e155c6c5909b0c86270215bcbdb09ae18c471885d5035a1abc7c3429b8ad63dfa0dec09b210201b43fc88ea817f02ec28880b1016a02cc63c8f6b037a02fc5c58f84817f3dfc05d8f7b016231e40598ecf014a02d47b580950cd619cc38f86e71f0a426c3ce8f770aae193c7c38e63017d029626484d7014a) (q (ReplayFast.packedGroup 6 0xcc62b784b303d616f4978427f8eaa0f2412a845484df038c0f582e704fe187437840938b6653640494131931204c413787a106620d1c4c686a912fa3c9c7848975103201ba1a3c3310f4213244c6887f12fa32949b88974866350dc4b0426f931204c4264826f0a02190c31983411cd2425c30c912b212628ec6f187a30b2a0be431880d7033109be4c48131201a23ec2718643066a25f4264887f04ae0d1a098c4c909fa09bc27e805b12f2190c098859d0b2e18ac2bd814f2a624404a86414f838640341fe4131931a13f40a783310af608742bb83c90c86132402d8979291e10143088131103e535c25c9444826318b419980b316fe26042a18130866312bca4786331875053e4bc948f262215d479387ad2a7a17cc1d489a1137e0cc40a789b2868f4c1406f892484ab095469441299a62397a01ec03d02510c462dd8310864f122c19343459a8a46ba19ec58116dd020e31a808286730df474743318c6e1002196c37d099d03b618d80ec864f007c218403989ee37fa018c03100710c4e06e877e861315d431a927109260b443b94301867e4b7c03f42fb823239aa178c48b0a72152431b879f0faa0574618809885b718d42bb85f506010b0e1f185bf0096016c64242ad8c061f320d7c8630c8505be1c482d1171247f442a40a18aee516c28f8437012a200a01ac1ed0ae20b1412891092072103c37786e9006a1b7c3be86f9269209d42e785d3236a02840b78447055a11ac0d786c6856f09443d0910d0cfa1e5437442a785b60f72150d1fd11510a7e972952928e1027604e81c28537392464a81191b9909ce691883a800b37840028d7e84df190c03f834084970d2c72041798d52244209fc6030749019e27e813f15ca13f4582824b09fa00cc507806703ca36249c48aee80cf13f4019834b09fa09bc58f81c30f4200cc507893501ba0b9c6ce86f109761ae477481791dda019c2248b0d1575092e27e80330916092c27b863710fa00aca9882730f420a6c66e94e306963cd414f82a10f7a3c9c17d42a195fa0bc453f429f891614cca6b94a30a5e1bdc2f78e052a72532a14dc4fd091618dc13d8033068a081c1c582530612294a139d53110fa13f4019885e849713f4580413f89fa2c0409f84fd160a54e427e8f2715ee3fcc20f850b09ee18dc57e857315b212142a1863b23ca0b04a0e93311af504fe27e8273027e2bf427e84f705362c1428586370bea2b6452985430dc6194ca988727070211ec49a413f89fa04fc26584fd160904fe27e8b0504de0ce428584f709fa092c5a6854320fe11a43a3894f0dd61d3c43e953116d204fc0f689ec8497142c13784f709fa092c1a98af7053e121456c429f8bea0b0c14f8b490c1626aa14fd07f067a1d1c2b6874f069a1772139c4f709fa2b6427e8273053701f4507427384e6172428584fd085a24d4813953110fa00ac3a989e315de29fc3be8cc684e7150c242850b04de13dc27e80dd08d21e845828a53122a288453f426f89fa231a12ac0431c05092e2bb94ae848f0d2c2e6406f8ffa0e2416880d3066615dc5dd806e81a74da41c482d107561a3c069931c845b122c92c421f98b2083608b8c3882430484479410785a2041a0efc57328f629fa0b5d4630b31010e1068535045a077c282820728c618d49ab804302d600dc296922106ba0d640a5865526ba092a0b5c53503be0834282816b0c3224fc22c416b8a6a077c106822d0a0a081c9ab8043216a10a448d8b9f040e51a483786dd02d64f3448c41df83be010c0ef825503be087c29a822d0a5a1664308916100dd087e29a81df0d32298472f822d041a087c12383c904de092c6ad85cd24960d2a137c1df133614d431a8e5f045a0834214803712362e7c48c82d10712194c5bc8370848f077c4cd853526ae397c116820d2442339422d8429006e246c04c940504c64ed210fc53503be397c11692c7043e091c12ac15d16e9091e0ef8a611cbe083429a89170712092a10fc635006e2e7ca7841df8a6a08b40ef8255043e10ac01b891b173e091c137827305a253c48cc861084e7091c01b8b9f04a509be29a822d041a17dc29a81df04aa087c11680370856246c5cf8429041a093c137829b122e0e2404c845b0c321d1405c8557053e0c8426f8bf304e50a7e3d08ec3044e403214dc53503be095410f822d006e10ac48d861122c20dc2139c1a7126d09be10f842922a60262082c6bf02090966a6b8bbb23f1095636583950d81092e22c9405090d091e324862906dd07861a5832c83bf14d410f842f03c2077a116c639270107861af85250c9a18e401b41df841a087c217826303c2077c2158535045a2e7c12386110c9e0dac3248630848f083410f842f04c610a448c81e1041a1f4c2da422d916600dc3139380843f1f2c106821f129601e68a98078843f1f2c3138f4b041a14d48a98486841b14d41ba821f0c9a0064106822d05310836106853506ea193410f8247050a1f2a123c01906ea0a54116c07512e21852106c3750a6a10a4116864d0032026403a820c845b10a41ba8099142a01d414c853526ae0424832421f843e14d41ba93b90a51087e1ad8109006d08361ba829508b6096462241d582b614dc91f88550c5200644c994b722c21852075cd5d079203aa0dec095128e0afa0d9c38905a208320d8c969054e090c50e41a9879a) (ReplayFast.packedGroup 6 0x97a11fc1ab00b6097c3a4805b029e0bac17c82f50356220c00a823f03f6475c15e8275143e093c90181c30fc621fc151c8ad115509d63a4801505d602a40d591d7110601fc13a85751c0d09d631c82750c6106ae441874900fe00cc054803d0c7206ac1758367237d09d626985e8835700cc05488830e9201fc1388221218a00f400a8639035644ec13a82f7079646fca4581c302920a6e45685ca8293070c0a44275802a00241818eaf06f60de40e182bd0fc60bba0d5c0330152220c3a4807f04e20884862803d002a18b417682cf2246166407283d306d209d40d582bd048220c445642758fbe0a6c43f4271806600f431c83db0e520f3c9ae93cd029e198c4504267802a26220d5c0152079069ea9182bc829f00cc19f90ba81b7016c82486411df1036600a8f3e815703948df8324815342440194045918a005679386190e92053c01982750c824f9413883e321220cfc1b98eaf067654e413282f70c96088406c81c3002a01141c585e90c222f5c2f29517082e0ea4055844108b2107c10a8a3f17e202a406d85cb11f5036e5be871d068e49d2055c27500660cec3a4814f27ca2f5c20b827121220cfc1b98eaf2a72099417b8221007a03640e18015008a45f40af80ab11a6036c1ad40ab80661d2406c909103860cfc0a783731d5e0cec1c58015007a09d432093e517ae105c8be815f17e254e413282710bd2532c055854107c60bdc11084e3008a255c806826711f6179c1ae874b034e06ac2e28d0284eb00cc8488749067e053c17495390c9600f400a863900fe039441f8a352666186481f832519c20f4a0a7c14f04e30ceca27414f8c72053c32641db854a224a0e7c1cf03b63b3411e8ed883b708ac1128ee6839f3b0475f82311d91053e06c804500661d24848803d102a0ceca9c833f04c6073c320827110520cec019953901b201143a49091007a205413181cf04e20cfc320811527ca08840e184e3002a14d413a830305820b3c0af861917ae076c2e588d30e3a0d1c424814e84eb00540199539067614d413181cf0e92424401e863905da014c6eb841684e300cc3a49091007a0cec00a80d9008a002418b80531886010c67841cf8676005406c804500661d2419f807f039e002418b91251c75073e00a80e500661d2419f9091007a03640e18eaf0bd2247430c903f064a0904306900d16fa229c2e0834c807b0cfc85684f900fd005630c878900661d2484880450b3a431419f8e5f044216642bd862d0ada03640e1923304c61864157861117ee179404d80b506023abc1c585e9007a00542e5871d01b622c444982510b9e1e0437082751ed208ac1148c8881b7172c2be8849067208ac2d2823718d500560e1858910fe40344248bff0482171c3ba877118a2313c62c90df0546073c00a403d8b3a1664316857b06024314271856d0386397c919833f05ee3a1493c91a5147e2fc4a15803d0d32036c0a4c979201a090206dc0db0b3a0ea40e185cb0e3a0d7c2be8149058609c44e8435f916222e41af84aa807b167486283a909c616642b681c31cbe48cc2c48d8d07c6190401e887f118622c42e594d1117241dc1afc73f0efa173c1288892807b070c01e85cb02920ce613882a583762422138c271023e31d458c8c62829315f41058e10807b545c0e1900d12ae0d742f3803d0ee2171c74f81491e2e1714630403d8ebe00f41528eda86030dcc004836f05b73a1455140d9808a28ec06c426790fe260c12b897b12fe25bc4be83b3094d076e4c1898712f625fc4c2897d0766076a0b2c84b02cd03660b2861906f601141818009006652e406c929b11b244ac0cc416586f600cc31c864d0a761d2419f94b901b230fc1768dd72a72014c127838b02ca511206cc04501b21e2419c41a197ee18420b2c6411ded0366019804506f628ec3a4833f02663c9ca5c8c3f2a6200241818cd51c160b0416682cf13ea179476b9123038e1b3406c864102ca068442485cb19ce158c55985bd156a2bcc56f87ff15890596320826681b300cc3a481c7067e011403f80e50a9e03640aac2b310fd03661e9884901b205942e5860081b3339c20483fb119e307a022c03301b21d2419f830100fe212c175805b02aa0be461f8619064a37f445a80e5212207f416d8405049e3abc0228a988603425c0aac0d9187e1d2417582f500660cfc31c913b060242443209539035218440fe85fd2972093c66b40d98e920bac17a8033067e18e406c913b06be01fc0aa83678b2a309a1afc0330e9203641ac863905ea193429a89270c8218645cc93e502262854100435d86ba117c8c9435d9e0a119c78740a9835653fc3d28cfd1a061184054944a86b318e4175913b05ea0c0484890ad035207ec2ca91a5002e14fa180c301079503660e180d9127e186206cc0d9212e0d621adc641118621fc43788710b7a053a1acc0330e920cfc90182eb05ea18e403f8a351c764b7ca9c933308ae0d4e29f91a481b303643a482f505d60dbc83995390676098a06cd09701b10a0e7808e591bba3ac47d28d5f05063ef21a3d00d16fa16f449741659c26315c08c8da0829f21b4437886b0b5a21a206cc74905f200cc02d8347102242443a482f900660cfc757814f01b20d342e08b7d02c90d36424886481b3165c06c8c34868f00cc3a482eb05f20cfc072909103f63abc2cb80d91a49))))) (q (q (q (ReplayFast.packedGroup 6 0x45686b88b0817702ec089c01f003a18d42ca88768213043416a801d049503a6086921101d213dc27d807d01f103a600f80e90f32359a081d2df069503a624a82d50c6a03a43ad93cd29e103a608680e917e64842074c10d24220cfc8a540db8c6a1e9c2ca80408143262c5078afd03be278a046c05701d202340508f27001216642bd83a107964b7c06d40a1946a002431a85950c324f3c50a82f328dd0236074859d011a2e74050408d8b3a3c9c08180e9146a015c004808d0212186450a946903c1042630c810900120e24281935701d2167451a8635142a42d4a3a946301fe346429f84891901023679386350c224b7c08a808c8213167479380e900ae18d40898e3b0142042430892df011b165c92c808d01661382084cf270206002412381131c7628d4074859d014210ec08481e300120524a318e3d0c322c6c05a80f502f9052651a8137142a166c0388e36814300242bb81bf0f7a362c13e80a082273c9c0818113022b0434321909106420c74411411380ae016c004834b00ae1e846c78aa8821315e4a3f4103843a42dc67240ff82ce453c0af40e983c628d402b95391a46186405a85eb079203fc21f92f501d103fe248854b035e51ca074cd23146a54e40f18619016a17ac1e483a9001218f458d8bd71e4e015c3d0814901d203fc45a89d113fa248c54d81e709e217c207fc5bf111e0902074ca350c323c9c02b8d2317ae0524004953903c602d42f583c901f21e9c40c8b1b055e18f431a87a101d2196445288610f0a142403781af02c6197461a93fd1092227c28e88b081d3052400487a1115e36b46e98bc120de081438e81db0696370c069825114dd036e1a5886680af1904004834b00ad036607c86cd20965222055c0f901ea40dca3140a98376288a049c1eb07660b8c37786f10ece2222047d0650c09020e10583370019011606f889e806703849d44015871234443fe4013891617bc498852e801f175c3044009802a00cc44180090c8204544c480450026020c110800f1cd22bb456b8a5115ea16f41f0400f9106020c11080151312003c0548749066a0af43ef8b8d218a167404740838026003c51d8092802700544c4800f006602a43a4803d1106070c04188ad0b9603640094093802a00cc0548749007a220c00781f50126002432084e30156093c564860710ba1cfc39c877d0df22bb457d8a5113c229f4163829e815707d407482ed012600cc00a86391062181c6388dfb209e1f845648ad715722bb45288afb0c7e29f204fcf411ede08ac73a4083844207d4338821a80271f7c82581ce801f00cc44187490012190408a82f9001e004c00a81fd057a053c4c48083037203fa041c015118a00cc3a480090c82004c00a800f03fa0af40a789891156071c441811505f20bac0fd809f01063be456b8a51020202aa041c159010502ae00a8989013e004c0198749001e07f415e814f05f2220c0048641022a17a4a078103192639c204fc0130e92005400781fd057a053c0e182a31311004e00781fb0e92053c17582f90066220c05480090c82045400a90c52092475c9ae80951c0e392c5ec8082801f220c31c8013008e003c8d58c970e920cd444180151312023e57a8aed14a209344f0400f811e02a400990c5001200cc3a4909f012a41ac82586cd029e0bac17c82f51106190408a803d002a07dc04f810909ce003c06d8989115a02ac5ec8c770c122bd457685bd17f902ae00a8e0b264a23145648ab9015624ca06dc63917d21934446851b0bd1027e04780a90026431400480330e92427c04a906b0d9a0bac44186410c72335c06d8be90ca2507414b809e8157037c340409f815200cc3a480090c8200f42718015013d023e0548013001200cc3a4904b0d9a0be417a8641007a220c31c8199034614dc089944504024a2434e40138e920bac17c82f5015200cc0048641007a220c31c80ab2276023c00988310a7a4cec1c391ab0d12126c29185e8802702ac01980a90e9200f4175808f02ca04240e188830012190408a82f9008a053c00a801311ba457c2a888ad02061eca009c0330e92070c44180a90012190408a803d201a004a0b2c0330e92220c0048641002a0af40a782f9022a099c0e180ff91ba2312055c4170011004e12b88fb0ab625f2004c03301521d2401e863900120bac02d80ab11061d2403f800905d6016c00a8367064a2a9a004c0ff0c5a166401988830e9203fc17681f504420ba416782cd0152002475781ab055e00f400a82dd01ca0da411f81650386057c44886cd10f60a641308aed0506004c1d8890a82cb08fc441874901fe0bb40fa801501ca0da4019822105d20b3c00481ab055e01fc054803d00b6059434487df0a7a18044ce9002847f220c3a480ff05da07d400a80e506d200cc11082e9059e02a40048eaf03560abc03f803d218a0f4c3ef886310fe059c42481c31caa1a2207fc0330e9202a401e863901fe46fc19780ff910606ac157805b01fe4df415240ff8e9202a4019805b110601fc0d582af007a18e4138913b04421f7c07f830306f6052207fc66300b61a2c0a4400983560abc441874900fe00cc054803d06e60b2c00491251c7608fc9198a3b1dc2310c07f859d092e114c1e5423f80b602a43a482cb006600f431c80aa835709d411f81ab0b390a9611087df1476052213ac05b0356) (ReplayFast.packedGroup 6 0x2c328883c803f04ec555400b80ee0204000863300c2017c0318831001611c49fc948d0aa2155400f93310206059c3d08cff1a024edc18c8652801718cc0618167253619fc00e8631010a15442aa80e90012002a042c05f00ca018c69f84750eba02144154081a88e01dc0008633010220f447c92d5084e097404e8363147d02761c290a1154a1d8c99291af08290206000805f0102000c03b806500c634fc061836504ba20f4061837d0c660184032805f00c6511432a86530a82179432681811a3e02743df87b920621f0a04ec06500be045c0978cf309ae35a2040c0810002027406140859ada087469a408180ee00041be811d010223e40428357087a0e8c9b4838f013a067c8b1853b279102760c387e4810b11cc1c290a108662a84056408181020214043805f00c610ec21b945d070a2fa404e90a104ba160c9b490bb20d628fc60192031a5e33b48c2921d1a750476030805f00c62c848b58cff04ba10ea03bc5370fc900061be863326f6000441e80092a62002e40d882500c2019491287f10eae1c049b38808800320f408e807100ee0df4135808100160004043806100ca018c42a813f02a64b5474e8285050205247458e5f1d4a16241118e95044a07cc36186e48293047441e81530292053c576415380e217442a68098829f01c409f80772a62053a09fd25105b204fa0a7c817104a206c3ff882e829301c403b837d00c2019403181d50f6a4b5474e8281165d048686087c109c104760c587e4820f0384278924681e316947ec40d199ce235202cc0e901a2016407885448207002415340f1826e249ca9880d10e0e03a401c805901e21e841a481030f6a041c08e854702c2039411994dd1c1104760688b150831041e09b805901a203c4081810704ba49441b683611a19041e9cc925105b2448a081c27b1c7503c631b848901a211dc82b80f10a66531c5b18d5a81e3034402c825d0f9e10642f0916109ba05b417f40e989f2410400480590681034602c80d109f200246da40d1aa6200e402c813709120d240e180d12406040c078951301920e64074805b0259040e09b892681e304dca89816081a318dc24494c700b200e409b9197163e070c1a487a1073203a477589e700b64db45ae4039807219045e880590fb213dc244871724ca123c2aa40bba26a0a6201cd531238e02ec0788e2900720f1c09b805906921e841dc84f7091218dc0e18b1f1dde041c25e8d9d02062c1466a8dd916e603a444e811d20ae03cc70780d10045040e58f81c3026e2e9c08187b502be18c2081c3490f422554707811d118d03c658080bb8176016472b40bb817601640fb8039077233640788dde817704dc05d805901e313dc44240e986921e840e18121163e3baa01cc059007102ee27b849f05f902760108585013902b610181d7013b096c0b14059a5be01f424486370206302ca988059013a13dc0ac8489015a12fc1dc80e90292471c0818159026e122431b815f257d02b602c809d09ee471c0a48137091218dc29984bd01e20aac26d9175268d027627b91c7020605640a48137091218dc0b28df3257e188c05d8ccb02bd016608192df026e02b43d0848900b2543492e809d163e2bbca8e8ee91de6162c761405980b2056405684890c6e041c25b929702a504367778aa91de6102c62a4107826e4bca02cc137124e040c96f8a43020605640a48637257e3a1c09b8059064902b60568159029d03a62448637257e38cc42d80e8815b04dc08192df02b2122431b810d015a12ec02c92bf227638cc01192c503ba33bc0cd83df0f0a265445a85cb28fa04e42b48cbe815b54c40a48137091218dc056892701e31c3408740adaa62043409b80ad23be03c2056c159257e04340818149091218dc19190c9020e4d3c056853324ee0964962933124b6336412a85b717ca0bc43f34103820605f408682f30b3905f609b8159257e327c0be84b726ad05f62ce810383fa040c0ac92bf0af612249e685790c6e0fe20afc5870cb61c320acc15f05aa0b240be81591be61fb4078417d82be0b54164848909f24d1492e4159835654c4164814905a2016c0af81a502b205f20d5c15f02b20b5416982c90c5a304c01180f128fe145421581c482bf057c24482d305aa008c26f831d06520b241dc81ab0f4206bc8d7805b2a060fd44bc41af82be122416982d50046137c18e832905920ee40d587a1235e40fc1fa822712f106ae16a82f282bf18dc09b885882b354c40e1414982b20b540a4815f2a6203c20b1c5df1286178a0afd53102b20b4c16a813702c6008c0d7816505a205243d083270386057c58f81aa835f122427c8baf0c8906ae02c824082cb0ee46f9416382b218b40a481630b2e0b4c101416382b20b4c16a814905e6080a0acc159257e05242bb8585040505660b28159026e122431b87230cba216424485ef1826543423b816282fb1e840af8b1f07f9059695f85830b0a0594086802282cb327c95f4115822a227a0acc159091218dc391415f962e22d450b8a830e0624ea0acc10d029f4afc64f81370c6e38e20a4c1490912265c2c1858519b10526004813708ba2c12084c9a51b3902ee24a810d09c202ec04a8947029102ee04c8d67017613dc8be84fb021a03a432e849509c2053c0a4815900123c9c08441598f621f220a7c0b50c3205266b384fb1601)) (q (ReplayFast.packedGroup 6 0x3c9c57b878f001a262c1058a5280df16fc57b403590a6186405c80a1011a02bc92590910186002430c82af1e4e54e43d0806f09c6105c1d480b302d615b401a887f1186227c458851d058a225444b8b23113502160988964806b002405787a1014254e4046924b2122138c061806f082e0ea45cc80b302d615b4a3193e50c322c6c15786110bca0f8c0728a0b006a25844ff882d0b96021446689f881cb03944ea8a71158e14744be40e581c22ddc2d482c5139e079c4ba40b3811a02bc050924b1e4e0024574909101864f9430c8b1b055e01bc30895390f4234f4088882301ea520c05981e501ca034407f856b0ac2317a07fc56b0ac236aa072c8c3113e22c447188928143002406182470c2254e40048f2715ee1e842f280a08187072c19540c18262268a005c643001502be0618489011a03fc96f80af2a821c5a057c0e50186002404680af0912188c1a1930100b6070c58f810c815f0024061808d068654e406084890c6a3c9c42680e501fe231c02d80af0d5a19541c5824f03862c7c2e5898a815f02bc849811b2a06514a07fc0c30912002431a8a5e81cb030c244863501763622061c61901860f1c84b40c381862aa428381c081870304a9c8635215a3c9c2029091291e030c29d80e50b321674315857b0976184446585fd0c3253c458d903f0c8651142a8881f02aa03a4159897881d30344424824108120fbc1068c2081cb14ec9ab86430c6a03945a180ba81cb14ec2cb857b032e4e7c30c40c3a12218d406191a5096e12b405d859c8193150c3d940c3a1223c9c004863506fe030c5a194f100de4f42061c6350b2e167431580ba818354e4004892701d609fc1bf40bb8012297a02bc9d70dea29ca01ac0091406015c4fe4001800200d2058c001220502be09688c680fb50dc03e4093876607ac3d080930c3e18842c993bb095102b623a855680eb12449e6407195e236e4566403b80122814321833515c654e401d80af0b7602b403880090eee01d43b586f3221229d412782e71256037445e40af95be02b63218ae30c6642cc2fc93c72a4d01d69738b5713d21b4c4d7407195c601c42c493e5001228546c58a150132185403a821704221b12038c071288a2b8c01d80090c860d0418f882701622b8c0048341002a1de401d80ad03d602eca9c80ae81771dac379910914e902c65158a3106222862056c9a913320c444d6407180b204dc8d2853f15c604dc51a8ae3001216247938099142a0cb40388d8b216e46bc05d829521b6161c06980ac815f504405783af165502be422941116ad02b657380a980124f4204ec4f31fed00ee5718ae72a7200ea044c49d0d9100ee573808701ca2b948568643066a2b8432086110bf200245028adf159e22f4560803b0ae64d649b8873914ea28cc00a8a4a810f2a7c042cae50012281445e90ad1582190c19a8641159e1c6c9b88a4b14ea0e24046865527ca1542040c0e105c101de30282f9233d01ce468805e80cb30cc173406380121e3a030c0090681017e2de880e801703e40e18b1f0211000603987b70002037404087f08003002c40d87dd0f6e01cc00087e91072018402f806302ee1ad435b86a10dbe019413c8239215a02a4409406580021fa402f806304ed002e3db80731072018402f80df02ee1ad439e93051042002c3208812801701cc030805f0f6e037c0bb86b30df2018c35a873d00ca4254912882509e212943108355101212ac1d68817008620ca000c0010fa2002c412883d107201dc074806100be20842a1848502ea06ec3db4077907a00243f8800b00e6206c412806100ca017c351400b907a002c00487f08017002c030805f00e601dc40483752a26206c91d80e30d6a1bb497683370fb901de41e800b101220e43198375247e200442a851b0ff901ce00087d08017000403087d1107a00243f893670dfe1ae418987b6800320e400586330002252c412400180e6200400087e9001601dc040c009107901de03080650fe200ac40d92250ea21bb44b587dc80e7190c005833f0f6e1fc40398825020e00ac40d40738b3e20f2005c83d0002002c47c807700e6195432880af071602643d0830700c2018c51f8e9b132202c405a8321063e1e2a039c077001600040398a3f289e20ca039c8f90c66018402f903304ca176c2ec94e3013203040398d0680ef002c000863300ee09942ec86510ca60e44a7140778016020447c80010c660224043805f00c601dc29282150cfe43040b3929b0a26109c264863119da03242e4853d0c9a1754001817f1a8e345c62e919b0d3501de47c80090c66017c03186550ca217941c587c10f4234ec3c9831919da18c42b685d50a264dec0c2817f0006345c08b87af11621f0c44f947b10fd002e0008633001601dc000806100ca018c74e82650fea019403080631d3a00048198e95192220ac03080651d66169475c40818c6601de0c4818b0c99002e319806500be018c69f80c304ca002c32a86530cfe21441c1400b80be01940318d3f04ca030c319826129c600741c887a10f7603fc6b58d550bea1e4c6b08cf3099a2b5a000c0770102000404280c32182002c04e84e1092a059a04ec00100be01940428081018601dc8608cf3001635ac41084cd1ac10216005808100ee0004042806300be28fc8608ced1a8604842c684cd104102160408077276e) (q (ReplayFast.packedGroup 6 0x82402e8b7b17d600645ef8249131102c63198b30803300643198b008037217c5d24019803218d431c82070bee006a056caa90d7a002c55340a1836a1334058408785ae131a03dd109116101d605f808c80ab0b448cc83ec809b26744bc403785f632fa00bc07501a9003628387848017002ca1b953d0012005c3088475006e19042ab400b80aa005c9e8800d00162ba40468635009a2104021837f01d6230492594770af602da02ac00d00162ba40468619009a459411693cd006d0036005808d002e1904006404d9a36005a01bc791002f002c0468619006e190ca1b8ae9009a01ec9ae80170aee51b430840178c32002c01b9091009a13ec02d9437002e190c574807b011a44f427c88d90c6a165c07a83cb27fa0ccc1c6933b00aa021643f80e912f101ee31a832303964eb4020404d806e50dc005804d10162062026c037286e002c40580372122002ca1b8ae90c3223643d0808d0c6a01340f2906b28c642d4088833305760e3430893f50aee475c3fd87ab075203d44c9808500ab533c43c92da809b18640059165011a013201bc619001602348b280372622475c48c40378c32002c046838f2a7a1844a36803724660154896945b00f607ec20982da806f18640058611011a0e3ca36857724660154896945b03f6519c01b83590c6a0f146918c110e99015602a844f0c8630ac9ab407ba466002c896916328b501369198918806f05c4348824e802f42d4a478d2328bd002e01b80170aee0134250800a806f186415c80170aee4ebc043859d014202b401b813719de01ec9ab40ad911654c4a2f4037802e15dc32180a10e9a00dc30c903f010e49c42ba821d2122070c159813101850286043859d002e15dc9d792710aea0874848864117321044059889d038602b405040b3802e4244043859d082219049388575043a15dc734837d006e3b5c0c980a18566041a043c6190572005c2ca909f002e021ca98857703fa00dc9d7857501420e3405980ed227a492a050c0172a6215dc01b8643212218ac32a91d50fb5021e00b85950aee18d431680a10c22507430c828b08ae0a249ab81fd006e49c42ba821d0a7e046c96f805b03860c944bc8a9d116a042446b80c9010d028600b85770c6a0ac405088412a26013430c82b901ae16540d0909f207e113206bd271021d028600b862b0c9602b429486110c3211cc50a40178b32028493886350206035c42081132122039c28086350d56005a089c59903fa4f4206bc59903fa4f4408180d70226492c08d91a48227040c2cc8597022609cc0734103a34a165c25b909081af54c42cc81fd27a2222c07385990c6a492c18a86ab0c320ae4145863124c6035c8aa40e78b32165c0fe92710c6a1904848925920ea190c1a080e7006e024427040e78082039c18e935e81e318ec1de40ed8af220ea026c635247e01342bb800b001207f4a1b8a3b1b462a8c1c79162809b16642cb81fd001603b4227804c81870cec56d40bf806e002c1c58be2806f030c01b800c80eb02fc2d185a11f1d00de061803701e215d488b80750aa903c6061800b006e49c407880b7a122190c10e84d7016e0d02078cb050187002c9d780ad01861e2414840c381860a2c30c40c380164ebc3c680ad826e0cec00640a18512186201bc33b001a2c14320864306822eac18d94bf01861862005c33b001600dc184818308ea184201bc33b001600360568610801749c431a800d05a2002c020913d18690036005833b06ea00342cc862b0c5a22da006c00b067618641ba827d061618bc270838f24060db2005c103006e002c9ae8103006e002c050811d0242523c9e89301068613fc3f98af7001a03c47f4412186ea166415a8c06823b028419d838e8143040c2cb833b01420e7c9b48b0481430b442cc863503f2028483180d71875028615a8598801749c410e9271043616642cb92710c6a1e8416893cd19ea149c5e580d711162ed4872800a806f040c2cb83bb0b320dd401b8315174e055c15a836e806f040ca578759006e49c418a811d0142043208ec15d1a29043619d8b048207040c2ba833b160a16c49e84107826225fa081c33b0206041c2ba8095038e0dd43168c3502ae0dbc15a8619103241ac159898c820f00dc19d8103071e041c04a81c70c6a48fc3d085750c5a18ac1ba927129e204341a5824b27320dbc82482b5044e40345a98ef0821b043408dd0ad173214fa086c0952092424431a85750c5653c40e3924b096e0c94084c979150222d446b87b2820f0dd431685750c5649c4a89853102ba535c18a924b0495040e2ba833b030503063f782e4810b138c06080850be204c447e40ffa6e201ca076c577167209743488ba324d903961c48656818706f43c840b38c8618d405990a7068102ce29e864300aa0d043488e6927cd02861ba835280e72b24566807301522b2a039c97d00e62b0c566833b006901ce5668009140207ac3d080a1158a01cc2de897c80e701cc52380a1158a15bc566858f00121dac9358a0080e72b2c3d080a1158a50dc4be8a0100be1dac379910914e201cc566837505a20284187838910aa1ff484880ed17760cca039d43714021e840508ac500e625f402f876b0de64424538824f0d520b9a039c0b3159625f4a1b8a0101422b143d0807314e102ce0df8acc81433c9c566408d806a00241a086430186) (ReplayFast.packedGroup 6 0x3c9c422860f0b25010e04680590fde186458d8009018200d43d0865502460c7c0214123840e190c42f865e8087186404680590fde19545eb80c1006a00241038b1b2a720abc3d080e723aa048c71d90910a020494159820710fe010c4b080e100e5048e0468059006a0024103870481cf081c321822712ee2bf442f896d11c6257a046c33b0c320024046820701ce3c9c11082bb01720d04321812281cf54e41278f27006a0e2416887fd0ca605bc325861902c6007407387d3176a04fc29181b281cf0e24a139539013202d4004802104aa116405c85cd04be46b407383d082c70e24a1395390ffa186404c80b905a23c9c10e82630666245c5dd815d88361e14056405980124f4402c4125aa72002c793800902fe42e420b410f8ed21a044e940f1820e080a06bc1ed22121bbc374877d0df20b1414f407581e22b62031c54b0075016600480592a7201d202cc00915de06d45778f2715ee01643778767149a49fa02cc009141e2bbc03187a109660162031c97700c6442202cd1091481010e2fb8db30ad6365a01ccb0516020024507803903da0cec4f14039960a2c04a9c8afd160a00249808b010086283c01c80ad13161704a97926914a60b0441a81e12166046c10e4043960a2c04021953915f9010e53f8b050012283c580804315ee42cc1c080590df61bb40d24059960a00245078a7f058a51c40cb89e280872c140048a0f058a00e405685bb260249a201cc1bf16022c140048a0f17aa2bdc2b7803900762e7442b854b19a22bf42f28381008629fc162835104a2278c02c8137159606040b18abb12c624d2021cafd160a0024507815d00860c34087893480732f5457b8b050012283c01c877b0eca06aa01ccb01160a18442f2812515fa2f5457b8009141e06fc744841f007229fc98081ae8073035c5808b050c2218640928afd00722b2c0048a0f037e02c449a84d10752115c05a8bf6824b19a458240d780722b2c5ea8af70ade2c140048a0f037e3aa42c981c1246d00e65828009160228d40df858900ce00e424480d7164a2aec092887502da2bf42108f5b0aba3d72092cb050912002401c858900ce2c9406b850b160206fc0e28173024a018c7a685671e9d0716582854101ae2aec0048bd515ee283c0df8afd0842071493f87610ed6425437993012782143a0e2cbd5149d070607088c6837f2c1400481b5a712283a0d7d1090dde1d9c0d5c05f131503c60f681ab00be269c2b780f10dd24ab488441ab85ba1dac37981a5a60244220cbc6131609064e23c80ac83170b642c841838bf618420b5c8d90c3104ce004834a821f3aa42688aca81e748ac01d40e5891600ea06ec6d1007502ee087816a814717bc01d40839d2e3aac1178c4a80f302a432a8319063e54e41f1800b0c32236481f825f095e03cc1594069875a02b202bc0df260a13a44a840138a6e004c0cc4015879e42e42bb811c80031e8456c818b15a22b5c000897f00ae2924a1b8a0300d2028c56d807915aa09145398043002901e656b953915b501a60348ad680af060c4bf8ad715b60b741838f2702662b4c1a08082800325fc56b807915aa17cc56980bb140600040c58ad103d60cc402f8a490ed61bcc884805715b501e605d8a030002275c0c58ad115ae01a4569897f01460cc41228a4914e62b6c1ba80e5061d01a67938ada8003060c16e818b15a2280c56b80dd0be62b542b8826b103a081c034824f14e6000415b8ada80d3062c56881ed15ae09ac55789290386534403480791a250376135818b15a22b645698193149250dc501897f0bee1b4c3b586f322120b9c56d8a73194a24a406e88ba8327062c5688ad30ade064c051897e8327062c56880bb140607b4978940683172b640058ad68307280c05dc00915b5006600c80ba80ab006402a4181803221020bfc0191a4102ae00c80aa81e70064079417d80320a820b7c01902dd05de00c861a82eb006436c4041803201020b9c0190dc505c600c87c682d70064275416580322dca0b1c01926f5058600c8d7282bf00640b9415d8032210a0acc019120d055e00c91be81230064048414b8032052a0aac0191795054e00c9198829f006461d4149803253ba09fc01929e104ee00c94e2826b006452f4131803240da097c019286504b600c93ce824300648f3411d8032498a08dc01903b1044e00c90ae82230064129410f80324a5a086c019051d042600c913a820f006482b410380321932076c0190c61039e856834a81af0f0c20b86cd1619030e27e841c817f0a741eb409d803218ac2e1406f8a6a00ea008d1d7075202b4037800b017e00443d08a8f14720b1406180d51676002c51c809d11dd03568eb92330193523c3fd40c380164f44008c577246600240fe81fb002102fe2df898880df02b423e806f131102de1e08baa816713d4056407f80fa01fa058c019267502be1d880ac80772b8c572800b15ba00ec573405d821a02ba00dd1d7089e44b200cc05d0c6a192431c8019040e48340e9869c803302fc02e80190c8e18d432486330c72006c20886190d9a0a6422d885f144e02c200dc01b016e04d426480b2816f017400c86350c9218cc31c8bd310be1b3414c401b80ba191c32486370c72036400c8649016e0a6431a86330c72006a05fc05b00b902de366805c816718cc31b904480bb017400c861880bb)))) (q (q (ReplayFast.packedGroup 6 0xc0bf807d008e2c0c00590ad279203e4a1c8cf080472ab415e821900fa355c084802301764f34832848d1dad05fe02180a9119105d69e88042809f3f2402381f310fe090c7a0804f082d049e7e281271c8503de004898c814f029c11782af03f1031e4c6806180c207ca053c211000603dc0bf942101ee05d4001800501ee05fc05381d11e5a00a4028866d0cf221fc07c80f502d2031c3678e351a6e047c0c68ed283a3087400182af03e60d046ab831b063e06f60a985fe82ff00244c68175849208ec7b040f7800a010c001817503e60be4157834501ee002c4c440f785f24874103906507a2074c98580f682eb07cc12480051f2a013e0e895150b2a04745a24005808e105a001c0431be2000c002800d001626340278c23046e090c6de91771b65013e6f88005001a26340ec906b1b9100160018df1057a0012001cdf102ea000c002c1bd1b91000e021817f045202a40ba800504d6089c2648b1b1e7e2ab415f8da71846000c04d8027115a05a41be8ca500d6198433d80d10cde013a114c175000a089c26485571bde150c114822b818207ee1be8102837b07644c44183808635c405440058086089c6f881f322be37240ec81fb131a11d40548655064200120bac043044e132400582e50306112c0ba81bc8453070ca678da6837b089c30c81bd0009089e021817f0c8200020ecc231049208f46de8c23000e36ca0cbc641008505fe6f88de103b2065c0bf8ded218a376a0fdc2af03f508960218a0d0302002c503421f82c6027e04f8f6104623cb20b1c1631f2a090c11e8c7f035f41ac04f4163845608a41128cbf20d63f22079cf2d046e3d82077d3d50085028e63f8c8f046232fa03fc07f0422016ca6781c3038d01fe021821f01de06bc27e807f02c6028c862898d1192012c079416382c6010a111c37d0ede0a62077c0ef043f010c05c87e481df03bc46482110086263402d804b01e6058e0058b0281e728444c689e503ce081c578818118e5021e043824e81cb14ec0eb80e501ce03cc9878162842f28340068a10842342b4021420d826e040a105c4cd1ec900ee060803a8397059c24a80cf09c106c60e581b1015a082a0d8ccb3195a143462340df81be06ec0d841f79e2e32fc08f8e6a82e705cc0fb41aba02206ac65f420b83aa3122017c0e1010200ba104c22f10fd080602588c883fb39840d38e6a83f7185c4c441f98c3226220fbc17f195d07d67c881a71f2907ce321804283df18ac258816080ff075c03f41e38a7a040a0aec15d08b1035e31580d717464962034c06909de0a320f0ccb1284e154a0efc54315a505f602182d106ea0024046879f0fd60e2432a865302fa15d42d7909120ca208a0d8c571076606c201dc0e7007501062bb804083b3308c6f881a11bc1075e96f804283ab32dc2868cbc836706cc576413382da4e74060803a810f0ddc29d80e701ca058c043813317cd07366f58df70a1a36520e5ccc31972312a0e3c1c71e0a3c5c0d08c5a838f071c0d380ad18c1071e62c81a51e1507160688849034a02b410f41c19686010a0dfd091008506d60d08804807b010c3219091007a0d0203fc07f173506ce0068af0835f039405c84c08317062c4c4404f87c6013a056c3ef015906ae1f580ac834f0fc405641a5881202b20d0c3f70159065e1f980ac8097012c056418b8b7e02b20c0c5c1015905fe1f480ac82e7100c05641718a1614fa0b7c50b093505b6285843c82cf142c0b3403b8a5600ea0b1c52f00750576217803a82b7148401d4133886a00ea092c54d0075048e28b803a81d3148c01d40e782b600ea06bc4990075030629b803a817314cc01d40b5892200ea050c46d0141023e17c808e806b08ec01a408d801a07ba045c00d2a9101e600581a680eb0ddc0c54059801a3332021cb05001a2c0201ac0291e3e09b40e6808a8027134c32a400d8c32023402c800d0f1200d2006d539002600ec04687a11e4e002400687890086081c84982bb017201d403c8073117e4b5c1628a7680f3002403c876d130e29ec88486ef0ece277c369803311d901e603c81eb006622c406b8892806701cc01992e080f321fc4ba82c501ae4b5c4ac4075a122138ca9c8009002600ec7938a0b140e01d4056864102e23be4159896080eb01cc24189f30b761cb2021c78915de0234a9c8afd00121e840604039864a02b2006c78900862bbc01c880d0086003402ec0670835003600680ac8087004c79390910c8654e485684f9212645940ba80ad207e154412f807909760212009c08d00b21e841838f2700121fbc021848b0a6654e403a805d0c320abc58d8bd70572040c05a8cdd027e0dfc0738133212242b427c8175015a097c25d8013010a03a403c8105042a08d42e085bf11d10176005805c818329fc4f180d7141d01d63f780988087023402c95390fde3c9c30c80c1006a010c0d08bd7016a01d410e813f00422e7c28b825f08b20f4203ac0430a96184430c808d00b20304a9c8009006a0abc2f28f2702462bdc57e8aef10be01d44fd83d5139901d653f807513c5048e004808d00b254e430c80c1006a1fbc0218bd70a9618440ae84e30c9e2c6c793850102ea049419982c104be0ea40b185f70245058e44f884912c228242de8a068247152c01a87a105be1bc43a0812300e641dc6be88e082471e8416f86ef0ece) (ReplayFast.packedGroup 6 0x84366816900aa2b5c0188f59041638b202ac5631e89010e0238067001e013c00682bd000e105c825859d194a01940e786cd00aa18ac316802100ee15ac021403184623cac69380311e5101de0db8199028e2eec10a8333070204ec08781cf060e08d403b808080ab003c023800d009e0af420b904b00ce001c65286cd00aa066410a867f074e053a03bc1171c4a08c4710405580fa0152032c1f320961b3403e8045063e18ac32a867f03320156a1093c902b1008603e85f6800f01f40e180f90042076c4308dad1b36001c11e8d96809f013c04683890ffa0dd49a78653005e03a402a404f8f42011c033807d00ee02540f2808f00e600044fc806500fa013a047c095008e01dc5b8807d008e019c07c81c3001e023c003cdad1786366c00382311b310256023806700fa01dc07c81c3001e105c04780950146366c6cb823d1b59028e00688ac812b003479f408f80fa00340f84077808e019c03b841680f301e403940818f4201f408a407981c2283203bc37d001a01f4366904b291215fc835869d131e475c86d404f8d5227e2023c05b007101160f9831f02ee194a017c1e10ca900860108073005e21943d0889f10fe079c0328001032e1e840f382e70de21d042778045117e002c462402f8f4201cc01080f9008e00bc0f382e70de2199c3a093590002065c02580b3028a2ddc0578b7d00161032017c7a1038603e40108073008e09ac63388fb005e065c000935900ca1d0c0f285f70d761a64aa6897a805f1e8403984f101021a7c0a080fb1b5a06d4017404784d61e844b081c313f213c46d68225032e000496e874314221a940068145057a011c5e1401d80de013c22c801d11f2022a03ac16701625392028c1b1034e069480490170a1a3ada022c0af0f3500863548179008a01ca00ec021003a05bc091815b08b1013e037815c806b02546a791ca802b00345064005837e001400a800300b612ec01a4015802a07cc0028003037e014402782f905da04240a84051800a016c01a403f8caa0c64076403580ea014200ac1bf000600140f9805b00ea014425d8017002a0e841df8881279100560f9805b00ea014425d8017001600540c58af4802b016c65f80150012080407b401583e6016c65f84bb0796005c005858917e600fc6ab8015015602c4445948b1ec2057c0c782bd1f5a07dc01a8fc880eb05cc0d54051994e400c0d08ff8809f4f2438a80ab02a1005e34382ed02ad0016002898d000a003e0068988800b084400b8003000a013c00781f3011e058c636404f802e000c002800f008707cc835808f043d005e0018005001e07cc00b906b0422010c07a834128420334065831f037a0872021c1f30d9a41aca8a800900fa536414989e515e207a4589401780060014108800f03e654546368017197e010c004807d05ee086c088802103ba013c653858b15e1010e0ba81f300865454636831b01f24f242fb805102a6355c20b405183e60c7c32981fb030e030429e8611032e31242a981d522be157a021c221043a01f4a10400b8016010a014c0d3008500960d48042804713ec0214017801e07cca8a8c6d191e08f465f400f808642b400780430016005c0048b02802f03d4a1080cd01961992007c00f02c63cb47b08c6d046206ba007c043215a07cc17c800f28c603d2007c0430016008c1be81f305f219048568025014603648c0904901ea1a7406086ab012a033407681291962003c00b81df1f8e407c1188f92804b41ac03a4023808607cc17c8076800b010c00181f3008e001401180250052014417c807500ef42b407c407580860a2c13e81f305f20df403a808f029213f46ab841c80eb010c00590ad0c82457c17c94a3207a5224302834101820334065811d00ea32c49e683330aee022c1c6405182c603ca014c043004a008c0028047000607cc15e9165001a002c32081bf09fa155c46c8077056500960218023000a011c00180c7060e01f443f81bf09fa4f2407c8417217200fc065811d0666236401282bd001a002c1c680b107a100960218047082e05a4135813107a2002c9ae85950aee457c15f8aad0176182404d8029002e0144335866d21be19e4109806b1a6d008e0218005014e3f247b78237004602a44c640238086029c0028f6f1f9208dc00181f3066a0c1c03e887f00f205a401283211c86049c08f84fd1dc6066c0bd80231d4e19ac0d680c50d261a9c085814d01fe258203cc87f0386319c77140259ede3edc15481f310fe0c1c0b480792436353401180250cd619b486f86791d46083c0358f41039243a203cc043031a01e477184fd02723f1203cc07d279203d45d58d488047486c6a6802500a10016053800303e6008c002807900fa0c8c7218127023e3b8c0c88725020501e60218fc903e602a41a082f91e82090c4c640058086011c00181f3000a088410d8341003a00842c0811300f20bdc027841d09f613f40f7816f0182040a027c043096a0584a1c83d0800b011c00181f300fa0c6c02780051aae04249e68153083633c45f9861102620af205dce2b023e3b12027c04f0085008e0218047000605fc03e8023009f04fc10e8d5701865082011c1f30006029c027817f063e0c6c03e80470432041405d800d0046105a082c04303e64e7c72f90ad01f20df41bb8185128204144588e8d1eaa0d3c79b40bb8086)) (q (ReplayFast.packedGroup 6 0x1c00e821727fe006a00ec2170036038400688c48037085c00b805f042e005c0f5876b00331bcc00d4017931200344c640158016004e0028b02800f01cc001c21100b6084400181d7000a154c0098014800708440018019002a15940e340038006006400b812500ba001a00bc1d7000a155a001c0b90032005c00183770076021c07380e5033e04946a74019838600ac0014017802e070400c4017837e019c02d4003800a08440014015802e005480781a51965005e80f8cc3034e405a009c5430001000e02d80110006001ea6781c68007001c01e81bf00b601fc00881d70032071c25d84af003a002c05b80ed000630d400980cf002e231200ec1bf007a016c00c84af097600440e380070a76075c03f855300fa03c4001801329ae0214159801d021200840c481028027154c00981b102564c82010c53b003211641e64007807a06fc02d853b00fe004403e81d7083e006425d839d005e051ca6b80311262008400b800726422ac4374402183ca088c010403181aa03ac0b6402f873a12bc25d81991262114406a8132802f071400b80d0800b0014030402d8f42037a014c7a100ad009e3d0826e804b1e840a1401d863607ca00dc7a105cd006620b803880230044004816b160500460b5801103e5000e0018017802e02b40d28c20802f30a40d38de4802b02b40d08cbc802706c4028901f0342403a008c341000a2c0a007c7a12801001e3d0807b113d00160df81f3000e003c002831f00260112007c1f3000e135c6b8400583e6001c0eb800f0046001400884e100fa067400b90c5002a070c01a8084802b07cc00381d7001e008c00283d31cca018c03a807d033a005c862800d00661f7c4c44011801e001c0eb8023000a01f40ce83d3218a003426a868f002214f402189888023001c0eb8023001e01f4002819d218a003401a8988801f001c0118046800b003c0038595000a04b416883890052046c0aa400583e6001c0078595002201f409690b901220054011805b001a00140c5801b003203b40b2814f026e0c6ca5f9357052a065404288dd11dd006e011818b013a0cf457a400583e6001c0078595025a00940b38011003601f485c8091002a008c02d800509a6007432a81cd0362014418f811903ea08247e4400583e6001c0078595025a00940b3807d2172024400880150046016c0eb800d060e041c00c80ed02ca04dc18c831b26ae0a5406d8195000a05c446e86b11832020c0b4813d144a3eb2012c1f300c602d401f401b91f20e7405280b5029d00460f98015000e008c007805b03ae132403e83070b92475c14385771a82206404880292172004401281c924e204bc9d393dd28b203740e582ad0882006c937809b0206140c0b4801d005a009c0178eab1a1e26d4750402f818a4cdc34a867900da35449508d65014235d2016cc29197e32546078c85196a312c230802d017d00960f98287000e008c40c8577005200448eb807d1a8242e4048800f0f9e005402d81d709920c1c0ff8041188a036c135820d26be1a44031912f0132059c0b8809b02d200146028c19010600b4035867b21e64cdc00ec1fd188100160038023001a21fc02680370009005600780070046075c00682bd009249c404e8045003a00548eb85770bc6036c936401da97e15d40a7401583e6003415e9271001e001c011805b03ae016418c803901b60482007c007001a48cc00782bd155a04dc72f9271011a3b5a007c00700460034007865509a6011400a8988801f07cc0038023063e003c00ac05b0fbd001e0f9800f0062431400a8007004a48cc017800d22be397c00e4025801e00c48628015000e0154012800d00fa00d402793c91aae0f4402285ab060901560f9800d207a00be3ef831f005d013e0078031218a00540128007006a329401781f3001a0c7c02187df0c9614f4556917d01f900d603e81c301f2013a003c031004a0054862800f001a001c81e8055008a172c4568007001a2ab481e82bd001e00c48628015004a140401a807d02620df4060917d2172068a02ac00d207a0af403e8d570456013e006807d03e2028c6d68c150486365a003c1f3001e00c48628015004a140401a807d0fbe0c7c18d8045284e19540848d5701d2048c0ad80070132013c0e180bd07a1013e1be8688800f07cc0078015006243143ef831f004a0c6c0849427000e0264a4883d0806b1a6401a87df1cbe206201ad233001a0af481e82bf1cbe49c406b8045011a09a42e580351159009600a8031218a003c00684af096e0114012404383e6003418f80258fbe0af481e81fb05350076658808a802b00c403e8015095e03240784015808600c403e850100aa18ac1cf80150eb24194101816f067a01bc086801c802b1e8402180310a02015403e839f009e07941d484e3001a009406b8015113e22c488486f10e820a3446d4033801a40f45568198802b1e84018850100aa010c1cf802501ae00540f2803280ab01f408382030b2a0eec0a7404f994a05f200ac07d0029010e0f28031075201f400c820528c611fc31784af1aae052c01480430f4201f4271889f116244243788741094601ca021c07d0062431400682bd001e01e460c4031809e00c403e82070b2e18ac09a403183e6003c0238067009e003415e8007194a105c032859d0086060c010809f2096003415e81cf0b3a) (q (ReplayFast.packedGroup 4 0x46001802100360dec004898d0b7a15bc003819703c600043d48abc801703bc00a81b3002a000c0058017037e004c0068023000e0014000807d14aa00440dc94cf06f6007c2a18553012e330c29e85bd0061007e00a8005018220da008c015001a001403e8a550202001c0148025126e1a7c1bd873b0fee078c55e400b8026003446440038026002c00f805b001200444c68af11192000c0c0804b18c232ac0dd8027187e24da00fc0150009000e001801e804f000c1e940198006237a007c00316690016001821700e606cc00b81eb002606fc00684e3000a003c0578181004e24da007c00300e6065c00086a90902129400c8742800b000c0d980050026003400886190b560aec00783a913e1008657a800d15f10016009802b0366001401081bf0be6138c0018073126e2af457f88c9005a2632015c02b000a006c017822b006300c457c8003032e000403981bf0be6138c83b8739212a409c55e842115fd00c6001800500e100be00181b3000a01c4007c1bf09c6003a015c005002600ac0c98abc8057000c0d98073015e00142778abd001e000c03982170056038c049898c8057000c03980af004217cc015822b126d00ae001807300d21cfc395940d15fd003e0018073042e279446481ed001d008657c801b8036007600a81b28037) (ReplayFast.packedGroup 2 0x4c0298015000a000c00480130be600340cb807d002e001c4648a5500022bfc0058abd187e533c01489368017007400585ad04860222004c01d0006008400d800900fa003c00388c914aa24dc0cb8001299e00a2007c021003600440018009032e003c00c84e511c9003e27884ed001d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35697 : (runProg 6 (evenMask 217) (s35697,get4 s35697 0) p35697).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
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
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h48 h64 h66 h69 h76 h79 h84 h87 h96 h99 h104 h112 h116 h118 h123 h125
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u62 (R u48 Z3267 48) 62) 64)
  have u60 := (R u64 (R u62 (R u48 Z3276 48) 62) 64)
  have u56 := (R u64 (R u62 (R u48 Z3278 48) 62) 64)
  have u32 := (R u64 (R u62 (R u48 Z3280 48) 62) 64)
  have good : Claims4 f s35697 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4319 u32 32) u96 96),(R Z7808 u104 104),(R u1 Z4 1)⟩,⟨(R (R Z913 u66 66) u84 84),(R (R Z5342 u32 32) u96 96),(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨Z1833,Z6718,Z1833,Z1833⟩,⟨Z2863,(R Z7181 u99 99),Z2863,Z2863⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4756 u76 76) u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1105,(R (R (R Z5520 u32 32) u63 63) u96 96),Z1105,Z1105⟩,⟨(R u57 Z2086 57),Z6814,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3380,(R Z7302 u104 104),Z3380,Z3380⟩⟩,⟨⟨Z503,(R Z4916 u84 84),Z503,Z503⟩,⟨Z1338,(R (R (R (R Z5650 u32 32) u56 56) u60 60) u96 96),Z1338,Z1338⟩,⟨(R (R Z2290 u76 76) u112 112),Z6922,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3596,(R Z7466 u116 116),Z3596,Z3596⟩⟩,⟨⟨Z682,(R (R (R Z5119 u32 32) u84 84) u96 96),Z682,Z682⟩,⟨Z1553,(R Z6002 u99 99),Z1553,Z1553⟩,⟨(R u121 Z2548 121),Z7049,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3809,Z7593,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4435 u32 32) u96 96),(R (R Z7848 u104 104) u116 116),(R u65 Z33 65)⟩,⟨(R (R Z968 u84 84) u87 87),Z5377,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1879,(R Z6741 u99 99),Z1879,Z1879⟩,⟨(R u57 Z2947 57),Z7202,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4787 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1139 7),(R (R Z5592 u32 32) u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2151,(R Z6854 u116 116),Z2151,Z2151⟩,⟨Z3434,(R Z7341 u116 116),Z3434,Z3434⟩⟩,⟨⟨Z552,(R (R Z4966 u32 32) u96 96),Z552,Z552⟩,⟨Z1373,(R (R Z5705 u56 56) u60 60),Z1373,Z1373⟩,⟨Z2332,(R Z6941 u104 104),Z2332,Z2332⟩,⟨Z3663,(R Z7488 u116 116),Z3663,Z3663⟩⟩,⟨⟨Z703,(R (R Z5147 u63 63) u84 84),Z703,Z703⟩,⟨(R u65 Z1695 65),(R Z6094 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2619,Z7074,Z2619,Z2619⟩,⟨Z3875,(R Z7641 u116 116),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4474,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z985,(R Z5429 u60 60),Z985,Z985⟩,⟨Z1924,(R Z6762 u116 116),Z1924,Z1924⟩,⟨(R (R (R Z3118 u116 116) u123 123) u128 128),Z7242,(R (R (R Z3118 u116 116) u123 123) u128 128),(R (R (R Z3118 u116 116) u123 123) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4833 u32 32) u76 76) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1235,(R (R Z5609 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2185,(R Z6879 u116 116),Z2185,Z2185⟩,⟨Z3489,Z7400,Z3489,Z3489⟩⟩,⟨⟨Z569,(R Z5018 u56 56),Z569,Z569⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R Z5786 u56 56) u60 60),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨Z2401,Z6978,Z2401,Z2401⟩,⟨Z3713,(R Z7517 u104 104),Z3713,Z3713⟩⟩,⟨⟨(R (R (R Z806 u76 76) u79 79) u112 112),(R (R (R Z5190 u56 56) u60 60) u84 84),(R (R (R Z806 u76 76) u79 79) u112 112),(R (R (R Z806 u76 76) u79 79) u112 112)⟩,⟨Z1746,(R Z6330 u104 104),Z1746,Z1746⟩,⟨Z2682,Z7107,Z2682,Z2682⟩,⟨(R Z4030 u76 76),(R Z7714 u99 99),(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4734 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1070 u69 69) u87 87),Z5468,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u7 Z1984 7),(R Z6791 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3325,(R (R Z7276 u99 99) u116 116),Z3325,Z3325⟩⟩,⟨⟨Z456,(R Z4870 u76 76),Z456,Z456⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5628 u32 32) u96 96),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2241 u99 99) u123 123),Z6898,(R (R Z2241 u99 99) u123 123),(R (R Z2241 u99 99) u123 123)⟩,⟨Z3534,(R Z7437 u99 99),Z3534,Z3534⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R (R Z5075 u32 32) u84 84) u96 96),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1484,(R Z5854 u56 56),Z1484,Z1484⟩,⟨(R u64 (R u48 Z2462 48) 64),(R Z7016 u99 99),(R u64 (R u48 Z2462 48) 64),(R u64 (R u48 Z2462 48) 64)⟩,⟨Z3775,(R (R Z7559 u104 104) u116 116),Z3775,Z3775⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5244 u32 32) u56 56) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1791,Z6534,Z1791,Z1791⟩,⟨(R (R Z2769 u118 118) u125 125),(R (R Z7153 u99 99) u104 104),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨(R Z4150 u84 84),Z7755,(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4371 u32 32) u96 96),(R (R Z7821 u99 99) u116 116),(R u1 Z12 1)⟩,⟨Z921,(R (R Z5347 u32 32) u96 96),Z921,Z921⟩,⟨Z1837,(R Z6724 u99 99),Z1837,Z1837⟩,⟨(R Z2874 u87 87),Z7188,(R Z2874 u87 87),(R Z2874 u87 87)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4763 u76 76) u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1113,(R Z5557 u60 60),Z1113,Z1113⟩,⟨(R u121 Z2112 121),(R Z6827 u116 116),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3386,Z7310,Z3386,Z3386⟩⟩,⟨⟨Z518,(R (R Z4924 u32 32) u96 96),Z518,Z518⟩,⟨Z1346,Z5655,Z1346,Z1346⟩,⟨(R (R Z2294 u76 76) u112 112),Z6926,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3613,(R Z7471 u99 99),Z3613,Z3613⟩⟩,⟨⟨Z686,(R (R (R (R Z5124 u32 32) u56 56) u84 84) u96 96),Z686,Z686⟩,⟨Z1592,Z6034,Z1592,Z1592⟩,⟨Z2560,Z7055,Z2560,Z2560⟩,⟨Z3825,(R Z7603 u116 116),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4450 u32 32) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z973,(R Z5381 u63 63),Z973,Z973⟩,⟨Z1899,(R Z6746 u116 116),Z1899,Z1899⟩,⟨(R u121 Z2953 121),Z7206,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4797 u60 60) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z5596 u32 32) u60 60) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6859,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3443,Z7349,Z3443,Z3443⟩⟩,⟨⟨Z556,(R (R Z4982 u32 32) u96 96),Z556,Z556⟩,⟨Z1381,(R Z5723 u60 60),Z1381,Z1381⟩,⟨(R Z2342 u125 125),(R Z6954 u104 104),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3674,Z7493,Z3674,Z3674⟩⟩,⟨⟨(R u7 Z713 7),(R Z5157 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1712,Z6130,Z1712,Z1712⟩,⟨Z2634,Z7078,Z2634,Z2634⟩,⟨(R Z3971 u63 63),(R (R Z7671 u99 99) u116 116),(R Z3971 u63 63),(R Z3971 u63 63)⟩⟩⟩,⟨⟨⟨Z156,(R Z4510 u63 63),Z156,Z156⟩,⟨Z989,(R (R Z5434 u32 32) u96 96),Z989,Z989⟩,⟨Z1937,(R Z6774 u104 104),Z1937,Z1937⟩,⟨(R u126 Z3206 126),(R Z7246 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R (R Z4837 u32 32) u63 63) u76 76) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1265 121),(R (R (R Z5614 u32 32) u56 56) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2189,Z6886,Z2189,Z2189⟩,⟨Z3500,(R Z7409 u116 116),Z3500,Z3500⟩⟩,⟨⟨Z609,(R Z5045 u60 60),Z609,Z609⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5805 u60 60),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2438,Z6983,Z2438,Z2438⟩,⟨Z3719,Z7522,Z3719,Z3719⟩⟩,⟨⟨Z811,Z5200,Z811,Z811⟩,⟨Z1755,Z6366,Z1755,Z1755⟩,⟨Z2719,(R Z7123 u104 104),Z2719,Z2719⟩,⟨(R Z4050 u84 84),(R (R Z7725 u104 104) u116 116),(R Z4050 u84 84),(R Z4050 u84 84)⟩⟩⟩,⟨⟨⟨Z267,(R Z4740 u76 76),Z267,Z267⟩,⟨(R (R Z1075 u69 69) u87 87),(R Z5501 u60 60),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R u7 Z1992 7),Z6796,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3341,(R Z7283 u104 104),Z3341,Z3341⟩⟩,⟨⟨Z472,(R Z4889 u76 76),Z472,Z472⟩,⟨Z1315,(R (R Z5638 u32 32) u96 96),Z1315,Z1315⟩,⟨Z2246,Z6903,Z2246,Z2246⟩,⟨Z3563,Z7445,Z3563,Z3563⟩⟩,⟨⟨Z652,(R Z5083 u84 84),Z652,Z652⟩,⟨(R Z1495 u125 125),(R (R Z5861 u56 56) u63 63),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u48 Z2472 48),Z7023,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3782,(R Z7576 u116 116),Z3782,Z3782⟩⟩,⟨⟨Z877,Z5288,Z877,Z877⟩,⟨Z1821,Z6558,Z1821,Z1821⟩,⟨(R (R Z2846 u56 56) u63 63),(R Z7158 u104 104),(R (R Z2846 u56 56) u63 63),(R (R Z2846 u56 56) u63 63)⟩,⟨(R (R Z4203 u32 32) u96 96),(R Z7764 u116 116),(R (R Z4203 u32 32) u96 96),(R (R Z4203 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4422 u32 32) u96 96),(R (R (R Z7825 u99 99) u104 104) u116 116),(R u1 Z16 1)⟩,⟨Z940,(R (R (R Z5351 u32 32) u63 63) u96 96),Z940,Z940⟩,⟨Z1859,Z6731,Z1859,Z1859⟩,⟨(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),Z7193,(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4768 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1124 u118 118),(R Z5579 u60 60),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 Z2121 121),Z6835,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3415,Z7322,Z3415,Z3415⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R (R Z4939 u32 32) u96 96),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1355,(R Z5670 u60 60),Z1355,Z1355⟩,⟨(R (R Z2318 u46 46) u61 61),Z6931,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3644,Z7475,Z3644,Z3644⟩⟩,⟨⟨Z691,(R Z5128 u84 84),Z691,Z691⟩,⟨(R (R Z1605 u79 79) u87 87),Z6050,(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨(R Z2584 u58 58),(R Z7063 u104 104),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3837,(R (R Z7616 u99 99) u116 116),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4458 u32 32) u56 56) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z977,Z5392,Z977,Z977⟩,⟨Z1908,Z6753,Z1908,Z1908⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z7217,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4813 u32 32) u76 76) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1203 u32 32),(R (R Z5600 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2166,(R Z6865 u99 99),Z2166,Z2166⟩,⟨Z3449,(R Z7375 u116 116),Z3449,Z3449⟩⟩,⟨⟨Z560,(R (R Z4987 u32 32) u96 96),Z560,Z560⟩,⟨(R Z1391 u123 123),(R (R Z5750 u56 56) u60 60),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R Z2347 u125 125),Z6960,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3690,Z7498,Z3690,Z3690⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5170 u60 60) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1726,Z6158,Z1726,Z1726⟩,⟨(R (R (R Z2660 u99 99) u116 116) u123 123),Z7084,(R (R (R Z2660 u99 99) u116 116) u123 123),(R (R (R Z2660 u99 99) u116 116) u123 123)⟩,⟨(R Z3986 u76 76),Z7693,(R Z3986 u76 76),(R Z3986 u76 76)⟩⟩⟩,⟨⟨⟨Z164,Z4567,Z164,Z164⟩,⟨Z1032,(R (R (R Z5440 u32 32) u56 56) u96 96),Z1032,Z1032⟩,⟨Z1957,Z6781,Z1957,Z1957⟩,⟨(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z7263 u116 116),(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4847 u60 60) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1274 121),(R (R Z5619 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2213,Z6890,Z2213,Z2213⟩,⟨Z3506,Z7417,Z3506,Z3506⟩⟩,⟨⟨Z623,(R Z5053 u63 63),Z623,Z623⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5815 u56 56) u63 63),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2449 u79 79) u112 112),(R Z6990 u116 116),(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,⟨Z3737,Z7528,Z3737,Z3737⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5235 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1763 u66 66),(R Z6382 u104 104),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7133,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨(R (R Z4071 u32 32) u96 96),(R Z7743 u104 104),(R (R Z4071 u32 32) u96 96),(R (R Z4071 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨Z287,(R Z4746 u76 76),Z287,Z287⟩,⟨Z1082,(R (R Z5511 u32 32) u96 96),Z1082,Z1082⟩,⟨(R u71 Z2018 71),Z6803,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3355,(R Z7290 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R (R Z487 u66 66) u76 76),(R (R Z4896 u60 60) u76 76),(R (R Z487 u66 66) u76 76),(R (R Z487 u66 66) u76 76)⟩,⟨Z1320,(R (R (R Z5642 u32 32) u63 63) u96 96),Z1320,Z1320⟩,⟨(R u48 Z2255 48),Z6909,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3569,Z7450,Z3569,Z3569⟩⟩,⟨⟨Z663,(R Z5092 u84 84),Z663,Z663⟩,⟨(R Z1499 u125 125),(R (R Z5870 u56 56) u63 63),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u57 Z2512 57),Z7031,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3793,Z7584,Z3793,Z3793⟩⟩,⟨⟨Z885,(R (R Z5312 u60 60) u63 63),Z885,Z885⟩,⟨Z1825,(R Z6610 u104 104),Z1825,Z1825⟩,⟨(R Z2851 u63 63),(R (R Z7165 u104 104) u116 116),(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨(R (R Z4263 u32 32) u96 96),(R Z7787 u104 104),(R (R Z4263 u32 32) u96 96),(R (R Z4263 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4430 u32 32) u96 96),(R (R Z7835 u104 104) u116 116),(R u65 Z26 65)⟩,⟨Z958,Z5365,Z958,Z958⟩,⟨(R (R Z1868 u99 99) u116 116),Z6735,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),Z7198,(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R (R (R u71 (R Z333 u69 69) 71) u79 79) u87 87),(R Z4778 u76 76),(R (R (R u71 (R Z333 u69 69) 71) u79 79) u87 87),(R (R (R u71 (R Z333 u69 69) 71) u79 79) u87 87)⟩,⟨(R Z1128 u118 118),(R (R Z5587 u32 32) u96 96),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u121 Z2128 121),(R Z6843 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3427,Z7332,Z3427,Z3427⟩⟩,⟨⟨Z548,Z4948,Z548,Z548⟩,⟨Z1368,(R Z5686 u63 63),Z1368,Z1368⟩,⟨Z2323,Z6937,Z2323,Z2323⟩,⟨Z3651,Z7483,Z3651,Z3651⟩⟩,⟨⟨Z699,(R Z5140 u84 84),Z699,Z699⟩,⟨(R u1 Z1668 1),(R Z6074 u99 99),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2608 u116 116) u118 118),Z7069,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3854,(R Z7628 u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4463 u32 32) u60 60) u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z981,(R Z5409 u56 56),Z981,Z981⟩,⟨(R Z1920 u69 69),(R Z6757 u99 99),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7224,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4828 u32 32) u76 76) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1224,(R (R (R Z5605 u32 32) u56 56) u96 96),Z1224,Z1224⟩,⟨Z2175,(R Z6872 u116 116),Z2175,Z2175⟩,⟨Z3456,(R Z7386 u116 116),Z3456,Z3456⟩⟩,⟨⟨Z564,Z4992,Z564,Z564⟩,⟨Z1397,(R Z5777 u60 60),Z1397,Z1397⟩,⟨(R u126 Z2391 126),(R Z6969 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3707,Z7508,Z3707,Z3707⟩⟩,⟨⟨Z758,(R (R Z5184 u56 56) u84 84),Z758,Z758⟩,⟨Z1740,(R Z6266 u99 99),Z1740,Z1740⟩,⟨(R (R Z2665 u99 99) u123 123),Z7096,(R (R Z2665 u99 99) u123 123),(R (R Z2665 u99 99) u123 123)⟩,⟨(R Z4007 u76 76),Z7701,(R Z4007 u76 76),(R Z4007 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4602,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨Z1054,Z5444,Z1054,Z1054⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z6786 u99 99),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z3318,(R Z7270 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z436,(R Z4864 u76 76),Z436,Z436⟩,⟨(R u121 Z1280 121),(R (R (R Z5623 u32 32) u60 60) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2228,(R Z6894 u99 99),Z2228,Z2228⟩,⟨Z3521,(R Z7421 u116 116),Z3521,Z3521⟩⟩,⟨⟨Z632,(R Z5063 u84 84),Z632,Z632⟩,⟨Z1476,(R Z5830 u60 60),Z1476,Z1476⟩,⟨(R Z2453 u79 79),Z6997,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3754,(R (R Z7550 u99 99) u116 116),Z3754,Z3754⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5239 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1787,Z6398,Z1787,Z1787⟩,⟨Z2761,Z7146,Z2761,Z2761⟩,⟨(R Z4131 u84 84),(R Z7750 u99 99),(R Z4131 u84 84),(R Z4131 u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z4750 u63 63) u76 76),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5516 u32 32) u96 96),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u48 Z2041 48),Z6808,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3373,Z7297,Z3373,Z3373⟩⟩,⟨⟨(R (R Z492 u66 66) u76 76),(R Z4905 u84 84),(R (R Z492 u66 66) u76 76),(R (R Z492 u66 66) u76 76)⟩,⟨Z1328,(R (R (R Z5646 u32 32) u63 63) u96 96),Z1328,Z1328⟩,⟨Z2271,(R Z6915 u116 116),Z2271,Z2271⟩,⟨Z3589,Z7458,Z3589,Z3589⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z5115 u32 32) u84 84) u96 96),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u126 Z1544 126),Z5978,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2541 121),Z7040,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3803,Z7589,Z3803,Z3803⟩⟩,⟨⟨Z897,(R (R Z5327 u32 32) u96 96),Z897,Z897⟩,⟨Z1829,(R (R Z6682 u104 104) u116 116),Z1829,Z1829⟩,⟨Z2856,Z7173,Z2856,Z2856⟩,⟨Z4294,(R (R Z7798 u99 99) u104 104),Z4294,Z4294⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4330,(R (R Z7810 u104 104) u116 116),(R u1 Z5 1)⟩,⟨(R (R Z914 u66 66) u84 84),(R (R Z5343 u32 32) u96 96),(R (R Z914 u66 66) u84 84),(R (R Z914 u66 66) u84 84)⟩,⟨Z1834,Z6719,Z1834,Z1834⟩,⟨Z2865,(R Z7183 u104 104),Z2865,Z2865⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4757 u76 76) u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1107,(R Z5530 u60 60),Z1107,Z1107⟩,⟨(R u57 Z2089 57),Z6815,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3382,Z7303,Z3382,Z3382⟩⟩,⟨⟨Z514,(R (R Z4918 u56 56) u84 84),Z514,Z514⟩,⟨Z1339,(R (R (R (R Z5651 u32 32) u56 56) u63 63) u96 96),Z1339,Z1339⟩,⟨(R (R Z2291 u76 76) u112 112),Z6923,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3609,(R Z7468 u99 99),Z3609,Z3609⟩⟩,⟨⟨Z683,(R (R (R Z5121 u32 32) u84 84) u96 96),Z683,Z683⟩,⟨(R Z1574 u32 32),(R Z6010 u104 104),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u121 Z2550 121),Z7050,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3818,Z7594,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R (R Z4438 u32 32) u96 96),(R Z7849 u116 116),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R Z969 u87 87),Z5378,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1893,(R Z6743 u104 104),Z1893,Z1893⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7203,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4793 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1141 7),(R (R Z5593 u32 32) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6856 u99 99),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3437,(R Z7346 u99 99),Z3437,Z3437⟩⟩,⟨⟨Z553,(R (R Z4979 u32 32) u96 96),Z553,Z553⟩,⟨Z1375,(R (R Z5706 u56 56) u63 63),Z1375,Z1375⟩,⟨Z2334,Z6942,Z2334,Z2334⟩,⟨Z3666,Z7490,Z3666,Z3666⟩⟩,⟨⟨Z704,(R Z5148 u84 84),Z704,Z704⟩,⟨(R u65 Z1703 65),Z6098,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2620,(R Z7075 u99 99),Z2620,Z2620⟩,⟨Z3881,Z7656,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4478,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z986,(R (R Z5431 u32 32) u96 96),Z986,Z986⟩,⟨Z1925,Z6764,Z1925,Z1925⟩,⟨(R (R (R Z3119 u116 116) u123 123) u128 128),(R Z7243 u104 104),(R (R (R Z3119 u116 116) u123 123) u128 128),(R (R (R Z3119 u116 116) u123 123) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4834 u32 32) u76 76) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1239 57),(R (R Z5611 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2186,(R Z6881 u116 116),Z2186,Z2186⟩,⟨Z3491,Z7401,Z3491,Z3491⟩⟩,⟨⟨Z571,(R Z5020 u63 63),Z571,Z571⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R Z5787 u56 56) u63 63),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u48 Z2402 48),Z6979,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3715,Z7518,Z3715,Z3715⟩⟩,⟨⟨(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112),(R (R (R Z5191 u56 56) u63 63) u84 84),(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112),(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112)⟩,⟨Z1749,Z6350,Z1749,Z1749⟩,⟨(R Z2689 u56 56),(R Z7116 u116 116),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨(R Z4035 u76 76),Z7719,(R Z4035 u76 76),(R Z4035 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4736 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1072 u69 69) u87 87),(R Z5471 u60 60),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u7 Z1986 7),Z6793,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3326,(R Z7278 u104 104),Z3326,Z3326⟩⟩,⟨⟨Z459,(R (R Z4874 u60 60) u76 76),Z459,Z459⟩,⟨(R Z1312 u58 58),(R (R (R Z5629 u32 32) u56 56) u96 96),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2242,(R Z6899 u116 116),Z2242,Z2242⟩,⟨Z3545,(R Z7439 u104 104),Z3545,Z3545⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z5078 u84 84),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1485,(R Z5855 u60 60),Z1485,Z1485⟩,⟨(R u48 Z2463 48),(R (R Z7017 u99 99) u104 104),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3776,(R Z7562 u116 116),Z3776,Z3776⟩⟩,⟨⟨Z859,(R (R (R Z5245 u32 32) u60 60) u96 96),Z859,Z859⟩,⟨Z1818,Z6538,Z1818,Z1818⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7155 u99 99),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨(R Z4154 u84 84),(R Z7759 u104 104),(R Z4154 u84 84),(R Z4154 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4382,(R Z7822 u99 99),(R u1 Z13 1)⟩,⟨Z926,(R (R Z5348 u32 32) u96 96),Z926,Z926⟩,⟨Z1838,Z6725,Z1838,Z1838⟩,⟨(R Z2875 u87 87),Z7189,(R Z2875 u87 87),(R Z2875 u87 87)⟩⟩,⟨⟨(R u7 Z312 7),(R (R (R Z4765 u56 56) u76 76) u84 84),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1114,(R Z5564 u60 60),Z1114,Z1114⟩,⟨(R u121 Z2115 121),Z6829,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3388,Z7314,Z3388,Z3388⟩⟩,⟨⟨Z519,Z4927,Z519,Z519⟩,⟨Z1347,Z5659,Z1347,Z1347⟩,⟨Z2295,(R Z6927 u104 104),Z2295,Z2295⟩,⟨Z3620,(R (R Z7472 u99 99) u116 116),Z3620,Z3620⟩⟩,⟨⟨Z687,(R (R (R (R Z5125 u32 32) u60 60) u84 84) u96 96),Z687,Z687⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),Z6038,(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨Z2576,Z7059,Z2576,Z2576⟩,⟨Z3830,(R Z7605 u99 99),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4451 u32 32) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z974,Z5382,Z974,Z974⟩,⟨Z1902,Z6749,Z1902,Z1902⟩,⟨(R u121 Z2961 121),(R Z7210 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4798 u63 63) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z5597 u32 32) u63 63) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6861 u116 116),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3445,(R Z7351 u116 116),Z3445,Z3445⟩⟩,⟨⟨Z557,(R (R Z4983 u32 32) u96 96),Z557,Z557⟩,⟨Z1384,Z5727,Z1384,Z1384⟩,⟨(R Z2344 u125 125),Z6955,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3675,(R Z7494 u99 99),Z3675,Z3675⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5163 u60 60) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1715,Z6134,Z1715,Z1715⟩,⟨Z2635,Z7079,Z2635,Z2635⟩,⟨(R Z3974 u76 76),(R Z7676 u116 116),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨Z161,Z4530,Z161,Z161⟩,⟨Z990,(R (R Z5435 u32 32) u96 96),Z990,Z990⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6777 u116 116),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 Z3209 126),(R Z7252 u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4839 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1268 121),(R (R (R Z5615 u32 32) u60 60) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2198,Z6887,Z2198,Z2198⟩,⟨Z3501,Z7411,Z3501,Z3501⟩⟩,⟨⟨Z615,(R Z5046 u63 63),Z615,Z615⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R Z5809 u60 60),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨Z2439,(R Z6985 u99 99),Z2439,Z2439⟩,⟨Z3722,(R Z7524 u99 99),Z3722,Z3722⟩⟩,⟨⟨(R u1 Z814 1),Z5204,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1760 u66 66),Z6370,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨Z2735,Z7124,Z2735,Z2735⟩,⟨Z4054,Z7727,Z4054,Z4054⟩⟩⟩,⟨⟨⟨Z268,(R Z4741 u76 76),Z268,Z268⟩,⟨Z1076,(R Z5504 u60 60),Z1076,Z1076⟩,⟨(R u7 Z1993 7),(R Z6799 u99 99),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3351,(R (R Z7285 u104 104) u116 116),Z3351,Z3351⟩⟩,⟨⟨Z473,(R (R Z4892 u60 60) u76 76),Z473,Z473⟩,⟨Z1316,(R (R Z5639 u32 32) u96 96),Z1316,Z1316⟩,⟨(R u48 Z2247 48),Z6904,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3564,Z7447,Z3564,Z3564⟩⟩,⟨⟨Z653,(R Z5084 u84 84),Z653,Z653⟩,⟨(R Z1496 u125 125),(R Z5864 u60 60),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u64 (R u48 Z2474 48) 64),Z7024,(R u64 (R u48 Z2474 48) 64),(R u64 (R u48 Z2474 48) 64)⟩,⟨Z3783,Z7578,Z3783,Z3783⟩⟩,⟨⟨Z879,(R Z5301 u60 60),Z879,Z879⟩,⟨Z1822,(R Z6562 u116 116),Z1822,Z1822⟩,⟨(R Z2848 u56 56),(R Z7161 u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z4206,(R Z7768 u116 116),Z4206,Z4206⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4423 u32 32) u96 96),(R (R Z7826 u99 99) u104 104),(R u1 Z17 1)⟩,⟨Z941,Z5353,Z941,Z941⟩,⟨(R (R (R Z1865 u99 99) u104 104) u116 116),Z6732,(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R (R Z1865 u99 99) u104 104) u116 116)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z7194,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4771 u32 32) u76 76) u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1125 u118 118),(R Z5582 u60 60),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2123 121),Z6836,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3422,(R Z7325 u99 99),Z3422,Z3422⟩⟩,⟨⟨(R Z543 u76 76),Z4940,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1358,(R Z5678 u60 60),Z1358,Z1358⟩,⟨(R (R Z2319 u46 46) u61 61),Z6932,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3645,(R Z7477 u116 116),Z3645,Z3645⟩⟩,⟨⟨Z692,(R Z5132 u84 84),Z692,Z692⟩,⟨Z1659,Z6062,Z1659,Z1659⟩,⟨(R (R Z2585 u54 54) u58 58),Z7064,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3839,(R Z7624 u104 104),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4459 u32 32) u56 56) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z978,Z5404,Z978,Z978⟩,⟨Z1909,Z6754,Z1909,Z1909⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7221,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4824 u60 60) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1205 u56 56),(R (R Z5602 u32 32) u96 96),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2169,(R Z6866 u99 99),Z2169,Z2169⟩,⟨Z3451,(R Z7377 u99 99),Z3451,Z3451⟩⟩,⟨⟨Z561,(R (R (R Z4988 u32 32) u56 56) u96 96),Z561,Z561⟩,⟨(R Z1393 u123 123),(R Z5759 u60 60),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u126 Z2380 126),Z6961,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3691,(R Z7499 u116 116),Z3691,Z3691⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5171 u63 63) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1729,Z6194,Z1729,Z1729⟩,⟨(R (R Z2661 u116 116) u123 123),(R Z7090 u104 104),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,⟨(R Z3994 u76 76),(R Z7695 u116 116),(R Z3994 u76 76),(R Z3994 u76 76)⟩⟩⟩,⟨⟨⟨Z166,Z4570,Z166,Z166⟩,⟨Z1044,(R (R (R Z5441 u32 32) u60 60) u96 96),Z1044,Z1044⟩,⟨Z1968,Z6782,Z1968,Z1968⟩,⟨(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z7265 u99 99),(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4856 u56 56) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1276 121),(R (R Z5620 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2216,Z6891,Z2216,Z2216⟩,⟨Z3509,(R Z7418 u104 104),Z3509,Z3509⟩⟩,⟨⟨Z624,(R (R Z5054 u56 56) u60 60),Z624,Z624⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5816 u60 60) u63 63),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2450 u79 79) u112 112),Z6993,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3738,(R Z7529 u116 116),Z3738,Z3738⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5236 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1764 u66 66),Z6386,(R Z1764 u66 66),(R Z1764 u66 66)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7135 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z4082,Z7744,Z4082,Z4082⟩⟩⟩,⟨⟨⟨Z288,(R Z4747 u76 76),Z288,Z288⟩,⟨Z1088,(R (R Z5512 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u71 Z2019 71),(R Z6804 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3357,Z7293,Z3357,Z3357⟩⟩,⟨⟨(R (R Z488 u66 66) u76 76),(R (R Z4899 u60 60) u76 76),(R (R Z488 u66 66) u76 76),(R (R Z488 u66 66) u76 76)⟩,⟨Z1322,(R (R Z5643 u32 32) u96 96),Z1322,Z1322⟩,⟨Z2257,Z6911,Z2257,Z2257⟩,⟨Z3570,(R Z7451 u116 116),Z3570,Z3570⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5100 u60 60) u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 Z1533 126),Z5954,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u57 Z2518 57),(R Z7032 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3799,Z7585,Z3799,Z3799⟩⟩,⟨⟨Z887,(R (R Z5314 u32 32) u96 96),Z887,Z887⟩,⟨Z1826,(R Z6622 u116 116),Z1826,Z1826⟩,⟨Z2852,Z7167,Z2852,Z2852⟩,⟨Z4274,(R Z7788 u104 104),Z4274,Z4274⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4431 u32 32) u96 96),(R Z7838 u116 116),(R u65 Z27 65)⟩,⟨(R (R Z964 u84 84) u87 87),Z5369,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R (R (R Z1869 u99 99) u104 104) u116 116),Z6737,(R (R (R Z1869 u99 99) u104 104) u116 116),(R (R (R Z1869 u99 99) u104 104) u116 116)⟩,⟨(R u57 Z2940 57),Z7199,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z334,(R Z4779 u76 76),Z334,Z334⟩,⟨(R u7 Z1132 7),(R (R Z5588 u32 32) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2131,Z6844,Z2131,Z2131⟩,⟨Z3428,Z7333,Z3428,Z3428⟩⟩,⟨⟨Z549,(R Z4949 u56 56),Z549,Z549⟩,⟨Z1369,(R Z5696 u60 60),Z1369,Z1369⟩,⟨Z2325,Z6938,Z2325,Z2325⟩,⟨Z3653,(R Z7484 u116 116),Z3653,Z3653⟩⟩,⟨⟨Z700,(R Z5142 u84 84),Z700,Z700⟩,⟨(R u1 Z1672 1),Z6078,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2611 u118 118),Z7071,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3861,(R Z7630 u116 116),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4466 u32 32) u63 63) u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z982,(R Z5410 u60 60),Z982,Z982⟩,⟨(R Z1921 u69 69),(R Z6759 u104 104),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u57 Z3032 57),(R Z7225 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4829 u32 32) u76 76) u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z5606 u32 32) u60 60) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,⟨Z2177,(R Z6874 u104 104),Z2177,Z2177⟩,⟨Z3458,(R (R Z7390 u104 104) u116 116),Z3458,Z3458⟩⟩,⟨⟨Z565,(R Z5000 u60 60),Z565,Z565⟩,⟨Z1402,(R Z5780 u56 56),Z1402,Z1402⟩,⟨(R u126 Z2393 126),Z6972,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3708,(R Z7510 u116 116),Z3708,Z3708⟩⟩,⟨⟨(R u48 Z771 48),(R (R Z5185 u60 60) u84 84),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1741,Z6294,Z1741,Z1741⟩,⟨Z2669,Z7097,Z2669,Z2669⟩,⟨(R Z4010 u76 76),(R Z7703 u116 116),(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u76 76) u84 84),(R Z4614 u60 60),(R (R (R Z191 u66 66) u76 76) u84 84),(R (R (R Z191 u66 66) u76 76) u84 84)⟩,⟨Z1056,(R Z5452 u60 60),Z1056,Z1056⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z6788 u104 104),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z3319,(R (R Z7273 u99 99) u104 104),Z3319,Z3319⟩⟩,⟨⟨Z440,(R (R Z4865 u56 56) u76 76),Z440,Z440⟩,⟨Z1282,(R (R (R Z5624 u32 32) u63 63) u96 96),Z1282,Z1282⟩,⟨(R (R Z2236 u99 99) u123 123),Z6895,(R (R Z2236 u99 99) u123 123),(R (R Z2236 u99 99) u123 123)⟩,⟨Z3524,Z7425,Z3524,Z3524⟩⟩,⟨⟨Z635,(R Z5065 u84 84),Z635,Z635⟩,⟨Z1478,(R (R Z5835 u56 56) u60 60),Z1478,Z1478⟩,⟨(R u48 Z2459 48),(R Z6999 u116 116),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3756,Z7553,Z3756,Z3756⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5241 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1788,Z6410,Z1788,Z1788⟩,⟨Z2764,(R Z7147 u104 104),Z2764,Z2764⟩,⟨(R (R (R Z4138 u32 32) u84 84) u96 96),(R (R Z7752 u99 99) u116 116),(R (R (R Z4138 u32 32) u84 84) u96 96),(R (R (R Z4138 u32 32) u84 84) u96 96)⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z4751 u76 76) u84 84),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5517 u32 32) u96 96),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u48 Z2048 48),Z6809,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3375,Z7298,Z3375,Z3375⟩⟩,⟨⟨Z493,(R (R (R Z4908 u32 32) u84 84) u96 96),Z493,Z493⟩,⟨Z1331,(R (R (R Z5647 u32 32) u56 56) u96 96),Z1331,Z1331⟩,⟨Z2276,Z6918,Z2276,Z2276⟩,⟨Z3593,(R Z7459 u116 116),Z3593,Z3593⟩⟩,⟨⟨Z679,(R (R (R Z5116 u32 32) u84 84) u96 96),Z679,Z679⟩,⟨(R u126 Z1545 126),Z5990,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 Z2542 121),Z7042,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3805,(R Z7590 u99 99),Z3805,Z3805⟩⟩,⟨⟨Z899,(R Z5338 u60 60),Z899,Z899⟩,⟨Z1830,Z6713,Z1830,Z1830⟩,⟨Z2857,Z7176,Z2857,Z2857⟩,⟨Z4298,(R Z7799 u99 99),Z4298,Z4298⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4350,(R Z7813 u116 116),(R u1 Z6 1)⟩,⟨(R Z915 u66 66),(R (R Z5344 u32 32) u96 96),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z1835,Z6720,Z1835,Z1835⟩,⟨Z2868,Z7184,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4759 u76 76) u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1108,(R Z5540 u60 60),Z1108,Z1108⟩,⟨(R u57 Z2095 57),(R Z6816 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3384,Z7304,Z3384,Z3384⟩⟩,⟨⟨Z515,(R (R Z4919 u60 60) u84 84),Z515,Z515⟩,⟨Z1340,(R (R (R (R Z5652 u32 32) u60 60) u63 63) u96 96),Z1340,Z1340⟩,⟨(R Z2292 u76 76),Z6924,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3610,(R (R Z7469 u99 99) u104 104),Z3610,Z3610⟩⟩,⟨⟨Z684,(R (R (R Z5122 u32 32) u84 84) u96 96),Z684,Z684⟩,⟨(R (R Z1577 u32 32) u63 63),(R Z6022 u116 116),(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨(R u121 Z2551 121),(R Z7051 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3823,(R Z7595 u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4439 u32 32) u96 96),(R Z7851 u116 116),(R u1 Z36 1)⟩,⟨Z971,(R Z5379 u56 56),Z971,Z971⟩,⟨Z1894,Z6744,Z1894,Z1894⟩,⟨(R u121 Z2951 121),Z7204,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4795 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1143 7),(R (R Z5594 u32 32) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6857,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3439,Z7347,Z3439,Z3439⟩⟩,⟨⟨Z554,(R (R Z4980 u32 32) u96 96),Z554,Z554⟩,⟨Z1378,(R (R Z5707 u60 60) u63 63),Z1378,Z1378⟩,⟨Z2336,(R Z6944 u116 116),Z2336,Z2336⟩,⟨Z3670,Z7491,Z3670,Z3670⟩⟩,⟨⟨(R u7 Z707 7),(R Z5151 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1704 65),Z6114,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2623,Z7076,Z2623,Z2623⟩,⟨(R Z3895 u76 76),(R Z7665 u116 116),(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4490,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z987,(R (R Z5432 u32 32) u96 96),Z987,Z987⟩,⟨Z1928,Z6767,Z1928,Z1928⟩,⟨(R (R Z3120 u123 123) u128 128),Z7244,(R (R Z3120 u123 123) u128 128),(R (R Z3120 u123 123) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R (R Z4835 u32 32) u56 56) u76 76) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1242 57),(R (R Z5612 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2187,Z6884,Z2187,Z2187⟩,⟨Z3495,(R Z7406 u104 104),Z3495,Z3495⟩⟩,⟨⟨Z572,(R Z5026 u56 56),Z572,Z572⟩,⟨(R (R Z1443 u76 76) u96 96),Z5792,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u48 Z2406 48),(R Z6980 u116 116),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3716,Z7519,Z3716,Z3716⟩⟩,⟨⟨(R (R (R Z808 u79 79) u96 96) u112 112),(R (R Z5195 u32 32) u96 96),(R (R (R Z808 u79 79) u96 96) u112 112),(R (R (R Z808 u79 79) u96 96) u112 112)⟩,⟨Z1750,Z6354,Z1750,Z1750⟩,⟨(R (R Z2691 u56 56) u60 60),Z7119,(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩,⟨(R (R Z4042 u60 60) u76 76),(R Z7723 u104 104),(R (R Z4042 u60 60) u76 76),(R (R Z4042 u60 60) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4738 u32 32) u76 76) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1073 u69 69) u87 87),(R Z5479 u60 60),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R u7 Z1987 7),Z6794,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3328,Z7279,Z3328,Z3328⟩⟩,⟨⟨Z461,(R (R Z4875 u63 63) u76 76),Z461,Z461⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R (R Z5630 u32 32) u60 60) u96 96),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u48 Z2243 48),Z6900,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3547,Z7440,Z3547,Z3547⟩⟩,⟨⟨(R Z650 u69 69),(R Z5079 u84 84),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1487,(R Z5858 u60 60),Z1487,Z1487⟩,⟨(R u64 (R u48 Z2464 48) 64),(R (R Z7020 u99 99) u116 116),(R u64 (R u48 Z2464 48) 64),(R u64 (R u48 Z2464 48) 64)⟩,⟨Z3778,(R Z7564 u116 116),Z3778,Z3778⟩⟩,⟨⟨Z864,(R (R (R Z5246 u32 32) u63 63) u96 96),Z864,Z864⟩,⟨Z1819,(R Z6550 u104 104),Z1819,Z1819⟩,⟨Z2825,(R (R Z7156 u99 99) u116 116),Z2825,Z2825⟩,⟨(R Z4170 u84 84),(R (R Z7761 u104 104) u116 116),(R Z4170 u84 84),(R Z4170 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4383,(R (R Z7823 u99 99) u104 104),(R u1 Z14 1)⟩,⟨Z935,(R (R (R Z5349 u32 32) u56 56) u96 96),Z935,Z935⟩,⟨Z1839,(R Z6726 u104 104),Z1839,Z1839⟩,⟨(R Z2876 u87 87),Z7191,(R Z2876 u87 87),(R Z2876 u87 87)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4766 u60 60) u76 76) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1116,(R Z5575 u60 60),Z1116,Z1116⟩,⟨(R u121 Z2117 121),Z6830,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3390,(R Z7315 u104 104),Z3390,Z3390⟩⟩,⟨⟨Z535,(R Z4935 u60 60),Z535,Z535⟩,⟨Z1349,(R Z5661 u60 60),Z1349,Z1349⟩,⟨Z2310,Z6928,Z2310,Z2310⟩,⟨Z3633,(R Z7473 u99 99),Z3633,Z3633⟩⟩,⟨⟨Z689,(R (R (R (R Z5126 u32 32) u63 63) u84 84) u96 96),Z689,Z689⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),Z6042,(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7060,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3833,Z7606,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4454 u32 32) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z975,Z5386,Z975,Z975⟩,⟨Z1903,Z6750,Z1903,Z1903⟩,⟨(R u121 Z2962 121),(R Z7213 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4800 u32 32) u76 76) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1149 7),(R (R Z5598 u32 32) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2163,(R Z6863 u99 99),Z2163,Z2163⟩,⟨Z3446,Z7366,Z3446,Z3446⟩⟩,⟨⟨Z558,(R (R Z4985 u32 32) u96 96),Z558,Z558⟩,⟨(R Z1389 u123 123),(R Z5741 u60 60),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R Z2345 u125 125),(R Z6957 u116 116),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3677,(R Z7496 u104 104),Z3677,Z3677⟩⟩,⟨⟨(R u7 Z716 7),(R Z5167 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1723,Z6138,Z1723,Z1723⟩,⟨Z2639,(R Z7080 u116 116),Z2639,Z2639⟩,⟨(R (R Z3978 u76 76) u84 84),(R (R Z7680 u104 104) u116 116),(R (R Z3978 u76 76) u84 84),(R (R Z3978 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨Z162,Z4554,Z162,Z162⟩,⟨Z994,(R (R Z5437 u32 32) u96 96),Z994,Z994⟩,⟨(R (R Z1949 u46 46) u54 54),Z6779,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z7253,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4845 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1270 121),(R (R (R Z5616 u32 32) u63 63) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2207,Z6888,Z2207,Z2207⟩,⟨Z3503,Z7412,Z3503,Z3503⟩⟩,⟨⟨Z620,(R Z5049 u60 60),Z620,Z620⟩,⟨Z1447,(R Z5812 u60 60),Z1447,Z1447⟩,⟨Z2441,(R Z6987 u104 104),Z2441,Z2441⟩,⟨Z3733,(R Z7526 u104 104),Z3733,Z3733⟩⟩,⟨⟨(R u1 Z817 1),(R Z5206 u60 60),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1761 u66 66),(R Z6374 u99 99),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7126 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z4058,(R Z7728 u116 116),Z4058,Z4058⟩⟩⟩,⟨⟨⟨Z269,(R Z4742 u76 76),Z269,Z269⟩,⟨Z1077,(R (R Z5506 u56 56) u60 60),Z1077,Z1077⟩,⟨(R u7 Z1995 7),(R Z6801 u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3352,Z7287,Z3352,Z3352⟩⟩,⟨⟨Z476,(R Z4894 u76 76),Z476,Z476⟩,⟨Z1317,(R (R (R Z5640 u32 32) u56 56) u96 96),Z1317,Z1317⟩,⟨(R u48 Z2249 48),Z6905,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3566,(R Z7448 u104 104),Z3566,Z3566⟩⟩,⟨⟨Z654,(R (R Z5086 u60 60) u84 84),Z654,Z654⟩,⟨(R Z1497 u125 125),(R (R Z5866 u56 56) u60 60),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2507,Z7026,Z2507,Z2507⟩,⟨Z3786,Z7579,Z3786,Z3786⟩⟩,⟨⟨Z882,(R Z5308 u60 60),Z882,Z882⟩,⟨Z1823,Z6566,Z1823,Z1823⟩,⟨(R (R Z2849 u56 56) u63 63),(R Z7163 u104 104),(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩,⟨Z4258,(R (R Z7777 u99 99) u104 104),Z4258,Z4258⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4426 u32 32) u96 96),(R (R Z7828 u99 99) u116 116),(R u1 Z18 1)⟩,⟨Z942,Z5359,Z942,Z942⟩,⟨(R (R Z1866 u99 99) u104 104),Z6733,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),(R Z7195 u99 99),(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4774 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1126 u118 118),(R (R Z5584 u56 56) u60 60),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 Z2125 121),(R Z6837 u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3424,Z7326,Z3424,Z3424⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z4946,(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨Z1363,(R Z5679 u63 63),Z1363,Z1363⟩,⟨(R (R Z2320 u46 46) u61 61),Z6933,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3647,(R Z7479 u104 104),Z3647,Z3647⟩⟩,⟨⟨Z693,(R (R Z5136 u60 60) u84 84),Z693,Z693⟩,⟨(R u1 Z1663 1),Z6066,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2596,(R Z7066 u116 116),Z2596,Z2596⟩,⟨Z3840,(R (R Z7625 u104 104) u116 116),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4461 u32 32) u60 60) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z979,(R Z5406 u60 60),Z979,Z979⟩,⟨Z1914,Z6755,Z1914,Z1914⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7222 u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4826 u32 32) u76 76) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1206 u32 32) u56 56),(R (R Z5603 u32 32) u96 96),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z2171,(R (R Z6867 u99 99) u116 116),Z2171,Z2171⟩,⟨Z3454,(R (R Z7378 u99 99) u104 104),Z3454,Z3454⟩⟩,⟨⟨Z562,(R (R (R Z4989 u32 32) u60 60) u96 96),Z562,Z562⟩,⟨Z1394,(R Z5760 u63 63),Z1394,Z1394⟩,⟨(R u126 Z2382 126),Z6965,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3694,Z7502,Z3694,Z3694⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5180 u56 56) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1734,Z6238,Z1734,Z1734⟩,⟨(R (R (R Z2663 u99 99) u116 116) u123 123),Z7092,(R (R (R Z2663 u99 99) u116 116) u123 123),(R (R (R Z2663 u99 99) u116 116) u123 123)⟩,⟨(R (R (R Z3998 u32 32) u76 76) u96 96),(R Z7698 u99 99),(R (R (R Z3998 u32 32) u76 76) u96 96),(R (R (R Z3998 u32 32) u76 76) u96 96)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u76 76) u84 84),Z4575,(R (R (R Z188 u66 66) u76 76) u84 84),(R (R (R Z188 u66 66) u76 76) u84 84)⟩,⟨Z1046,(R (R (R Z5442 u32 32) u63 63) u96 96),Z1046,Z1046⟩,⟨(R (R Z1971 u104 104) u118 118),Z6783,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R (R (R Z3260 u123 123) u125 125) u128 128),Z7266,(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4857 u60 60) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1277 121),(R (R Z5621 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2219,Z6892,Z2219,Z2219⟩,⟨Z3517,Z7419,Z3517,Z3517⟩⟩,⟨⟨Z625,(R (R Z5055 u56 56) u63 63),Z625,Z625⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5826 u60 60),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2451 u79 79) u112 112),Z6995,(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,⟨Z3739,(R Z7534 u104 104),Z3739,Z3739⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5237 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1773,Z6390,Z1773,Z1773⟩,⟨Z2757,Z7141,Z2757,Z2757⟩,⟨Z4107,(R Z7746 u116 116),Z4107,Z4107⟩⟩⟩,⟨⟨⟨Z289,(R (R Z4748 u56 56) u76 76),Z289,Z289⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5513 u32 32) u96 96),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2023 71),Z6806,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3359,Z7294,Z3359,Z3359⟩⟩,⟨⟨(R (R Z490 u66 66) u76 76),(R (R (R Z4901 u56 56) u60 60) u76 76),(R (R Z490 u66 66) u76 76),(R (R Z490 u66 66) u76 76)⟩,⟨Z1325,(R (R (R Z5644 u32 32) u56 56) u96 96),Z1325,Z1325⟩,⟨(R u48 Z2260 48),(R Z6912 u104 104),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3572,(R Z7456 u104 104),Z3572,Z3572⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z5102 u32 32) u84 84) u96 96),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u126 Z1535 126),Z5958,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2535 121),(R Z7034 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3800,(R Z7586 u116 116),Z3800,Z3800⟩⟩,⟨⟨Z888,Z5317,Z888,Z888⟩,⟨Z1827,(R (R Z6634 u99 99) u104 104),Z1827,Z1827⟩,⟨Z2853,(R Z7168 u116 116),Z2853,Z2853⟩,⟨Z4278,(R (R Z7789 u104 104) u116 116),Z4278,Z4278⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4433 u32 32) u96 96),(R (R Z7844 u104 104) u116 116),(R u65 Z31 65)⟩,⟨(R (R Z966 u84 84) u87 87),Z5373,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R (R Z1870 u104 104) u116 116),Z6738,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u57 Z2945 57),(R Z7200 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4782 u60 60) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1135 7),(R (R Z5589 u32 32) u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2136,(R Z6846 u116 116),Z2136,Z2136⟩,⟨Z3430,Z7337,Z3430,Z3430⟩⟩,⟨⟨Z550,(R Z4951 u63 63),Z550,Z550⟩,⟨Z1370,(R Z5700 u60 60),Z1370,Z1370⟩,⟨Z2326,(R Z6939 u99 99),Z2326,Z2326⟩,⟨Z3658,Z7485,Z3658,Z3658⟩⟩,⟨⟨Z701,(R (R Z5145 u56 56) u84 84),Z701,Z701⟩,⟨(R u65 Z1692 65),(R Z6082 u104 104),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2612 u116 116) u118 118),Z7072,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3866,(R Z7636 u99 99),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4467 u32 32) u63 63) u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z983,(R Z5413 u60 60),Z983,Z983⟩,⟨(R Z1922 u69 69),Z6760,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u57 Z3033 57),Z7227,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z386 u104 104),(R (R (R Z4830 u32 32) u76 76) u96 96),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R (R Z5607 u32 32) u63 63) u96 96),(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R (R Z1230 u84 84) u87 87) u96 96)⟩,⟨Z2180,(R Z6875 u104 104),Z2180,Z2180⟩,⟨Z3470,(R Z7393 u116 116),Z3470,Z3470⟩⟩,⟨⟨Z566,(R Z5011 u63 63),Z566,Z566⟩,⟨Z1408,(R Z5781 u60 60),Z1408,Z1408⟩,⟨(R u126 Z2394 126),(R Z6975 u99 99),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3710,Z7512,Z3710,Z3710⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z5188 u60 60) u84 84),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1743,Z6310,Z1743,Z1743⟩,⟨Z2670,(R Z7102 u104 104),Z2670,Z2670⟩,⟨(R Z4014 u76 76),(R Z7710 u116 116),(R Z4014 u76 76),(R Z4014 u76 76)⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u76 76) u84 84),(R (R Z4722 u56 56) u60 60),(R (R (R Z193 u66 66) u76 76) u84 84),(R (R (R Z193 u66 66) u76 76) u84 84)⟩,⟨Z1058,(R Z5462 u60 60),Z1058,Z1058⟩,⟨Z1977,Z6789,Z1977,Z1977⟩,⟨Z3321,(R Z7274 u99 99),Z3321,Z3321⟩⟩,⟨⟨Z452,(R (R Z4866 u60 60) u76 76),Z452,Z452⟩,⟨Z1288,(R (R Z5626 u32 32) u96 96),Z1288,Z1288⟩,⟨(R Z2238 u123 123),(R Z6896 u104 104),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3527,(R Z7429 u104 104),Z3527,Z3527⟩⟩,⟨⟨Z644,(R Z5069 u84 84),Z644,Z644⟩,⟨Z1479,(R (R Z5836 u56 56) u63 63),Z1479,Z1479⟩,⟨(R u64 (R u48 Z2460 48) 64),Z7005,(R u64 (R u48 Z2460 48) 64),(R u64 (R u48 Z2460 48) 64)⟩,⟨Z3757,Z7554,Z3757,Z3757⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5242 u32 32) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1789,Z6454,Z1789,Z1789⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7150 u116 116),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨(R (R (R Z4139 u32 32) u84 84) u96 96),(R Z7753 u99 99),(R (R (R Z4139 u32 32) u84 84) u96 96),(R (R (R Z4139 u32 32) u84 84) u96 96)⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z4752 u76 76) u84 84),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1103,(R (R (R Z5518 u32 32) u56 56) u96 96),Z1103,Z1103⟩,⟨(R Z2053 u56 56),(R Z6811 u99 99),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3376,Z7299,Z3376,Z3376⟩⟩,⟨⟨Z499,(R Z4912 u84 84),Z499,Z499⟩,⟨Z1336,(R (R (R Z5648 u32 32) u60 60) u96 96),Z1336,Z1336⟩,⟨Z2282,Z6919,Z2282,Z2282⟩,⟨Z3594,(R Z7461 u99 99),Z3594,Z3594⟩⟩,⟨⟨Z680,(R (R (R Z5117 u32 32) u84 84) u96 96),Z680,Z680⟩,⟨(R u126 Z1546 126),Z5994,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2544 121),Z7043,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3806,Z7591,Z3806,Z3806⟩⟩,⟨⟨Z908,(R (R Z5340 u32 32) u96 96),Z908,Z908⟩,⟨Z1831,Z6715,Z1831,Z1831⟩,⟨Z2859,Z7177,Z2859,Z2859⟩,⟨Z4299,(R (R Z7801 u99 99) u116 116),Z4299,Z4299⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4370 u32 32) u96 96),(R Z7819 u99 99),(R u1 Z7 1)⟩,⟨(R (R Z916 u66 66) u84 84),(R (R Z5346 u32 32) u96 96),(R (R Z916 u66 66) u84 84),(R (R Z916 u66 66) u84 84)⟩,⟨Z1836,Z6723,Z1836,Z1836⟩,⟨(R Z2873 u87 87),(R Z7186 u116 116),(R Z2873 u87 87),(R Z2873 u87 87)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4762 u76 76) u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1110,(R Z5549 u60 60),Z1110,Z1110⟩,⟨(R u57 Z2102 57),(R Z6822 u99 99),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3385,(R Z7305 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z517,Z4921,Z517,Z517⟩,⟨Z1341,Z5654,Z1341,Z1341⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z6925 u99 99),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3611,(R Z7470 u99 99),Z3611,Z3611⟩⟩,⟨⟨Z685,(R (R (R Z5123 u32 32) u84 84) u96 96),Z685,Z685⟩,⟨(R Z1579 u63 63),Z6030,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2556,Z7054,Z2556,Z2556⟩,⟨Z3824,Z7596,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4446 u32 32) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z972,(R Z5380 u60 60),Z972,Z972⟩,⟨Z1897,Z6745,Z1897,Z1897⟩,⟨(R u121 Z2952 121),Z7205,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4796 u56 56) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z5595 u32 32) u56 56) u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2160 u58 58),(R Z6858 u104 104),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3441,(R Z7348 u104 104),Z3441,Z3441⟩⟩,⟨⟨Z555,(R (R Z4981 u32 32) u96 96),Z555,Z555⟩,⟨Z1379,(R Z5715 u60 60),Z1379,Z1379⟩,⟨Z2339,Z6946,Z2339,Z2339⟩,⟨Z3671,Z7492,Z3671,Z3671⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5155 u60 60) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1706 u99 99),Z6118,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2632,(R Z7077 u104 104),Z2632,Z2632⟩,⟨(R Z3903 u84 84),(R (R Z7668 u99 99) u104 104),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨Z141,Z4494,Z141,Z141⟩,⟨Z988,(R (R Z5433 u32 32) u96 96),Z988,Z988⟩,⟨Z1931,(R Z6772 u99 99),Z1931,Z1931⟩,⟨(R u126 Z3205 126),Z7245,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R (R Z4836 u32 32) u60 60) u76 76) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1248 57),(R (R Z5613 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2188,Z6885,Z2188,Z2188⟩,⟨Z3498,Z7407,Z3498,Z3498⟩⟩,⟨⟨Z599,(R Z5033 u56 56),Z599,Z599⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5794 u60 60),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R Z2427 u63 63),Z6981,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3718,(R Z7520 u116 116),Z3718,Z3718⟩⟩,⟨⟨(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),Z5198,(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112)⟩,⟨Z1752,Z6362,Z1752,Z1752⟩,⟨(R (R Z2692 u56 56) u60 60),(R Z7121 u99 99),(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩,⟨(R (R Z4046 u63 63) u76 76),(R Z7724 u104 104),(R (R Z4046 u63 63) u76 76),(R (R Z4046 u63 63) u76 76)⟩⟩⟩,⟨⟨⟨Z247,(R Z4739 u76 76),Z247,Z247⟩,⟨(R Z1074 u69 69),(R Z5497 u60 60),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u7 Z1990 7),Z6795,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3337,(R Z7281 u116 116),Z3337,Z3337⟩⟩,⟨⟨Z462,(R (R Z4881 u60 60) u76 76),Z462,Z462⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R (R Z5631 u32 32) u63 63) u96 96),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2244,Z6902,Z2244,Z2244⟩,⟨Z3550,(R Z7442 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z5080 u84 84),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1490,(R (R Z5860 u56 56) u60 60),Z1490,Z1490⟩,⟨(R u64 (R u48 Z2471 48) 64),(R Z7021 u99 99),(R u64 (R u48 Z2471 48) 64),(R u64 (R u48 Z2471 48) 64)⟩,⟨Z3780,Z7568,Z3780,Z3780⟩⟩,⟨⟨Z875,(R Z5275 u60 60),Z875,Z875⟩,⟨Z1820,Z6554,Z1820,Z1820⟩,⟨Z2838,(R Z7157 u99 99),Z2838,Z2838⟩,⟨(R (R Z4182 u60 60) u84 84),Z7763,(R (R Z4182 u60 60) u84 84),(R (R Z4182 u60 60) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4407,(R (R Z7824 u99 99) u104 104),(R u1 Z15 1)⟩,⟨Z938,(R (R (R Z5350 u32 32) u60 60) u96 96),Z938,Z938⟩,⟨Z1844,(R Z6729 u116 116),Z1844,Z1844⟩,⟨(R Z2877 u87 87),Z7192,(R Z2877 u87 87),(R Z2877 u87 87)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4767 u63 63) u76 76) u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1119,(R Z5578 u56 56),Z1119,Z1119⟩,⟨(R u121 Z2119 121),(R Z6834 u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3413,Z7320,Z3413,Z3413⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4936 u63 63),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1352,Z5663,Z1352,Z1352⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6930 u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3642,(R Z7474 u104 104),Z3642,Z3642⟩⟩,⟨⟨Z690,(R Z5127 u84 84),Z690,Z690⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),Z6046,(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7061 u99 99),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3835,(R (R Z7613 u99 99) u104 104),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4455 u32 32) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z976,(R Z5388 u60 60),Z976,Z976⟩,⟨Z1905,Z6751,Z1905,Z1905⟩,⟨(R u121 Z2963 121),Z7215,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4811 u60 60) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1182,(R (R Z5599 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2164,(R (R Z6864 u99 99) u104 104),Z2164,Z2164⟩,⟨Z3447,(R Z7370 u99 99),Z3447,Z3447⟩⟩,⟨⟨Z559,(R (R Z4986 u32 32) u96 96),Z559,Z559⟩,⟨(R Z1390 u123 123),(R Z5745 u60 60),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R Z2346 u125 125),Z6959,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3689,Z7497,Z3689,Z3689⟩⟩,⟨⟨(R u7 Z719 7),(R Z5168 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1724,(R Z6150 u104 104),Z1724,Z1724⟩,⟨Z2652,Z7083,Z2652,Z2652⟩,⟨(R Z3983 u76 76),(R Z7683 u116 116),(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩⟩,⟨⟨⟨Z163,Z4558,Z163,Z163⟩,⟨Z1023,(R (R Z5439 u32 32) u96 96),Z1023,Z1023⟩,⟨Z1955,Z6780,Z1955,Z1955⟩,⟨Z3257,(R Z7255 u116 116),Z3257,Z3257⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4846 u56 56) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1271 121),(R (R Z5617 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2212,Z6889,Z2212,Z2212⟩,⟨Z3505,Z7413,Z3505,Z3505⟩⟩,⟨⟨Z621,(R Z5052 u60 60),Z621,Z621⟩,⟨Z1461,(R (R Z5814 u56 56) u60 60),Z1461,Z1461⟩,⟨Z2444,Z6988,Z2444,Z2444⟩,⟨Z3735,Z7527,Z3735,Z3735⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5222 u32 32) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1762 u66 66),Z6378,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7132 u104 104),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z4062,Z7742,Z4062,Z4062⟩⟩⟩,⟨⟨⟨Z270,(R Z4745 u76 76),Z270,Z270⟩,⟨Z1079,(R (R Z5509 u32 32) u96 96),Z1079,Z1079⟩,⟨(R u7 Z1996 7),Z6802,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3353,(R Z7288 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z485,(R (R Z4895 u56 56) u76 76),Z485,Z485⟩,⟨Z1319,(R (R (R Z5641 u32 32) u60 60) u96 96),Z1319,Z1319⟩,⟨(R u48 Z2253 48),Z6906,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3568,Z7449,Z3568,Z3568⟩⟩,⟨⟨Z657,(R (R (R Z5089 u32 32) u84 84) u96 96),Z657,Z657⟩,⟨(R Z1498 u125 125),(R (R Z5867 u56 56) u63 63),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u57 Z2509 57),(R (R Z7029 u104 104) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3787,(R Z7583 u104 104),Z3787,Z3787⟩⟩,⟨⟨Z884,(R (R Z5310 u56 56) u60 60),Z884,Z884⟩,⟨Z1824,(R Z6602 u99 99),Z1824,Z1824⟩,⟨(R (R Z2850 u56 56) u63 63),(R Z7164 u104 104),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩,⟨(R (R Z4262 u32 32) u96 96),(R (R Z7780 u99 99) u116 116),(R (R Z4262 u32 32) u96 96),(R (R Z4262 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4427 u32 32) u96 96),(R (R Z7830 u99 99) u116 116),(R u65 Z25 65)⟩,⟨Z943,(R Z5361 u60 60),Z943,Z943⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),Z6734,(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z7197 u104 104),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4775 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1127 u118 118),(R (R Z5585 u56 56) u63 63),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 Z2126 121),(R Z6841 u99 99),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3425,(R Z7330 u116 116),Z3425,Z3425⟩⟩,⟨⟨Z547,Z4947,Z547,Z547⟩,⟨Z1364,(R Z5685 u60 60),Z1364,Z1364⟩,⟨Z2322,Z6934,Z2322,Z2322⟩,⟨Z3649,(R (R Z7481 u104 104) u116 116),Z3649,Z3649⟩⟩,⟨⟨Z696,(R Z5138 u84 84),Z696,Z696⟩,⟨(R u1 Z1666 1),Z6070,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2607 u116 116) u118 118),Z7068,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3841,(R Z7626 u104 104),Z3841,Z3841⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4462 u32 32) u60 60) u96 96),Z88,Z88⟩,⟨Z980,Z5408,Z980,Z980⟩,⟨(R Z1919 u69 69),Z6756,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7223,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4827 u32 32) u76 76) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R Z5604 u32 32) u96 96),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2173,(R Z6869 u104 104),Z2173,Z2173⟩,⟨Z3455,(R (R Z7381 u99 99) u116 116),Z3455,Z3455⟩⟩,⟨⟨Z563,(R (R (R Z4990 u32 32) u63 63) u96 96),Z563,Z563⟩,⟨Z1396,(R Z5766 u60 60),Z1396,Z1396⟩,⟨(R u126 Z2384 126),(R Z6966 u104 104),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3696,(R Z7507 u104 104),Z3696,Z3696⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5181 u60 60) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1735,Z6254,Z1735,Z1735⟩,⟨(R (R (R Z2664 u99 99) u116 116) u123 123),(R Z7093 u116 116),(R (R (R Z2664 u99 99) u116 116) u123 123),(R (R (R Z2664 u99 99) u116 116) u123 123)⟩,⟨(R (R (R Z3999 u32 32) u76 76) u96 96),(R Z7700 u104 104),(R (R (R Z3999 u32 32) u76 76) u96 96),(R (R (R Z3999 u32 32) u76 76) u96 96)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),(R Z4582 u60 60),(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,⟨Z1049,Z5443,Z1049,Z1049⟩,⟨(R (R Z1973 u104 104) u118 118),Z6785,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7267 u104 104),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4859 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1279 121),(R (R (R Z5622 u32 32) u56 56) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2222,Z6893,Z2222,Z2222⟩,⟨Z3519,Z7420,Z3519,Z3519⟩⟩,⟨⟨Z631,(R (R (R Z5060 u32 32) u84 84) u96 96),Z631,Z631⟩,⟨Z1475,Z5828,Z1475,Z1475⟩,⟨(R (R Z2452 u79 79) u112 112),(R Z6996 u104 104),(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,⟨Z3741,(R (R Z7547 u99 99) u104 104),Z3741,Z3741⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5238 u32 32) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1779,(R Z6394 u116 116),Z1779,Z1779⟩,⟨Z2758,(R Z7143 u116 116),Z2758,Z2758⟩,⟨(R Z4130 u84 84),(R (R Z7749 u99 99) u104 104),(R Z4130 u84 84),(R Z4130 u84 84)⟩⟩⟩,⟨⟨⟨Z293,(R (R Z4749 u60 60) u76 76),Z293,Z293⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5515 u32 32) u96 96),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u48 Z2035 48),Z6807,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3372,Z7295,Z3372,Z3372⟩⟩,⟨⟨(R Z491 u66 66),(R (R (R Z4903 u60 60) u63 63) u76 76),(R Z491 u66 66),(R Z491 u66 66)⟩,⟨Z1326,(R (R (R Z5645 u32 32) u60 60) u96 96),Z1326,Z1326⟩,⟨Z2270,Z6913,Z2270,Z2270⟩,⟨Z3574,Z7457,Z3574,Z3574⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5113 u60 60) u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1536 126),Z5962,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2538 121),Z7038,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3801,Z7588,Z3801,Z3801⟩⟩,⟨⟨Z895,Z5323,Z895,Z895⟩,⟨Z1828,(R (R Z6646 u99 99) u116 116),Z1828,Z1828⟩,⟨Z2854,(R Z7170 u116 116),Z2854,Z2854⟩,⟨Z4290,Z7791,Z4290,Z4290⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4434 u32 32) u96 96),(R (R Z7846 u104 104) u116 116),(R u65 Z32 65)⟩,⟨(R Z967 u84 84),Z5376,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1871,Z6740,Z1871,Z1871⟩,⟨(R u57 Z2946 57),Z7201,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4786 u32 32) u76 76) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1137 7),(R (R Z5590 u32 32) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2140,Z6853,Z2140,Z2140⟩,⟨Z3433,Z7339,Z3433,Z3433⟩⟩,⟨⟨Z551,(R (R Z4953 u32 32) u96 96),Z551,Z551⟩,⟨Z1372,(R Z5703 u60 60),Z1372,Z1372⟩,⟨Z2330,Z6940,Z2330,Z2330⟩,⟨Z3661,(R Z7486 u116 116),Z3661,Z3661⟩⟩,⟨⟨Z702,(R (R Z5146 u60 60) u84 84),Z702,Z702⟩,⟨(R u65 Z1694 65),Z6090,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,Z7073,Z2613,Z2613⟩,⟨Z3868,Z7639,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4470,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z984,(R (R Z5415 u56 56) u60 60),Z984,Z984⟩,⟨(R Z1923 u69 69),Z6761,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u57 Z3034 57),(R Z7236 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z387,(R (R (R Z4832 u32 32) u76 76) u96 96),Z387,Z387⟩,⟨(R (R (R Z1233 u84 84) u87 87) u96 96),(R (R Z5608 u32 32) u96 96),(R (R (R Z1233 u84 84) u87 87) u96 96),(R (R (R Z1233 u84 84) u87 87) u96 96)⟩,⟨Z2183,(R (R Z6876 u104 104) u116 116),Z2183,Z2183⟩,⟨Z3471,Z7398,Z3471,Z3471⟩⟩,⟨⟨Z567,Z5017,Z567,Z567⟩,⟨Z1424,(R Z5784 u60 60),Z1424,Z1424⟩,⟨(R Z2396 u112 112),Z6976,(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3712,(R Z7515 u99 99),Z3712,Z3712⟩⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),(R (R Z5189 u63 63) u84 84),(R (R (R Z805 u76 76) u79 79) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨Z1744,Z6318,Z1744,Z1744⟩,⟨Z2676,(R Z7105 u116 116),Z2676,Z2676⟩,⟨(R Z4019 u76 76),(R (R Z7713 u99 99) u104 104),(R Z4019 u76 76),(R Z4019 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4733 u76 76) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1067,Z5464,Z1067,Z1067⟩,⟨(R u7 Z1981 7),Z6790,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3322,(R Z7275 u99 99),Z3322,Z3322⟩⟩,⟨⟨Z453,(R (R Z4867 u63 63) u76 76),Z453,Z453⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5627 u32 32) u96 96),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2239 u99 99) u123 123),Z6897,(R (R Z2239 u99 99) u123 123),(R (R Z2239 u99 99) u123 123)⟩,⟨Z3531,Z7430,Z3531,Z3531⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R Z5071 u60 60) u84 84),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1481,(R (R Z5837 u60 60) u63 63),Z1481,Z1481⟩,⟨(R u48 Z2461 48),(R Z7014 u116 116),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3763,(R Z7555 u116 116),Z3763,Z3763⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5243 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1790,Z6494,Z1790,Z1790⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7152 u99 99),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨(R Z4142 u84 84),(R Z7754 u104 104),(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R (R (R Z4755 u32 32) u76 76) u84 84) u96 96),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1104,(R (R (R Z5519 u32 32) u60 60) u96 96),Z1104,Z1104⟩,⟨Z2083,(R Z6813 u104 104),Z2083,Z2083⟩,⟨Z3378,(R Z7300 u99 99),Z3378,Z3378⟩⟩,⟨⟨Z500,(R Z4915 u84 84),Z500,Z500⟩,⟨Z1337,(R (R (R Z5649 u32 32) u63 63) u96 96),Z1337,Z1337⟩,⟨(R Z2289 u112 112),Z6920,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3595,(R Z7463 u104 104),Z3595,Z3595⟩⟩,⟨⟨Z681,(R (R (R Z5118 u32 32) u84 84) u96 96),Z681,Z681⟩,⟨(R Z1547 u96 96),Z5998,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u121 Z2547 121),(R Z7048 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3808,(R Z7592 u104 104),Z3808,Z3808⟩⟩,⟨⟨(R (R Z911 u66 66) u84 84),(R (R Z5341 u32 32) u96 96),(R (R Z911 u66 66) u84 84),(R (R Z911 u66 66) u84 84)⟩,⟨Z1832,Z6716,Z1832,Z1832⟩,⟨Z2862,Z7179,Z2862,Z2862⟩,⟨(R (R Z4318 u32 32) u96 96),(R Z7806 u116 116),(R (R Z4318 u32 32) u96 96),(R (R Z4318 u32 32) u96 96)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35697 ok35697)
