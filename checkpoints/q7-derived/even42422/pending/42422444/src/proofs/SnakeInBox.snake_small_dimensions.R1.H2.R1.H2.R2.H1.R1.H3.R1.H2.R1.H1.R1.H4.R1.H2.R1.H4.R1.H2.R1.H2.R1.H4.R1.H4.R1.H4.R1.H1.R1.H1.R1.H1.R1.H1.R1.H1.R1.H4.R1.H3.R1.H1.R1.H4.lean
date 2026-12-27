import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s20901 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 12482723880) (lf 90117) (lf 90117)) (node (lf 102816082649251) (lf 1103500665089097736) (lf 102816082649251) (lf 102816082649251)) (node (lf 102762974726248130400632852) (lf 8560226107782356140102) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3211569)) (node (node (lf 81000834017446539126980612) (lf 11543461932) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959857203) (lf 134705074077790) (lf 3959857203) (lf 3959857203)) (lf 1013431976714764496) (lf 3391851)) (node (node (lf 14295408787) (lf 102261695660090) (lf 14295408787) (lf 14295408787)) (node (lf 1564847) (lf 7969687075554907602964) (lf 1564847) (lf 1564847)) (lf 15906676941) (lf 102263910383674)) (node (node (lf 4228112411) (lf 1117009263874228308) (lf 4228112411) (lf 4228112411)) (node (lf 99739700883462732043010058) (lf 127555697704992) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1941693) (lf 10469310492))) (node (node (node (lf 1204363) (lf 1117009263874179112) (lf 1204363) (lf 1204363)) (node (lf 97318390292621) (lf 1103490770289606676) (lf 97318390292621) (lf 97318390292621)) (lf 66526963769429) (lf 3309887)) (node (node (lf 81605370723245044590002182) (lf 954875276826345524) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819259559) (lf 1103509466550960216) (lf 12819259559) (lf 12819259559)) (lf 107598678076773038304280612) (lf 3187075)) (node (node (lf 12416376981) (lf 1116998268757917760) (lf 12416376981) (lf 12416376981)) (node (lf 1663171) (lf 7305604289999667413014) (lf 1663171) (lf 1663171)) (lf 1007715) (lf 116557292945492)) (node (node (lf 2617548835) (lf 136347495645270) (lf 2617548835) (lf 2617548835)) (node (lf 15906513101) (lf 828759099599880230) (lf 15906513101) (lf 15906513101)) (lf 3195139) (lf 1116978477548339228))) (node (node (node (lf 1155205) (lf 16643981352) (lf 1155205) (lf 1155205)) (node (lf 3288719399) (lf 1103478676735262756) (lf 3288719399) (lf 3288719399)) (lf 1810525) (lf 3211601)) (node (node (lf 2214731785) (lf 125351037157428) (lf 2214731785) (lf 2214731785)) (node (lf 11585104751532957909018) (lf 8560262102494514708488) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 131407277777063) (lf 10470121500)) (node (node (lf 85231410240267290920763402) (lf 1035940071327055948) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15369674957) (lf 936849887629803542) (lf 15369674957) (lf 15369674957)) (lf 958549) (lf 1106006)) (node (node (lf 55528894341157) (lf 15033172058) (lf 55528894341157) (lf 55528894341157)) (node (lf 16040730831) (lf 8560181056392919564330) (lf 16040730831) (lf 16040730831)) (lf 3211535) (lf 954848890023739420))) (node (node (node (lf 1187977) (lf 8412634126500250615852) (lf 1187977) (lf 1187977)) (node (lf 1450033) (lf 1103496269055787046) (lf 1450033) (lf 1450033)) (lf 14832738461) (lf 3473755)) (node (node (lf 1812127763) (lf 868404) (lf 1812127763) (lf 1812127763)) (node (lf 12684992669) (lf 8560054939110678544396) (lf 12684992669) (lf 12684992669)) (lf 15638257893) (lf 116557561364532)) (node (node (lf 10478164982626875768844) (lf 125358016593996) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 15638077639) (lf 855768595756744730) (lf 15638077639) (lf 15638077639)) (lf 1121530463204868280) (lf 15436144742)) (node (node (lf 57727112241189) (lf 136354743648356) (lf 57727112241189) (lf 57727112241189)) (node (lf 123709085556881) (lf 1044939579503476798) (lf 123709085556881) (lf 123709085556881)) (lf 3440925) (lf 125354795368476)))) (node (node (node (node (lf 548875) (lf 954875276826345512) (lf 548875) (lf 548875)) (node (lf 1417261) (lf 1103472078054785036) (lf 1417261) (lf 1417261)) (node (lf 14564368533) (lf 8560262138778398425162) (lf 14564368533) (lf 14564368533)) (lf 3391797)) (node (node (lf 112711552868493) (lf 125355869110316) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466531) (lf 1103500668712976446) (lf 1466531) (lf 1466531)) (lf 1153045214430691536) (lf 3285391)) (node (node (lf 14295408773) (lf 125356808634426) (lf 14295408773) (lf 14295408773)) (node (lf 175926223028272) (lf 7969732111551181389844) (lf 175926223028272) (lf 175926223028272)) (lf 1957999) (lf 1116994971229945914)) (node (node (lf 10671579287) (lf 9150593983432754987092) (lf 10671579287) (lf 10671579287)) (node (lf 927853687049044106) (lf 1044953867785797664) (lf 927853687049044106) (lf 927853687049044106)) (lf 16040845503) (lf 7822194192156302082076))) (node (node (node (lf 1597603) (lf 7114244136) (lf 1597603) (lf 1597603)) (node (lf 97318390243469) (lf 1103478675795738646) (lf 97318390243469) (lf 97318390243469)) (lf 1777877) (lf 3506497)) (node (node (lf 1433745) (lf 1026932871938015284) (lf 1433745) (lf 1433745)) (node (lf 104465954128038) (lf 6493992579054663139336) (lf 104465954128038) (lf 104465954128038)) (lf 15906676963) (lf 3416479)) (node (node (lf 12416360585) (lf 126456722931776) (lf 12416360585) (lf 12416360585)) (node (lf 14161633475) (lf 765694402843901974) (lf 14161633475) (lf 14161633475)) (lf 811059) (lf 1008922874092453972)) (node (node (lf 12013838499) (lf 1117015860944044118) (lf 12013838499) (lf 12013838499)) (node (lf 1695823) (lf 891813892429758502) (lf 1695823) (lf 1695823)) (lf 3514795) (lf 102265050841116))) (node (node (node (lf 73735) (lf 94565113954348) (lf 73735) (lf 73735)) (node (lf 7449468971) (lf 1103490771363348516) (lf 7449468971) (lf 7449468971)) (lf 6241869853) (lf 3375445)) (node (node (lf 5436088337) (lf 136347495612468) (lf 5436088337) (lf 5436088337)) (node (lf 105015911211163) (lf 7674521151578461880332) (lf 105015911211163) (lf 105015911211163)) (lf 1071984270166999238) (lf 1138728)) (node (node (lf 6862900449933387776138) (lf 1008918473160212556) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1630279) (lf 7674701301061115166742) (lf 1630279) (lf 1630279)) (lf 2007253) (lf 123151745499147)) (node (node (lf 125355869642914) (lf 868442) (lf 125355869642914) (lf 125355869642914)) (node (lf 14966972615) (lf 8560262121186212380714) (lf 14966972615) (lf 14966972615)) (lf 3195157) (lf 1008892084881113116))) (node (node (node (lf 352267) (lf 954857684774584364) (lf 352267) (lf 352267)) (node (lf 91880723694654925561987088) (lf 1103509463463952426) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 15101321375) (lf 3440993)) (node (node (lf 14161191059) (lf 7822284280641524072506) (lf 14161191059) (lf 14161191059)) (node (lf 1432179320012783646) (lf 7674701295563557027852) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 109412288176133265261609034) (lf 6040223755)) (node (node (lf 103914386137229) (lf 136353133035596) (lf 103914386137229) (lf 103914386137229)) (node (lf 1777873) (lf 7453250302382673575962) (lf 1777873) (lf 1777873)) (lf 1007725) (lf 1138794)) (node (node (lf 26940786647049) (lf 134701181263908) (lf 26940786647049) (lf 26940786647049)) (node (lf 5839167571) (lf 1044949475108126800) (lf 5839167571) (lf 5839167571)) (lf 3211553) (lf 136349911810076)))) (node (node (node (node (lf 1106053) (lf 112157300195368) (lf 1106053) (lf 1106053)) (node (lf 26941055082509) (lf 1103490769752735756) (lf 26941055082509) (lf 26941055082509)) (lf 52232775720983) (lf 3522869)) (node (node (lf 7526974222789667537028) (lf 136350985551916) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1387172460461703204) (lf 1103503967784779846) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 7181492323) (lf 3252619)) (node (node (lf 1252017190627065862) (lf 136351925076026) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1153027620231151800) (lf 8560145015501272629268) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16040911023) (lf 954875280517398604)) (node (node (lf 14966579351) (lf 126458065109076) (lf 14966579351) (lf 14966579351)) (node (lf 1679437) (lf 8560036937906308562980) (lf 1679437) (lf 1679437)) (lf 140753462083774) (lf 774704904928591900))) (node (node (node (lf 2483101701) (lf 737320) (lf 2483101701) (lf 2483101701)) (node (lf 6936768500368374268044) (lf 134701180551200) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 16711950553) (lf 3211591)) (node (node (lf 1433759) (lf 116554004594740) (lf 1433759) (lf 1433759)) (node (lf 104465551376534) (lf 6494001586253917896712) (lf 104465551376534) (lf 104465551376534)) (lf 9003074085041039229092) (lf 3539325)) (node (node (lf 101165137297544) (lf 8265096220299510841420) (lf 101165137297544) (lf 101165137297544)) (node (lf 15369609411) (lf 828753600967917590) (lf 15369609411) (lf 15369609411)) (lf 2007219) (lf 14227767307)) (node (node (lf 15235113123) (lf 1117018059967332438) (lf 15235113123) (lf 15235113123)) (node (lf 7449747535) (lf 999900283486847014) (lf 7449747535) (lf 7449747535)) (lf 3260681) (lf 8412634117704157593628))) (node (node (node (lf 1122439) (lf 837764095804915756) (lf 1122439) (lf 1122439)) (node (lf 12819243183) (lf 1103503965503078436) (lf 12819243183) (lf 12819243183)) (lf 6241820749) (lf 3490133)) (node (node (lf 14026940557) (lf 136347495645236) (lf 14026940557) (lf 14026940557)) (node (lf 855787295844155546) (lf 7674539165976971395084) (lf 855787295844155546) (lf 855787295844155546)) (lf 1071983720075411622) (lf 11543863340)) (node (node (lf 1286173) (lf 1117004865827717196) (lf 1286173) (lf 1286173)) (node (lf 15503777987) (lf 8560181045397803286550) (lf 15503777987) (lf 15503777987)) (lf 2039929) (lf 1138778)) (node (node (lf 10846892702916925472774) (lf 9150612004428334268512) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 12396644407632502292496) (lf 7969885249331675054128) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3227927) (lf 10469687324))) (node (node (node (lf 1400971) (lf 9150539918246993887276) (lf 1400971) (lf 1400971)) (node (lf 106114751766673) (lf 1103492971191943216) (lf 106114751766673) (lf 106114751766673)) (lf 53332690018337) (lf 3391845)) (node (node (lf 14161240211) (lf 8412634134196832010298) (lf 14161240211) (lf 14161240211)) (node (lf 1581247) (lf 7674755338759085572108) (lf 1581247) (lf 1581247)) (lf 109412288176132714901618730) (lf 1138740)) (node (node (lf 990895282651873420) (lf 1035944469373567060) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1777801) (lf 7674755346455666966554) (lf 1777801) (lf 1777801)) (lf 2105589) (lf 16643981323)) (node (node (lf 1400875) (lf 1103472077786349576) (lf 1400875) (lf 1400875)) (node (lf 6107586627) (lf 7969885257028256448574) (lf 6107586627) (lf 6107586627)) (lf 3162407) (lf 1008900880973791272)))) (node (node (node (node (lf 1597573) (lf 116554273030184) (lf 1597573) (lf 1597573)) (node (lf 11068532859376786292772) (lf 1103472078591655956) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 1777753) (lf 3473723)) (node (node (lf 647185) (lf 1116994970222805044) (lf 647185) (lf 647185)) (node (lf 12416606375) (lf 1103500669518282826) (lf 12416606375) (lf 12416606375)) (lf 15504007331) (lf 3449251)) (node (node (lf 10256777031044682629126) (lf 8265096213702441074752) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1597507) (lf 8560226080294565445652) (lf 1597507) (lf 1597507)) (lf 1007735) (lf 13690830859)) (node (node (lf 10625612834976808796176) (lf 123151745499222) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12249124504285802504204) (lf 8560081973902582349860) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 2105537) (lf 954848888547082268))) (node (node (node (lf 10000343173) (lf 15301640232) (lf 10000343173) (lf 10000343173)) (node (lf 8707709974640019669132) (lf 134703730999328) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 104576584825608357357961242) (lf 3195211)) (node (node (lf 1140957193) (lf 14227767348) (lf 1140957193) (lf 1140957193)) (node (lf 16711688377) (lf 828759097586614280) (lf 16711688377) (lf 16711688377)) (lf 57731273252903) (lf 85767678558219)) (node (node (lf 118759605059720) (lf 9150539935839179931724) (lf 118759605059720) (lf 118759605059720)) (node (lf 1679493) (lf 8560054944608236683286) (lf 1679493) (lf 1679493)) (lf 134155586912434) (lf 123154631229526)) (node (node (lf 29140078370853) (lf 136347495776342) (lf 29140078370853) (lf 29140078370853)) (node (lf 7449731143) (lf 7453277332776530870314) (lf 7449731143) (lf 7449731143)) (lf 3195149) (lf 954848888681562140))) (node (node (node (lf 1122313) (lf 7822338316140471222316) (lf 1122313) (lf 1122313)) (node (lf 16040452267) (lf 101166210785318) (lf 16040452267) (lf 16040452267)) (lf 15101305037) (lf 3277145)) (node (node (lf 936845489248239752) (lf 125351439925300) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12685107373) (lf 828753600296828940) (lf 12685107373) (lf 12685107373)) (lf 66527500754985) (lf 102263909990452)) (node (node (lf 18143888187405) (lf 123158993305676) (lf 18143888187405) (lf 18143888187405)) (node (lf 1777863) (lf 8560226081394077073430) (lf 1777863) (lf 1777863)) (lf 1693419988130267224) (lf 15033524320)) (node (node (lf 15503581351) (lf 136354475212896) (lf 15503581351) (lf 15503581351)) (node (lf 123709085573325) (lf 7969930285327948841008) (lf 123709085573325) (lf 123709085573325)) (lf 3244315) (lf 10469720092))) (node (node (node (lf 42333143932933) (lf 94565114232876) (lf 42333143932933) (lf 42333143932933)) (node (lf 864788446912544912) (lf 1103512762401538096) (lf 864788446912544912) (lf 864788446912544912)) (lf 12986944727638820388896) (lf 3539301)) (node (node (lf 46732801187861) (lf 954865382698156090) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819325087) (lf 7305586274501646270484) (lf 12819325087) (lf 12819325087)) (lf 7315742765) (lf 954865384912748602)) (node (node (lf 2214846487) (lf 1008922871206723668) (lf 2214846487) (lf 2214846487)) (node (lf 15638143113) (lf 972867685371379744) (lf 15638143113) (lf 15638143113)) (lf 2007277) (lf 85767678656540)) (node (node (lf 90068884478223274941366282) (lf 1103486371437723656) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 116562394103954) (lf 8560199081786545356862) (lf 116562394103954) (lf 116562394103954)) (lf 3457325) (lf 5771788328))))) (node (node (node (node (node (lf 155653) (lf 1116994970222805032) (lf 155653) (lf 155653)) (node (lf 783720904639398026) (lf 1103503963624030216) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12544308438262509879316) (lf 8560262136579375169606) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3260721)) (node (node (lf 81000834017453136398098442) (lf 1116987273641672748) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3557187619) (lf 134705745166440) (lf 3557187619) (lf 3557187619)) (lf 1153045214564942040) (lf 3441003)) (node (node (lf 117108525670547) (lf 12482986042) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564831) (lf 8559982885914686996500) (lf 1564831) (lf 1564831)) (lf 15906676909) (lf 12483354682)) (node (node (lf 6375596059) (lf 8412724220483030745172) (lf 6375596059) (lf 6375596059)) (node (lf 99740291179273090748661770) (lf 936857579513495584) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1810621) (lf 1116978477548240924))) (node (node (node (lf 1335435) (lf 123151745466408) (lf 1335435) (lf 1335435)) (node (lf 95119232770189) (lf 1103500665894404116) (lf 95119232770189) (lf 95119232770189)) (lf 1549291054346977364) (lf 3350935)) (node (node (lf 1187979) (lf 112155958018100) (lf 1187979) (lf 1187979)) (node (lf 12819259543) (lf 1103509466953613406) (lf 12819259543) (lf 12819259543)) (lf 13134604255219359170596) (lf 3219847)) (node (node (lf 14563860629) (lf 12885639232) (lf 14563860629) (lf 14563860629)) (node (lf 1728707) (lf 7453178242589612261398) (lf 1728707) (lf 1728707)) (lf 1007699) (lf 116557561380948)) (node (node (lf 2885984291) (lf 1026943867054456918) (lf 2885984291) (lf 2885984291)) (node (lf 14027432077) (lf 7969786164642314584102) (lf 14027432077) (lf 14027432077)) (lf 3285391) (lf 7527109337371195686940))) (node (node (node (lf 11074183301) (lf 864785690750517292) (lf 11074183301) (lf 11074183301)) (node (lf 4228259887) (lf 792723702625468452) (lf 4228259887) (lf 4228259887)) (lf 6510321755) (lf 3244369)) (node (node (lf 3288473609) (lf 126450683002932) (lf 3288473609) (lf 3288473609)) (node (lf 11585104751532957843482) (lf 7453151215494289850380) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 128108608413863) (lf 327687)) (node (node (lf 85232590831888008332066826) (lf 112157300277324) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15369609349) (lf 1044936278686892054) (lf 15369609349) (lf 15369609349)) (lf 958517) (lf 704523)) (node (node (lf 125905692565667) (lf 1117015860944044122) (lf 125905692565667) (lf 125905692565667)) (node (lf 13893198023) (lf 7674755355251759988778) (lf 13893198023) (lf 13893198023)) (lf 3244303) (lf 116558702215196))) (node (node (node (lf 1138699) (lf 918828889097732140) (lf 1138699) (lf 1138699)) (node (lf 35737416622121) (lf 1103500667102363686) (lf 35737416622121) (lf 35737416622121)) (lf 1826911) (lf 3490139)) (node (node (lf 10134659219) (lf 136347495776308) (lf 10134659219) (lf 10134659219)) (node (lf 1564735) (lf 8560081960708442816524) (lf 1564735) (lf 1564735)) (lf 16712016103) (lf 9060401204)) (node (node (lf 86322065875085) (lf 126457528238156) (lf 86322065875085) (lf 86322065875085)) (node (lf 15638143175) (lf 972862187813208090) (lf 15638143175) (lf 15638143175)) (lf 1007723) (lf 15435874315)) (node (node (lf 26940786663433) (lf 15435907174) (lf 26940786663433) (lf 26940786663433)) (node (lf 15101206673) (lf 1044943977549987910) (lf 15101206673) (lf 15101206673)) (lf 3490077) (lf 9150611967044938924060)))) (node (node (node (node (lf 286739) (lf 112155958018088) (lf 286739) (lf 286739)) (node (lf 26941055131685) (lf 1103478675124649996) (lf 26941055131685) (lf 26941055131685)) (node (lf 14832803989) (lf 8560262142076933308496) (lf 14832803989) (lf 14832803989)) (lf 3424565)) (node (node (lf 95118293049477) (lf 9150611975841031946284) (lf 95118293049477) (lf 95118293049477)) (node (lf 1466515) (lf 1103509464806129726) (lf 1466515) (lf 1466515)) (lf 1859683) (lf 3482023)) (node (node (lf 117108525670533) (lf 9150611983537613340730) (lf 117108525670533) (lf 117108525670533)) (node (lf 175926223028256) (lf 828753600833699860) (lf 175926223028256) (lf 175926223028256)) (lf 61030076833871) (lf 105559156588555)) (node (node (lf 12819095707) (lf 1026937270387376212) (lf 12819095707) (lf 12819095707)) (node (lf 113263389532298) (lf 6494001601647080685604) (lf 113263389532298) (lf 113263389532298)) (lf 17181819102) (lf 774704903586414620))) (node (node (node (lf 7158066364012550996100) (lf 704552) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304007577765) (lf 134702523662358) (lf 130304007577765) (lf 130304007577765)) (lf 16711885013) (lf 3522881)) (node (node (lf 1695889) (lf 112157300195380) (lf 1695889) (lf 1695889)) (node (lf 104465954128022) (lf 828752500516749320) (lf 104465954128022) (lf 104465954128022)) (lf 15369789605) (lf 3441021)) (node (node (lf 14563844233) (lf 1116998268758081600) (lf 14563844233) (lf 14563844233)) (node (lf 15235375299) (lf 792716001010778134) (lf 15235375299) (lf 15235375299)) (lf 679987) (lf 1035944471588290644)) (node (node (lf 15235063971) (lf 1035953265466703958) (lf 15235063971) (lf 15235063971)) (node (lf 5436465227) (lf 909828290939273254) (lf 5436465227) (lf 5436465227)) (lf 3178761) (lf 7822338307344378200092))) (node (node (node (lf 188423) (lf 11543150636) (lf 188423) (lf 188423)) (node (lf 4228243495) (lf 1103492970386636836) (lf 4228243495) (lf 4228243495)) (lf 6510321749) (lf 3391829)) (node (node (lf 5436219409) (lf 123151745499188) (lf 5436219409) (lf 5436219409)) (node (lf 102816351084699) (lf 8559964867118130970636) (lf 102816351084699) (lf 102816351084699)) (lf 1071984270166999206) (lf 136348770959400)) (node (node (lf 711654513434574986) (lf 1026932871938129996) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12027664488512300269574) (lf 7969849206241004863510) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 8121147495) (lf 125351037190155)) (node (node (lf 1026915284114751620) (lf 136347495776346) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040714439) (lf 1044936280431722544) (lf 16040714439) (lf 16040714439)) (lf 3227925) (lf 1026906483659030556))) (node (node (node (lf 614411) (lf 954857685043019820) (lf 614411) (lf 614411)) (node (lf 11215841098488869093392) (lf 134702523875376) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 123160269275294) (lf 3490145)) (node (node (lf 10403111059) (lf 864793388808405050) (lf 10403111059) (lf 10403111059)) (node (lf 12953575611) (lf 7453376395475658784780) (lf 12953575611) (lf 12953575611)) (lf 109412288176133265261609002) (lf 125351036878859)) (node (node (lf 846763051944411276) (lf 116554273046612) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1908945) (lf 8560054946807259938842) (lf 1908945) (lf 1908945)) (lf 1007709) (lf 136348502524010)) (node (node (lf 57727649128485) (lf 1103458883646619656) (lf 57727649128485) (lf 57727649128485)) (node (lf 6107603027) (lf 1044953873154637912) (lf 6107603027) (lf 6107603027)) (lf 3244321) (lf 864785690750451752)))) (node (node (node (node (lf 1138821) (lf 13690830888) (lf 1138821) (lf 1138821)) (node (lf 59926672416781) (lf 1103492968776024076) (lf 59926672416781) (lf 59926672416781)) (lf 48934106488855) (lf 3359035)) (node (node (lf 7527046280383705464964) (lf 102260353220660) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1387172460461703188) (lf 1103509465343000646) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 15504023779) (lf 3375481)) (node (node (lf 10256777031044682629126) (lf 112163071557696) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1153027620231151792) (lf 7674737328758622568468) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 131407076245678) (lf 112156226453515)) (node (node (lf 14966841503) (lf 14227947604) (lf 14966841503) (lf 14966841503)) (node (lf 44535388921869) (lf 8560054952304818077732) (lf 44535388921869) (lf 44535388921869)) (lf 15973728446) (lf 94568469331996))) (node (node (node (lf 1409392645) (lf 136347495645224) (lf 1409392645) (lf 1409392645)) (node (lf 8707709976289488486564) (lf 134701985955872) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 2040025) (lf 3227975)) (node (node (lf 1695919) (lf 116554273030196) (lf 1695919) (lf 1695919)) (node (lf 1581241) (lf 828753600028393480) (lf 1581241) (lf 1581241)) (lf 1892455) (lf 3383707)) (node (node (lf 118757323341960) (lf 8486457149184428113996) (lf 118757323341960) (lf 118757323341960)) (node (lf 15369674947) (lf 7305676347593705472022) (lf 15369674947) (lf 15369674947)) (lf 1859795) (lf 14228217940)) (node (node (lf 8338730055520019054755) (lf 126450951569494) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5302214727) (lf 1044936279760633894) (lf 5302214727) (lf 5302214727)) (lf 3293449) (lf 918820093004709916))) (node (node (node (lf 1237127) (lf 9150422824656682041388) (lf 1237127) (lf 1237127)) (node (lf 16040468655) (lf 1103509463061299236) (lf 16040468655) (lf 16040468655)) (lf 6241820701) (lf 3539285)) (node (node (lf 11879456905) (lf 123152416636980) (lf 11879456905) (lf 11879456905)) (node (lf 846779546229620890) (lf 7969687071156861091852) (lf 846779546229620890) (lf 846779546229620890)) (lf 1908841) (lf 1116987273641295879)) (node (node (lf 18143888236565) (lf 8412724216084984234060) (lf 18143888236565) (lf 18143888236565)) (node (lf 15503843527) (lf 7674755344256643710998) (lf 15503843527) (lf 15503843527)) (lf 13872496543863466164312) (lf 1026943867054456843)) (node (node (lf 10847144904496058220550) (lf 126458870415456) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1513254010252525584) (lf 8560181059691454447664) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 3277079) (lf 1116978477548617756))) (node (node (node (lf 1663115) (lf 94564040491052) (lf 1663115) (lf 1663115)) (node (lf 864788446912544912) (lf 1103496269726875696) (lf 864788446912544912) (lf 864788446912544912)) (lf 53332689952801) (lf 3424613)) (node (node (lf 7748434236364146507923) (lf 112162668904506) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953575599) (lf 8781559983183671934988) (lf 12953575599) (lf 12953575599)) (lf 1941613) (lf 136348502523956)) (node (node (lf 990895282651824268) (lf 116555346788436) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1908873) (lf 7969903251635556663322) (lf 1908873) (lf 1908873)) (lf 2105581) (lf 16644137080)) (node (node (lf 58827831877675) (lf 1103473177297993736) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107586579) (lf 8560181067388035842110) (lf 6107586579) (lf 6107586579)) (lf 3162411) (lf 11543085096)))) (node (node (node (node (lf 1204359) (lf 1008922871206674472) (lf 1204359) (lf 1204359)) (node (lf 11068532857727317475340) (lf 1103473178103300116) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 53332287348821) (lf 3506491)) (node (node (lf 253963) (lf 105558888153140) (lf 253963) (lf 253963)) (node (lf 12819308711) (lf 1103509465611436106) (lf 12819308711) (lf 12819308711)) (lf 1035953273856082082) (lf 3473785)) (node (node (lf 1237139) (lf 116561118134336) (lf 1237139) (lf 1237139)) (node (lf 5033746499) (lf 8560262109091584475156) (lf 5033746499) (lf 5033746499)) (lf 974947) (lf 13691347020)) (node (node (lf 10625756950164884652048) (lf 125351037190230) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14027432139) (lf 1044936279626416164) (lf 14027432139) (lf 14027432139)) (lf 17249018081) (lf 85767678754844))) (node (node (node (lf 11074084997) (lf 1117018059967332392) (lf 11074084997) (lf 11074084997)) (node (lf 8707709976289488437388) (lf 134704670638112) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 104576584825608357357895706) (lf 3457357)) (node (node (lf 2214731789) (lf 1117009263874179124) (lf 2214731789) (lf 2214731789)) (node (lf 1531963) (lf 7969786148149640167432) (lf 1531963) (lf 1531963)) (lf 61029808136231) (lf 85767946993675)) (node (node (lf 118759605043336) (lf 112156226535500) (lf 118759605043336) (lf 118759605043336)) (node (lf 1876181) (lf 7674638250666331865110) (lf 1876181) (lf 1876181)) (lf 2007157) (lf 125351037157387)) (node (node (lf 55528357437477) (lf 16643981398) (lf 55528357437477) (lf 55528357437477)) (node (lf 7449862223) (lf 8560081977201117233194) (lf 7449862223) (lf 7449862223)) (lf 3244301) (lf 954848888949997596))) (node (node (node (lf 9740061023700435124228) (lf 918828887755554860) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12819226791) (lf 134702523793446) (lf 12819226791) (lf 12819226791)) (lf 15101304989) (lf 3359067)) (node (node (lf 1204243) (lf 15301640244) (lf 1204243) (lf 1204243)) (node (lf 12685107357) (lf 7453232280287582666764) (lf 12685107357) (lf 12685107357)) (lf 66527500738601) (lf 105557411659787)) (node (node (lf 10478164982626875818004) (lf 9150593979034708475980) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1908935) (lf 8560262110191096102934) (lf 1908935) (lf 1908935)) (lf 1153058410180968664) (lf 15301927012)) (node (node (lf 1035923583015338118) (lf 126459138850916) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15101206735) (lf 8560226095687728234544) (lf 15101206735) (lf 15101206735)) (lf 3293467) (lf 8412724189696705167388))) (node (node (node (lf 42334217805837) (lf 11543429164) (lf 42334217805837) (lf 42334217805837)) (node (lf 105564995960976) (lf 134703463465030) (lf 105564995960976) (lf 105564995960976)) (lf 123710025212113) (lf 3457383)) (node (node (lf 10182836931262867980292) (lf 116560715481146) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1564859) (lf 7453160227091591118868) (lf 1564859) (lf 1564859)) (lf 7315693645) (lf 102260621656075)) (node (node (lf 4228128799) (lf 1026937269984641108) (lf 4228128799) (lf 4228128799)) (node (lf 1044953874766020744) (lf 101166210138144) (lf 1044953874766020744) (lf 1044953874766020744)) (lf 2007261) (lf 85767947091996)) (node (node (lf 90068884532267570048622602) (lf 1103490769484300296) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1744981) (lf 7969930293024530235454) (lf 1744981) (lf 1744981)) (lf 3506477) (lf 6040223784))))) (node (node (node (node (node (lf 548869) (lf 12885426216) (lf 548869) (lf 548869)) (node (lf 837765199746654346) (lf 1103509461182251016) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 12544308438262711230484) (lf 8781695123058330501190) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 3309873)) (node (node (lf 95118293082253) (lf 1008900881645305900) (lf 95118293082253) (lf 95118293082253)) (node (lf 3557187603) (lf 134706147819630) (lf 3557187603) (lf 3557187603)) (lf 1153045214564942032) (lf 3457387)) (node (node (lf 10537312389) (lf 123157785346106) (lf 10537312389) (lf 10537312389)) (node (lf 1581121) (lf 972858889278324756) (lf 1581121) (lf 1581121)) (lf 15906480301) (lf 12482723851)) (node (node (lf 4228112407) (lf 8486511196778003169364) (lf 4228112407) (lf 4228112407)) (node (lf 113813212455107) (lf 972886377069330464) (lf 113813212455107) (lf 113813212455107)) (lf 1153055660864929980) (lf 6862963500321660567580))) (node (node (node (lf 1335443) (lf 125351037157416) (lf 1335443) (lf 1335443)) (node (lf 130303739125901) (lf 1103509461987557396) (lf 130303739125901) (lf 130303739125901)) (lf 15101272277) (lf 3408193)) (node (node (lf 1187975) (lf 112156226453556) (lf 1187975) (lf 1187975)) (node (lf 12013854871) (lf 1103512766159634536) (lf 12013854871) (lf 12013854871)) (lf 13134604257418382426148) (lf 3375485)) (node (node (lf 12416376969) (lf 9150593972437638709312) (lf 12416376969) (lf 12416376969)) (node (lf 1859779) (lf 7674539171474529533974) (lf 1859779) (lf 1859779)) (lf 1007667) (lf 116557561413716)) (node (node (lf 11208532131) (lf 1035951066443415638) (lf 11208532131) (lf 11208532131)) (node (lf 15906480269) (lf 8560081975002093977638) (lf 15906480269) (lf 15906480269)) (lf 3318163) (lf 837755298638151708))) (node (node (node (lf 1220741) (lf 918828887084269612) (lf 1220741) (lf 1220741)) (node (lf 7449485359) (lf 134702523777060) (lf 7449485359) (lf 7449485359)) (lf 6241869909) (lf 3260753)) (node (node (lf 5435957257) (lf 7114244148) (lf 5435957257) (lf 5435957257)) (node (lf 11585104749883086422042) (lf 7969660049559096819724) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 131407143526567) (lf 1105960)) (node (node (lf 102815008792731) (lf 13690912844) (lf 102815008792731) (lf 102815008792731)) (node (lf 15369674885) (lf 7305766419586253045782) (lf 15369674885) (lf 15369674885)) (lf 2040053) (lf 1138774)) (node (node (lf 125905692565637) (lf 125351439925338) (lf 125905692565637) (lf 125905692565637)) (node (lf 14966972619) (lf 7969903260431649685546) (lf 14966972619) (lf 14966972619)) (lf 3260687) (lf 9150539909450900865052))) (node (node (node (lf 106507) (lf 112161729380396) (lf 106507) (lf 106507)) (node (lf 35737416605737) (lf 1103509463195516966) (lf 35737416605737) (lf 35737416605737)) (lf 53332690034775) (lf 3539291)) (node (node (lf 10403094675) (lf 16643981364) (lf 10403094675) (lf 10403094675)) (node (lf 35738356244527) (lf 1044936278015803404) (lf 35738356244527) (lf 35738356244527)) (lf 136355080093924) (lf 5771788299)) (node (node (lf 103914386186381) (lf 13691076684) (lf 103914386186381) (lf 103914386186381)) (node (lf 14564253833) (lf 828753601236353050) (lf 14564253833) (lf 14564253833)) (lf 1007707) (lf 1106026)) (node (node (lf 57727649128487) (lf 136354877866086) (lf 57727649128487) (lf 57727649128487)) (node (lf 1008921229322190992) (lf 1071965575314260038) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3522845) (lf 126454307012636)))) (node (node (node (node (lf 548883) (lf 112156226453544) (lf 548883) (lf 548883)) (node (lf 26941055131661) (lf 792710508485935116) (lf 26941055131661) (lf 26941055131661)) (node (lf 9003002018649834406036) (lf 8560289168072744091736) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3473717)) (node (node (lf 112711552966797) (lf 11543593004) (lf 112711552966797) (lf 112711552966797)) (node (lf 12550824099) (lf 1103492972668338246) (lf 12550824099) (lf 12550824099)) (lf 6913040483) (lf 3359091)) (node (node (lf 954848892909928580) (lf 12483117114) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 175926222913568) (lf 8560081965106489327636) (lf 175926222913568) (lf 175926222913568)) (lf 1648378493358686254) (lf 12886007872)) (node (node (lf 14966579355) (lf 125358553464916) (lf 14966579355) (lf 14966579355)) (node (lf 112163810721930) (lf 828753601907441700) (lf 112163810721930) (lf 112163810721930)) (lf 17181819070) (lf 774704903854850076))) (node (node (node (lf 872488965) (lf 123151745499176) (lf 872488965) (lf 872488965)) (node (lf 103915460010125) (lf 1103509462121775126) (lf 103915460010125) (lf 103915460010125)) (lf 16711950553) (lf 3547567)) (node (node (lf 1433739) (lf 13690830900) (lf 1433739) (lf 1433739)) (node (lf 101167016493206) (lf 7969732104954111623176) (lf 101167016493206) (lf 101167016493206)) (lf 15638241445) (lf 3473789)) (node (node (lf 14564139157) (lf 136352327729216) (lf 14564139157) (lf 14564139157)) (node (lf 1745091) (lf 855766396733489174) (lf 1745091) (lf 1745091)) (lf 111830139851395718072385586) (lf 14227767303)) (node (node (lf 11476983971) (lf 125351439925334) (lf 11476983971) (lf 11476983971)) (node (lf 5436465223) (lf 936849888703545382) (lf 5436465223) (lf 5436465223)) (lf 3211529) (lf 918820091662532636))) (node (node (node (lf 319495) (lf 1116987273641361452) (lf 319495) (lf 319495)) (node (lf 7449600047) (lf 1103496268921569316) (lf 7449600047) (lf 7449600047)) (lf 6510321741) (lf 3424597)) (node (node (lf 9731940489) (lf 7114276916) (lf 9731940489) (lf 9731940489)) (node (lf 855787295844221098) (lf 6272586616372495335436) (lf 855787295844221098) (lf 855787295844221098)) (lf 1044962122311188646) (lf 94567328825388)) (node (node (lf 837756402579759242) (lf 112157300310092) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12027736546106338197510) (lf 8560145016600784257046) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 8121147479) (lf 9329000538)) (node (node (lf 125355399856260) (lf 16643981402) (lf 125355399856260) (lf 125355399856260)) (node (lf 16040845519) (lf 7674701315354766327856) (lf 16040845519) (lf 16040845519)) (lf 3162391) (lf 1035913683047989276))) (node (node (node (lf 1155211) (lf 954857686116761644) (lf 1155211) (lf 1155211)) (node (lf 11215908654132681310224) (lf 1103486374122078256) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 1843297) (lf 3514795)) (node (node (lf 14161207443) (lf 918836584336949306) (lf 14161207443) (lf 14161207443)) (node (lf 12953575611) (lf 7674737324360576057356) (lf 12953575611) (lf 12953575611)) (lf 109412288176133265261412394) (lf 1105972)) (node (node (lf 990878240020267148) (lf 1008922871206690900) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1712265) (lf 1044936278955327514) (lf 1712265) (lf 1712265)) (lf 893021) (lf 136348770959466)) (node (node (lf 57727112224777) (lf 1103463281693196296) (lf 57727112224777) (lf 57727112224777)) (node (lf 6107619411) (lf 1071984267011932264) (lf 6107619411) (lf 6107619411)) (lf 3277089) (lf 94563771711528)))) (node (node (node (node (lf 1204357) (lf 1117004865827602472) (lf 1204357) (lf 1204357)) (node (lf 59926403915789) (lf 1103500665357533196) (lf 59926403915789) (lf 59926403915789)) (lf 47834326425623) (lf 3391803)) (node (node (lf 7527046286980775231620) (lf 102261695397940) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11363716796102272647188) (lf 1103512763877933126) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 15369789635) (lf 3408249)) (node (node (lf 1252047976952643590) (lf 9150503900445091135552) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1153027620231119024) (lf 8560181044298291658772) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 958563) (lf 112159514902604)) (node (node (lf 35736342749213) (lf 1117009263874359380) (lf 35736342749213) (lf 35736342749213)) (node (lf 59928820162573) (lf 828759099465662500) (lf 59928820162573) (lf 59928820162573)) (lf 2105593) (lf 9150359765465805717532))) (node (node (node (lf 2483134469) (lf 15033172008) (lf 2483134469) (lf 2483134469)) (node (lf 8707655931444491223180) (lf 16443179040) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 52232909840411) (lf 3260743)) (node (node (lf 7600842271574581133446) (lf 1008922871206674484) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16711688377) (lf 7969741112153366380552) (lf 16711688377) (lf 16711688377)) (lf 61029942616135) (lf 85765396856843)) (node (node (lf 118759605059732) (lf 954875278302806092) (lf 118759605059732) (lf 118759605059732)) (node (lf 1745101) (lf 7453250300183650320406) (lf 1745101) (lf 1745101)) (lf 1859763) (lf 1117009264881107028)) (node (node (lf 1351717) (lf 15435874390) (lf 1351717) (lf 1351717)) (node (lf 6375989323) (lf 1071957877524906022) (lf 6375989323) (lf 6375989323)) (lf 3326217) (lf 112160655638556))) (node (node (node (lf 1368199) (lf 8412580083304722071596) (lf 1368199) (lf 1368199)) (node (lf 11745452199) (lf 1103512761596231716) (lf 11745452199) (lf 11745452199)) (lf 6241755165) (lf 3178841)) (node (node (lf 14026940553) (lf 15033172020) (lf 14026940553) (lf 14026940553)) (node (lf 855786745484361882) (lf 972854491231813644) (lf 855786745484361882) (lf 855786745484361882)) (lf 66527500755045) (lf 1116987274916986924)) (node (node (lf 18143888236557) (lf 8486511192379956658252) (lf 18143888236557) (lf 18143888236557)) (node (lf 1035941177349128326) (lf 8560199059796312801302) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1693419988264583272) (lf 15033491552)) (node (node (lf 11745419427) (lf 15033253984) (lf 11745419427) (lf 11745419427)) (node (lf 1513262256791076880) (lf 7674755358550294872112) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 3326231) (lf 1026906483659063324))) (node (node (node (lf 1155085) (lf 1008900880974135340) (lf 1155085) (lf 1155085)) (node (lf 105564995961004) (lf 1103500667773452336) (lf 105564995961004) (lf 105564995961004)) (lf 53332287299617) (lf 3457381)) (node (node (lf 1220629) (lf 954865381355978810) (lf 1220629) (lf 1220629)) (node (lf 12953575583) (lf 7969930265536739541004) (lf 12953575583) (lf 12953575583)) (lf 7315742821) (lf 954865384644313146)) (node (node (lf 1302559) (lf 14227783764) (lf 1302559) (lf 1302559)) (node (lf 15638143185) (lf 7969930273233320935450) (lf 15638143185) (lf 15638143185)) (lf 2105565) (lf 918820090991149084)) (node (node (lf 58827831894059) (lf 1103478674856214536) (lf 58827831894059) (lf 58827831894059)) (node (lf 14295916739) (lf 7674755366246876266558) (lf 14295916739) (lf 14295916739)) (lf 3391789) (lf 1116987273641295912)))) (node (node (node (node (lf 1335431) (lf 116555346772008) (lf 1335431) (lf 1335431)) (node (lf 11068532859376786243596) (lf 1103478675661520916) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 66526426882133) (lf 3522875)) (node (node (lf 385035) (lf 105560230330420) (lf 385035) (lf 385035)) (node (lf 12819308695) (lf 1103512764146368586) (lf 12819308695) (lf 12819308695)) (lf 1876069) (lf 3506553)) (node (node (lf 1302679) (lf 9150539929242110165056) (lf 1302679) (lf 1302679)) (node (lf 5570617411) (lf 693636808134836246) (lf 5570617411) (lf 5570617411)) (lf 974931) (lf 1117004866834595916)) (node (node (lf 87046201075363972919820304) (lf 7114276950) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13758980237) (lf 7969849213937586257956) (lf 13758980237) (lf 13758980237)) (lf 17249018049) (lf 85767947190300))) (node (node (node (lf 10000375941) (lf 15435874344) (lf 10000375941) (lf 10000375941)) (node (lf 1433647) (lf 134705744511008) (lf 1433647) (lf 1433647)) (lf 104576584816600607743361050) (lf 3490125)) (node (node (lf 3288473613) (lf 6040502324) (lf 3288473613) (lf 3288473613)) (node (lf 34638576050203) (lf 8560081958509419560968) (lf 34638576050203) (lf 34638576050203)) (lf 108203214782563847118798886) (lf 1008892084880637963)) (node (node (lf 1269787) (lf 1008918473160179788) (lf 1269787) (lf 1269787)) (node (lf 1745029) (lf 7969786155846221561878) (lf 1745029) (lf 1745029)) (lf 991349) (lf 125353654517846)) (node (node (lf 29139809902597) (lf 1026943867054456922) (lf 29139809902597) (lf 29139809902597)) (node (lf 14027448523) (lf 1044936280029069354) (lf 14027448523) (lf 14027448523)) (lf 3326221) (lf 8265096193911231774748))) (node (node (node (lf 1188959098322862084) (lf 918828888023990316) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 16040452263) (lf 1103490771497566246) (lf 16040452263) (lf 16040452263)) (lf 14832804045) (lf 3391835)) (node (node (lf 1543675923) (lf 1117018059967332404) (lf 1543675923) (lf 1543675923)) (node (lf 12953559213) (lf 828755799320117260) (lf 12953559213) (lf 12953559213)) (lf 1621361843598311464) (lf 116557292929076)) (node (node (lf 10478164982626875817996) (lf 8486529206778466173004) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1630345) (lf 8560289131788860375062) (lf 1630345) (lf 1630345)) (lf 1153058410180968632) (lf 15301640203)) (node (node (lf 26940786663461) (lf 15301689444) (lf 26940786663461) (lf 26940786663461)) (node (lf 15101206733) (lf 8781587024572645507120) (lf 15101206733) (lf 15101206733)) (lf 3375389) (lf 123155772080156))) (node (node (node (lf 80999653353768227677749252) (lf 1116987273641639980) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105564995944592) (lf 134704134553680) (lf 105564995944592) (lf 105564995944592)) (lf 123710025179345) (lf 3309929)) (node (node (lf 10182981046450943836164) (lf 102261695627322) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12819325103) (lf 7674521155976508391444) (lf 12819325103) (lf 12819325103)) (lf 7315693613) (lf 1026922976333217803)) (node (node (lf 6375612447) (lf 116555346821204) (lf 6375612447) (lf 6375612447)) (node (lf 1663051) (lf 909820588183601184) (lf 1663051) (lf 1663051)) (lf 2007229) (lf 1008892084880736284)) (node (node (lf 102816082665643) (lf 1103492968507588616) (lf 102816082665643) (lf 102816082665643)) (node (lf 51133264076821) (lf 8560262132181328658494) (lf 51133264076821) (lf 51133264076821)) (lf 3522861) (lf 426024))))) (node (node (node (node (node (lf 155659) (lf 1116998268757737512) (lf 155659) (lf 155659)) (node (lf 837765199679471754) (lf 1103512759717183496) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14295916693) (lf 8560226109981379395658) (lf 14295916693) (lf 14295916693)) (lf 3375413)) (node (node (lf 112710479126669) (lf 1026915280154820652) (lf 112710479126669) (lf 112710479126669)) (node (lf 1532083) (lf 1103490773108179006) (lf 1532083) (lf 1532083)) (lf 1153045214564909264) (lf 3162479)) (node (node (lf 14295474325) (lf 1026922976736215098) (lf 14295474325) (lf 14295474325)) (node (lf 35738356162593) (lf 828752501322055700) (lf 35738356162593) (lf 35738356162593)) (lf 130307430383788) (lf 12483387450)) (node (node (lf 6375596055) (lf 123159530176596) (lf 6375596055) (lf 6375596055)) (node (lf 927853687049044106) (lf 1044943972181000224) (lf 927853687049044106) (lf 927853687049044106)) (lf 17248936159) (lf 7527046286976412385308))) (node (node (node (lf 1597587) (lf 126450683002920) (lf 1597587) (lf 1597587)) (node (lf 103915728511141) (lf 1103472078725873686) (lf 103915728511141) (lf 103915728511141)) (lf 15101272277) (lf 3440961)) (node (node (lf 1302673) (lf 1008918473160097844) (lf 1302673) (lf 1302673)) (node (lf 12819161239) (lf 6125057697579801018376) (lf 12819161239) (lf 12819161239)) (lf 13134604257418583777316) (lf 3391869)) (node (node (lf 14564139159) (lf 125357211287616) (lf 14564139159) (lf 14564139159)) (node (lf 13624729795) (lf 8559982887014198624278) (lf 13624729795) (lf 13624729795)) (lf 811091) (lf 1008922873824018516)) (node (node (lf 11476967587) (lf 15033172054) (lf 11476967587) (lf 11476967587)) (node (lf 8707854109071898132620) (lf 855785095410728998) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3350935) (lf 837755299711893532))) (node (node (node (lf 1351813) (lf 94563771777068) (lf 1351813) (lf 1351813)) (node (lf 4228243499) (lf 1103486373316771876) (lf 4228243499) (lf 4228243499)) (lf 6241869901) (lf 3342673)) (node (node (lf 3288604689) (lf 704564) (lf 3288604689) (lf 3288604689)) (node (lf 105015911276699) (lf 7453160222693544607756) (lf 105015911276699) (lf 105015911276699)) (lf 131407143297191) (lf 327691)) (node (node (lf 102814874558611) (lf 1117004865827684428) (lf 102814874558611) (lf 102814874558611)) (node (lf 1026937276964814980) (lf 7453340372176197894166) (lf 1026937276964814980) (lf 1026937276964814980)) (lf 2007269) (lf 136348502523990)) (node (node (lf 94569074278532) (lf 15301640282) (lf 94569074278532) (lf 94569074278532)) (node (lf 16040714443) (lf 8560199070791429079082) (lf 16040714443) (lf 16040714443)) (lf 3326223) (lf 85767947468828))) (node (node (node (lf 221195) (lf 9150503889449974857772) (lf 221195) (lf 221195)) (node (lf 35737416572945) (lf 1103512761730449446) (lf 35737416572945) (lf 35737416572945)) (lf 15101321423) (lf 3318163)) (node (node (lf 12013707411) (lf 7527136375461634375738) (lf 12013707411) (lf 12013707411)) (node (lf 35738356244511) (lf 7453340366678639755276) (lf 35738356244511) (lf 35738356244511)) (lf 61030076604459) (lf 9328836660)) (node (node (lf 121506572230797) (lf 1117004865827848268) (lf 121506572230797) (lf 121506572230797)) (node (lf 15637995657) (lf 828755800259641370) (lf 15637995657) (lf 15637995657)) (lf 1007675) (lf 868363)) (node (node (lf 57727112241161) (lf 16643981418) (lf 57727112241161) (lf 57727112241161)) (node (lf 1728595) (lf 1044946176573243466) (lf 1728595) (lf 1728595)) (lf 3178785) (lf 10469851164)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008918473160097832) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 24741897609229) (lf 134702523580428) (lf 24741897609229) (lf 24741897609229)) (lf 52232775721031) (lf 3506485)) (node (node (lf 6346382602072256233604) (lf 1116987273641803820) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12550824083) (lf 1103500669249847366) (lf 12550824083) (lf 12550824083)) (lf 7181475939) (lf 3391859)) (node (node (lf 1237015) (lf 1116994970223198266) (lf 1237015) (lf 1237015)) (node (lf 869299194305118384) (lf 1044936278552674324) (lf 869299194305118384) (lf 869299194305118384)) (lf 16040911055) (lf 12885426187)) (node (node (lf 12819095703) (lf 9150611997831264501844) (lf 12819095703) (lf 12819095703)) (node (lf 113263322349706) (lf 7969741127546529169444) (lf 113263322349706) (lf 113263322349706)) (lf 17181687998) (lf 8486276978811053899804))) (node (node (node (lf 1409359877) (lf 7114276904) (lf 1409359877) (lf 1409359877)) (node (lf 130303739076749) (lf 1103472078994309146) (lf 130303739076749) (lf 130303739076749)) (lf 1843417) (lf 3162439)) (node (node (lf 1433735) (lf 1117004865827602484) (lf 1433735) (lf 1433735)) (node (lf 104465954029718) (lf 8560027915313891016712) (lf 104465954029718) (lf 104465954029718)) (lf 15906676901) (lf 3506557)) (node (node (lf 14564139145) (lf 954875277229064268) (lf 14564139145) (lf 14564139145)) (node (lf 1876163) (lf 936831191234117654) (lf 1876163) (lf 1876163)) (lf 2007267) (lf 14228185172)) (node (node (lf 12013887651) (lf 15301640278) (lf 12013887651) (lf 12013887651)) (node (lf 6376005711) (lf 972878685722574886) (lf 6376005711) (lf 6376005711)) (lf 3227913) (lf 918820091930968092))) (node (node (node (lf 581639) (lf 7084387488397454164012) (lf 581639) (lf 581639)) (node (lf 11879702695) (lf 1103500666968145956) (lf 11879702695) (lf 11879702695)) (lf 6510321693) (lf 3473749)) (node (node (lf 11879456909) (lf 737332) (lf 11879456909) (lf 11879456909)) (node (lf 855787295844221082) (lf 7453178237092054122508) (lf 855787295844221082) (lf 855787295844221082)) (lf 1071984270166769830) (lf 11543085067)) (node (node (lf 837756402512576650) (lf 13690945612) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12027736550504854511622) (lf 7674737329858134196246) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 7986798679) (lf 737291)) (node (node (lf 125355869642884) (lf 125359358771296) (lf 125355869642884) (lf 125355869642884)) (node (lf 1712209) (lf 7674737344151785357360) (lf 1712209) (lf 1712209)) (lf 3211543) (lf 85769021210652))) (node (node (node (lf 1269899) (lf 116559775957036) (lf 1269899) (lf 1269899)) (node (lf 106114751783085) (lf 1103490772168654896) (lf 106114751783085) (lf 106114751783085)) (lf 53332690018385) (lf 3375461)) (node (node (lf 12013756563) (lf 918836584605384762) (lf 12013756563) (lf 12013756563)) (node (lf 12953575583) (lf 8560181039900245147660) (lf 12953575583) (lf 12953575583)) (lf 109412288167125515646877738) (lf 425995)) (node (node (lf 990895282651873428) (lf 1026937269984608340) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1908953) (lf 8560181047596826542106) (lf 1908953) (lf 1908953)) (lf 1711434936395595868) (lf 16644104312)) (node (node (lf 57727649128457) (lf 134699301470216) (lf 57727649128457) (lf 57727649128457)) (node (lf 5839151171) (lf 7674737351848366751806) (lf 5839151171) (lf 5839151171)) (lf 3326241) (lf 94564040146984)))) (node (node (node (node (lf 1335429) (lf 116554004594728) (lf 1335429) (lf 1335429)) (node (lf 11068262641749675245580) (lf 1103509461450686476) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 52232641372183) (lf 3440955)) (node (node (lf 385041) (lf 12482723892) (lf 385041) (lf 385041)) (node (lf 1387172460461588500) (lf 1103496271471706186) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 15369789603) (lf 3424633)) (node (node (lf 1252047977422446598) (lf 954868679890862144) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 1153027620096901296) (lf 7969903248337021779988) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 958547) (lf 13691314252)) (node (node (lf 53330676293661) (lf 136353669906516) (lf 53330676293661) (lf 53330676293661)) (node (lf 12249124504285601153036) (lf 7969786163542802956324) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 2105569) (lf 918820090991247388))) (node (node (node (lf 9463472261) (lf 1117015860944044072) (lf 9463472261) (lf 9463472261)) (node (lf 8707709976289488486540) (lf 134703462531104) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 104576584825608357357961290) (lf 3342663)) (node (node (lf 1187857) (lf 116555346772020) (lf 1187857) (lf 1187857)) (node (lf 2039993) (lf 8560036922513145774088) (lf 2039993) (lf 2039993)) (lf 61029942616103) (lf 837755296490422283)) (node (node (lf 972878684649324680) (lf 116561923440716) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1876173) (lf 7674611229068567592982) (lf 1876173) (lf 1876173)) (lf 1728691) (lf 123154362794070)) (node (node (lf 29139809902627) (lf 868438) (lf 29139809902627) (lf 29139809902627)) (node (lf 6375989319) (lf 8560262118987189125158) (lf 6375989319) (lf 6375989319)) (lf 3178765) (lf 9150503880653881835548))) (node (node (node (lf 1630343) (lf 864785693569187884) (lf 1630343) (lf 1630343)) (node (lf 12819226795) (lf 1103478676869480486) (lf 12819226795) (lf 12819226795)) (lf 15101305045) (lf 3227993)) (node (node (lf 14027202705) (lf 1117015860944044084) (lf 14027202705) (lf 14027202705)) (node (lf 12953559227) (lf 8560027917512914272268) (lf 12953559227) (lf 12953559227)) (lf 57731273498665) (lf 102258474123275)) (node (node (lf 15944730714125) (lf 1008918473831350348) (lf 15944730714125) (lf 15944730714125)) (node (lf 1712327) (lf 7969930271034297679894) (lf 1712327) (lf 1712327)) (lf 1693419988264583256) (lf 15033171979)) (node (node (lf 15503515811) (lf 1117015860944126048) (lf 15503515811) (lf 15503515811)) (node (lf 14027448525) (lf 8560199074089963962416) (lf 14027448525) (lf 14027448525)) (lf 3195163) (lf 85769021243420))) (node (node (node (lf 42333143965709) (lf 1026915279752052780) (lf 42333143965709) (lf 42333143965709)) (node (lf 97318457409680) (lf 1103509463866605616) (lf 97318457409680) (lf 97318457409680)) (lf 12986944728738600517664) (lf 3506533)) (node (node (lf 29139004465171) (lf 954865381624414266) (lf 29139004465171) (lf 29139004465171)) (node (lf 12819325103) (lf 8560262104693537964044) (lf 12819325103) (lf 12819325103)) (lf 7315742797) (lf 954865381221548043)) (node (node (lf 2214846491) (lf 1117009263874195540) (lf 2214846491) (lf 2214846491)) (node (lf 14564335753) (lf 8560262112390119358490) (lf 14564335753) (lf 14564335753)) (lf 2105533) (lf 954848888546983964)) (node (node (lf 58827831861283) (lf 134702523547656) (lf 58827831861283) (lf 58827831861283)) (node (lf 14295916691) (lf 7969903271426765963326) (lf 14295916691) (lf 14295916691)) (lf 3440941) (lf 105557411659816)))) (node (node (node (node (lf 1597575) (lf 14227767336) (lf 1597575) (lf 1597575)) (node (lf 97318390292645) (lf 134702523645972) (lf 97318390292645) (lf 97318390292645)) (lf 66526963769431) (lf 3244351)) (node (node (lf 647215) (lf 12885426228) (lf 647215) (lf 647215)) (node (lf 12416508055) (lf 1103509466014089296) (lf 12416508055) (lf 12416508055)) (lf 13134604257418583777378) (lf 3539321)) (node (node (lf 10134659209) (lf 12885606464) (lf 10134659209) (lf 10134659209)) (node (lf 1630403) (lf 7010456384819777716246) (lf 1630403) (lf 1630403)) (lf 974899) (lf 1117004867103031372)) (node (node (lf 10625756967207516225552) (lf 737366) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 130305886871693) (lf 828755801064947750) (lf 130305886871693) (lf 130305886871693)) (lf 17248821441) (lf 10469408796))) (node (node (node (lf 11074117765) (lf 868392) (lf 11074117765) (lf 11074117765)) (node (lf 3288719403) (lf 1103473179177041956) (lf 3288719403) (lf 3288719403)) (lf 104576584825607806998102042) (lf 3178833)) (node (node (lf 5435957261) (lf 123151745466420) (lf 5435957261) (lf 5435957261)) (node (lf 11585104751532957909034) (lf 1044936277747367944) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 108203214755541699262988326) (lf 10469212171)) (node (node (lf 50031738724379) (lf 1026932871938097228) (lf 50031738724379) (lf 50031738724379)) (node (lf 1876101) (lf 8560081966206000955414) (lf 1876101) (lf 1876101)) (lf 958565) (lf 126452897726550)) (node (node (lf 55528894308389) (lf 123152416637018) (lf 55528894308389) (lf 55528894308389)) (node (lf 14966989007) (lf 7453340383171314171946) (lf 14966989007) (lf 14966989007)) (lf 3162383) (lf 8412670146501176623132))) (node (node (node (lf 1188972292932182022) (lf 8265060173910305767468) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 16040583343) (lf 1103492970520854566) (lf 16040583343) (lf 16040583343)) (lf 14832803997) (lf 3440987)) (node (node (lf 1812111379) (lf 15435874356) (lf 1812111379) (lf 1812111379)) (node (lf 12953559197) (lf 7453250294686092181516) (lf 12953559197) (lf 12953559197)) (lf 136904835916005) (lf 116553870114827)) (node (node (lf 10478164980977407000588) (lf 1026932872340865100) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 14564335815) (lf 8781695096670051434518) (lf 14564335815) (lf 14564335815)) (lf 1153058410180837560) (lf 15301959780)) (node (node (lf 22542605918217) (lf 1117018059967381604) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027432081) (lf 8560262124484747264048) (lf 14027432081) (lf 14027432081)) (lf 3391773) (lf 9150593952646429409308))) (node (node (node (lf 81000833945388945089052676) (lf 94565114265644) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1466419) (lf 134704671424600) (lf 1466419) (lf 1466419)) (lf 141302345490641) (lf 3359083)) (node (node (lf 10537312403) (lf 12482953274) (lf 10537312403) (lf 10537312403)) (node (lf 12819325087) (lf 8559964871516177481748) (lf 12819325087) (lf 12819325087)) (lf 7315497005) (lf 102261695397899)) (node (node (lf 2080595991) (lf 14227816532) (lf 2080595991) (lf 2080595991)) (node (lf 58829979623499) (lf 118759604551712) (lf 58829979623499) (lf 58829979623499)) (lf 1941725) (lf 85769020833820)) (node (node (lf 102815948431523) (lf 1103496267042521096) (lf 102815948431523) (lf 102815948431523)) (node (lf 12544308438262711230546) (lf 8560199086184591867974) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 3178801) (lf 136347495333928))))))
set_option maxRecDepth 524288 in
private def p20901 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13c1a5434f809e0d3a0e9c04d03a5044e0258112822b012c08a41178096045a1c0c06b070101fe032807e8107019404142958a860a52149c54305250a5e2a18296880b150420244038a82100a200c54108010a462a182908aab14f42aa42bf8ace0afa21ec565087910e62b284388cff159460f42c58ace0b12161c56705850b062b382c08ab314f42ac43ff8a820ffa0fdc06903f5129e29f84a6893f14fc24f44a18a7e1282339c6990ce519b635486a68beb1aa42fa45df8d52177a32bc6910cad172e34885ca8b7f1a842df462d8d421a1a315c62d0c551876316861c8c2318b430845fd8c5a17f22f2c62d0bc919ae336866a8cc719b433146518cda194231ec66d0c79178e33685e28cfb1a2c342467b8d1619ea31dc68b0c7519d634586748a5b1acc29646478d6619fa311c6230c8d199e333867c8cb31a2432c45ed8d1217b22b7c6b10add1ab6357856e8d4f1a9c2b746ab8d5a15ba346c6ab0add14b6346852c996f03040248cb699ef0384647c04b191d31d622f8c74993b150c64e4caf8aca32ba632c07118c9317e0388c5e98bb151462e409580da0252049c06d012512c62a384b0871301cc1c4438d80e60e320edc05503b5081e0388206840701c4101455b8a8a156a206c549081902460368090811f01b4047455d8a8a15722b0c5450ac130660378c18829701bc0a5414980de052267ac5970b0933ce12f8c9a99e314042c24cb7996e016a677c209038d17e610d860d02db1a2c2fc416b82da160c0b5461f8486031c183826886ab015c1aa43158ba2187a187c3150aee0c3a676c065017a084401a807c822303740884ceb847233a6067827a99cb034c6724ce7804e0d1a672c2b304f5338e0df8c2899c3093c13b4cdf80520d1a66ec1a5039930ae15983108b8b01c461540a18b8a028266dc12505613366217848899af035c1df80b499ab0c1c0cc46a38c5e16aa2d3c04900d6169c66446398d4618e21c5c0730715334e024805d000a0d2a1c7c073071d334602a824f016932260398c88999f02ac0598276999b00b40404ccb815609ea664c3ab00920c6c1a64cc780920d32662c07104b2081c01483c7071d171e2e380a0998701240894cc1814e02c413b45bf8b7e028265fc2bd05d11a3e354868f0a5909b6183826c99130c841c745a188e60f52007c00f014232242d0447f88e60ebc23f4cbd8c7e0f5231bc1a7046d188631186368bb7188433385da997700fc1118cb9834e071a2e0c5c10141322e15e80a11916050223fc0a107aa11fc2df4cb7992e066265ac29b062532ce02480b900fa0174658c5af0b7532be22183ed08ca10e2654c0b1195132b6132830c995703d420c81328c2b1aa430a4ca9814e09ea652c0cf194916f632386230b79329e127827a992b01b4067822919293296114827699471554650c56f0d2a1aa435345a98b521942334c66908ed1976354865c8d2f1a6434b464b8d52192a64fc54305020a4a64ec2810521326e1e080b4992703346494c99834a071a639c543050231ca2f9c6a10be5325e2f585af8d2216ba302c04b0221046602580a10c0a0462639c29118e60b02309c6b30c2517fe2a182910c1215522dcc6a30b7109ae2ff826a992b00fc0474c9380da00dc04745a78c6e02842d385c68b87170c05046338d2218ca300c07d04d216e435186008b47168c05045d18d221742302c5d10d22170a2d1c5a30b8916962d286048b9b1a842e64c91837e212a640c05b1887028464085aa8ba718bc2f345a38b46174c08845f1988617c2647c17f0221323635085f08baf1a8c2eb462f8d4218ba645c5d719131a8c2e04c878bce066a642c0a11902179a0a6c06f0299320e2e68c438d4216aa2e4c6a30b91073e03881ce8d0301cc62142058d521a020e7c257040907260e48017039d053e03780eb029d17fe05085ff19031a842df4c7f803200a40e346a58d4a15ba63ec06f029d31ce63986128b5316a434e4c7b827e056a304c6950abf1aa430442b58a8a167415a855e98f306a401541cb834e00fc0e54c77832e0c2a63ac10702dd31ce3598606988b0a4c305c56f188a182a2abc53d0aad193634c864c8cb7196c35985dc98e3198c336861a8c931924637c6b30cb531b632d86b30d2531ae16782d1051a080a634c5e118cf1a643054c6388c2318a632c1b104b2080a631c08702e1318616f858498bf095410146698d2e1a643344c5d8b2a157262dc2ed059d0e1e193838698b301cc1e18327071d315e16c82d298ab029c055846a98a70f24628c19108d5313e2cc82dd0b09313631a8c4b8d12174a624c53f094e311e2b78673188b1a6435541a9835206ac29c4c43878a0e3a620c89105b2244261fc3cd016930f622c83a6987715142af447f8d4218fa1c3c07307860e1a23dc47f08f6161261cc07306420e6c1de8386986f15bc18486a70d52189261ac46105c21612619c4610b0930c6223856506fe13dc617c437185b15bc32d86b30d4930ae12c820489db159427b837f09d930a629e85550942309e34a86718d5219c2612c219184715bc2fc868b0d5930862b2844706fe10f260fc44308713076078816e98370f6c1f180b4983303c40a54c17982e261c20e89a6982f107c2108974982b0fd41fb802a982714f42ab851f0521304627c883e981f110c2b2846507da10da2a9c53d0aa5) (ReplayFast.packedGroup 6 0xe741c5461985b630ca276c17f01c2044a195c32b0a7110fe17081711a1206c60728c7c810f15344cf854b0a9a26d428f851d0a32146c29e84ed05c60c0418182fb11fe18640d8846308ce1d143a080b511fe26dc21f8c31128a141443d8d79088a11244ba87d1010e318c6d98c7c83631d143a085970b16142428780b50362111c22489450fa20f8424241b1936e147c28c851b036221ec30d89450a0a36ea30dc5190a36186a30cc7450e82165c2c086190b16142428780b5136e36ec4a284470c370dfc27b86ab0cfa129230cc58105c61d143a0846308ce02d421fc9b7186225141f08d530582186c3318439087e11241be87d1010e30f2276c54d0a36147428f854b134e247c4da87450e82165c28c853d0b1e1634231846908ce142428880b5136e186447f84ed05b20b6c463887b0fa213e4224856f0d561a9431586110cfa31bc148829309d210e41058153061913b614389b70e8a1d0416682cf03e204f46d88945184213b4330c67d0cc136c605a83e11b7a080c04485051b6136f605a802503ae052c15882a9010e04846844619936e30c44a28dbb0b02141443d8619027a04fc63187d09b770f844db8d530c3221ec0448db1991230f26a9c13d027e1f446448db0934f165c178858d0a1226dc6a988ff134e0b7c16e87d110f604fc30c49a78b2e26d41788d8508d2163428884670e8a1d0405a89b7060a11b418982711056231c43d81b909f20a444d386470c0d354e16b8c2a934f269c48f87410e8a26d46c282f108d2119c2c6899f0a12144405a89b7094a13a41bf81f1128a354c43d81f311fe353616b8d4c92bb1a54338849e8cb7123c248895c82bb196c0ae4db9891e127a6c5c51d0a3e362a242c45b090936161788d849b6f149c0e84db58c7a19da6d9c1031a1136c622c83e1010e318c2c083a69b5f0cbc19f802a99cf00546734dad808202526d5c5431b2536a65cf8bab09ce2ed22cec59d085630ea6d3c06d00de05aa218c431187536960dd84a69b4719441ff4da188a234726cfc461074d164623585909b3b1a542af8c9e9b37184434f85569b3301b403882370462140c6bf4d978cea18326cac2df1ae91d7e36484db0ebd364e3058c9c9b23157c64e4d8f891e128221bc37f086d36361f584009b1710041498d898c22194a6c3c0130046071a6c2c5990b1d360e68582388c3313e40f982c509d219f430c4d818d5619d424f4d0f8766343a6bfc013004607326becd2b09d135ee3b484f90da135e62b381b09adb18446b64d7785023112342c02d00ba32c43424d7580da01bc22d81709ae716a420046d981f21b62568c15902a62b426b8c0ad014609da326c64d0d1935be6a083fe9adb1a7c2aa4ad582ae2b526b5c255035a076a15fc24f1ad108562a1855f0cda085414b41b189f207cc3528613057d06be0d781b10a7135a60d281da9acf350c17080909acb07bc5d94d63819e08840494d6187d610e26afcc270aa9357624781d095e72bcc1a54d5b805a10d61c9807e870310d41c04d5980e2095c05a4d5781de31f26aac0470055354e13882dd0a0a022411b41a3847e068c10581f89aa30ee425a834c9a9f0b8c0f882cc84fb033c049427584fa02a413a4d4d85d60a1c1664d4b88c202340b94d49885e120a6a3c8e50ffa136c46d4d4587d2106c2004d4381a2024a6a0c6510d5934fe27a8d1e9a7b1aac33e84ea8c2f185c6338c9e9a73107469c84009a77178c3564d398ca21a742ab464d8c9a100269bc497092a00aa68dc44f1a3534d621083fe9a670b642c24d17888a345a698c107081934be07c815e9a5b107468e4d2b8cfa1aaa694c56f0a32155a693cca10aa5349631d86609a470a041624d21834e080a68fc06b00d2346268ecca10aad346e0338065032e057232fccaf0cbe1a5c2ab4d19891e13aa68bc3eb0879345600a81c698e70664639807c9a2701040484d1183de343e18d834d0d46016a2dbc033009602ec68681110b9a16da686c15900f9342e2a381cc9a13116c0b94af38d460172575caf309762baa683c037012105260c480eb0291121e2178481890e15d42404cb7860e05ec65b4d0581ae09da681c03100b5322e0348247191534061f5843699ff035c13d4cfd82aa066267dc3af0b7d063e029818f016933e6658807e99e7188c1ea4cd788861a32666c25304e5331e12485c2857b11742c24141857a06040a04cc384a2064c66b4c1f8326307a659c47507a132360c7805319e5321e0cd807f18e716e42f44c3f87920d5260fc25f187d172e2e585ba89e311d40cd40fb89e203ea359c41702251ac62df8c86846b0c7c1aa404d8b5632340264231846a160411846af8b6e173467b46a981c205dc2dd85d10c091a9e06883a301250c962b7862b06150c8e19283230a710e9601f822f074a024a350cc8319ed1a661d883d28d23165461d4601817a00d410880650c01169e1d985a68b430ebc2d0426d848609b2345c065196504460bc81108d1305e46614687875a331a342c065199913c62b38c7280b7012402d405d8092017202fc04900bd13be2b184f089d7158c27744e98ac613aa252c56309d110fe2b2843e8877159421d44378aca10da251c53f0945074629f84a48283019c0a0404d809a0742040c065010107e603481f88287019c0a1434d809e0d3203ec06500f90e0e03583828697)) (q (ReplayFast.packedGroup 6 0x319429c4eb98b320bb42c7488d8d4a31bc6104865911a13dc27c88649d6f272427c88809d6b279c27c889092cf259c27b84f910cd259e44784ff12cd3ace44684f7129d3ac620f893a9cef0bac73b4eaf83720a42756c44712793aae2a385010c313a4614382db1d213a8e2a18ea29d5304f4753c28705f60b3a752c28705f60b32733c5651ccd3a8e3368ea18c4a0c32748c2cd124a3a424b2c211052d22364b284ff11193a7e2ca858a9d3b277427e888c9d3715347234e9986420e3274bcc290d2a14a46ce4db18a3e36c2047c03d011d3a56226844312993a4e2a185e10bca319c2b785250525095622782549d230adc6f94e8f838206fc3f84e8d9d1a111c221895a9d1b270c22689509d17126429c4e89838206fc3fa4e87914e111c4654e85924a0b32741c2d3059e095c10149bd8a7a34724a9c953088e26f2693c53d1a4d3a0633981d09b2f365c6ae485589ea215217bc28705ee0b3273fc429081939f673e844d089e1ec23bec4550ef939f64a984550fb539ee27b893e9cf3099461b4e77856637ca73acc0f12ed36e614382d49abf13d46af8db89ce70fb44bb4da3981e22c2324c4450c9119de6d186768fd707040df87ea9ce3311c6dc4e638c22398a737c445089626fa736c4f90d5939ae09e81f105a539a62a58e469ccf0fac6b74e6598ce398e28f82909cc3111422588ca92931114228844b12911936210864c90ab13e442a4e5f8a5e132268cc1f11a3137e66fc89829b2f365c14b4d6f8a8235ba72ec5570d2a19c46ae4e5b8b1614242524e0f807e025231ec4f70a821ab43468e0f0c7a19cc1cb820f1ab90cae194832a9bab37542b74e59883a10844d1486189ea2182422c4f909ee211262dc2d7050e316a431ce5909fa13ec4314e59910e13fc4af486189f213dc4304e578842395607c8e2c9ca7107c3dc4325832e0c92728c4211c5b362c71646098c12154a727c075047520760df881c9c9b183c30886510ade148c2014e4b85f6163a724c0f91c2338442014e478a863472722c56309ee30da721c4f50cd9390620e87c89c7f158c24784f51c7b311c2504e3b883e267271cc53d0a7e237271bc5950b1d38d629e85430de531c663882c49c13153470443df87be02d2715c5450b3616126fcc41f12dd346627a8d189aef0bec2c94d358d2a192c69a4d3d8b32162a347c5630922152c3478e2a8a2f159c2a18d768a2b34f428a851709d6198421e4d3d8d4a34f46378df89c670aac718c1891c5f03ac0a54e2d8aae384e34a855f0c96384a6e0cdc10ab138ae34a85549b9719b4346869518ce372c2aa4e29832e05826a0cd4108050be617c82aa8c930fac68b864907fd389e07c87d699c7136c6714d3987d234e200cc019039934e607c854d1a71389630882929c471fa407c89969c4314f42a088ba9c3f106c4dc4d3d8ac634f270ec13506e204c270dc53f1c1d09560cb815a835b06b412a820686c30d8426884e49c33065c4964e178fce13d43f0426b819609aa70ac4f5139d383e2b184f51c1d384e2008e118a560a4a707c48f1a79383665085588ecb1d9427a875a912b159c2b188949c17108420d88c89c13107c68e4e0791b613d4470443f88b610fa688c3b31a21322e0c08c8a9c0b0314683448d89aa12326f0c0c71bc1321e05d8c8699a715e46694c33818a30ca65fc0c10335169e1238cbe810303142d34035806a0202701c4f51b7134360198d0c8b4303242d0426d818e09b2345c02d0d1538060c6814a9bbb00cc6ee4d5d89ea35722cec2b90b3935162258d449acf03446b34111809604426f8c5991be124760c6891c9bff063460c4dfd8b2a1632389c443089a1c4a6fdc0b3071137e6293843c9bef019c0348d229a3f1d9c68f86ee9a570f3412c80b49a3f150c68f856309e61b3c355806500d205b410d81b90d8d347e2b184f30a061d746958d1e9beb070410d4df3850e0aa26f8c2f10b1937be01280150399320e641805c993300ec64c4bed808604323d7c4450f5d2d8e5f38bed09ce2ef256acad513ba13ec4b24ad589ee13d44b047af88a611443d74ad395a62b545b14ded88ae10326f5c493099137a6069827a9a0f11d41ea4c7b819a341a62fc44918f524960d68c5e923b03c463e4919923a246420e8924923b106c20f891c9bcf0b7c4aec59906211cde12781da891b152c246895d0aa91c9e39b8727083e1c8239bc421083a1cda6f0c1591bc1379622283eb07fd321e0198c8698e702ec6394de387f214e2569c15902a62b4a359c1870d653786108807c9bbf16e403e4ddd82b202ec03f4ddb81ea04ca643c159190d03f601980bb01f9020610880809bb31a6c2ac4dd785b6052a6eac611052d374e2a685569ba3155430482929b9f014c02881389b9b05e40cf4d9b9b36327a6e5c51f0525372631a86331896170c00381129b8f123c27a84a09b8b124c2584abd957a2ada6e1c0f5026103f60ac80fc9b831a546cec55f0521172e6ce855881fb01fc2e580fc9b7f0adc62e4da589fa36926dec5030b0936ee1f483fe9b67138c1bd4abb83ba077c55d4db19b2e0a4255ec1dd1579352e1708d4a9b07015402982fb050e0ac25cac1e303be2e526bcc05700aa354e24984cc855f015402982f1055d334e2be8d82986716c431a8cd2934f14cc29b81b2923f081c1018745850e1d0616c82ce8c37) (q (ReplayFast.packedGroup 6 0xa3c42f84430aca21f443c8e9d1d3521f629f84fd10f921fe27485f9051e13d422182db10fe110c29f8ea7027a197c3f681bf110921fe27a853f10f921ce7798cae909304f432f88c689d317e422185650a7e0b6c274884909fa1ab43318921118913a62fc8443051e0b6c31e8ea709d204f432f884689d3117c24784f50aca14fc16d8ea705f63a9475d813d1d0a041c0f88127081a0f9c27447ef866a3ac22fcc8cf051e3adc2fc887f10e6123c2a68ce30fdd17e631e8eb7119e17de0e0845f05b63a9408381f102e601d46fa85f90bee14a4740467388c6259a147c8a1125604f44c482db11c6110c2b288870a7e1a34352867318de32bc1478d5d137124ae16d8ea691c7110c29f88e3109a2324736866312433aa4657491985f63a1232fc41f0cbd22864c489cc910f13f427a888e8c7b18f4443889d90be273a443c89d0c7a217c4c6844b1142221c2b1853d123221da450c89d10be18f44c6844b0a7a0b6c76c88a1135a246674e897291433b64210844b0a7a13e417d8ea71d4a04f40f889731a3a146c28e84e91335227631e885f113726244f04843827a07c4274ce6d0d4a198c3238439108613a243ec1c11109215e33a8dd890ab309c2ac484388c614242c9463d9cee18f23f5c1f10a1213a231ec63d10be261c33f87eb1dd63a3c74e88431cde11143fb854d1331210e747853f1df6399434647f79cba0ff46cb47eb8c7a261c33f853f11a622fc2b184f51cc225ca33fc98913b118f642f8e9d1da2112c29f863d084219fc44281c11dce25cc43d467f9da218f4210844b0a7e262442f88cd1a8e383231ec7eb1da2112c29f898905b63afc31e868d0ce619fc20d89b91aba21f233fc53f0896262475f82db0c7a1ab4331898910be0b6c17d8ea71d763a1409e8127051e072413a81c11d8e2e7231ec44b0a7e213446488d111c639b4232863d0ca2198c33f88af1a8a04f423088a08fd7217c3f584fd10aa215a3f5ced11232262442f842105b6054417d8ebb1d0a049c14f8121024a072413a87f70fd62e3c5568b7916122e745cb802f03c632da3fbc843113a226c3fb8d470a9a06ec6c749199da2112c4c48921125624641f4856309ea35ba768c85f05b63a744eb8edf1d4e04f429f8ed0843307c410c4d8f8aa6309e6138d8e9df7305c29f8d1c9cd739ac6104ef99b12100a77bce5b0c0d18f62b1863c9d0b0a1c7428df29d930b6c0128ec89deb27042228986905b203c223882c9d8316542c78ec108d53bce09e816e9abb07046ae463d86fe18f274ece9d09f213d44444ef1820e10ac20645f9838217e2777c48f09d13ba622189c698770adc61d4e718ac639c24ebc44b13ad3b9e2b2856310fd3b6e2b2856313913b662b2856313893b4635686631db13b062ca8dfd1d670f342c74d19824205ba431c3c508d5193e1e3832b071d0f7e1eb83de8c930dfc6f286490c9e04f433e8d1905a5218643088629d233a0c169802500520fe40d74e3f8a7e38fa623cc471ab939b62b18e6c8cbf153432f4591816609642cc85909ceb0f141c54e5b98de10e270fc0bb0b72343242fc98910bd368e1718e369a5b0adc2ae4c6b85360b324ebc44312fd270e012802907f1262617d8e9092630bb463548b7878a0e22450c0f502dd217e19b833b1156217c71088451142234419d88b3119a25cc45e48a18676217c45088bb066e22bc46b8e2107d6238c7688c3091430cdc42f833b1c4224c4466833b115622dc696884511420dfc35686631b4525e62318e5a92cf14242c548b7867634b445b4931867622ac45a8845119a25cc45f485f866e217c4e68ebf12ce150c19d88ab05b61ab4331893107d625e44c489c31d4e04f476049c3867622ac75f854312ce1ab433182db1d52270a4c4ce1f13ad25e6498833b1156259c7334931867622ac75f854312ce1ab43318989132a24e41bf8e7490bf0cdc42f833b11563acc498897908423acc2a1833b115627242b18ee71a3925e619d897e92633bac19d89790a8625cc4cc485f866e24c442f8d2d867622ac43284211ccd217e4ea885f07d615942a1833b11560b6c356866312b23aa461049738a9a34b24a4c4630b1d24c64a48931067621642b2854311560b6c7538ea5027a07c43568663195e3ba44b94949867624da498c33b130d22ae4a4893090b3216427f84f710d9216649a84f910b1211642288ab109119fe1f5867e9387256c76d89c31842275a776c3eb184139de6a689251ced3bae2b28563137d3ba61bf8514926324c42268443125d24c6498844712f13b9e28e8d6e9dcb151c2498538910b34a430882910a4a147c68e485f910a13dc27c885e910b255c27f88849dc707c403a821a8bf317e41484ee187fe304e32986510c221a746094edf8aca158c4be4edd84ca0c2276dc9c307d6262276cc97f195e25d2146c28d05993b5e03780231d053b5629e866c9da70f141e38e9e919b15942b188cc9da3119446448a79196229c61088d291bf1ff426c88de9d9f14f470648ab89fe22aa766c2cf05a201c41464ecb80de01c41684ec9828e3a0a147c883195e21f2146c28d051e00aa763cb79060e2e5a635c2d100e231aa622c54318893b1617683109d870b6c63a4ec1984232bc4a34ebf8aca158c4e54d298d3e34a2635c59905da31ac1688ebd84b2163275dc28705f63a141584c65859a) (ReplayFast.packedGroup 6 0x2ade0f581dd156d180602480c3047e0282049c3070486180201bc0370125350e01f8d42886f0fb421b4b6b80d2019c5b54b0588261892580c0b900b5171e0bd80c90b8d2b1675985128df3096410346d98db21be226bcac51602055458244d589aa135c42049db90761ffc0e087f4907b06e40dd88dc89ab276c41c84d51079276e26c84db13b5135e4f084d713c939b60f7805e8c0700c402e419d833a17b43014e67805a01f20a1c0e102852c7e0bd8b1e9ccb104c2114e6186360ecc1a64e5d805a017272dc457084e1222728c06900ce2b3271cc36d091113c606484f0994f124c26f84b08787034c653432787860c9c1aa45f79c72146c2fb4e399d2e1552715c0f908a638b2710c1d7038d3836177830e9c130acc1874df5808e26526d1c4631b460c2a6f6c83f1bc313dc4094dd983fa0a3a6e4c163029532060248c809b670ecc18d834a9b6311c40be8cbe855f0acc1574da188661a426cfcc9f1b2f36246a2494985c625226c7c0c300b535ce2258dba99070304088802f190535762258e50859f0b6c1674d3188be34c268ec45f020e39fa160c2810581345622684fb0cfd101622984048a5b159c140852c9a1b35cc2a94ce38d2a192c6dd4c33806637825cec599173921e627a887895e7117c77840bd89ea3bba01ac0bd00692ae605d8d0c84bf165412f49898a062ae24b2c5431c7110c62cd82b70861168e02585a28d13012c6e4462582f2262210acc3318961a24006800315e5084e31285690426085475046258cda1a343128c6712ca0c32657c27104de02d263ac4470d19097e2c5825f0b1d2fc61838bf098db10942414c698a221632631c55518da10e262fc0f9193d311e62f8c69193d03be2c682590cc20b44077814a984f109c6f642f585ea0bcc05a4b9d85ae3b1223bc197089e11da5cac9e709ee25a25bcc11b0559024e06680928e2b111422887149613113433f4af787ee31f2081c45f020600aa55cc497038612c24efc02b028e3b324e5c107084e120c0b5891d081927165cd8ae5041e2ef20dec1bd19390b4e037807105a526e62bb8172932b01cc4ca4273814a02bc13949a1831631f24ccc0251a29217e4d0885f13712656190802a93130374089425784ae081a0fcc4e703f126062a18e2092cf0aa409382b08bb7096c0ed45a781be05042ed85a68207040c16d8957828e05ba4a8c8d30a7124ae017805c913b22745558b95171924860dc8c9c91c70ab4076853891a70a2447146a780821a9a099c11b02651a3e29e868e913b234c44e48e3851600aa46cc25d03b5234e0f481dd1565232e55f8bcb03c62eca462c45f182a00ac081840c914f02346cf48a18a6e0aa244ecba1172a2ae2073c0e701d214e2443c8871742079c55c489b95821a2c57b443f816a021421f488783ca07bc55948438a7a10746d0405780ae1064421487f932610744db487d883a267a1c2c3851879210e16d82871dae0a3c2cb8ea505f6163417f825910850e1664483850d010e861f5844502d9015e43e828f08b6015c2a482db0b2e161428383a10911210e421859708b60f64244487d80ae109c1474879891e129242fc37f128d210e00e82028fef0a3c2cf82db05d630aa02bc2871d3a015c29f828f010e3b6c421887d0fee217c43c89c890fb212c4408879888a391a3fbcedb0a7e217c0e087f71c8d217e76d88cf088a3472421cedb051e021c17f897f0e5e22e47238447108624da42dc97f088e24da3f8c4db1009015e143805682db396c352405782da015c43e86498c92111422389388c932604228895080af05b402b849b939a11144cb4057851e3b2416d85451d221fc429c8649003a007c028805710be126a324c2db051e165c2a2885b05fa192217fc2db05fe05141674843851e165c16d8ed708b63aec75282fb0b1a096474283d9024e1222324c14505b63b5c14783d90b2e116c216848882db05b416d887f10fa210c438888f0c92219a421c87f02da21f443c856510c214fc16d8887091e3a9c75282fb1085221e6b7899490fb0b6c147845b0a0e38aa0b6c87d10fe2624443816d1cce21c2446c3dd19b105b62b288870a7e1a9463786ab02da21e414785970382223409e843908c60f74242488d851e165c16d8ed7059e3a0c1698c631d220bf417f801d03e235642bc83d90436119c03a858b078e30f243fc87d0a7e0a3c16d8989110e3afc4e589811106268473686ab03820fa4328816d080203d47528ee31a1121f64678e9d1cce22e243cc3eb1ce5217e21683dd1b65216e632858c8fe30c8c1fc466185fa3af416643d987c20f6405a428f851e2274147898910be19844ef885b0fe2110c4e2485b883e26b23f8c85f051e19844d6885f13120a3c33089df0a9a236476c8e9d1c8d198642f8e9d0cc2158c1478ee9135e19fe29e8e088cc3217c147889a8c7b1294330843a89d3111c4ab428f851e13a44ea45f98ac6111c44645f79b621282274c5f909d20a3c27a848f0bee21d42a68ce30fe117de27484f50bee18f22fcc28f0cfd13a614788d3051e14fc2b184f50c7a22fc46583ed066a3a1c761813d185a229a147c5f9051e21f420f84e90c7a21e427e85f68bf313d4147887d083e106427485f90886159429f863d10fe117c2b282db020e0cd463a840d10b604f41f3888c90ff13d429f81c1188d21f643f84e90bf2)))) (q (q (ReplayFast.packedGroup 6 0xbcc2c84d1181863442446c459111924c616b89309d170a247454c7988a6395a021c04318f1334605d8cd09d23076c11e85a29ccf08347334e8f8316356261dc2591a41186630c828e885710ac61d46198a0a1862334c6691ba508d611a837a89c70adc27142df85be30aa743c1d7036534c62138d309d0b116467a4e7f9d4e0a1c17d8e329b1b0fac6c6843901ea3bca699c5051a6536f62a38dbc98bb0c042c644e389c63172202c0f90809308e03d845518460872103c499040d328e29e8ca28943150c355856f0cea184474284a09ce3046c1584e6f883e374a10ac3ad0429375e0bc819a8b17119c287858a8d13087c3444655876e11c4207834b0caa108a65bc1e9196d0ed66d88c970d650e061da8380893f1a34290849e812303940a5403d807a024217cc11d050e0be2614c52118513726170816e95c724941584ae19bae0b3256bc0871381083e1078ae315ae082c5704db5929e13ec4e34da7831a218a6cec2871aad32e602a8cb8874315942a083a0914f14144534bbb873a3a625c9c0e51b910466063811881270564049420f97262eec1078b98972708441068b92937315d44dc4cfb819233ea2f8c02b065e07320d0c1a1006217c265cc1a515551a2601d8cb8823309142e14009875a05e4209868900120462344c17908261a22383c0d70e0d31360898c4d1b65365626285389b271d0449282d49af70094103447f82fa11fa64dc3b1049a170a383c25319351ace060805c84931c1c35941f9849207e26aac2530a251a26344834a9a0f188c2d04cdf8baa18841a74b9b882e0d3a5c5c185155d2b4e02a82a50a720c8c0768c1507f12b0e18d834c8be317c402d4ab182f6090c2df4aaf80d2091c2e14aab86463552554c63f0b412a9e062805a954b032c1ea4329878a0ca230bcc1710810b0630b82c0833b187c183817b03392a5611486a694cf0b8404281729203158c2b28567120120de5278a27149220dc50c49d18a8e33724dfc1790826045a465c3ad1a0d22d60348e6e89772a9454984bb14c920de20983988ed3011c1a3468581721a123afc03d02191cce02085470a921cca3acc04502191cce1908e7e8c7b151c2a4801719bd129e06284a68b7b15142a4863d0b7a106c20f88ba8b7b18f42a285bd116918f62a385450c7a22d420e89d1037e20da31ec5470a8a152420d841f0c791c96208839886ab0f2c1aa471b8e3612dc25c8a948e37299c25a8a5c8b7b107446b43d38b7a0f4a388cd6b057e08e208cc1190d121c1e006834a83c307845cd8bb303be2afa0f0c70703ce07845554707971a07b455946d1910e232a360caaf0da22e2c3608aaf0da22e2c55446d1955e07ac0f681e115611b060f28aa68bf313dc2fc464d9b6a1d7c3a885651b6a14f405680a300e601b4038833b0e2235ec38d8391088e1ccc3b486d107d60dfc5618725137e1b0456f86f10e0e08445dc82791b4e365407a864d0eb11c1e388833b0e361d443b4837f15861c1c2238d7b0aca36d429e8d9295871b44399807300da00840098ad30de20434360807b15852b4e16d8d75051d1c6e19b871a8e2336d4421833b0ea2159429e80ad014601b4038827b0462367419b81b50e221c6c3b484f70d1a319c3788c9d0e0d210e16e873985661b9e2cc82f106211b8637386e08e53153442147018ace158c38047238e46107421087388e471c8c20f87288dcf1074373440187d2107420047258da226fc38d807300da01c4037807b15be2b341bf813f0e01135e56984d68e2b116c67a47118e2a1c9422387109cdf091c2d14ac381f22b0a61ac50518690c9622783249717079c0f781ed171538961f6843885a70a1c1694dff80e201bc1438c569b6b1dcc2698dbe9b3b01b4038850305b208da679c07100de0bec6dc4cd182aa066a5aec07100de0b5c16849bf8da21da40f98706935309ec11849a38ac613dc22a866c8cf3380c6af86790a3e38924c7c56d1307136c5ae4947889e112c3df493d878e0e22274ce9509d226fa07bc28501ee0a4a464c35b14dd21d633884a39b3a14a42514829818a030c539480b99a2132a0e9c0dd022906860d081df03a518f64c781bf1041129e02e83cf99e616d21ccc8c7130603e46ff857b0ae20e643bc88c91cde10840df863d111a24f21ccc9830a8a0e6421089ba873303d420c898307fa37fc2a38399079e26bc4c183fd1bfe14ec0df880b09f639c441443cf8afa15ec0b985471a960f3c74789a2879f15ec2b883a309110e662be857b02e601d420c857110ea12241d18547135e10642bd857109120f3c2a28399127a251a1ccc4fb073236d4253493d8bee13ec4a248758a8e15144d189a90bee13f427d88751a9624f2742c5290521260e2a489748cab18bc32a48b58a8e15244c1881b037e22d2740c6a31b652e4627e8b909cff0e741a34c6586f6319473bc3a31a251f8e2a3854511ba03e43f14e7386b62812464c545119139be2a38e6f118125de27a8e70919323242a2854912ee03e43e94e6f81f21f2a6ffc82b0a8a26ec2a384db135d319606880cd06f50f8e2bd857107c6122231ec5490f9222fc07c896c871f13dc1bf84470c790b2e1658dff18c90ca6194838e974b039c0154b91838217da5aec1bf0bed2af628184b0955f2d7455e8aae96bb2d740f181df17312d765c881e91749060e0bf818316b9) (q (ReplayFast.packedGroup 6 0x2b245a4868901be013c05d809f166e322c1d98b528ab700ec1b68371054a018404b81a501c200dc63d822d02de15d422d845f0ab62b8204cc099018e2f3c2098cdf1609045606e803b06da0dc41528061012e1b34259835d060e08345e781150d5231345ea40978d9a2fec5ab8b7502a6025c57a815717b20c1c0638199022317ac2e88110812f054c0d280bb0066025c357807d060e08246708bd8841b08342098307179d139e0d28b2516762b245978177012e0c1c5a4843585362d02152c03b13a2069402881cd09560ca208bc3b919be045a106cb4908262fba0c1c9d1034a07342558e191b5e03c429c411596762f645e78bdd160a104c08a410f924e1fc4496402186da043c0108b5906da04945f441578452338204bc153006633bc6394021807606940e684e7034a236426284b30be226fc1ae8097021e168c1d6803b13a2014419b802100e20ca45698aff16aa2cfc5938ac3019618c42dc81571596088c01b41578066055c21a402186760cbc0d284e711b212cc2f889bf06ba025c08785a3075a060c037806d00422bfc5aa8b3f16722c9c5658ac3019600cc10681571bbe18c2010c03b0042069446c89d1054a0fe46ca4183865e139c0d288d9098a17c44df835d021e168c01d89d100a236bc0c180ed12a1060e46c84c509660eb40278b55167e2ce4194806b1586032c11f8b270c66170c0c181810b122d32273c9bf021e0dc401d81a500a22d846b581db015a07346df833b1b5e046c5ad8b5516be2ce4273887f13cd26fe35489be916b0c8445a49bf8642069401d8b6103b602cc0e688b5866e0e22354cebd066e2fb22f8c097044f034c6708227049e37a41598e1d054e25722d1cb51024a2f8a0e9c3b107a904561dc8cde821f025c1b8835d06da00ec0d2810f1632302c600841303a607342ea832f066e18846d98c071d7a37ac6fd81da821f0dc41ae81a50076014408787371ad6076c2ed88d9015a02cc0e6832f066e36bc1c480db022a30145e98bc117e60ec40658185116904562d181150c0a104c0c28bfc8b470eb402585d50ba218842f884131b662f1c5eb85a317f117c60258bdf17922ff42d1c0cb1715043e08783710966168c1d685f10baa18841a78413171117c65b084c5012e0dc401d89d1034a014467b81cd0be2074c209832916ed17c61948b028b47043c1ae8b8686530cbc0378daf01e22542087c09706e20d7401d89d100a205e42f8810f1ad612cc5b084c50d5204442ea85d10c4217ac1948c0309e205440ac8aef0446324a194c4b300e20eb42d18b9b069e0c84209895106523032354cb1b162a0eb44df825b8826337a087c371021e025c12d86a919ca04d2354c36d06ba0dc42f8825b1ad212cc0648179021e025c01d813505362c3406e81110baa188404f85a317822fcc5ff83ab1169168e1d685a284b70db41ae83710be203240bc8097007608f412e825b049e2f6c586809f0d5203746048c0317922ff41d988b48d5303240bc804b08ea00245e08bf3180a01a418383b1190a37322f8c36d06ba30041b88c0b0826025c58c8b050baa18846d98c070076027e0d281cd066e3a6204bc36d012e04a45f44097812e039406d8b8119ba05e41b8835d034a00ec30285d10bd6027c6018b6f08ea13c4668815115de033401e80e1866e073204fc0db02f20324072828b007606941d680e91ad62dac748409780a206946fa8cdd17020dc41ae836d007617c403780ad1ad212cc04b8c01180e0ecc3544097812e018c037812919ba2e041b8835d019203845f14097815a35a4259806d00de33745c0837106ba0db404f86a91802025c1048c988d53168c31a8c4b137e33dc5bb45a3869e2b0c2098c08812f025c5778bff16de0e4c0aa86a9010503860bc83ad0012168c0708b7697b72f6c5e940e981d23b940e64cdd823e04a45a14bdb97b600245ef4b8182522e025b0cb6117d92c462098c4c961b2c4458d8b19162a2c34121800897db00ec66e4b6186ba37aa596c0e917d92c7e2cb84828fd716042b984f305f63a943f5858c963b00fc0e6477d889a1df2570cc1713b226ec20d89968d9b1b340bf8179030a2d82366c6cd02ee060459646cd963e2c7216acae105a908c603682310d992e960388d2a857b152415e403980a200e45d24ec380d208fc2e14d3b84aa113c69d4ebd878e0e2a75dc30118d125de29f89768c13182464f4dcb8a7a372a75bc54b09b21552759c4e11b893ac64c984f7126d3aa627b88ac91e7243427b88f29d432b5c6e84e9b931236ba74bc13f1dee327a74acee51af238661458dae91f323e447d424b8496238247cc7a901f2225a125c7a701f223e2123c24b048e2e7a6c4c9d91c321fa214acd89052939563f088db131a39544f041af8a6a14dc0d781ad0df2132a084c3930d0904060808109005533460bb8cd097370edc5cd400981920022465c0c9119510de2238436956f07a455b460180d21802736c0c31cd9015e24e80568b2302c42c84d2f88a634ba6b2c1e31ac939de2368ad68397088c0e54ccd81ae333272ec0b91cb92c060168b0087c710bc1f14e0d856638322c5c5970b1539460328e50829f06240a742fd81a239da077c2fd01dd25ce2a089728a2b159428a49df85b6277a471c28b11c522162a188849a5314f46944e4d8a8239322d3c1810b4d272e22d89ca8b23) (ReplayFast.packedGroup 6 0x36146f882cb1a991cae1bf83ed027e31c421e472788d2120a381c2db0e05143620f850c8e4304fc32f415d82ba10f2187c2f11be20acc344830e8e3b0acc4ae4717958a1632337c66f0c8e02f2386c13f18411c2622f81728c1303d430447078a8630b2381c10708be165c21381730d4e122237ac0f51a950b962ca842a80730c0401c426b85ce0b941d7826a8de72154470427385c209ca376cceb04651b8e2cb86dd88be272c6988107084e122424180410746247400d42b985722e72273c45b09cd010e2a68ca28023004402146cd80222e9215fc011057d040600881008d8b004474d46c180223862357c0111d1d1aa60088aaa8d130044383463180222542313c0111a6d0a36008828c8c4b004465742f580220bd22f8c01113bd040e00881028bd300444ca45d7802223121ecc01107b1175600888d2887f004421f43df80220f7a2e8c0111b5d173e0088d588b6f004460f45a98022330a05ac0110169169e0088c1a8057004401545a3802230522adc13d1a751436232866889cf165c24444d79a66015a23fc505189d100e6b7851d13790abe05880a704ee3832139c505011a08e2098c2f11bcd02be2b28c2e814b075c26540558a32148c686405383ba27ca008c2af002101462b28ca2803f152422b8cf4803b0eb41a5401b82de359c0b540118d8a007400881310036073423f82b7015e029402a805104f61394360401b82620adc3b7847f0ec2006c36286ed1d6e1a54325855f00a601441b7833b066e1cbc38b84511bb6384200dc6c500aa014c26b827305620b8c00d870d02620adc19d87351c6a015402883370d821c743b5826108a2391200dc4ab09ae09cc19d85470a72007c00d83f884e704c415b86f306761cd4029805104fe14d41398747036a0fa4148860f0ca20cdc38e84511b7632ac20144d780aa014c26b82e3056209fc29a86ed04e606d414886110d3e3adc273427380aa01443608abd04e5139e19d847f015e029402a80510e561cfc2a6841d0aae1a542af829104f606d436044d78dda11fc02a805109ae2adc3b08eb70d2a157c64e8d830e05135e386847f0612189c34b8eb70ec111fe23f84e11af111fe09882b70d8a1bb43b2875b13061dba21ac56518e9100620f866887630b840468505047504c61d8843508fe1004390854d0e4e014c028813101ea1b746cd8d830de910060298051085204e21d8cda108020ec437944c5888a36321d8c3b10eaa11fe2178dce8763100402980510896108409886e301ea0ec2200c05300a2370c20044359b421dba202c17d033510066d08dcf08321004716844b085e1d52200c747085e1d546cf8d830e110ec66e985a908010ca60f48ab4857f0bd44ae42a59ad637ca14ace4d052614942958d408087152407384070085096e24b81a5096108b622b83f8844f101407c8294841b190c1ea41178826045a0c1c06500d62b3a0abc3b1048a14320a0c2d905990456132889081c301a4032806b15bd026608a87c280c301842354097819211fa01cc59718d100de22d8dc88043069402883730042193401b8dbf11b21cdc26a8daf007612ac4e885db1ad60cdc2578183007101862cb858c8073039c01d81c7007231ec11b85770b1900e66e485750b1900de04b8373004219341b8835d034a00ec0288dbf01322fb41978337067636bc49e81c7007208a41118c7b006e060c07f815101b612cc0308dc90d9a116c07081410192055c30285d10bd613c40cc8bf117a1055e5a28b331642169c57c40e18d9a013c1d680e102ae18cc7308b2315f62d1c2d38b3482af17ac0ab80c909e2066459e83071695038630280e10baa18847308bc517ee2dcc2d38b1682af2cac59480cb1d8505065708b84806f06940288373004219345f68daf066e00e463d80ff06e2025c01b8061853604d201bc1a500a20dcc010864d17da36bc01d832f066e00e463d80ff012e0a9401b815106da0d7404c81c70446036c49e84b30d9a18142e785d50bae18840a08e6117060184589414196e22fd40a08bc2822b1ebc088c455126d00e601d81a500a20dcc1ae809917da13144e88329007103a63d587b70f5a1ebc4b9403980a200ec0d28373004219345f6832f11a636bc04b8371007203a409a4039834a2fb401c803b038e076425781290536247c113823681c3096c302403986e636fc5f6833b00a206941b683710042193401d835d01320cbc4c081c7066e13144e885770b0608b41708e95065200e41f3848901c2118c57084d70fce1f6461887b481c300ec0d2837106e60084326809706ba02645f6832f0aee13144e88039026a0a6c2c740dd883a1084411409f8fce13dc3da4037812e0db401b8afc813306946f581cc812f0dcc010864d034a00ec02881cd023636ba01bc1a5054a025c04c836d007603845928b3b16921b3459784e701be054c18380c7006e088c0cc8b370bd2175c0a0409986da0a9c21a409786e60084326835d06da069401d805101a60afc6708157096607346f58209065e0cdc6d7893d02362d4c5a78ac907662b0c31885b915722cba030c03b034a0d7415280e100c212cc1b8836d0d9a025c2ad816b15a2027c08880dd0132066410681150c4a1de45748bcd0b9e099470f40dd81ba069467081cd04120cbc6f585b7127a2bb45888af0813f0db41528ad106ba00ec2738b25169e))) (q (ReplayFast.packedGroup 6 0x12c43da84470fb112c622a8449129d12be1bf81f300f62b7a254c7d5088e1ec2201c44912950a7614e840286133794467429d8a460ffa04cc0990676136a0e3c5670ac62142099cd9d056104761708dbc81e715342a588c281b335ac4aa409981b2136c079829d0a8e0c240e383370b2e11046de82e10131036608e88df01b20c0c3268301053a169c17d80f3036a136c19b8963110a106427389010951047626984db0a8e03cc06c8309053a124c18083030c9a162c0e38989066e0bec21f881b01ce25b40da811d083204ca254c53d0d1a36ac63388f9052d047604c811c853b03cc0da84db09a6305c14e89890952237c49e881b110a12bc07f8d4b12c512be46f890709b226d44c8876b0fc912a626984db053a262406c8c1705f603cc0da864d0952238444a83370d8222ac7548ee507ce22f2254c4a909b60cdc45544a989a6136c14e8989182e03cc0da864d09520cdc3608eb11dca0f9c77044a9982e03cc0da8884853b03cc26d80d905f606d419b886505390c2602380f2853b14f460b8309112a22ac33686951ba6231a06cc0f309b6151c32684d301b2011c14e85970b1a071c4c486c110362364738429d81e6036446f81b509b6208c49e8885066e258a0e3c99918fe071c1fc81a884b7189416e831281331ebc04c422785660aa206cc4db092603cc2a3864d09a6011c197896d0c62036446980390ec210bc1168b2d0265036632680f3008e136c2a38493065e18c41f385d5066e06d42698c1701b21b1407888ab0e82240445e8eb107fe194c32886110d3a155c28f829103673aa4470411d920204744708ea9102e26f42a688b0823b221460982271d61036632680f3008e136c2a38493065e18c414e8c170baa134c4b684af066e06d44cc8275038e32e4052825b1aa60ac4284851110ca0d5c08e80b501b236b414788ab03650c2660b88ab11090a7615988431c4222820d9c53d110a238444a89bd0a3615346be889303e6211a079c4db0366237c19b84a905c60bc449483090606193418085a705f6134c3b0814d01e612c42bf87da81e7193419f832f0baa10bc26985330a6a189c14e80f30252121c61f837a8613258c4118809110a34a4315830903d6207c41f85631cd225cc41344a98366136c2a3864d067e0cbc2ea85010ae612a438b858d139614e412c825d01da269c2e845018c9a136c0d9833f065e175426984b1092e189c08d82b103b6236405880b300c2164a0d9c4d309b6151c32684931b8a2af4279857f0b02140419f832f0c6217541f3873505c60bc417d81b30ba2039c078890102de234c29e8c17115635bc34686971ba6245c3e483250f711cd626d85470926193419f84d3065e18c46e28abd0ae61634287858f09b614042bf864d11a6305c39a846a902f1ebc20147358ae6163c1f384f30e6a240445589bd1a5235bc2a68611102e22c4434892111e9272e38b858d04ba0ac2494c80509b224a24b1c96309b237b24b1c9e309ee258a4dfc45b0b3e31824d1c4f7136d265621a897e930b11444a7498185121b02483c93d120d25560ed824f0465241e483881e927b24f426c89910896274a29ac4a90a6924f641a844b103d24ce60887f2920f20d43fe8e570f01037606e8906917b22146b788b884b7124c12d80a50796354a113c22707fd206e32685d09013206c499844b089a1364404481b903624f422884d912a9208e41188bd083e206a411c421083a269426c88229037261426c881a917b25c426c8816844f0fac1f488bd0a560fac1f482270f8d14d632684d30a6a046c313496d86ba00846a9413781ce04da3dece410f7914d629a896c92df0d14313496d855a0aac12d85da92bb25bc222899a92a30c0c234858e9267112c2268932928f0cb42eb475b8ace1d6a49ec44b08a2203a3ddc4470f7522fe14382eb18b635347188ae28367075c05285c503651f263e4896d1c5622fa48fccdb0551241e40b841f103521fe1198b1d046d19a64d184350f75161e0c980b489b7154426a85510cd221fc6a384db105619342c387810ed6207c22b88d380721f6a2c3c42f09b61934269845b11a6207c698853307ee0fd419e802b03ae02942668357090e161c24448d389b6107446984451061234e6718dd2918b36141e68df08a1b110c286487f8cd2136c41a882b10fe19a2098c2b3026121fe20f854d0aae1a5432584db10fe207c19a88311026159468a487f883e35ca334c5510cd2135242ac4ff18451fc62248e968cd319a401c89af0c9a1f6c220845708b2271c4c6856515aa25ca3edc42f0b2e1c9c3b7c5a70911040619681008ed7114c69c476588a611143ea428b85162de23b0c59708b610bc27387270b4d19a633489ce8eab075c266466991b620e433489af0a9a107c3aa8e6f12121a541408d9b0abe03d475788890eaa24242b38d4b12c22b54584475585b63a9c09e865f138d1c86288850f016919a64e787e10e420acc2278927032e26bc20f866908ca271a390c721050e1d541758e3318b51d563f08927032e1d5421489af083e2dfa3adc563120d1c8639089ce8eab251c3f0898d1cae236a390c7e1121226bc39089c68e8f26343aa8747139d1d564a384530fb51d1e2a884211ca91cfe22283eb1df2327a39bc08d08c205c2395c1f30e551cd61438191031a364c158472f9c620ac2165c2ed05ae) (q (ReplayFast.packedGroup 6 0x1fb40e380428473074c028805510c2260a028c05510c21e5c06c82390ff2153402842398376212a028c79700a21fea0eac2d70e71074e02a88db117e24241408403111227744b087e1135e1cac4e3411180aa2b5206cc84710ba328a042c6950ce2369202ac08500aa140c759405586760154042849301b20cfc75985730b0204442e288590bae35d43914111850e0a3c16986610ec1036604c81d4815b0b6c75240559b5a219402a8c17010a3acc2bf84e110ca02b404c88d3007201c40518cf30e0209e42b5820f0a9a074a02ac0990aa203a402a408586761f3c19f832f015a0a243ea850302220b8418185d501b21c0c24b862702360ac41808257047208cc042827a8e070cfc19780ad05121f5404c87030ab20c0c2ea86950c96151c29c83e711560ffc75887d6851304443ea82e11bfe0bec1448ea48fab0cec04c81110e06305c432828f0fa91f3e3818c168f9b315436647038222116c2cb811d053a044422d8597023a026443288a10b2e0964480827d010e328a14ec5970e061b720eac5590d2a1a5c325829c81b3075406c47ad8aca158c71d8eea84b30a1c17d858d13961c5c08d825905a9139e14382fb05b21cbc4068e7e82230cec08842a585b20bec1528ea4822302642a8811101d23ac476f88148223230c04c855101d2139c088855101d2027c02a44e785b20bec75281fd0e2e165c60b855101d2027c27387ad0ac625ca3d6c8e110321f9a273c8b112b1044620e8111102a159c2b188fc8223107408888ed0f5a181c3088c6f0d3e15542a58e7713661f3427389408f5b1f3c27b88a318be1eb23e7c8e118be1f3a4acc8e110321f3a476c8ed09ee23f21f4c3e909ad23361f684d6813f15b404f48c3813221942a880e91db62056651854d0a96230c3e6881512e1015602a8ecf0aca158c4668e271dbd15ae29e85550ad6328a2ebc32f0a8e17543d885d0851710943b74133829e04ca144c1ff0bad02b617880ad1d66160439c40ad9be216641598ac5015a0974154828b051217422a9ceb1083a14ca04fceb10366154c07c809e8aa73ac42a981b2905b20b42cc82f11be2094c562485985123a1a416c2f11c11175e19f832f0be1136622f85d70056102426c43098d2a192c18488b8903303e42a9cd8b1c26154a40ac0f91b951d062a880e88ddb11a405a429d8a7a0a7442c8995126d0a766f2894f053a22020eacd6b03aa1bb2397c72f0e8120366b58c6a8feb079c5d14115822a210225bc4b7107d0c0e038806d014602b44d440b181620c0c38b47838f06205403d87f4822b0454496466f8cde371a114c03f04511f163e2882c8fbf1f7c41c42f38b320bcc634450d832e14323efc4fb10251f4e3f984ff10251f16221844d10191dde3bb844908a6206220dc7df0f8a106c3e943d987b230f24abc9e709ea27824aac7e9089e27624a8c2611c9d25361bf8514929721c449c807b0f89243e2b38563121d17162e281cf0b191ebe27f89688cd3273c27d89588ad715ac3d786950d2e19a249ec031154d24be1918de290d715342a589aa90bb146c42e47ab8f56114c22287d88f1b1e34229844910d51e363c484450f1924a64eb8ef490b7216c44848ef888a114c3e3479389fa1e4a459c8b313c119d63558d6f0cea36da459c4fb12d1217629f8e3c90b713f44f044b789ea20e21e5c3cb1a7912d625a84b709722f9225acba9096a2ed2194c32915762ab40f18b9686532e8c1948b8e9013105c10a47bf8182067a3d5c97f08921f0a13ec27d10b51c3649d84490f5919a6334870d0f551e5e3cb845510111e1e3c38455088e1e323c3c787089221723d1c7a308aa111c3d247a391de11243d1479d8a9a39dc22484470f591e663df879d088a1e623dfc453089222ca3bbc77b088a1dda3b2c76512f611243df49178a9a3ab456b49078a9a107c693449f8aaa1a5434b8671093d224e1f4889291f301c403682388cd313dc33440e98ada03a247ac4f910951e5e3cb84470f39237e1bf839691b3158c29e8e42917b15dc16d86dc914f1d5c68d86be8bd317a445348b18ac63b3a14ec4ff08a20a72347c3e90d1d1c9e0ff89a68a5b165c39344d78a8614b2118c46109ad074e03882308197032c0e941af8a6206ba452c0b91ccd211e28c8846902f032440b421581820852052c499014922862cb89508307019c0c142138a86084a449c44b1a6921a62b18d7c893f14fc24f40ef816203ba428c031196d211e2b48c28904f031c558482382fa33ea0d0c1df03410676063819c902f0eb4659480f8ace36aa146cecb0519202622488a48f7b1ef42108e5280ab026476780551dbd1f5e04c87d5920222ac76747c9808a0d1a15fc50f057d1ee63dc844912d51f063e087d7088e1eca3e0c44908aa25323ddc2ed0e2d1ec62bf853901ce30723bec5730aee08ca13ec445130908a6114827c857b13cc15e8ad4895310bc3ba44038952115420147758b3e122239ac59f1119044621089d509ee2562074c7af022203a2386c449125d15ae2b587c108a21eca2b5c45308aa24d2074c56b0f5e1eec07446c188aa1f82328c835083e20aa2d3c41f118d155e4c6841d135d14d646a8421117114ce4d189448853306462b440d8d463982080c42902021032288c37b06a20d1a280ce591bf1139e1f5870c89b71df4407844f0ee9136617089568963) (ReplayFast.packedGroup 6 0xe441c981579cea2eaa0a7c46d18a9035605b80a71bba035403f40a3819a033c5598ba1014639b41b78bb2814700445d6808306b203345bd80cf174216ac2d9862d0b4a0dbc5d986d104da2e9c2c48bb5096a055a04bc09909b9020e0418bb100222eb42398b7a81072ec40518ba907722b645bd8065009e00445d68097079e00445d683af06be2acc0698ba1048608fc5d38b9f0356190c32086330c7216e40418bab06360e4c6d98381082e2d9459882c9029d020e05b80a90cf200d45c681a71a421be410482c90546020a33cc3911d790f3e5da83cf1742034c5598b7b00222eb42d086430c3316bc72e43cf80ca013c0088bad048a025c5bd43b981462ea41dc8bb1175601ac5bd80cf1742013c0088bad079e2e7c11f8096879f033c0668011175a02a41e786190446348230ccab3113a24f45c643cf80222eb41d780b7079d0ee6055861a81472ec40518c5917550d7e0088bad075e02dc1e78e5c854705545b240a380222eb41d782a30c8616bc1af8ba1019e034c0518ad886bf0d7c56c835b0772172e1ae8ab287733594580435f819a2acc1ad8e6d17650a8e0088bad016e0f441c98ad9019e2a945d042698092190c31f85af1046000402e41ab80222a945d641a987220e4c1c38baa827716d43118aa481ab02445854011816e034406a8ad9156600b402e8c39002102460a8815501222d92008cbab00220d5c5d4401182762ebc2d5862f00222ed406a8ab30092034456c806516f6035c5d083b31b66209c20781a882772dec0088bb50356035c5d080d115b20354559826916160d7c09d42698b5a16e40ac8c33157222945c6820918762e7a0d5c17d02f606a65d881958b122e9a09dcba90b6217b40088bb501aa2acc0248b7b01a22b6406b8ba1016e04ec1d987d7175611f42c48da7174e2d941838cfc827716ac0328827174e16245d8824902462cc2051ce5d1565004606b8ba1048a0354559804901a22b64016806516f602dc52d835717520ee41b486b30b5616b42d988270b7e16e42d28ba702ee05e45b28b3100222e346768211032a2274134401181aa04ec07580a305461aa419181ab035200444e144618c7e3812225ca250b090ff62a285950c310fe663f899907f103f613281b90ada1a5434f85f50abe03f410e43b18a8e1e1a1a1c6791c060ff442b42858dea172a139cc9f0c0e184c14082e104e607c4162813d0e6d03f67578297050a18ac76e8cad02f603f42258c8680c3173c36680608663388c472402b9a960b8439b80e500de23b46a582e10e6e039403788d71a960b8439b80e500de11841d88343066200ac0ff8ca918f923b613988d786621ef2230c4610a8e11fa2f2c1970c56179418689511c510f7e2ba8a66852b150414a433987be0ce42f448c389fe150c34648bf888621ce356866310e514a62a1856310d214a46224587877e161a45dc069198d22c61c98ae491571d84426483d8392294c41dc9db107620f4744884c91173304189483b907620f444548a38ade398c65148718c96157c42ec4531c9121660da8d90908f353c61247d58faa249a40ac88104ca20c201cc58b114200e405a47bd838a070c015441b8f7a106a3fdc0c100bd1c9e027806b0766170a379ce8b03ae1c9a2fbc5f70de501ce0368073074d0ede2a18dd4845f041c45e8d08807f00fc6b38d43045e11ea10fc21f03910b1e1638d56849317343178417076e09223fcc9c303511fb6437826512351f9e0598cca87130cac1c447dd9ada0a5a3ebcba9076e2ec23b6c07116c61db22aec4df0ab91f5641c82651111168e1a285a28f9f165c45082588f6b15142ca8c348f6730640488c268517115c145479d868201523cbc54d11811e1e2308cf08dcf13542728b98861f22843738583061e12a23bdc2d91d4d1d8643880f90f291c5e19a8e8c8cef0b7437341d18a7e074233ac67519221fca33ac1bb03821ff2291c4fd0fe50e36195838c8a430a1c16c866105f61c5a0e8c6750a42148c33b81d08e73235c70588ba8e571fa422a89688e4722f46ba470391aa225c4638567120d08ae282822b09b51b7617d8df28d83116c66c464799622c022ebc4d106c6132a118c2310db900a6500868b1429006601480188aff0724028456b9c2e275463c89928a37263c3bb4241837e1dfa0e9c1d3088611243ee41d39382113c3ec4027804e052a06cc1d301b10136061805f0482013226dc05509b62584088c05509b6146c0888e7d013215fc2b5451d90d6328a28dc4db00aa1b0428e80990222010c28d451d89b6015476c451b8132044426d80550a7a26b42b186a51946191c28d851c8aff153476c8ca28ad7136c02a89ae8a1b15442ab8e5489b7175c286857f1306136c2b5457f8afe22b2286c57f0bae1ed42bf805100aa244c3348db50a1a25122ebc57f0132015456a84970f3a175c2248d5f0f651c062b285631339189e2a688c68baf026473b8d5f0f81147628e853d08da165c56b837f12f230c22bfc4fb0bae260c2bf8455088e1dea2ebc7970aff13ec2b5c099092f14f424f851b0a3236020e9c1d311b50b7e6e585190a4a3742165c45718d90a2624c885884b7028c12d415d8892057213cc37312d9089e178822684730b2c62d40518b320bc404c82df108601420e9c4fb1159071e5c887f280a3074c02a8861117e014411c8b910f0e))))) (q (q (q (ReplayFast.packedGroup 6 0x2eb41ae8ab3018a044c32185af0c06017c5c68c95015d012e01f800308da000407180e516622d94025806702fe025c56c803d05fa04045d64113807e0bf45d68001007a000c23680c5014504061ce8bab07560d741ad8ab31766031405186430c7e16bc2df805f047a0c9c443409781ca2d94001846d06ba0d5c5598bad012e05545bd409199a22dea02cc42f000500fe0488ad916f6058c5b2817702a2000c02c8357007e03561b68ab2807f11b4060819b0bd617b42d7803f0c062e3201fc6a70746296c54a8223007e2e845cf87d70c0101660488ad916f6058c5b2817702a2000c2368bad0192066c2f7862300b22ea41d683d480b3172c0488ad916f6058c5b28177000611b40a88bad0192066c2f786230bd616bc02c87fb0c062e340518229015f0d6c36840a387220e740d583d08123000c0a8846d01222acc5bd80a3175a01fe05c8e5d00fe16c45d885ed0809028e0518b6516f602445598003015e032e1b48bae815f01bc05c815108da000472e85ad0b6216e42f6819b1b6205ec5d88ba7077e1abc2d48b9f114a2e82051cb7b01222acc001846d19a218642f54097805a02e40478e5d07220e4c2da8bab0c460e2c1d483d481232dec1b68bad000602440958baf02a211b41ae8ba9075a08fc0bc8dd7082600342f3409181762dea047ce5d017233e2004c5350e71000e001836906da0d5c5d78ab3175200245988413011e2eac04b8db315b218d417e8c4b02c6028a047cab317522ebc5988413041a04ea004c003000200241cd80d48013000c5bd835717520db45598369175e2eac0478189012205440048bb1077e11aa048c6dd0291023e065800306d62dec1b48baf16ca023c17e8ad902aa36fc20d408f80062dec1ab8ba917560db45598369175e05440048bb1077e3142004c40f020236c2001cbad015e2ebc001847516f5000e0578baf175a2dec064800306ba047c5d48b3108260eb40048179047a00342f3863f1b9a2a941828de91741003631785cd069600340894003975a2dec0018bb1015e2ebc5598119000a2b6403f813903220242002c0c9000201b4047803d07220e745d5806b07560f4432186410b5e18e43598603000a2e341c18c95044636a45d085b7063e2e9a08ccab3175a2dec0648003176202bc5d7815100fe2b640b18b6502ee13c42f685b10c062e3408c813880ff03240168e5d0b5a16e403f8d5b0722055a08cc15100062ec40578baf175a032c0008a5b02c605a41d28b6502ee13c42f7862318a62ea41bd8817095a0e440e581c90ff208a443f4003815e2ebc5d6811902a2000c598811f15662dec6d88d070bdd000e08c8151175a02bc5d781870822050c55981230b9a044c5bd80030769050e08c8151175a0d745d4832d16f5046608c8b7a824703141d7846f197904665d680af02322cc409c835d175209245544119975a02bc5d7846f023e2acc2d0817d0192190c32282690b5e17b472e805f0c061efc56c8263171a32545d040af815e0d645d440af96f6048c598817902562acc0248bad0192032c4948a59075a085420b8415176201141b78bb30c9a0d545b2806703c216ec2ec85c302322e841a48ad9005a055403f83950286356c0574119800204641218bb50b6e2e9a1a4c12b156601245bd8123166205e45d680c9042a105c5d8804506de0d545b28067075a07842e1823d064e1a843fd41e197660d2455986330b5e397402e805f15b2001436881e10d0e12d41298ca486ab2ecc55980491b4e06345d583550b5e397402f8ad90da207840b18c9486ab19341d680010c861c9c11e80b5079a2ed434c88bb048a0e441c98b9f1742358c56c432d819211cc12485e71bad0c9e65281e0841b0e8c1cd8ad9012e2eaa080c5d31b65032e0808409175e032c5d683fb00020cd4203832d06e60d6c5598ba9041a2b6468e803c841b39742da8623041a103c5d88b7b102e0e4c45b8baa841b39742d88659012e108c5d5846f032b22dc5d84101820e10245d780cb175a0fec000810117520dec1d683351a26047c56c8b7b166202fc23a8e650cae0832080c1071766032c5d68001066a101c205832d1a260d7456c8ab3017e39742da862302020c9c1aa8bab176a0e4c34c41018c9a040452d8e8a829f0ebc23784a68277000406a40cb866a000406580d5877a0f92065c33500020d5c5d48409175e0fec5d580cb17620efc1f240cb863619545bd40a389da2d9204bce811cb9020e05f83d300fd00461c98321175500060518baf029e2acc06a8ad916f600445d68475019e2e8402480b7014e025c5d483ad01062ed412280cb094e18fc000802f0b7e2c2c0bb8b9316c9020e0088bad012e2ea41d680d515b2028c5d7814f15662dec0678ba1010604ec3598001032a0c7e024882708c104ee0088bad012e2ea41d680d515b2028c5d78b7b08ea033c09d8ba0812f053c55980d515b2033c5d08083063e30fc259835b17661b4473685b30cce025a06ac0d516f506ae1d58baa81ab053c559802d010600445d686b30b5a16e40d580d4829f053c151c35d1751053e0668ad9010600445d681ab00222eb41d68b7b019a2b640518baf102e190c32086330b723774585814f000a0d2c136c413047f047c598414f819a2b6406a8b7a81470dc404180a306b22ea456c8ab300222eb41d680b70c32190c0a783d10357) (ReplayFast.packedGroup 6 0x26402288ad00fa2354226807f108a1c0c03e82db00ba235203fc04500fe236c02a85490de2070c0e285a301060a1c08184950a71020e02288ad00fa235422681b30e0501fe463854d00bd01f619d88db010e017e47080598132357a022c8cf0682238404c85631c0e011446a85a708863b3a022c34111b6011402c8549046101661a088db08ba152404c88e100b2227c23f82391be2212c44b850903e619d43374059808a016444688d480b31e7c2278197118e011473784010d3e118c315830b05c6163a022c5970b32235444f85a70132156434e866b008a1e7c23b88c708ca233a022c59711aa011402c405d9d4e212446740598b2e14d445c88d50132156444988c680972384703802b11e9011646385770aea041c0b7813d0cbe233a021c44512e500f604c8042806700cc01781c904ea00f43ea8889124e20e446d81b91486222474e89af138e15342aa8ca3088e03f201ec033005e19d401e884b008a21d434a40458aaa153443d403d805e00cc01e8045010a189c2aa4045805e00cc5c8403f88b2116c26d403d838e1ff2019c099005f224413a8115039220ec0178d471486216c4b2810f006600f401f87e90e56114c19a8996807f0a7424d4033908215bc6128e79101e18ac2fe861103e20b8c4888cad043a0a5c1438159059a0b6c3f4402f84ea072408a883b14861b9c42d803313c200bc220877311a500ce01e803313c100f638b8928806709d40e481151076290c42d802f8942239200ec2b71b4100460c08aae8017193403680711ae2083c36a40058152094c405400180022dea001c2c904ad000600e8ba90016004456c8005175a11cc0be803d175601ac0018b0b00020d745598049005e0404019401d8016004456c8005175a11cc064817d007a2eac000831b007e2ebc207801d0c6a18cc2f68643009613c201fc00b00222b640028bad08e603240be800106e20dbc0f085eb0c86012c0cd403382a2344a005c0cb001600140be8003161611c406a802f805e1acc64b8cbe8017000c0228b0a800b00f45d5800507660eac02f8ba8800b00cc5da800b174e05ec01f8baf176200f45d5806b00062c2c000805d156600bc06086b300fa16b42d88243048e16e42f68ba10d9a01640028ad908ea08843538bac80bb00cc5da800b174e00fc5d880030002020c048805d048e01fc3664091809e0a8a041cbb1007e000c06480bb018e2eb456c8ba100da1a2403fc191026901765d88033176a0f340058ba702f600fc5d7803d175601ac0018b0b000217042df85b90bce016456c806d00fe054c5b2818d016a094c5d08307033e11d402e407f82f600f45d5806b0b7e179c278805c80b305ec0018b0b02b2004455c800d033208245d08305199900ce0058ba702f600f45d5806b00062c2c126805915b200cc05d801101aa01f6024807c80b3002c5d3824d02f600f45d5806b00062c2c02c8ab3009200bc060807d98861aca02cc00b174e093401f8baf06ba2ea4027805900bb0db45d6405982f600f45d5806b0002032423a85c70d62188c025c1510146344a005c04b01aa03040018b0b005e2ec40c9800100960efc2e78b9f0d6616b42dc800b15b2056403e88a504122e841288d04801716b42e485ab0be616bc0608003161600bc024819300020efc2e78b9f05c600f45d5806d0d4e0bf42db85870b5208240a88bb51b5208f45d081f9117607ec0d1800b02ee03ea025c03f175e000c5858bad08ea012c559802f094d012e01f8baf175a00045d8801115b201b42db8bb506ba2ea401e8bab0636012c1b98bb2809735443198643119500fe01f8bb08023000c5858159002100fe01e8bab06b22ea418d83b3009e000c585800106d20dc41b78bad15662ecc064802f00ba19340f085ab0c5e17341a684b50b6e2e9c0bd8aaf173e1b340c6819116ca2cc406f8604807b000c5858bbb15b200f4008815916f500f601e804b15b200fc1ce8386807f01645d88baf1752103c01f804b15b20e7461c8bad08de0dcc5d98ebd096a133c24089a4807f01645d8837d007d01660258ad9078a186a025cb7b00062c2c0ac8c39002100fe5d78bab00062c2c559802f1872053c5d6401180222acc0018b0b175a00cc047839107262eac19088b7176200fc5bd4011975a000c585835d17520eb41b88baf16f600cc02580110105012e1d68003161600cc041839317560e4405f8475119619142f6819b02fa065201ec39b007a2dea01fc00316160564239807e807b00f41bb8ab2807b000c58580c1007a16c42f6803f008b05440ac82fd15b100fe1de800107ca11b423e819b02fa2ec201ec0c1000624ac585400d818e3352002c003161606440c68b3116f62d940a98dd6800701640028bad06da2acc01f82fd15b2012c5d48045175e39742d585b10b9a17b432c800307f6043407180e516622d9420984ec800701645d7803f000611b473284231662103c0718090800b012c5d48059175e00fc00083ad012e190c31f85af000a2eac01e8ad91cba2acc08f8b3116f6104c0bc800c807b0e7401e409780962ea402c8baf11962dea002c059175e00fc001846d0c6616bc6d9840f04da2ec45598e5d16f6001456c404b8b96012c02fc3571759012e02f8ad9009606a472e85b50c4616c42f680b9007e000c23683d1075e02465d88e0101222d9202fc03f05fa)) (q (ReplayFast.packedGroup 6 0xcec20f83350f5a016404c813b036a052209dc335027610643d6854900b2026426d828f1bfe0cf44a381430de6125c28e413b8f5a016404c813b02a6107c19a84db036a0cec0a4c157018e052471f8e7a82af238471f88c082a704ec3d6805901322354482833509b606d40638c9d0c221a7c2aa854d0a6504ee3d680590676054c09d833510c104ee04c803d092e04ec4608825037221da0a9c33b0f5a016404c853d1a960b84384807502861aac01e84970c7626b44cd88df127d050e02c80990286107c3344143828605264d684fb1285050e4bb8e7a8277031c3cb8ca281b30b6475382fb1d4a392c0c687cd0b19017e06c805982760524220856d013201640a1844702a6055c391848d02b215346af805f131e20420acc8d31281055e19a805882a7016419a80590676050c22389608287050c09d80991cee357c02f898f105d050e02c813b02921c8c69883f507ee271c3ce87bd0539016602c814304fa0cdc4ae841d12f5050e2238445126e050c02cc1490276026402c88e11722053c222844710da24d4282808d07ba0e14243414f933a10744be40598276026402c84451cee357a02cc05912e905260a4814f0a361e620a7c149029e016419a87c080b3153402c414f829e11244cf414f82921e6c4c78778829305240a781530f8e1f2c22383410e19054e0a78455089224ec1a0899a829f23bc3dc4149883a0524224897f089212c41a089c682931f0c25883410fc1050e19b8556827724a409d8929066a0cec274891700b2254a09dc44d08861fba09ac16f003615dc244412b993a2412091c0f505bd046633881bf0945044e18089ca80a3116c08e40438196021415c880100a203d43fe8043106a1674089408581ba1fcc3fe80850f02010c41a844f00a203d44208d5d103e026416f8b9102461f4a06ec8430197021440280cb0f02014407a8043106a046412a813d01ba1dec499411981ba032c49982d9107e378425b84f3010a1ff44028043106a1e040cb805101ea17842f18c670c520a5c186830b036a0984171834104761d14072875e81bb02143fe8805008620d43c0819700a203d44008c471061032e02188350ffa02143c0844f00a203d406585171001032e4028043106a02143c0805101ea1ff42278e9304aa04f40cb81610a8620fc2b1832504260b8c3a287f2810b021406e88010086032c3e2805101ea1ff417d80ad1bfa37b40f885090a5220fa042c0851081037602180cb0f8a014407a87fd0ace0a046f68c448197010c41a87fd00a203d40658107103e03744004113903e03766cf882a8197010c04283fd108102163fe805101ea010c41a8d5d020e207a028c6c901ba046408981350276014402381cd034e02b2028c12b0232021402880ca810b04ac36480dd0232044c09a813b0fbe20e441580430f8a20d4042883f0ac625dc33f84d31a5a2102042c28705b615241ef80851372010419184d8810b07fc042827b0ef904ee16d845f023a0ccc1a284d903fe070c042877d1a9a0f7c13d41359056010c41a8119022604ac3e987c505b603743fe85431062117c2b288728257046408982db01ba117c3fe8543008620d44188565105622fc6a5852302470d0441c41138226210404c80dd066a20c42b280430ffa1e0441a844f09b637b40da80c68233037408c82e51081046609188010232010c3e287fd0132159c76785590fbe1a5442c80548247200406e85490ffa11740898841013204642ac86950abe048c64e8341107211fc33a412381ba044c42081190132201409183410065048e02185590d3e18ac34e866b10021ff441a86c70d8608241428781089e065c23b8c77061a09ac23c411980861942089c2e501bb00744208043103e037404c85590d2a192c6f28830822310cc15a408f805a023a006c17b0019043e13c8eb280c3167c0304103888a3402080c4990ea903ee02288e481c7062c16340df8b021ec206ac29910190186053825a808720c4021878100c2200409f80d5103e20ac1f68457089210c42138841163e021c04c846318c5018606a881f1142010c3c088310892159421887b31082018406cc0870132328a030c5971c96119c17d88a11b721dec0308e5b07c21f4a06ac7fd00861e04415876b01a902be07c83eb027e1fc44a482c08087010c22d8597106202bc415884107da14f406c881f05961094231848907ba204c618883e81b3010c05788410ffa021c41588310aca165c22d8445083a391c279842f111a1b042418a7f0fa60b8423d40af885a1a42021c0df01b202bc40f88311db620ac499804281bf0adc42040d988b60b8406c85470a0633d206cc2b71082026405787fd1072210440f883f068625da057c2b7053a210404c86c9108202bc41c83351062021c40987df088e127a057c02b00aa02bc69840d588622102065c2b9108103262f28652818f14f445140798b2a148203bc37f09ee04fc62382c1193e05ec30686070c1e19f463786130bc6308421d8d2302be149c1f883f303ea07dc03c8077094a0eec00740bf92aa362475f892d1d46239205dc391022102be0e185a281470f241e5409781f20a52048c2870e5d021610082f6810720ec522407f88a6206203ec0990aa9017619b8054808b231c02288b9083a0c246e94045808a22b403e88d5089a017426d81b501320cec06c88da80bb) (q (ReplayFast.packedGroup 6 0x36d427f8055110206d419d80510132026a0a9c903119e27040a98db500aa06d464e86110d3e39bc4cf4153929e2704226880f036a01544e381239306032a090c0e1066e233c481814d0502026419a897f02421f6443e8284824331e407c8ea081c3048419b815305b204844e3875101320a1c3bd81231d4a27240ff81fd09ea03840e9849682a7054c0a6c0990299054e19b81218242052402a81b505f60a1c440894f124613fc0a98e77114201f434a85f51332205410c82d482a7233c4e0844d133e107c442414d919e22045c889c6824304840a680991382253c6da8edb089a006c767414d8242048e2cb82d901320bec752858d03e2006c28485590d2a08144e380bd1391048616c85470a06048438a80e2824301540da801b119e27044a789c9089a13dc442411b856204840b9409b8aaa1a542af8c9d0f4a026c47b40e38b2e228417d82870ef616340488c191b2a1f3a054c0a9015610fa070c2ff028e0ce204ec8c51b0a0acc0918677055e11aa04dc0f918f20a5c56b8d6c80d70e6450f406980d2078c0f78bb680d31fd45ef4067866e1392013cd97052d00560a6814b002a009a032c8af0f4201ec426400791c222bc3d088d1113212bc4264003800e000c04c87671a7e1a0c34b80e2800f019c03481530d2a185400382e305f60b0c38240078eba001c3b181530d2a081430a85df02c601ac034809b02ae124403284eb0a1213e427b858d0d9e1c642cb809c81371d74003876302a61a54102865d0bea177c0b1806b00d21d9c37781610136124436784eb0fd60b6427b801f0e32027601588a680cb01ac034815e80c707fc2d1400782a61a5430a85f50006018c00382fb02ba055c04e8ee501c21e741fb83f50f7a0192070c2fb02b102760a98695000e0bec0b28158800f054c34a800702ca0272003c1530d2a001c04ec65d0137019c03587311a2e1d3a003c00302a61a542fa8063000e046c3ae8ee50f3a0fd43de876700cb1bbc0b086ce800f0ac40ec8549000e0cac32786810b25001e0b1830500d601a400380e1177e33a45be83071771001e003809b013a01ac03281ad124a0aec16c816715ce2b1c17483150c09059e0018067044a32ec00f879d0ea61d2c32f873a82cb000c00d81530d2a185404c806700d209fc143815d0f3a06d46e082c50dad058e0b281630006021c03e41658e9e000c03387570cbe1d0a0b1c1630e1d05763758df70df9056632e861500ce01ac0ac81651bee05720b2c65d0c2a1bdc6fb815882c71a542fa86ef0ece058442186ce82c3000c2a8806500d213e410d81b90109057e24884ee82bb345c37d415980ce01ac36f8d170dd1055e4708df70dfd054e001814f8132038e00d85588007053c38780e300061b3a071c0e30dde05160dc804281c71bbc07182650085038e0a2877100ce019403482170bf6178c68d8d2f01c610ac39840038ee2000c035859502a6055c35d86bd0d6a1ae460786650c3a37dc06c86b682af1dc40a98595029e055c0ac87490e16346c2ee86131bee036437d4159829e1c3c0a987710eae1124033806b1a36065c2ee85e318de18a46d1843a82af019c03580650dd21b6c46a86e5032e0fb40ae415388621dc20a2c0030d7d038e2cd875680071dc42188003051e038c001806700d2051415b8b66828b16542e240e38b2a000c2e280e302b23b4c2ca854502ca059c2c2839f0715038e2ca80030a8a038c0a2815302ca059c0c585851a3e24a457b8af282a7000c2ca806700d601a40a9414580061654033806b00d205140a9c5c516d1051671b800301c616542a2816502ce24742c28d1f15e624a2071c59500d6019403485c515bd000e035806500d2054c001814501c62b7c0c18e3704be35ec4d040e39da605140a9854502ae39443da8e3701c60e220abc1450006331474f41458006054c033806500d205140c6819303062b346628dfc828b000c0a988630a8a060c63e8d57123a009429c846b00ca01ac0348adf01660f341e4820702ae1d8a001c3fd02a601940358e9900d22b7c0ff818300060514760415980ca01a415b8adc82af2bac0ed8ada82a71d5c04687190e26019c03580690ece1d3c27b8514829f04443b841498aa200ca0a1c0210001009e146802705a104ee31b823a8257320c516411d8256235202fc8331042200c39f87fe80b3255c5ca802b1d6900fe65a8316807b06e40df88888037006c380803f00be041a00dc01b020e016408e803f0079047622b85650ac624043a6813a807f006c19a833b15a9006e01f841d1326006c01f841d1dbe016427a803c803700fc20e8edf003601644c58143007900fe08e801b020e016404c89b7028625dc39e88c11946031c43581b5007e234a0a1c4f50aad04ee46987ce82470acc187411d8aca158c0a7401b80b23b6c00d841d066e3ac401e401b8aa203ec00d8059013225d43e880f905be0cdc2a9401b820e106422d85970912047402c8099111a219409d806f00261b84091801a8277041c2cb888d00aa06d422d811d10ca106429680590132234c12c8901018e0112083cc17013204ec07a8107029226dc0a181b5066a136a0a4c059013225dc19d8563027603d402c8099029226bc20f8e148293328c16f87968287107c2a687dd11a904ee19d8143036a04ea0a1c33b028623543d680590132031c19a86688287) (ReplayFast.packedGroup 6 0x2b414382ff000e0a946ec822304b2076c2ba811a810f021c56a805d1252053c34a853d1db619b2043c05d0096021c05681ff1bb2027e1708ea7028e0a1c17f8cf30671021e2a88087013e03ec04c898d121202944e7409f810e02642a88901013e03ec27a899313aa2434052c4210509027e0a7869512523b52043c14f0d2a0264494853d15aa125c039c75b0cd9012e29e805d1252053c34a828f009501ae490804280bf022402f405d80e601741708d750036027c03585311142116c2cb87db085e096462e830104ba044c53f81331a3101ae039805d05c235d404f814f0d2a1974325801b1142026400e845b0b2e30d43ed842f04b201ac6a48c5d060209740458463026604d42628087008a182447d409f88b6234a02ec0730b2e053c34a865d00ba392c16d8ea708c604f404f801d087238941f58974813f0114039805d05b602642cb827d014a0ec40a68b91088a263202ec14f002a0174022809f0722029406280b3124503160a78445123602ce07e8042814b21bc2228880813f09f402ec14f0d2a01cc29e804b80ba2254336804b1089017604f805d1205027e0a786950c96017447f88fb083a379202ec09f029e1a542af8c9d036a017204fc015029101ce04f80728143026403fc01b00fd01ce0a7869500e602842b680450a1a1e4c27e887110dd0286039814f0d2a14f43d5866d0aca053204fc337008a01cc26d81b50e82219403b405f8a7a19b402f889480e7006c0394089836632744794073813a24040a78697013201cc19b85510a7a03a404f868c80e70274480814f0d2a154429e807315aa03a433640738b2e1544282807301120f7405080b3085e11642728e390469028622c87da80e711641ee80728113162c2cb8ebb0a0a228401c808919120f6204ec59701c60b64679857b01de1f6a033c56502d900962a8805500ce2af200ac015118a0bc46f88007004901ae0b881b102e501862c783cd0b1900560988015105900966aa8e08802b0bc400e85650a7a16642c7801508d2210c74e814f0d2a074c33640158b32163400a82dd00c2009439040619b3235fc11588f8804b16642c6850f04b5005638e85830b023a7400e85650a7a15fc00a8073029e0cd41ee8024802b16642c6858f05e61c8474e80150132166462a801b051601aa012c9291941005603082ed05ae24c42bf809d002a052c01282030e6a164204ec06105da0b5c2cc888a80c3166404e806101b1027616b859901de1eea04ac7e1008a01fc4c640618b160bcc1768eb916ba0184376406980d21e9c27c878480d30a040348eaf09f21dfa034c01b00d21e2c3c4868f0f1d01f62a783e880ef026402f40118aca335a006c17b048600342f6801080df147c14880f280d7240476787650f1a1ddc0dd85f680d31e4403f886c809b0a741474007867601a4026805d000e0cdc022806b050e0fe4772406b829e1a542af81b50566327442788e911ce23ac14884ff0a4a1ca2034c06900890136022804d00d30cec0348929085e1104281810f0412053c34a855f00ba06d414b8c9d09c2026400d88d300da37fc36c889a80d3011402e833b029e1a542af81b5052214ac29283370c9614f4336801b07fe3ac2026c33b008a006c182805d1332361c2708337029e1a542af81b505220a0c13f85470132219413a805f125210bc5ef827919722b045db80690099017e06385190a4a17fa001c0031901013e0018c9a801f000c007401180060282005c06b14fd001e197800b0c9a0cfc2ea85470926138400381011dca206c07680e71c39001e0038279065e002c326833f0baa3b9419d84930a8e0d64037892e800f002c32684e10926151c759833f157a0cbc2c085d50c62001c1ac835d00de17440eb8289055224640e740078006002c3268eb3065e151c249833f0c6217542c084e1157a0cec03e8099066e040426685d1124a03c407380df071a19247418095000e00443698867111e1e54455888300ee214a008c331160e06e402f400b89c20cdc2498547009e029408084cd002201f4759833f06762af41978581124a002c2e885d50c6203c407380df1d062c3c04a838d000e27143b0401189c2124c05284cd17c6027419b84b300422afc00883c107162f9c73086210b6a03140368e5d15c9031627080a517c612cc04e801107820cdc1c58be71cc218d4625833f065e124c08085470ba2036c31840118926138405284cd00422f8c04e801106f502961ac84e1009e027419b838717ce0d5c5f484930a8e131c4718561014a1b1403688b10e3d0296270835d013a131c027835706760cfc1a88beb0ac2124c2a388e3014a2f2c36881150d96185c318822d0ee9029613a8d711302089a04ec04f09c237ac0528351066e0e1c1ac835d092613842a38561067e1db431885d100df03b409b404f81c20274249805d09c213345f1801b17d600462708021157e0da45f4801117ce0f1c45a4011818a0eb4270804f0966398431a8633189604441438981035e0a840378bbd17c200445b641118676138424985471dca24bc06dc0db01da03c45a18c8f16d90276270809c81c313846f5809d80360d645f5409b8222139203ec55d0ae6329a00ec07d003a273203ec07d0ea2027203ec0e10242233c48181531cee165c04d807d138e048c467407d80aa06d464e86110d3e01f204dce77129e)))) (q (q (ReplayFast.packedGroup 6 0x7a46c7405b800229dc5298a9303d2030c018805b0b5618bc7308c391535000e1ab8061000a294c25980030af600241ee863d0bb6017c2c48b1e80c312cc030408f93f628042a283bd077e0f5c1ed89fd1406041c207885e80070014001836b14a5000e001806d86d62812001c3570002151c2be85710a8a00c40018a6f150e07a4061805b0b661694189806d146d000e1b58003151501f61b58aa080ef07a4323803480e3000406180b9141501b630f8209006501862a3854509c9000e5028031000229dc0f482430af6151c2be85710a9215e451e817b00060ecc54d873306420e6c50b87c90126112a001ca05000229dc061800280bf1c6c25d404f8002079c0f289f4809712e44f2402f8a8e0182014c4b309a9008e43f81c8802716dc1584005808e00042a3857d0a9215e40e480191a160d1c1d1813a800300040098071004601b46698d70800300a41598a35000215f42b88311054e28ac0bc80050a8e026c25984c109862a1453d811706de29fa005c545010900060008029000a151c04d40018052001429785310afa15c4025831100020d9c1bc84d10b120ab453f8a7b1502047c207800a8003012c2598029005e029c05580b700fa00044fb81a1148900be027804b005e15f4014857106220014297805f031e0d4c15f84d080bf15f42b883110a5e04e41b185d70b1228d44fb8a7d14f628ac4048a80809f15f4014857100960c4400285470a5e151406b837506c2323409c404b856600a2017c0290afa15c41288c2a805315ec2b88ca90052093c017842f0edd00be0028029049e33fc2a285471bd2139413d8ce9098202dc0258083005d012e2a285470066093c6748de90012012c1b78a89053629fa025c209009e06d42a282610a8e0b8c025805f116602fa027c391009d017e05d804f86de28543428a00809715ec2be804b02e500be5188a4513e229345048a55053e0a6c0248e5d144e291c2d78179009d00a600280290af61f6c02f85490a8a151c6f484e504f612cc05b8077005e2b84527402f801200ba03bc36f0009017e2a48929001e151426985470afa06d402f89571d4a151c2a2853b121e15bc624861111ba3274485402f94020684531402984a614bc00285470a8a13941ad84d08013151c2a285490012185c2de81bf0a0226c2002c005005200bc05580d301ae033c1f1837b083201dc6448090810f133426a40778a9224a406780d701a602ac05385470a8a09c403e885b107601a44f88a0913d22924526899709aa39741d684b30b5618bc1a6834f07de35ba017c087005e00142a3854509aa397c28780768107011c4e84077810e01dc014c57b0afa15c42bc80991506020c097802880ef15f42b882b300ee09c417a8310805f0acc54140058af615f42b88579000a006c04c8a8315420d94014c12d024e28f4502812b0895001601480a3005200bc002826f016a0bbc2be8571185500162a3852f0a8a3304667827700d2001426a402f8a8e151405380ab01a6035c067827100fa20ec52689f1146228240178387012a0e4c525402f941239742d685b90a920e440478ddd02a2055450c8a2f01ca1d62014c5470a8a021c06980d7019e0f8c048838707220d640178029041228143428a168053152449485450a8e00bc4ab8d47132e082404b8ae1005102462bd85470a8a15e41d388b30a9215142a3802f041202446a389970a8a151c0178549125203744f08ae1037e074204ac54512d102465028a9f1536042450b40878fce32a42b880b504a2094c2c6408380360264550407f83821f8a03ec5471afe18940e440778a8e15140e4808280d3151c2a2883c80c3151426a405f8a8e087a02ec54501f606fc06e404b820a03fc12783c302a2151c2be85710a9215e41048cff19d21c440eb85e9009604b428884c10b19012e4fb868b141d009626f8dbe801f053c34a855f0c960094025800f10ba2382007c05d001e053c34a892911b1012e02e804b001e24a402f856300ee0904470405f80ba012c007849d029e028434a402580ba012c007849d029e1a5449480a10ac601dc40e88e0801f026402f8025001e01fc022400f8aa203ec0a7869f0c56017400a804b123600944c3819706160c3412182e30d3619ec34a855f0d26026404380f71326032c4c8872d0922099c3f6854b00fa23ec64e81bd05ce135c0db81dd097a12fc285831d001d009602580450f860174025814f0d2a157c04c8087125214f40128061012a01a4336406180ba021c17d80910162392c030846a812333cc14382fb0a8e15dc7538ea5124a247c4b382b101d602440d386a88123005413a801b0652010a012c04b029e1a4c34a808709ce009203ec2d9054a035404840258abe02940da802509161ea43f2807d0fa1029664e87a8810f001c04340778ad2158c03b88e0810f012c00a814f0d2a157c0528095010e0522052c05d0096053c34a805f014324a42a8853d0cda13d42b580fa812b159c2928563112a092c149405f80ba0264025805e810f0174025874705f60a1c0a081f100ba012c0a78695040a24a429e80870a1202f4470801d0aca19b44c980a11c2d021e3bd813d029e1a5432e8671013201744948d7708c6380c00e8d611325017e28080948097021c025802b00aa06d40a786950abe026402e892900be0bec043804b005601540e182e100ba) (q (ReplayFast.packedGroup 6 0x37fc2558002805b277419d8992805306d40644023829e1a5404c8119008500060008714804300044df401980023a1200bc0011869004e0008322801b00042c2400b837209942a18847186d002637a8272800b0d0426d400380020b641438ea500c614e2000c0010832000c2bd85710a8a152471c8ae08003000c1b980090a8a2a842a384d5000a000453a8aa1000614bc2658021149e07ac0214009801600240028e5f0006151c2a2812f09aa2a0a005c379000500261b28002800b000c1b980090016000c00285790afa04a409781250af615c42258aa1145a1c94551400989a6000c0048547004214bc2a284d506ba1332005c003000a15e42be80090a8e072401d8d0b000204ec09280cd1afe0084298801280130014001812f00060d7400680090016000c1b98aa08017002c00280010a8a134c00c802914ea293c01181eb05360acc00b88068053003400c800981ea0014001857b0ae238e40048125106d00661ae8002801b001400c800c8047298c550852f0a8a2a3c266804a801b000c097800c8033106400280030af615c40948a191c72002200bc001151229d41838a3a801b04a4511400b8a92003a002c003000a002c00683651506000453580030a8e14bc2a284d5008613340f58021148900360058a83000229ac00185450a9229fc30b800903ca050c522400b86e6000a002c00306e200142bd8571091100161b680038a8a0214011800b0966001400180010a8e15f42bc800d039208dc016801713fe27cc0278a050a8e00642a48e7306de1ccc3b489fb140227f41c88e610c66190c40b89ee802f15e4000857d0a8e072443f8017046e00646f7882903de078c5308a650966151c2a4835b0e661da452e8a5f011a332408686210052286a016c0230af200042be8547000a00340e4887f002e08dc00c8def001612cc001854914e627d452b8829009e29dc46487330ed229c40468cc9021a188450e80298b6a24aa011c023034e011c6854023800a1514042800d801a008c4f881e3147d008e0f48052801b00044fa8a4103be295a005c0050002151c2a284e509aa281453b8a6503c60212002c0010a8e15f42a28579000a139426a8d6b140a29dc005800d14a608cc0f487f2801b00042a3857d0af20694011400b8a8e08240e4800114ee294c1058a68800b151c2a28029001a072400289f101f600f40214005800a00a4006800b0006152401684c1001e01a2016c5450a8e00cc0e4852f09920dbc02181e9149e15ec2a2854909522b82014c00b000a130c502804303d2020c529400d800a151c2a2800d140a020c1b789f11402017400d89e0801b002c006804303d2020c524400d801600142598003000215f42bc800d09822a7c041823b14a61ccc018805f00522a6a006c00b0966000c000857d0af2020c11d8733001a293454b8031081a017a006c00d14aa2a74018805f00531a8c664400d848a010c0f48a4b148a020414d829f148e0614513400b800a12cc001800114ee29cc4fa84c3098229bc53c800d141629ac14d829f14da28a412681850102002a006c0010106151c2be85710a8a15e403a823b007e00ca002c083000200144fa8545148207b4042400b8e6629c2002c005008607ac04189f0800b07bc005400386d20014006802900062a62014c00114ea293c2be85790e660e6c036823b142a136c043400386d20034500800114ea0014527803106ae2a3c0018d1109660182006c357000200d4020800d00ee0304519400d800a00b400184d306ae0da46328041006a016c017864d001a00c402f80290b6217b40a880d1146e21446d88a870b0e2a42006c0c302a203440248357005e193452483b3146239b400685b1148e17b42c38db114a100b60328041006a0014001835700e201dc03e8a49141200b4014407d8af200042be823b0a8e152467385450062017c2d685b9005228441088ced02a21d6426d88ab144100a62a385450052344203bc005000600042a3854514de29040f680310052343a032c5450a920f745704041806a0014000804107220e6c1d18a4b14e201dc5094041806a0014001835700b600bc1b4864d09a600042a3854900ca03446328733008205445468a4b14e20d1c018805f063216ac2d8862f0bda354454e83c107ca02d42368175197e28e2032c5470a92339c01a8005000600042be85450af208ec03e875909b6023c5208a0b143a252c032807f1155023e00284db0af200042be823b0a8e1514047883b1411023e00181ef000a136c2a28782810f1514108889080fb01c4000815100da292c5388a1303d6340c6588cec80db15ec2a3857d0a920c843e48172806b0014001835700b600bc2bd85470afa152401a89fd06421ccc1cd87c902e601b2017c4d30a5e0974264802e806b00d4001800113ea00144f881eb06d20d5c047864d09a615ec2b8807d01a2319435383e5016a0544104846d13de120c0ce819313f101f601a835713f600144f8800113ea000c2a3854513d601b40a88ced0b7618cc0148e6080db27c400089f513d608442bc857d0476151c2a48ce70a8a1d6426d88ab13d900d61ab89fb06360da4047800513e200044fa805b00060e441d189eb006a16ec3198d511cc2281c259825d0a250186017800280b7000c26985470a5e1514043400386d201f4036800500060d5c1b5805a80bf) (ReplayFast.packedGroup 5 0x84009400f8ae60004007400b850e0b6c00e84450aca001c005804280270004019400d800a000616d80010006006c75380ad027a00740f8805f001a15d422f8e4b08c60162006c2db050e02b40ff82d305f6003404580130be10036143802b00260032015c05f05b63a9c00e813d05f60004001801b091e15cc0158e4a801b0b6c16982fb015a07fc2f882db1d4e017c05681f1001a00bc2848d77003a0004001801b027a118c02c810b1371016627a805880bf02b40ff81fd013d01661d08059007d00be2cb80010006006c27a848f0a7e00740178868805716342318509005501761f6804480570e3c01c4001803a006c02f802b05b6140c000802f01f6001c16d800100b9017e015803880bb0dfc2b1870700b7005c6078044805f110c223802e80b3111c4a6403d807a00bc012855b0ef5015e00e84490045000e00189e080ab000c746405380060cc2027c0031c45013600187ae8097000c08a404980063622023c0031881011600189ba8083000c496403f800624e201ec003122900e60018968805f000c4ad402580061eda011c0030fd1006e00189e6802f000c4ec401580062442008c0031729003e00180571d562782003c00300b100164488003801e001422f8003002200542a88033007e0b840038597057a005c14386610fb5005e00e8597002e053c34b8693004614f40208435007223c44af88a9127e196c01e40078046273a002c0030022008c4e7800f0006154400a8033029e1a5404e8335004614f456a840300e5000e0078003000a06d40238007004a003c00d8003000a06d4008814f0d2a157c017811c804b00742b2814f0d2a157c29e87cf0112011464e87a30cd9006e023800f000600140da8551003603ec003814f0d2a157c03784b1003a15944328e46800700440078003004a1e72001c28705f633cc167814712de000c0264025836a003c0a786950abe1b8c08e4011801e0124012834100aa06d4017814f0d2a157c04486970a7a0042012c0490096013c007801b029e1a541fd8099004614f446d8025121201cc1428ad4809f110c00e404b80461f84011801b029e1a74335804b08ee26bc232801c809700540118926809300542a88033029e1a5c29e804710ca0042023c341001d010605380a88047008c022403f9afe0c0a008c011003900f62a688cc8077111400e4009901e06d400440358a0e0002016c13d03e21452012c02d004a00d44c6401985b2141400c4035866a2b544b0803b09c6278404c803508ae37fc4694035806a26ba01dc33500f2258456a89af13c202643e780358ac6273c2268906804b0cec018802500f100c60078996805f))) (q (ReplayFast.packedGroup 4 0xe4223800101f6150c0088023027e145c029842708ae2c7c23180668003000400a803903aa007c008800f001a0b6c00d801d008603ec22385630a86230c0dc86ad18ce0a4461286630a5609fc735400f803e09d400280fb0086008c2a181b910aa003c7078a42803f07540254001802a0094000805701f6004400f809d0ef604f474980230092056a00fc0210036000407d80570a86158c00886ad0cc600e400f801d06fe016a00fc0f50002015c16c801d003e0dfc28180031c3607c422b8427184e14b429b84288043007407d85430002006c2b18011005600b41bf8021007900b6000801100ae0b643bd802d1d4900ae000809c804b0bac62d82090572003414382b305f238bc1554021807e03e40124013803a0e4407a845b088e006c003801306fe22f41178d3102de01d41f3813d072e349421e40138072006c003803101ea11442a08edb0d4a00e41bf845b18de040c7768463027a00dc0b5816f0aee1a9c242400f80f609d40258a0d10a9002e00087f70082003c018800d001603ea007c0fb001e0514006400f801a004c007804c802700740078013088e00e2007c341001d004e009854301f5004e00e8565002603d41db80fa8027007422f82db02de04f400d803900ba17e2007c00f00020a3a007c00105b6004c00780348027) (q (ReplayFast.packedGroup 3 0x401d80fb0016005400480fb006200ec001880f01f6051400240038022003400d84f90ada13cc0188045000a001c00b802300060054023800f008203ec0298d450052009a007c01b09f200940024003800e003400b80450062000c07d400d803613e400280070046006400a801d0062165c05780fa8007013c6cf4001803a000c23680fb0002015400885670a861a94637803900b60dfc00d4003808a00e400e844701f6150c00085670022182c001800501f601ac0004003802e00742cb800101f600e400680510036000c1bf800f193e1834303867d18de21e43398436801f005c00680130071003600b801d07da) (ReplayFast.packedGroup 1 0x5000610cc0004005856e0002001c6910003000419a80fb000a013c018805700060a52002c0030062))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20901 : (runProg 6 (evenMask 217) (s20901,get4 s20901 0) p20901).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h56 h64 h76 h80 h84 h90 h91 h98 h100 h107 h109 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u34 := (R u98 Z1712 98)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u91 Z3057 91) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s20901 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1060,Z6014,Z1060,Z1060⟩,⟨Z2159,Z7825,Z2159,Z2159⟩,Z3546⟩,⟨⟨Z270,(R (R (R Z5289 u56 56) u109 109) u120 120),Z270,Z270⟩,⟨(R u57 Z1242 57),(R Z6558 u28 28),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2502 u80 80),Z3803⟩,⟨⟨(R u76 Z470 76),(R (R Z5562 u109 109) u117 117),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u127 (R u91 Z1597 91) 127),Z7064,(R u127 (R u91 Z1597 91) 127),(R u127 (R u91 Z1597 91) 127)⟩,(R u126 Z2815 126),(R Z4408 u117 117)⟩,⟨⟨(R u7 Z719 7),(R Z5766 u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1893,(R (R Z7451 u28 28) u80 80),Z1893,Z1893⟩,(R u126 Z3208 126),(R (R (R Z4918 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5155 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1105,Z6142,Z1105,Z1105⟩,Z2254,Z3611⟩,⟨⟨(R u7 Z317 7),(R Z5363 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u91 Z1378 91),Z6694,(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2582,Z3866⟩,⟨⟨(R u76 Z575 76),(R Z5623 u107 107),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z7181,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,(R u57 Z2942 57),(R Z4554 u107 107)⟩,⟨⟨(R u1 Z814 1),(R (R Z5794 u107 107) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u98 Z1962 98),(R Z7578 u28 28),(R u98 Z1962 98),(R u98 Z1962 98)⟩,Z3319,(R Z4950 u90 90)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u7 Z1135 7),Z6358,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2348,Z3690⟩,⟨⟨(R u7 Z339 7),(R (R Z5384 u90 90) u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1470 u30 30),Z6879,(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2646,(R (R Z4112 u56 56) u120 120)⟩,⟨⟨Z620,(R Z5720 u107 107),Z620,Z620⟩,⟨(R u98 Z1755 98),(R Z7252 u28 28),(R u98 Z1755 98),(R u98 Z1755 98)⟩,(R u62 (R u57 Z2971 57) 62),(R (R (R Z4610 u56 56) u107 107) u120 120)⟩,⟨⟨Z882,(R (R (R Z5820 u56 56) u109 109) u120 120),Z882,Z882⟩,⟨(R u71 Z2013 71),Z7671,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3384,(R Z5017 u117 117)⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z5262,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1182,Z6430,Z1182,Z1182⟩,(R u126 Z2394 126),Z3738⟩,⟨⟨(R u1 Z398 1),(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 Z1546 126),Z6980,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u100 Z2695 100),(R Z4276 u90 90)⟩,⟨⟨(R Z678 u30 30),(R (R Z5740 u56 56) u120 120),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u100 Z1850 100),(R Z7298 u80 80),(R u100 Z1850 100),(R u100 Z1850 100)⟩,(R Z3121 u123 123),(R (R Z4698 u56 56) u120 120)⟩,⟨⟨Z974,(R (R Z5860 u56 56) u120 120),Z974,Z974⟩,⟨Z2071,(R Z7739 u28 28),Z2071,Z2071⟩,Z3454,(R (R Z5044 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5138 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1076,Z6046,Z1076,Z1076⟩,⟨(R u98 Z2177 98),Z7838,(R u98 Z2177 98),(R u98 Z2177 98)⟩,Z3564⟩,⟨⟨Z289,(R (R Z5300 u56 56) u120 120),Z289,Z289⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6586,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,(R Z2506 u80 80),Z3823⟩,⟨⟨(R u76 Z481 76),(R (R Z5574 u56 56) u120 120),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7091,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2825,Z4414⟩,⟨⟨(R u71 Z742 71),Z5772,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1920 u117 117),(R Z7484 u80 80),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u127 Z3257 127),Z4927⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5161 u84 84) u107 107) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1114,Z6190,Z1114,Z1114⟩,(R u100 (R u76 Z2283 76) 100),Z3618⟩,⟨⟨(R u71 Z321 71),(R Z5367 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R u91 Z1389 91) u123 123),Z6795,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,(R u98 Z2592 98),Z3875⟩,⟨⟨(R u76 Z586 76),(R (R Z5644 u56 56) u120 120),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u65 Z1703 65),(R Z7190 u80 80),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z2946 57),Z4564⟩,⟨⟨(R u65 Z845 65),(R Z5800 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1977,(R Z7590 u28 28),Z1977,Z1977⟩,Z3337,(R (R Z4976 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5204 u90 90) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1145 7),Z6374,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u62 Z2358 62),Z3707⟩,⟨⟨(R u7 Z343 7),(R (R Z5388 u90 90) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1487,Z6912,Z1487,Z1487⟩,(R Z2660 u123 123),(R (R (R Z4180 u56 56) u84 84) u120 120)⟩,⟨⟨Z646,(R Z5725 u109 109),Z646,Z646⟩,⟨Z1765,Z7260,Z1765,Z1765⟩,(R u126 (R u121 Z2997 121) 126),(R Z4623 u109 109)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R (R Z5832 u56 56) u109 109) u117 117) u120 120),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2021 71),Z7683,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3413,(R Z5022 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5268 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1203,Z6486,Z1203,Z1203⟩,(R u127 Z2437 127),Z3760⟩,⟨⟨(R u65 Z422 65),Z5511,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1579 u27 27) u63 63),Z7004,(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,Z2740,(R (R Z4283 u90 90) u109 109)⟩,⟨⟨Z695,(R (R Z5750 u56 56) u120 120),Z695,Z695⟩,⟨(R u100 (R u98 Z1855 98) 100),Z7337,(R u100 (R u98 Z1855 98) 100),(R u100 (R u98 Z1855 98) 100)⟩,(R u62 Z3181 62),(R (R (R Z4712 u56 56) u117 117) u120 120)⟩,⟨⟨Z982,Z5899,Z982,Z982⟩,⟨(R u57 Z2086 57),(R Z7761 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3470,(R (R Z5054 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5144 u84 84) u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1088,Z6074,Z1088,Z1088⟩,Z2196,Z3570⟩,⟨⟨Z295,(R (R Z5310 u56 56) u120 120),Z295,Z295⟩,⟨(R (R Z1310 u28 28) u30 30),Z6642,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,(R u57 Z2518 57),Z3854⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R (R Z5584 u56 56) u120 120),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R Z1655 u80 80),Z7143,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u127 Z2869 127),Z4516⟩,⟨⟨(R u71 Z749 71),(R (R Z5780 u56 56) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1924,Z7499,Z1924,Z1924⟩,(R u127 (R Z3261 u125 125) 127),(R Z4933 u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1123,(R Z6294 u80 80),Z1123,Z1123⟩,(R u76 Z2287 76),Z3644⟩,⟨⟨(R u71 Z330 71),(R (R Z5373 u90 90) u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R u91 Z1393 91) u123 123),Z6807,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,Z2608,Z3879⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z5710,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R u98 Z1744 98),(R Z7217 u28 28),(R u98 Z1744 98),(R u98 Z1744 98)⟩,(R u121 Z2953 121),(R (R Z4579 u56 56) u120 120)⟩,⟨⟨(R u65 Z856 65),(R Z5805 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1987 7),(R Z7594 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3355,Z5006⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5231 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1163 71),Z6390,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u62 Z2365 62),Z3713⟩,⟨⟨(R u71 Z364 71),(R (R Z5395 u90 90) u109 109),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1497 u125 125),Z6927,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R Z2665 u123 123),(R (R Z4244 u56 56) u120 120)⟩,⟨⟨Z652,(R Z5730 u109 109),Z652,Z652⟩,⟨(R u100 Z1794 100),Z7276,(R u100 Z1794 100),(R u100 Z1794 100)⟩,Z3071,(R (R (R Z4640 u56 56) u109 109) u120 120)⟩,⟨⟨(R Z938 u27 27),Z5841,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z2052 u36 36),Z7714,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3425,(R (R (R Z5026 u56 56) u107 107) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5275,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1222,Z6510,Z1222,Z1222⟩,Z2461,Z3776⟩,⟨⟨(R u65 Z431 65),Z5536,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u127 (R u91 Z1586 91) 127),Z7022,(R u127 (R u91 Z1586 91) 127),(R u127 (R u91 Z1586 91) 127)⟩,Z2745,(R (R (R Z4304 u56 56) u90 90) u120 120)⟩,⟨⟨(R Z702 u80 80),(R Z5756 u107 107),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u100 (R u98 Z1859 98) 100),Z7383,(R u100 (R u98 Z1859 98) 100),(R u100 (R u98 Z1859 98) 100)⟩,(R u126 Z3200 126),(R (R Z4723 u56 56) u120 120)⟩,⟨⟨Z1023,Z5974,Z1023,Z1023⟩,⟨(R u57 Z2100 57),Z7778,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3498,(R Z5066 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5149 u84 84) u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1098 u30 30),Z6114,(R Z1098 u30 30),(R Z1098 u30 30)⟩,Z2242,Z3594⟩,⟨⟨(R u7 Z306 7),(R Z5338 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u91 Z1369 91),Z6658,(R u91 Z1369 91),(R u91 Z1369 91)⟩,(R u121 Z2548 121),Z3861⟩,⟨⟨(R Z519 u27 27),Z5610,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1659,Z7165,Z1659,Z1659⟩,(R u57 Z2938 57),(R (R Z4543 u56 56) u120 120)⟩,⟨⟨(R Z779 u12 12),(R (R Z5789 u107 107) u109 109),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1950 u34 34),Z7520,(R Z1950 u34 34),(R Z1950 u34 34)⟩,(R u127 (R u126 Z3294 126) 127),(R Z4942 u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1127,(R Z6326 u80 80),Z1127,Z1127⟩,Z2318,Z3663⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u76 Z1439 76),(R Z6829 u28 28),(R u76 Z1439 76),(R u76 Z1439 76)⟩,Z2623,(R Z4087 u107 107)⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z5715,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R u100 (R u98 Z1751 98) 100),Z7236,(R u100 (R u98 Z1751 98) 100),(R u100 (R u98 Z1751 98) 100)⟩,(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z4596 u107 107)⟩,⟨⟨Z875,(R (R Z5812 u107 107) u117 117),Z875,Z875⟩,⟨(R u7 Z1996 7),Z7637,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3373,(R Z5012 u107 107)⟩⟩,⟨⟨⟨Z141,Z5258,Z141,Z141⟩,⟨(R u71 Z1171 71),(R Z6409 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u126 Z2388 126),Z3729⟩,⟨⟨(R Z386 u80 80),(R (R Z5404 u90 90) u117 117),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u126 Z1535 126),(R Z6961 u28 28),(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2675,(R Z4260 u90 90)⟩,⟨⟨Z663,(R (R Z5735 u56 56) u120 120),Z663,Z663⟩,⟨(R u100 (R u98 Z1846 98) 100),Z7285,(R u100 (R u98 Z1846 98) 100),(R u100 (R u98 Z1846 98) 100)⟩,(R (R Z3097 u28 28) u64 64),(R (R Z4664 u56 56) u120 120)⟩,⟨⟨(R u91 Z961 91),(R (R Z5850 u56 56) u120 120),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z2058,Z7723,Z2058,Z2058⟩,Z3445,(R (R (R Z5033 u56 56) u109 109) u120 120)⟩⟩,⟨⟨⟨Z265,(R (R Z5281 u107 107) u117 117),Z265,Z265⟩,⟨(R Z1232 u120 120),Z6530,(R Z1232 u120 120),(R Z1232 u120 120)⟩,(R Z2480 u64 64),Z3783⟩,⟨⟨Z459,(R Z5547 u117 117),Z459,Z459⟩,⟨(R u91 Z1591 91),Z7046,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u62 Z2781 62),Z4384⟩,⟨⟨(R u7 Z710 7),(R Z5761 u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1864 100),(R Z7407 u80 80),(R u100 Z1864 100),(R u100 Z1864 100)⟩,(R u126 Z3204 126),(R (R Z4912 u84 84) u107 107)⟩,⟨⟨Z1046,Z5994,Z1046,Z1046⟩,⟨(R (R Z2131 u107 107) u109 109),Z7785,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,Z3531,(R (R (R Z5079 u84 84) u90 90) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5113 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1072 u117 117),Z6018,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z2161 u34 34),Z7828,(R Z2161 u34 34),(R Z2161 u34 34)⟩,Z3548⟩,⟨⟨Z271,(R Z5290 u109 109),Z271,Z271⟩,⟨(R u57 Z1244 57),(R Z6562 u28 28),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R Z2503 u80 80),Z3805⟩,⟨⟨Z473,(R (R (R Z5563 u56 56) u109 109) u120 120),Z473,Z473⟩,⟨(R u127 (R u91 Z1598 91) 127),Z7066,(R u127 (R u91 Z1598 91) 127),(R u127 (R u91 Z1598 91) 127)⟩,(R u126 Z2816 126),(R (R Z4410 u56 56) u120 120)⟩,⟨⟨(R u7 Z720 7),Z5768,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1894,(R Z7469 u80 80),Z1894,Z1894⟩,(R u126 Z3209 126),(R Z4919 u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5158 u84 84) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1108,Z6154,Z1108,Z1108⟩,(R (R Z2264 u12 12) u36 36),Z3613⟩,⟨⟨(R u71 Z318 71),(R (R Z5364 u90 90) u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u91 Z1379 91),Z6702,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R Z2584 u34 34),Z3868⟩,⟨⟨(R u76 Z576 76),(R (R (R Z5629 u56 56) u109 109) u120 120),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z7182,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,(R u57 Z2943 57),(R Z4556 u107 107)⟩,⟨⟨(R u1 Z817 1),(R Z5796 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u98 Z1963 98),Z7584,(R u98 Z1963 98),(R u98 Z1963 98)⟩,Z3324,Z4968⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5195 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1137 7),Z6359,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u62 Z2351 62),Z3691⟩,⟨⟨(R u7 Z340 7),(R (R Z5385 u90 90) u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1471 u30 30),Z6895,(R Z1471 u30 30),(R Z1471 u30 30)⟩,Z2649,(R (R (R Z4177 u56 56) u84 84) u120 120)⟩,⟨⟨Z621,(R (R Z5721 u107 107) u117 117),Z621,Z621⟩,⟨(R u98 Z1757 98),(R Z7255 u28 28),(R u98 Z1757 98),(R u98 Z1757 98)⟩,(R u62 (R u57 Z2972 57) 62),(R (R (R Z4611 u56 56) u107 107) u120 120)⟩,⟨⟨Z897,(R Z5821 u109 109),Z897,Z897⟩,⟨(R u71 Z2016 71),Z7673,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3385,(R (R Z5018 u56 56) u120 120)⟩⟩,⟨⟨⟨Z194,(R Z5264 u117 117),Z194,Z194⟩,⟨Z1187,Z6434,Z1187,Z1187⟩,Z2401,Z3739⟩,⟨⟨(R u65 Z415 65),(R (R Z5413 u90 90) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1553,Z6990,Z1553,Z1553⟩,(R u100 Z2700 100),(R (R Z4278 u90 90) u107 107)⟩,⟨⟨Z683,(R (R Z5744 u56 56) u120 120),Z683,Z683⟩,⟨(R u100 Z1852 100),(R Z7303 u80 80),(R u100 Z1852 100),(R u100 Z1852 100)⟩,(R u62 (R u57 Z3129 57) 62),(R (R Z4699 u56 56) u120 120)⟩,⟨⟨Z976,(R (R (R Z5863 u56 56) u117 117) u120 120),Z976,Z976⟩,⟨(R u100 Z2074 100),(R Z7752 u28 28),(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z3456,Z5045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5139 u84 84) u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1077,Z6058,Z1077,Z1077⟩,⟨(R u98 Z2180 98),Z7844,(R u98 Z2180 98),(R u98 Z2180 98)⟩,Z3566⟩,⟨⟨Z290,Z5301,Z290,Z290⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6594,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,Z2507,Z3830⟩,⟨⟨Z484,Z5575,Z484,Z484⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7097 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2837,(R Z4439 u109 109)⟩,⟨⟨(R u71 Z745 71),(R Z5775 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1921 u109 109) u117 117),Z7490,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,(R u127 (R (R Z3258 u123 123) u125 125) 127),(R Z4928 u107 107)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1115,(R Z6194 u28 28),Z1115,Z1115⟩,(R u76 Z2284 76),Z3619⟩,⟨⟨(R u71 Z322 71),(R (R Z5369 u90 90) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R u91 Z1390 91) u123 123),(R Z6796 u28 28),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,(R u98 Z2596 98),Z3876⟩,⟨⟨(R u76 Z587 76),(R Z5648 u117 117),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u65 Z1704 65),(R Z7191 u80 80),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u57 Z2947 57),Z4570⟩,⟨⟨(R u65 Z847 65),(R Z5802 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1981 7),(R Z7591 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3351,Z5002⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1146 7),Z6378,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u62 Z2360 62),Z3708⟩,⟨⟨(R u7 Z344 7),(R (R Z5390 u90 90) u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1490,Z6915,Z1490,Z1490⟩,(R Z2661 u123 123),(R Z4184 u84 84)⟩,⟨⟨(R Z647 u109 109),(R Z5726 u109 109),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R Z1787 u36 36),Z7261,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u57 Z3020 57),(R Z4627 u109 109)⟩,⟨⟨(R Z913 u84 84),(R (R Z5833 u109 109) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2022 71),(R Z7695 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3415,(R Z5023 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5269 u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1205 u56 56),(R Z6494 u28 28),(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R (R Z2449 u107 107) u109 109),Z3762⟩,⟨⟨(R u65 Z424 65),(R Z5512 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1580 91),Z7016,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2741,(R Z4291 u90 90)⟩,⟨⟨(R Z699 u80 80),(R (R Z5753 u107 107) u109 109),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u100 (R u98 Z1856 98) 100),Z7341,(R u100 (R u98 Z1856 98) 100),(R u100 (R u98 Z1856 98) 100)⟩,(R u62 Z3182 62),(R Z4714 u117 117)⟩,⟨⟨Z983,Z5954,Z983,Z983⟩,⟨(R u57 Z2089 57),(R Z7764 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3471,(R Z5060 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1092,Z6078,Z1092,Z1092⟩,Z2198,Z3589⟩,⟨⟨Z296,(R (R Z5331 u90 90) u107 107),Z296,Z296⟩,⟨(R (R Z1311 u28 28) u30 30),Z6646,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R u121 Z2535 121),Z3858⟩,⟨⟨(R Z515 u12 12),(R (R Z5605 u56 56) u120 120),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1656 u80 80),Z7153,(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R (R Z2874 u117 117) u120 120),(R Z4523 u109 109)⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5783 u56 56) u117 117) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1928,Z7510,Z1928,Z1928⟩,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R (R Z4934 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5170 u84 84) u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1124,(R Z6306 u80 80),Z1124,Z1124⟩,(R u100 (R u76 Z2288 76) 100),Z3645⟩,⟨⟨(R u71 Z332 71),(R (R Z5374 u90 90) u109 109),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u91 (R u76 Z1426 76) 91),(R Z6808 u28 28),(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,Z2613,Z3881⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z5712,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u98 Z1746 98),Z7231,(R u98 Z1746 98),(R u98 Z1746 98)⟩,(R u121 Z2961 121),(R (R Z4580 u56 56) u120 120)⟩,⟨⟨Z859,(R (R Z5807 u107 107) u117 117),Z859,Z859⟩,⟨(R u7 Z1990 7),(R Z7595 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3357,(R Z5008 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5233,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1165 71),Z6394,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u62 Z2367 62),Z3715⟩,⟨⟨(R u71 Z366 71),(R (R Z5399 u90 90) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1498 u125 125),Z6928,(R Z1498 u125 125),(R Z1498 u125 125)⟩,Z2666,Z4245⟩,⟨⟨Z653,Z5732,Z653,Z653⟩,⟨(R u100 Z1797 100),Z7278,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R Z3092 u64 64),Z4651⟩,⟨⟨(R Z941 u27 27),(R (R Z5844 u56 56) u120 120),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R (R Z2053 u36 36) u56 56),Z7716,(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,Z3427,(R Z5027 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5277 u107 107) u109 109),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1229 u84 84),Z6514,(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2463,Z3778⟩,⟨⟨Z436,(R (R Z5539 u56 56) u120 120),Z436,Z436⟩,⟨(R u127 Z1588 127),Z7026,(R u127 Z1588 127),(R u127 Z1588 127)⟩,Z2772,(R Z4306 u90 90)⟩,⟨⟨(R Z704 u80 80),(R (R Z5757 u107 107) u117 117),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u100 (R u98 Z1860 98) 100),Z7384,(R u100 (R u98 Z1860 98) 100),(R u100 (R u98 Z1860 98) 100)⟩,(R u126 Z3201 126),(R (R Z4724 u56 56) u120 120)⟩,⟨⟨Z1032,Z5978,Z1032,Z1032⟩,⟨(R u57 Z2102 57),Z7780,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3517,(R (R (R Z5070 u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5150 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1101 u30 30),Z6118,(R Z1101 u30 30),(R Z1101 u30 30)⟩,Z2243,Z3595⟩,⟨⟨(R u7 Z308 7),(R (R Z5343 u90 90) u107 107),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u91 Z1372 91),Z6666,(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R Z2556 u117 117),Z3862⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R (R Z5614 u56 56) u120 120),(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨(R u1 Z1672 1),Z7168,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z2939 57),(R (R Z4544 u56 56) u120 120)⟩,⟨⟨(R Z780 u12 12),(R (R Z5790 u107 107) u109 109),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u98 Z1951 98),(R Z7529 u28 28),(R u98 Z1951 98),(R u98 Z1951 98)⟩,(R u126 Z3302 126),(R (R Z4943 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5181 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1128,(R Z6334 u80 80),Z1128,Z1128⟩,Z2319,Z3675⟩,⟨⟨(R u7 Z336 7),(R Z5380 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1447,Z6835,Z1447,Z1447⟩,Z2632,(R Z4091 u109 109)⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R Z5717 u107 107) u109 109),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u100 (R u98 Z1752 98) 100),Z7243,(R u100 (R u98 Z1752 98) 100),(R u100 (R u98 Z1752 98) 100)⟩,Z2965,(R Z4599 u107 107)⟩,⟨⟨Z877,(R (R (R Z5814 u56 56) u107 107) u120 120),Z877,Z877⟩,⟨(R u7 Z1997 7),Z7641,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3375,(R Z5013 u109 109)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5259 u107 107),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u71 Z1172 71),(R Z6410 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u126 Z2390 126),Z3733⟩,⟨⟨Z387,(R (R (R Z5405 u56 56) u90 90) u120 120),Z387,Z387⟩,⟨(R u126 Z1536 126),Z6965,(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2681,(R Z4263 u90 90)⟩,⟨⟨(R Z675 u30 30),Z5736,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u100 (R u98 Z1847 98) 100),Z7288,(R u100 (R u98 Z1847 98) 100),(R u100 (R u98 Z1847 98) 100)⟩,(R Z3118 u123 123),(R (R Z4682 u56 56) u120 120)⟩,⟨⟨(R Z966 u84 84),(R (R Z5854 u56 56) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u100 Z2061 100),Z7725,(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z3447,Z5036⟩⟩,⟨⟨⟨Z267,(R (R (R Z5282 u56 56) u107 107) u120 120),Z267,Z267⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z6542 u28 28),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,Z2482,Z3789⟩,⟨⟨(R Z461 u12 12),(R (R Z5548 u56 56) u120 120),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u127 (R u91 Z1592 91) 127),Z7047,(R u127 (R u91 Z1592 91) 127),(R u127 (R u91 Z1592 91) 127)⟩,(R u62 Z2789 62),(R Z4391 u109 109)⟩,⟨⟨(R u7 Z713 7),(R Z5762 u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1869 100),(R (R Z7413 u28 28) u80 80),(R u100 Z1869 100),(R u100 Z1869 100)⟩,(R u126 Z3205 126),(R (R Z4913 u84 84) u109 109)⟩,⟨⟨Z1047,Z6002,Z1047,Z1047⟩,⟨Z2136,Z7787,Z2136,Z2136⟩,Z3533,(R (R (R Z5080 u84 84) u90 90) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1073 u117 117),Z6022,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z2162 u34 34),Z7832,(R Z2162 u34 34),(R Z2162 u34 34)⟩,Z3550⟩,⟨⟨Z287,(R Z5294 u117 117),Z287,Z287⟩,⟨(R u57 Z1245 57),(R Z6566 u28 28),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R Z2504 u80 80),Z3806⟩,⟨⟨(R u76 Z477 76),(R (R Z5569 u56 56) u120 120),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1606,(R Z7078 u80 80),Z1606,Z1606⟩,(R u126 Z2818 126),(R (R Z4411 u56 56) u120 120)⟩,⟨⟨(R u7 Z722 7),Z5769,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1898,(R Z7470 u80 80),Z1898,Z1898⟩,(R u126 (R Z3210 u125 125) 126),Z4923⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5159 u84 84) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1112,Z6162,Z1112,Z1112⟩,(R u100 Z2279 100),Z3615⟩,⟨⟨(R u71 Z319 71),(R (R Z5365 u90 90) u109 109),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u91 Z1381 91),Z6710,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R Z2585 u34 34),Z3873⟩,⟨⟨(R u76 Z580 76),Z5636,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z7183,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,(R u57 Z2944 57),(R Z4560 u109 109)⟩,⟨⟨(R u65 Z840 65),(R Z5797 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u98 Z1969 98),Z7586,(R u98 Z1969 98),(R u98 Z1969 98)⟩,Z3326,(R Z4971 u109 109)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z5197 u90 90),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u7 Z1139 7),(R Z6362 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u62 Z2354 62),Z3692⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1472 u30 30),Z6897,(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2652,(R (R (R Z4178 u56 56) u84 84) u120 120)⟩,⟨⟨Z628,(R (R (R Z5722 u56 56) u107 107) u120 120),Z628,Z628⟩,⟨(R u98 Z1758 98),Z7258,(R u98 Z1758 98),(R u98 Z1758 98)⟩,(R u126 (R u121 Z2992 121) 126),(R (R (R Z4612 u56 56) u107 107) u120 120)⟩,⟨⟨Z909,(R (R Z5824 u109 109) u117 117),Z909,Z909⟩,⟨(R u71 Z2018 71),Z7674,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3386,Z5019⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5265 u56 56) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1193,Z6442,Z1193,Z1193⟩,Z2402,Z3741⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1555,(R Z6999 u28 28),Z1555,Z1555⟩,(R (R Z2714 u84 84) u120 120),(R (R Z4279 u90 90) u107 107)⟩,⟨⟨Z686,(R (R (R Z5747 u56 56) u117 117) u120 120),Z686,Z686⟩,⟨(R u100 Z1853 100),(R Z7322 u28 28),(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u62 (R u57 Z3130 57) 62),(R (R (R Z4710 u56 56) u117 117) u120 120)⟩,⟨⟨Z977,(R (R Z5866 u56 56) u120 120),Z977,Z977⟩,⟨(R Z2080 u120 120),(R Z7753 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3458,(R (R Z5048 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5140 u84 84) u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1079,Z6059,Z1079,Z1079⟩,⟨Z2185,Z7849,Z2185,Z2185⟩,Z3568⟩,⟨⟨Z293,(R (R (R Z5307 u56 56) u117 117) u120 120),Z293,Z293⟩,⟨(R u121 Z1279 121),Z6630,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u57 Z2509 57),Z3833⟩,⟨⟨(R Z491 u90 90),(R (R (R Z5581 u56 56) u117 117) u120 120),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7126,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R (R Z2850 u56 56) u63 63),(R (R Z4458 u56 56) u120 120)⟩,⟨⟨(R u71 Z746 71),(R (R Z5776 u56 56) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z7491 u28 28),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,(R u127 (R (R Z3259 u123 123) u125 125) 127),(R Z4929 u109 109)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5165 u84 84) u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1119,Z6226,Z1119,Z1119⟩,(R u100 Z2285 100),Z3620⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5370 u56 56) u90 90) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R u91 Z1391 91) u123 123),Z6802,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,(R u98 Z2602 98),Z3877⟩,⟨⟨(R u76 Z588 76),(R (R Z5650 u56 56) u120 120),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u100 (R u98 Z1740 98) 100),(R Z7193 u80 80),(R u100 (R u98 Z1740 98) 100),(R u100 (R u98 Z1740 98) 100)⟩,(R u57 Z2948 57),(R (R Z4577 u56 56) u120 120)⟩,⟨⟨(R u65 Z849 65),(R (R Z5803 u107 107) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1984 7),(R Z7592 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3352,(R Z5003 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5206 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1149 7),Z6382,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u62 Z2362 62),Z3710⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5393 u90 90) u109 109) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1495 u125 125),Z6920,(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R Z2663 u123 123),(R Z4220 u107 107)⟩,⟨⟨(R Z649 u109 109),(R (R Z5728 u109 109) u117 117),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R Z1788 u36 36),Z7263,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u57 Z3021 57),(R (R Z4636 u109 109) u117 117)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5835 u56 56) u109 109) u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2023 71),Z7700,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3422,(R Z5024 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5273 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1207 u56 56),Z6498,(R Z1207 u56 56),(R Z1207 u56 56)⟩,Z2454,Z3763⟩,⟨⟨(R u65 Z428 65),(R Z5533 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u127 Z1583 127),Z7017,(R u127 Z1583 127),(R u127 Z1583 127)⟩,Z2743,(R (R (R Z4302 u56 56) u90 90) u120 120)⟩,⟨⟨(R Z700 u80 80),(R Z5754 u107 107),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u100 (R u98 Z1857 98) 100),(R Z7360 u28 28),(R u100 (R u98 Z1857 98) 100),(R u100 (R u98 Z1857 98) 100)⟩,(R u62 Z3191 62),(R Z4716 u117 117)⟩,⟨⟨Z986,Z5958,Z986,Z986⟩,⟨(R u57 Z2095 57),(R Z7768 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3472,(R (R Z5064 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5146 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1095,Z6086,Z1095,Z1095⟩,Z2204,Z3591⟩,⟨⟨Z298,(R (R Z5336 u90 90) u117 117),Z298,Z298⟩,⟨(R Z1312 u28 28),Z6650,(R Z1312 u28 28),(R Z1312 u28 28)⟩,(R u121 Z2541 121),Z3859⟩,⟨⟨(R (R Z517 u12 12) u27 27),Z5606,(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨(R Z1657 u80 80),Z7156,(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u57 Z2935 57),(R Z4524 u109 109)⟩,⟨⟨Z761,(R Z5784 u117 117),Z761,Z761⟩,⟨Z1940,(R Z7512 u28 28),Z1940,Z1940⟩,(R u127 (R u126 Z3291 126) 127),Z4935⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1125,(R (R Z6310 u28 28) u80 80),Z1125,Z1125⟩,Z2310,Z3647⟩,⟨⟨(R u71 Z333 71),(R Z5375 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u91 Z1427 91),Z6814,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2619,(R Z4059 u90 90)⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z5713 u117 117),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u100 (R u98 Z1749 98) 100),Z7232,(R u100 (R u98 Z1749 98) 100),(R u100 (R u98 Z1749 98) 100)⟩,(R u121 Z2962 121),Z4582⟩,⟨⟨Z864,(R (R (R Z5808 u56 56) u107 107) u120 120),Z864,Z864⟩,⟨(R u7 Z1992 7),(R Z7596 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3359,(R (R Z5009 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5241,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1167 71),Z6398,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u62 Z2368 62),Z3725⟩,⟨⟨(R u71 Z367 71),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1499 u125 125),(R Z6942 u80 80),(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2668,Z4248⟩,⟨⟨Z654,Z5733,Z654,Z654⟩,⟨(R Z1817 u107 107),Z7281,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R (R Z3093 u28 28) u64 64),(R (R Z4662 u56 56) u120 120)⟩,⟨⟨(R u91 Z954 91),(R (R (R Z5847 u56 56) u117 117) u120 120),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R (R Z2055 u36 36) u56 56),Z7718,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,Z3430,(R Z5030 u109 109)⟩⟩,⟨⟨⟨Z247,(R Z5278 u107 107),Z247,Z247⟩,⟨(R (R Z1230 u84 84) u120 120),Z6518,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,Z2472,Z3780⟩,⟨⟨Z440,(R Z5542 u107 107),Z440,Z440⟩,⟨(R u127 Z1589 127),Z7027,(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R u62 Z2777 62),Z4382⟩,⟨⟨Z705,(R (R (R Z5758 u56 56) u107 107) u120 120),Z705,Z705⟩,⟨(R u100 Z1861 100),Z7388,(R u100 Z1861 100),(R u100 Z1861 100)⟩,(R u126 Z3202 126),(R Z4910 u84 84)⟩,⟨⟨Z1038,Z5986,Z1038,Z1038⟩,⟨(R u121 Z2117 121),Z7782,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3528,(R Z5071 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5153 u84 84) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1102 u30 30),Z6126,(R Z1102 u30 30),(R Z1102 u30 30)⟩,Z2245,Z3596⟩,⟨⟨(R u7 Z309 7),(R (R Z5348 u90 90) u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u91 Z1373 91),Z6670,(R u91 Z1373 91),(R u91 Z1373 91)⟩,Z2560,Z3863⟩,⟨⟨(R u91 (R u76 Z525 76) 91),Z5615,(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨(R u1 Z1674 1),(R Z7173 u80 80),(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u57 Z2940 57),Z4546⟩,⟨⟨Z782,(R (R (R Z5792 u107 107) u109 109) u117 117),Z782,Z782⟩,⟨(R u98 Z1957 98),Z7535,(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R u126 Z3303 126),(R (R Z4944 u90 90) u109 109)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1129,(R Z6342 u80 80),Z1129,Z1129⟩,Z2320,Z3677⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5382 u90 90) u107 107) u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1461,Z6837,Z1461,Z1461⟩,Z2635,Z4095⟩,⟨⟨Z599,(R Z5718 u107 107),Z599,Z599⟩,⟨(R u100 (R u98 Z1753 98) 100),Z7244,(R u100 (R u98 Z1753 98) 100),(R u100 (R u98 Z1753 98) 100)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4600 u107 107)⟩,⟨⟨Z878,(R Z5817 u109 109),Z878,Z878⟩,⟨(R u71 Z2007 71),(R Z7650 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3380,Z5014⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z5260 u109 109),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u71 Z1174 71),Z6422,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u126 Z2391 126),Z3735⟩,⟨⟨(R u1 Z389 1),(R Z5406 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 Z1541 126),(R Z6972 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R (R Z2691 u36 36) u56 56),(R Z4274 u90 90)⟩,⟨⟨(R Z676 u30 30),Z5738,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u100 (R u98 Z1848 98) 100),Z7290,(R u100 (R u98 Z1848 98) 100),(R u100 (R u98 Z1848 98) 100)⟩,(R Z3119 u123 123),(R (R Z4683 u56 56) u120 120)⟩,⟨⟨Z971,(R (R (R Z5857 u56 56) u117 117) u120 120),Z971,Z971⟩,⟨(R u100 Z2067 100),Z7726,(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z3451,(R (R Z5039 u56 56) u120 120)⟩⟩,⟨⟨⟨Z268,(R Z5283 u107 107),Z268,Z268⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z6550 u28 28),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,Z2485,Z3799⟩,⟨⟨(R Z462 u12 12),(R (R Z5555 u107 107) u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u127 Z1594 127),Z7048,(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R u62 Z2790 62),Z4399⟩,⟨⟨(R u7 Z714 7),(R (R Z5764 u109 109) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1871,(R Z7428 u80 80),Z1871,Z1871⟩,(R u126 Z3206 126),(R Z4914 u84 84)⟩,⟨⟨Z1051,Z6006,Z1051,Z1051⟩,⟨Z2149,Z7792,Z2149,Z2149⟩,Z3534,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5125 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1075 u117 117),Z6026,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u98 Z2171 98),Z7835,(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z3563⟩,⟨⟨Z288,(R Z5299 u117 117),Z288,Z288⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6574,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,(R Z2505 u80 80),Z3818⟩,⟨⟨(R u76 Z479 76),(R Z5573 u117 117),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1614,(R Z7085 u28 28),Z1614,Z1614⟩,(R (R Z2821 u117 117) u120 120),(R (R Z4412 u56 56) u120 120)⟩,⟨⟨(R u7 Z723 7),(R (R Z5771 u56 56) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1919 u109 109),(R Z7472 u80 80),(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u127 Z3245 127),Z4926⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5160 u84 84) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1113,Z6178,Z1113,Z1113⟩,(R u76 Z2281 76),Z3616⟩,⟨⟨(R u71 Z320 71),(R Z5366 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u91 Z1384 91),Z6793,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R Z2586 u34 34),Z3874⟩,⟨⟨(R u76 Z582 76),(R (R Z5640 u56 56) u120 120),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u65 Z1698 65),Z7186,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z2945 57),Z4562⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5799 u56 56) u107 107) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1974,(R Z7588 u28 28),Z1974,Z1974⟩,Z3328,(R Z4975 u117 117)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z5199 u90 90) u107 107),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u7 Z1143 7),Z6366,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u62 Z2356 62),Z3696⟩,⟨⟨(R u7 Z342 7),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1485,Z6911,Z1485,Z1485⟩,Z2658,(R (R (R Z4179 u56 56) u84 84) u120 120)⟩,⟨⟨Z631,(R Z5723 u107 107),Z631,Z631⟩,⟨(R u98 Z1763 98),Z7259,(R u98 Z1763 98),(R u98 Z1763 98)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4614 u107 107)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5825 u56 56) u109 109) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2019 71),Z7676,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3390,(R (R Z5021 u107 107) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5266,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1199,Z6446,Z1199,Z1199⟩,(R u127 Z2435 127),Z3756⟩,⟨⟨(R u65 Z421 65),Z5510,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1556,Z7003,Z1556,Z1556⟩,Z2735,(R (R Z4280 u90 90) u107 107)⟩,⟨⟨Z687,(R Z5748 u117 117),Z687,Z687⟩,⟨(R u100 Z1854 100),(R Z7333 u28 28),(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R u62 (R u57 Z3131 57) 62),(R (R (R Z4711 u56 56) u117 117) u120 120)⟩,⟨⟨Z980,(R (R (R Z5869 u56 56) u117 117) u120 120),Z980,Z980⟩,⟨Z2083,(R Z7757 u28 28),Z2083,Z2083⟩,Z3469,(R (R (R Z5051 u56 56) u117 117) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5141 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1082,(R Z6062 u28 28),Z1082,Z1082⟩,Z2194,Z3569⟩,⟨⟨Z294,(R Z5308 u117 117),Z294,Z294⟩,⟨(R u121 Z1280 121),Z6638,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u57 Z2512 57),Z3835⟩,⟨⟨Z493,(R Z5582 u117 117),Z493,Z493⟩,⟨(R Z1653 u80 80),(R Z7135 u28 28),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u127 Z2868 127),(R (R Z4459 u56 56) u120 120)⟩,⟨⟨(R u71 Z748 71),Z5777,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1923 u109 109) u117 117),Z7497,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,(R u127 (R (R Z3260 u123 123) u125 125) 127),Z4932⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1121,Z6238,Z1121,Z1121⟩,(R u100 (R u76 Z2286 76) 100),Z3642⟩,⟨⟨(R u71 Z328 71),(R Z5371 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R u91 Z1392 91) u123 123),Z6804,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,(R u98 Z2605 98),Z3878⟩,⟨⟨(R u76 Z592 76),(R Z5709 u109 109),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u100 (R u98 Z1741 98) 100),(R Z7197 u80 80),(R u100 (R u98 Z1741 98) 100),(R u100 (R u98 Z1741 98) 100)⟩,(R u121 Z2951 121),(R (R Z4578 u56 56) u120 120)⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5804 u56 56) u107 107) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1986 7),(R Z7593 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3353,(R Z5004 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5222,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1161 71),Z6386,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u62 Z2364 62),Z3712⟩,⟨⟨(R u71 Z363 71),(R (R (R (R Z5394 u56 56) u90 90) u109 109) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1496 u125 125),Z6926,(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R Z2664 u123 123),(R (R Z4243 u56 56) u120 120)⟩,⟨⟨(R Z651 u109 109),(R (R (R Z5729 u56 56) u109 109) u120 120),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R Z1790 u36 36),Z7273,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u57 Z3032 57),(R (R (R Z4639 u56 56) u109 109) u120 120)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5840 u56 56) u120 120),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2030,Z7713,Z2030,Z2030⟩,Z3424,(R (R Z5025 u107 107) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5274 u56 56) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1210,Z6506,Z1210,Z1210⟩,Z2459,Z3775⟩,⟨⟨(R u65 Z430 65),(R Z5534 u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1585 91),Z7020,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2744,(R (R (R Z4303 u56 56) u90 90) u120 120)⟩,⟨⟨(R Z701 u80 80),(R Z5755 u107 107),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u100 (R u98 Z1858 98) 100),Z7381,(R u100 (R u98 Z1858 98) 100),(R u100 (R u98 Z1858 98) 100)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z4722 u56 56) u120 120)⟩,⟨⟨Z989,(R Z5970 u80 80),Z989,Z989⟩,⟨(R u57 Z2097 57),Z7777,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3475,(R (R Z5065 u84 84) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5148 u84 84) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1097 u30 30),Z6094,(R Z1097 u30 30),(R Z1097 u30 30)⟩,Z2207,Z3593⟩,⟨⟨(R u7 Z305 7),(R (R (R Z5337 u56 56) u90 90) u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6654,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R u121 Z2542 121),Z3860⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R Z5608 u107 107),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R Z1658 u80 80),Z7159,(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u57 Z2936 57),(R (R Z4542 u56 56) u120 120)⟩,⟨⟨Z774,(R (R Z5786 u56 56) u120 120),Z774,Z774⟩,⟨(R Z1949 u34 34),Z7518,(R Z1949 u34 34),(R Z1949 u34 34)⟩,(R u127 (R u126 Z3293 126) 127),(R Z4941 u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5176 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1126,(R Z6322 u80 80),Z1126,Z1126⟩,Z2316,Z3651⟩,⟨⟨Z334,(R (R Z5378 u90 90) u117 117),Z334,Z334⟩,⟨(R u91 (R u76 Z1430 76) 91),Z6816,(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,Z2620,Z4067⟩,⟨⟨(R u76 Z596 76),(R (R Z5714 u56 56) u120 120),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u100 (R u98 Z1750 98) 100),Z7233,(R u100 (R u98 Z1750 98) 100),(R u100 (R u98 Z1750 98) 100)⟩,(R u121 Z2963 121),(R Z4594 u107 107)⟩,⟨⟨Z866,(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),Z866,Z866⟩,⟨(R u7 Z1995 7),Z7628,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3372,Z5010⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5243 u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1169 71),Z6406,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u126 Z2386 126),Z3727⟩,⟨⟨(R u71 Z370 71),(R Z5401 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u126 Z1530 126),Z6957,(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2670,(R Z4259 u90 90)⟩,⟨⟨Z657,(R Z5734 u117 117),Z657,Z657⟩,⟨(R u100 (R u98 Z1845 98) 100),Z7283,(R u100 (R u98 Z1845 98) 100),(R u100 (R u98 Z1845 98) 100)⟩,(R (R Z3094 u28 28) u64 64),(R (R Z4663 u56 56) u120 120)⟩,⟨⟨(R u91 Z958 91),(R Z5848 u117 117),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u100 Z2057 100),Z7721,(R u100 Z2057 100),(R u100 Z2057 100)⟩,Z3443,(R (R Z5032 u109 109) u117 117)⟩⟩,⟨⟨⟨Z262,(R Z5279 u107 107),Z262,Z262⟩,⟨(R (R Z1231 u84 84) u120 120),Z6526,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R Z2477 u64 64),Z3782⟩,⟨⟨Z446,(R Z5543 u109 109),Z446,Z446⟩,⟨(R u91 Z1590 91),Z7032,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u62 Z2780 62),Z4383⟩,⟨⟨(R u7 Z707 7),(R Z5759 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1862 100),Z7393,(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R u126 Z3203 126),(R Z4911 u84 84)⟩,⟨⟨Z1041,(R Z5990 u28 28),Z1041,Z1041⟩,⟨(R u121 Z2119 121),Z7783,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3530,(R (R Z5075 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1103,(R Z6130 u28 28),Z1103,Z1103⟩,Z2248,Z3609⟩,⟨⟨(R u7 Z316 7),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u91 Z1375 91),Z6682,(R u91 Z1375 91),(R u91 Z1375 91)⟩,(R Z2581 u34 34),Z3864⟩,⟨⟨(R u76 Z574 76),(R (R (R Z5622 u56 56) u107 107) u120 120),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z7179,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,(R u57 Z2941 57),Z4548⟩,⟨⟨(R Z783 u12 12),(R (R (R (R Z5793 u56 56) u107 107) u109 109) u120 120),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1960,(R Z7568 u28 28),Z1960,Z1960⟩,(R u126 Z3306 126),(R (R (R Z4949 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1132 7),Z6350,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2321,Z3689⟩,⟨⟨(R u7 Z338 7),(R (R Z5383 u90 90) u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1469 u30 30),(R Z6846 u28 28),(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2637,(R (R Z4111 u56 56) u120 120)⟩,⟨⟨Z609,(R Z5719 u107 107),Z609,Z609⟩,⟨(R u100 (R u98 Z1754 98) 100),Z7246,(R u100 (R u98 Z1754 98) 100),(R u100 (R u98 Z1754 98) 100)⟩,(R u62 (R u57 Z2970 57) 62),(R Z4602 u107 107)⟩,⟨⟨Z879,(R (R Z5819 u109 109) u117 117),Z879,Z879⟩,⟨(R u71 Z2012 71),Z7654,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3382,Z5015⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z5261,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R u71 Z1175 71),Z6426,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u126 Z2393 126),Z3737⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 Z1542 126),Z6976,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2694,(R Z4275 u90 90)⟩,⟨⟨(R Z677 u30 30),(R Z5739 u117 117),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u100 Z1849 100),Z7292,(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R Z3120 u123 123),(R (R Z4684 u56 56) u120 120)⟩,⟨⟨Z973,(R Z5858 u117 117),Z973,Z973⟩,⟨(R u100 Z2069 100),Z7728,(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z3452,Z5040⟩⟩,⟨⟨⟨Z269,(R (R Z5288 u109 109) u117 117),Z269,Z269⟩,⟨Z1235,(R Z6554 u28 28),Z1235,Z1235⟩,Z2488,Z3801⟩,⟨⟨(R u76 Z467 76),(R (R (R Z5556 u56 56) u107 107) u120 120),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u127 Z1595 127),Z7051,(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R u62 Z2792 62),(R Z4407 u117 117)⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5765 u56 56) u109 109) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1879,(R (R Z7449 u28 28) u80 80),Z1879,Z1879⟩,(R u126 Z3207 126),(R (R Z4917 u84 84) u117 117)⟩,⟨⟨Z1054,Z6010,Z1054,Z1054⟩,⟨(R Z2157 u34 34),Z7821,(R Z2157 u34 34),(R Z2157 u34 34)⟩,Z3545,(R (R Z5086 u84 84) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20901 ok20901)
