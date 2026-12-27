import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s27742 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 918820090991247388) (lf 90117) (lf 90117)) (node (lf 1450155) (lf 12885426234) (lf 1450155) (lf 1450155)) (node (lf 53332287332377) (lf 138001058709546) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178761) (lf 7969876235535350530084) (lf 3178761) (lf 3178761))) (node (node (lf 647199) (lf 3892740136) (lf 647199) (lf 647199)) (node (lf 483381) (lf 119860458373196) (lf 483381) (lf 483381)) (node (lf 1585320401054597152) (lf 999880487445102600) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3195205)) (node (node (lf 50031738724379) (lf 94565113954348) (lf 50031738724379) (lf 50031738724379)) (node (lf 1026932878448541828) (lf 1008923971389489238) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66527500738601) (lf 666609716033650700) (lf 66527500738601) (lf 66527500738601)) (lf 3375481)) (node (node (lf 12013887651) (lf 13690830900) (lf 12013887651) (lf 12013887651)) (node (lf 5839167571) (lf 1130507970007253012) (lf 5839167571) (lf 5839167571)) (node (lf 9224480056518695862450) (lf 720658410730946582) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 116553870163992))) (node (node (node (lf 1597603) (lf 1035913683047759900) (lf 1597603) (lf 1597603)) (node (lf 62125695639569) (lf 112157300195386) (lf 62125695639569) (lf 62125695639569)) (node (lf 1558297154224275530) (lf 1130534360165761072) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227925) (lf 101166210678822) (lf 3227925) (lf 3227925))) (node (node (lf 10403094675) (lf 126450682773544) (lf 10403094675) (lf 10403094675)) (node (lf 11732696719620923932702) (lf 119861129461846) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 15504007363) (lf 87967909806088) (lf 15504007363) (lf 15504007363)) (lf 3391829)) (node (node (lf 1946329101) (lf 94565114003500) (lf 1946329101) (lf 1946329101)) (node (lf 58829979623499) (lf 9371972933313251541088) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856929871) (lf 765688909446594572) (lf 62129856929871) (lf 62129856929871)) (lf 3539327)) (node (node (lf 125355399856260) (lf 1035944469373550644) (lf 125355399856260) (lf 125355399856260)) (node (lf 1744981) (lf 1130522263792844822) (lf 1744981) (lf 1744981)) (node (lf 16712130775) (lf 8191147084731138834454) (lf 16712130775) (lf 16712130775)) (lf 16107044888))) (node (node (node (lf 13221666949) (lf 7822338307344378200092) (lf 13221666949) (lf 13221666949)) (node (lf 1499191) (lf 1035951066443415610) (lf 1499191) (lf 1499191)) (node (lf 15101305037) (lf 1130534361507938372) (lf 15101305037) (lf 15101305037)) (node (lf 3195173) (lf 96764003221552) (lf 3195173) (lf 3195173))) (node (node (lf 117108525670533) (lf 1080976068271767592) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115624272048) (lf 15033253984) (lf 106115624272048) (lf 106115624272048)) (node (lf 1099004218327990436) (lf 792726996127137800) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3408225)) (node (node (lf 4228112411) (lf 8412670155297269645356) (lf 4228112411) (lf 4228112411)) (node (lf 42336231399437) (lf 137999446966280) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856913457) (lf 7231844334202947633172) (lf 62129856913457) (lf 62129856913457)) (lf 1144040757645852683)) (node (node (lf 57727649128487) (lf 1080990361923141684) (lf 57727649128487) (lf 57727649128487)) (node (lf 9003002017000365523092) (lf 137999044902938) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905573990584) (lf 972862188887408666) (lf 136905573990584) (lf 136905573990584)) (lf 1144034160575987736))) (node (node (node (lf 80999653353768227677749252) (lf 9371954881531346681884) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7010591510958326464662) (lf 117660629778496) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 105785658228184424395685918) (lf 138004682096744) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3309873) (lf 972885278631592004) (lf 3309873) (lf 3309873))) (node (node (lf 14362534034) (lf 131948912394280) (lf 14362534034) (lf 14362534034)) (node (lf 15235375299) (lf 136355548954736) (lf 15235375299) (lf 15235375299)) (node (lf 131407143297191) (lf 6979977224) (lf 131407143297191) (lf 131407143297191)) (lf 3457387)) (node (node (lf 123708011454621) (lf 105557411708980) (lf 123708011454621) (lf 123708011454621)) (node (lf 5436465227) (lf 1130484879725854732) (lf 5436465227) (lf 5436465227)) (node (lf 811059) (lf 7969786154746709934100) (lf 811059) (lf 811059)) (lf 139646432772120)) (node (node (lf 3288703019) (lf 112162400469046) (lf 3288703019) (lf 3288703019)) (node (lf 118211661586583) (lf 138001058660388) (lf 118211661586583) (lf 118211661586583)) (node (lf 1148555360443547838) (lf 828753601907441700) (lf 1148555360443547838) (lf 1148555360443547838)) (lf 85769020833820)))) (node (node (node (node (lf 155659) (lf 1035913683047710748) (lf 155659) (lf 155659)) (node (lf 1400999) (lf 14227767354) (lf 1400999) (lf 1400999)) (node (lf 136903762043093) (lf 138000118448170) (lf 136903762043093) (lf 136903762043093)) (node (lf 3293449) (lf 999889283538616356) (lf 3293449) (lf 3293449))) (node (node (lf 5435957261) (lf 7113965608) (lf 5435957261) (lf 5435957261)) (node (lf 532525) (lf 131955086458956) (lf 532525) (lf 532525)) (node (lf 123709958095064) (lf 747680004065902600) (lf 123709958095064) (lf 123709958095064)) (lf 3227975)) (node (node (lf 85232590957989897477251082) (lf 100067101294636) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 56630687883331) (lf 8412724223781565628506) (lf 56630687883331) (lf 56630687883331)) (node (lf 1630363545429098538) (lf 8781316788803793485836) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3473785)) (node (node (lf 29139809902627) (lf 15033172020) (lf 29139809902627) (lf 29139809902627)) (node (lf 6107619411) (lf 1130525562193559572) (lf 6107619411) (lf 6107619411)) (node (lf 2023543) (lf 7969732112650693017622) (lf 2023543) (lf 2023543)) (lf 139646432919576))) (node (node (node (lf 1409359877) (lf 8412580074508629049372) (lf 1409359877) (lf 1409359877)) (node (lf 11216124835161333628944) (lf 1035944469373550650) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 122610245066955) (lf 138004682702958) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277079) (lf 909818391173873702) (lf 3277079) (lf 3277079))) (node (node (lf 12013723795) (lf 139646432919592) (lf 12013723795) (lf 12013723795)) (node (lf 140200686117047) (lf 14362165334) (lf 140200686117047) (lf 140200686117047)) (node (lf 57731139264581) (lf 101166075904008) (lf 57731139264581) (lf 57731139264581)) (lf 3539285)) (node (node (lf 88521223348365) (lf 112161729380396) (lf 88521223348365) (lf 88521223348365)) (node (lf 99740291233317385855918090) (lf 9150666049822886068324) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61030076833871) (lf 972854492306014220) (lf 61030076833871) (lf 61030076833871)) (lf 94560953106439)) (node (node (lf 56628540153895) (lf 981902372551442484) (lf 56628540153895) (lf 56628540153895)) (node (lf 1531270608053633044) (lf 1130493676758532122) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17114783927) (lf 7969849206241004863510) (lf 17114783927) (lf 17114783927)) (lf 1117004865827602456))) (node (node (node (lf 319495) (lf 8043735265026314502172) (lf 319495) (lf 319495)) (node (lf 11437512784544503578662) (lf 125351439925306) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14832738461) (lf 1130534361642156102) (lf 14832738461) (lf 14832738461)) (node (lf 3260711) (lf 108864000032838) (lf 3260711) (lf 3260711))) (node (node (lf 116558232961156) (lf 1080983764853276712) (lf 116558232961156) (lf 116558232961156)) (node (lf 1597507) (lf 126459138850916) (lf 1597507) (lf 1597507)) (node (lf 65428391796839) (lf 891809487940616200) (lf 65428391796839) (lf 65428391796839)) (lf 3375461)) (node (node (lf 6375858207) (lf 1080958476085968940) (lf 6375858207) (lf 6375858207)) (node (lf 1495239061920055308) (lf 138000520839176) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1657386792662138928) (lf 6493992585651732906004) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 819740897712504856)) (node (node (lf 57727112224777) (lf 1144046255204073524) (lf 57727112224777) (lf 57727112224777)) (node (lf 52232775720983) (lf 1130496975696117792) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056413) (lf 6494001599448057430048) (lf 2056413) (lf 2056413)) (lf 1144037459110920216))) (node (node (node (lf 112710479093893) (lf 94561490010152) (lf 112710479093893) (lf 112710479093893)) (node (lf 9076653869361651826838) (lf 126456722931776) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140202833862871) (lf 792710503452475400) (lf 140202833862871) (lf 140202833862871)) (node (lf 3506485) (lf 108858631127110) (lf 3506485) (lf 3506485))) (node (node (lf 13745439023113) (lf 1144046255204073512) (lf 13745439023113) (lf 13745439023113)) (node (lf 46734412128261) (lf 8486484170782192386124) (lf 46734412128261) (lf 46734412128261)) (node (lf 1071983720075411622) (lf 5534689831825006821388) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3342703)) (node (node (lf 15033958561) (lf 117653516009524) (lf 15033958561) (lf 15033958561)) (node (lf 5302214727) (lf 1130496974353940492) (lf 5302214727) (lf 5302214727)) (node (lf 2056437) (lf 7453367392674450538516) (lf 2056437) (lf 2056437)) (lf 1026915279751708696)) (node (node (lf 97318390292645) (lf 123157516910646) (lf 97318390292645) (lf 97318390292645)) (node (lf 9076798002144061571222) (lf 1130496976098770982) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3195139) (lf 8781397866791225835556) (lf 3195139) (lf 3195139)) (lf 7527046286976412385308)))) (node (node (node (node (lf 548883) (lf 1144000075715215388) (lf 548883) (lf 548883)) (node (lf 1958055) (lf 15301640250) (lf 1958055) (lf 1958055)) (node (lf 123159866687700) (lf 138001058758704) (lf 123159866687700) (lf 123159866687700)) (node (lf 3260685) (lf 999889284209819684) (lf 3260685) (lf 3260685))) (node (node (lf 3288604689) (lf 12214255656) (lf 3288604689) (lf 3288604689)) (node (lf 368669) (lf 119860995244116) (lf 368669) (lf 368669)) (node (lf 123709823844512) (lf 891795194289242120) (lf 123709823844512) (lf 123709823844512)) (lf 3244363)) (node (node (lf 119857237680274) (lf 864785690750566444) (lf 119857237680274) (lf 119857237680274)) (node (lf 98531217821735768159698950) (lf 9371954915616207143002) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175177901) (lf 6493929530858903093260) (lf 16175177901) (lf 16175177901)) (lf 3219847)) (node (node (lf 55528894308389) (lf 16107044916) (lf 55528894308389) (lf 55528894308389)) (node (lf 14295916739) (lf 1130493676490096662) (lf 14295916739) (lf 14295916739)) (node (lf 8121147447) (lf 7305658333195195957270) (lf 8121147447) (lf 8121147447)) (lf 1144019866924613656))) (node (node (node (lf 2483134469) (lf 116558702215196) (lf 2483134469) (lf 2483134469)) (node (lf 132504104607917) (lf 1080981565829988410) (lf 132504104607917) (lf 132504104607917)) (node (lf 9224371956933029675162) (lf 1130522266477199422) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195163) (lf 972868785957175334) (lf 3195163) (lf 3195163))) (node (node (lf 7748434236364146507923) (lf 14227767336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362592305) (lf 123159932829786) (lf 4362592305) (lf 4362592305)) (node (lf 1603338648727339044) (lf 1071946878649925640) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3359067)) (node (node (lf 990879889489084556) (lf 126455380754476) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 119860459299010) (lf 9372063008604333998182) (lf 119860459299010) (lf 119860459299010)) (node (lf 13503584177088541573198) (lf 6124994653782087483412) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 112155286634503)) (node (node (lf 10847144912192639614982) (lf 119853881704500) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 117112149942421) (lf 138001058578458) (lf 117112149942421) (lf 117112149942421)) (node (lf 2039929) (lf 882787997316579350) (lf 2039929) (lf 2039929)) (lf 1080980466318344216))) (node (node (node (lf 9739988966106397196292) (lf 8855392004271011168284) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 101717107957927) (lf 1080990361923141690) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825498701911) (lf 1130534361910591562) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195179) (lf 999917876880851032) (lf 3195179) (lf 3195179))) (node (node (lf 47832447000599) (lf 1035953265466703912) (lf 47832447000599) (lf 47832447000599)) (node (lf 13356277955) (lf 139653278580836) (lf 13356277955) (lf 13356277955)) (node (lf 61029808136231) (lf 118759604551688) (lf 61029808136231) (lf 61029808136231)) (lf 3506533)) (node (node (lf 35736342732825) (lf 918834384642424884) (lf 35736342732825) (lf 35736342732825)) (node (lf 121509793800333) (lf 138001997414408) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507124990128) (lf 738671709728833556) (lf 132507124990128) (lf 132507124990128)) (lf 85769020735512)) (node (node (lf 58827831861283) (lf 981884780365168694) (lf 58827831861283) (lf 58827831861283)) (node (lf 103367511432038939215151126) (lf 1130514567882424352) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69826438225983) (lf 972878685319921696) (lf 69826438225983) (lf 69826438225983)) (lf 1144050653250650136))) (node (node (node (lf 112160656171140) (lf 963864884028997672) (lf 112160656171140) (lf 112160656171140)) (node (lf 16644513974) (lf 139650862661696) (lf 16644513974) (lf 16644513974)) (node (lf 139653010940122) (lf 675621309442588680) (lf 139653010940122) (lf 139653010940122)) (node (lf 3424567) (lf 972888577166475338) (lf 3424567) (lf 3424567))) (node (node (lf 48929945346057) (lf 11543150636) (lf 48929945346057) (lf 48929945346057)) (node (lf 125907840311491) (lf 9150548947436481200212) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454243941) (lf 6124985642184786214924) (lf 62129454243941) (lf 62129454243941)) (lf 3457393)) (node (node (lf 2885984291) (lf 126450682773556) (lf 2885984291) (lf 2885984291)) (node (lf 7449731143) (lf 1130534357749841932) (lf 7449731143) (lf 7449731143)) (node (lf 2023635) (lf 81370840432660) (lf 2023635) (lf 2023635)) (lf 126450682724376)) (node (node (lf 130304007577765) (lf 136351656640566) (lf 130304007577765) (lf 130304007577765)) (node (lf 1777753) (lf 1130512369261789222) (lf 1777753) (lf 1777753)) (node (lf 3285391) (lf 7305703376888051138596) (lf 3285391) (lf 3285391)) (lf 8486276978811053899804)))) (node (node (node (node (lf 1335429) (lf 10469457948) (lf 1335429) (lf 1335429)) (node (lf 26941055115281) (lf 16643981370) (lf 26941055115281) (lf 26941055115281)) (node (lf 136354476007636) (lf 138000521101360) (lf 136354476007636) (lf 136354476007636)) (node (lf 3244303) (lf 7305703377987562766374) (lf 3244303) (lf 3244303))) (node (node (lf 1543675923) (lf 116553870164008) (lf 1543675923) (lf 1543675923)) (node (lf 69823350956087) (lf 14227947604) (lf 69823350956087) (lf 69823350956087)) (node (lf 7181492323) (lf 747685501624123400) (lf 7181492323) (lf 7181492323)) (lf 3211601)) (node (node (lf 1286173) (lf 981879282807029804) (lf 1286173) (lf 1286173)) (node (lf 126458200121538) (lf 9371981937213971415130) (lf 126458200121538) (lf 126458200121538)) (node (lf 1080994217999302828) (lf 7969732107153134878732) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3408255)) (node (node (lf 125905692565637) (lf 1080976068271767604) (lf 125905692565637) (lf 125905692565637)) (node (lf 14430134419) (lf 1130507970141470742) (lf 14430134419) (lf 14430134419)) (node (lf 7986798647) (lf 6494019608349008805910) (lf 7986798647) (lf 7986798647)) (lf 14630469656))) (node (node (node (lf 10000375941) (lf 126454307012636) (lf 10000375941) (lf 10000375941)) (node (lf 12282388627) (lf 119853881704506) (lf 12282388627) (lf 12282388627)) (node (lf 14832853205) (lf 1130512371275055172) (lf 14832853205) (lf 14832853205)) (node (lf 3326235) (lf 93465468338218) (lf 3326235) (lf 3326235))) (node (node (lf 46732801155093) (lf 868392) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115691389089) (lf 131956025983066) (lf 106115691389089) (lf 106115691389089)) (node (lf 125909316706469) (lf 891803990382395400) (lf 125909316706469) (lf 125909316706469)) (lf 3490139)) (node (node (lf 2214846487) (lf 139649520484396) (lf 2214846487) (lf 2214846487)) (node (lf 14631395522) (lf 137998104625160) (lf 14631395522) (lf 14631395522)) (node (lf 17114734831) (lf 7969669061156398088212) (lf 17114734831) (lf 17114734831)) (lf 126450682724363)) (node (node (lf 26940786663461) (lf 123152416636980) (lf 26940786663461) (lf 26940786663461)) (node (lf 121510330671253) (lf 1130514567479771162) (lf 121510330671253) (lf 121510330671253)) (node (lf 206716307046488) (lf 972859989864153110) (lf 206716307046488) (lf 206716307046488)) (lf 117654858416152))) (node (node (node (lf 221195) (lf 981870487788011548) (lf 221195) (lf 221195)) (node (lf 135802505339063) (lf 139646433312826) (lf 135802505339063) (lf 135802505339063)) (node (lf 69825364451407) (lf 1130525566756962392) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326251) (lf 882809987549134910) (lf 3326251) (lf 3326251))) (node (node (lf 84023517546408279848181766) (lf 126450951569448) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 13624729795) (lf 139653412798566) (lf 13624729795) (lf 13624729795)) (node (lf 131407143526567) (lf 104460584468488) (lf 131407143526567) (lf 131407143526567)) (lf 3457383)) (node (node (lf 53330676293657) (lf 1026920777309929524) (lf 53330676293657) (lf 53330676293657)) (node (lf 1062962225558880396) (lf 138003608223752) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 974947) (lf 747678908983590932) (lf 974947) (lf 974947)) (lf 3892641816)) (node (node (lf 10994736881380117200906) (lf 1080963973643714614) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 122610110881943) (lf 1130534359092019232) (lf 122610110881943) (lf 122610110881943)) (node (lf 1720444884026638398) (lf 8191327234213792120864) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 918820090991149084))) (node (node (node (lf 253969) (lf 1080958476085461032) (lf 253969) (lf 253969)) (node (lf 4228341787) (lf 8855446067257749012544) (lf 4228341787) (lf 4228341787)) (node (lf 53332690018385) (lf 792714901499052040) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309887) (lf 130849266532432) (lf 3309887) (lf 3309887))) (node (node (lf 48930482233353) (lf 981879282806980652) (lf 48930482233353) (lf 48930482233353)) (node (lf 125907840311429) (lf 9150593983432754987092) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129454243881) (lf 7010429357724455305228) (lf 62129454243881) (lf 62129454243881)) (lf 3424627)) (node (node (lf 12013838499) (lf 12885426228) (lf 12013838499) (lf 12013838499)) (node (lf 12396716465226540220432) (lf 1130493676355878932) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2056371) (lf 6125039690877872898070) (lf 2056371) (lf 2056371)) (lf 139646432870424)) (node (node (lf 1062946280693907620) (lf 9371927874227233570870) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 66526963769431) (lf 1130525563401519142) (lf 66526963769431) (lf 66526963769431)) (node (lf 3482023) (lf 882806693040783396) (lf 3482023) (lf 3482023)) (lf 819740897712701468))))) (node (node (node (node (node (lf 155653) (lf 954848888547082268) (lf 155653) (lf 155653)) (node (lf 1450151) (lf 954868679756480570) (lf 1450151) (lf 1450151)) (node (lf 66526426865689) (lf 1130507971483648042) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211529) (lf 8191237164420267802660) (lf 3211529) (lf 3211529))) (node (node (lf 9961593097067841011718) (lf 426024) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 483373) (lf 123158993305676) (lf 483373) (lf 483373)) (node (lf 123710025212065) (lf 81370839941128) (lf 123710025212065) (lf 123710025212065)) (lf 3227973)) (node (node (lf 50031738740763) (lf 1080958476085526572) (lf 50031738740763) (lf 50031738740763)) (node (lf 1026937276495052932) (lf 9371954913417183887446) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66528037642281) (lf 7969660049559096819724) (lf 66528037642281) (lf 66528037642281)) (lf 3408249)) (node (node (lf 15235113123) (lf 14227767348) (lf 15235113123) (lf 15235113123)) (node (lf 6107603027) (lf 1130512368053829652) (lf 6107603027) (lf 6107603027)) (node (lf 2040053) (lf 6125057705276382412822) (lf 2040053) (lf 2040053)) (lf 119852807700504))) (node (node (node (lf 106663500726404) (lf 85769020981276) (lf 106663500726404) (lf 106663500726404)) (node (lf 11215908654132547092496) (lf 1144026463994478650) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1558297154224275482) (lf 138001461477438) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162391) (lf 1071957877524906022) (lf 3162391) (lf 3162391))) (node (node (lf 12013707411) (lf 7114014760) (lf 12013707411) (lf 12013707411)) (node (lf 11732696719620923899934) (lf 123159664394326) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 15504007331) (lf 747687700647411720) (lf 15504007331) (lf 15504007331)) (lf 3424597)) (node (node (lf 88521223397525) (lf 1080958476085575724) (lf 88521223397525) (lf 88521223397525)) (node (lf 58829979639883) (lf 1080987063388291168) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826572574823) (lf 7969786150348663422988) (lf 69826572574823) (lf 69826572574823)) (lf 2684551179)) (node (node (lf 1026915284114751620) (lf 116555346772020) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 46734814781461) (lf 1130525562327777302) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130743) (lf 972878684648833046) (lf 16712130743) (lf 16712130743)) (lf 16643981336))) (node (node (node (lf 13221798021) (lf 8486421093999130017820) (lf 13221798021) (lf 13221798021)) (node (lf 34638307680295) (lf 123152416636986) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101304989) (lf 1130514570432561222) (lf 15101304989) (lf 15101304989)) (node (lf 3162407) (lf 8191327243009885143088) (lf 3162407) (lf 3162407))) (node (node (lf 85771907383428) (lf 1117004865827602472) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115624272032) (lf 131956428636256) (lf 106115624272032) (lf 106115624272032)) (node (lf 9003074083391570215076) (lf 972870983906312200) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3440993)) (node (node (lf 6375596059) (lf 8265105209906579554348) (lf 6375596059) (lf 6375596059)) (node (lf 44535388872717) (lf 137999715434504) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856716849) (lf 7969714097152671875092) (lf 62129856716849) (lf 62129856716849)) (lf 85764591550488)) (node (node (lf 57727112241161) (lf 1117019159478976564) (lf 57727112241161) (lf 57727112241161)) (node (lf 9003002018649834291348) (lf 1130534358689366042) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2089211) (lf 6125057710773940551712) (lf 2089211) (lf 2089211)) (lf 1026943867054456856))) (node (node (node (lf 81000833945388945089052676) (lf 9371981903129110954012) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 9076653869361651925158) (lf 119859653066816) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 105785658223678075989245982) (lf 666609712007053320) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3326257) (lf 1071964470836527172) (lf 3326257) (lf 3326257))) (node (node (lf 117659959222418) (lf 136347495776296) (lf 117659959222418) (lf 117659959222418)) (node (lf 8338874188302428700867) (lf 139654083887216) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805189808295) (lf 999917870841004040) (lf 135805189808295) (lf 135805189808295)) (lf 3260783)) (node (node (lf 12886220956) (lf 475188) (lf 12886220956) (lf 12886220956)) (node (lf 5436465223) (lf 1130485979237498892) (lf 5436465223) (lf 5436465223)) (node (lf 679987) (lf 792714905257377812) (lf 679987) (lf 679987)) (lf 94561490010136)) (node (node (lf 26941055131661) (lf 116560447045686) (lf 26941055131661) (lf 26941055131661)) (node (lf 122609976533143) (lf 1130507971080994852) (lf 122609976533143) (lf 122609976533143)) (node (lf 1148555359906676926) (lf 7305658340891777351716) (lf 1148555359906676926) (lf 1148555359906676926)) (lf 1116978477548240924)))) (node (node (node (node (lf 286731) (lf 85769020932124) (lf 286731) (lf 286731)) (node (lf 1564843) (lf 14362001466) (lf 1564843) (lf 1564843)) (node (lf 136904298930391) (lf 1130522265135022122) (lf 136904298930391) (lf 136904298930391)) (node (lf 3178765) (lf 90166933454884) (lf 3178765) (lf 3178765))) (node (node (lf 2214731785) (lf 131948911951912) (lf 2214731785) (lf 2214731785)) (node (lf 532509) (lf 136353133035596) (lf 532509) (lf 532509)) (node (lf 1013431976714764448) (lf 792716001010696200) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3293511)) (node (node (lf 85232590957989897410068490) (lf 7822239236948668891180) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12027664488512300269574) (lf 8486511200076538052698) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1630361895557480490) (lf 6051207673089068548108) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3506553)) (node (node (lf 55528088969251) (lf 15301640244) (lf 55528088969251) (lf 55528088969251)) (node (lf 5839151123) (lf 1130534358286712852) (lf 5839151123) (lf 5839151123)) (node (lf 8523817079) (lf 738672809240461334) (lf 8523817079) (lf 8523817079)) (lf 963875879145439256))) (node (node (node (lf 2483101701) (lf 8855301932278463594524) (lf 2483101701) (lf 2483101701)) (node (lf 12953460909) (lf 116555346772026) (lf 12953460909) (lf 12953460909)) (node (lf 122610245066907) (lf 1130512370872401982) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293463) (lf 8781559997477323096102) (lf 3293463) (lf 3293463))) (node (node (lf 14161207443) (lf 12885426216) (lf 14161207443) (lf 14161207443)) (node (lf 17114341567) (lf 131955757547606) (lf 17114341567) (lf 17114341567)) (node (lf 55531981545509) (lf 891802890870751240) (lf 55531981545509) (lf 55531981545509)) (lf 3359063)) (node (node (lf 121506840682637) (lf 116559775957036) (lf 121506840682637) (lf 121506840682637)) (node (lf 99740291233317385788735498) (lf 1117019159479009382) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826438324303) (lf 1071933684510949388) (lf 69826438324303) (lf 69826438324303)) (lf 94560953106443)) (node (node (lf 10846928731713944436742) (lf 117654858416180) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1531272257522401300) (lf 1130494776270176282) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16577781975) (lf 7453367393773962166294) (lf 16577781975) (lf 16577781975)) (lf 1026937269984591896))) (node (node (node (lf 581639) (lf 8412670146501176623132) (lf 581639) (lf 581639)) (node (lf 11437512784544503578646) (lf 1080989262411497530) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1826911) (lf 138002265931850) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 1071965575314260038) (lf 3309863) (lf 3309863))) (node (node (lf 116558702747780) (lf 1117012562409111592) (lf 116558702747780) (lf 116558702747780)) (node (lf 4765294659) (lf 15301689444) (lf 4765294659) (lf 4765294659)) (node (lf 61029942616135) (lf 972874282441244680) (lf 61029942616135) (lf 61029942616135)) (lf 3391845)) (node (node (lf 1318945) (lf 1144008871808679980) (lf 1318945) (lf 1318945)) (node (lf 130305886871749) (lf 16845832200) (lf 130305886871749) (lf 130305886871749)) (node (lf 1657386792259289136) (lf 7305649324896429572116) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 10469212184)) (node (node (lf 57727649128457) (lf 12214288438) (lf 57727649128457) (lf 57727649128457)) (node (lf 48934106488855) (lf 1130500274231050272) (lf 48934106488855) (lf 48934106488855)) (node (lf 1941725) (lf 7969741125347505913888) (lf 1941725) (lf 1941725)) (lf 126450951569432))) (node (node (node (lf 112711552835717) (lf 819749693805658152) (lf 112711552835717) (lf 112711552835717)) (node (lf 9076653868811560468630) (lf 12885770304) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 140202699612375) (lf 882782497342062600) (lf 140202699612375) (lf 140202699612375)) (node (lf 3522869) (lf 972886378143219782) (lf 3522869) (lf 3522869))) (node (node (lf 48929945346069) (lf 1144050653250650152) (lf 48929945346069) (lf 48929945346069)) (node (lf 11953868503918561476612) (lf 981896876067078220) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1108012517094375590) (lf 5682263784414951669772) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3375473)) (node (node (lf 123158188531868) (lf 119852807700532) (lf 123158188531868) (lf 123158188531868)) (node (lf 6375989323) (lf 1130500272888872972) (lf 6375989323) (lf 6375989323)) (node (lf 2007251) (lf 882786896194338836) (lf 2007251) (lf 2007251)) (lf 100059182432280)) (node (node (lf 95119232770189) (lf 125356540198966) (lf 95119232770189) (lf 95119232770189)) (node (lf 9076770979996205891734) (lf 1130500274633703462) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3219847) (lf 7969759141945038684196) (lf 3219847) (lf 3219847)) (lf 7822194192156302082076)))) (node (node (node (node (lf 548899) (lf 100066027552796) (lf 548899) (lf 548899)) (node (lf 1958079) (lf 15435874362) (lf 1958079) (lf 1958079)) (node (lf 1117015867454570708) (lf 1130507971886301232) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3293453) (lf 1071946878650482724) (lf 3293453) (lf 3293453))) (node (node (lf 5436088337) (lf 1026920777309929512) (lf 5436088337) (lf 5436088337)) (node (lf 1564735) (lf 123159530176596) (lf 1564735) (lf 1564735)) (node (lf 1859683) (lf 972859988789870600) (lf 1859683) (lf 1859683)) (lf 3342667)) (node (node (lf 14631010459) (lf 11543199788) (lf 14631010459) (lf 14631010459)) (node (lf 127008023044291) (lf 9371972930014716657754) (lf 127008023044291) (lf 127008023044291)) (node (lf 15906676941) (lf 7231799293808627335180) (lf 15906676941) (lf 15906676941)) (lf 3416479)) (node (node (lf 55528894341157) (lf 16643981364) (lf 55528894341157) (lf 55528894341157)) (node (lf 14295916691) (lf 1130494776001740822) (lf 14295916691) (lf 14295916691)) (node (lf 8523800679) (lf 747680006884605974) (lf 8523800679) (lf 8523800679)) (lf 13690830872))) (node (node (node (lf 4630618117) (lf 117658213859356) (lf 4630618117) (lf 4630618117)) (node (lf 3691421747) (lf 1144031961552699450) (lf 3691421747) (lf 3691421747)) (node (lf 9224371956933029609626) (lf 1130525565012131902) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244315) (lf 1071947978162110502) (lf 3244315) (lf 3244315))) (node (node (lf 1220629) (lf 14630469672) (lf 1220629) (lf 1220629)) (node (lf 4362592289) (lf 125358956118106) (lf 4362592289) (lf 4362592289)) (node (lf 1603336999258325028) (lf 792724797103849480) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3391835)) (node (node (lf 990878240020267148) (lf 11543593004) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13691871426) (lf 1117024657037197418) (lf 13691871426) (lf 13691871426)) (node (lf 13503584177088541540430) (lf 6493929535256949604372) (lf 13503584177088541540430) (lf 13503584177088541540430)) (lf 112155286634507)) (node (node (lf 127005875298467) (lf 1080983764853276724) (lf 127005875298467) (lf 127005875298467)) (node (lf 121510599237829) (lf 1130507970409906202) (lf 121510599237829) (lf 121510599237829)) (node (lf 1693419988264484952) (lf 909809593470238742) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 1117009263874179096))) (node (node (node (lf 9740061023700435124228) (lf 8043744272225569259548) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 101717107957911) (lf 1117019159478976570) (lf 101717107957911) (lf 101717107957911)) (node (lf 69825498701903) (lf 138003205521488) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244331) (lf 118759604682840) (lf 3244331) (lf 3244331))) (node (node (lf 84022336846697872777953286) (lf 1080989262411497512) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 13624713411) (lf 15435907174) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798918) (lf 12348882952) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3359079)) (node (node (lf 53328528777241) (lf 954863182198259764) (lf 53328528777241) (lf 53328528777241)) (node (lf 130305886822541) (lf 138002265882632) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507124990128) (lf 6494001592850987663380) (lf 132507124990128) (lf 132507124990128)) (lf 1080949679992307736)) (node (node (lf 10994520700901422022666) (lf 1008906378532044854) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 122610110882003) (lf 137999447359520) (lf 122610110882003) (lf 122610110882003)) (node (lf 1720444884563640414) (lf 101165808025632) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 774704900767809564))) (node (node (node (lf 112161729912964) (lf 981879282806915112) (lf 112161729912964) (lf 112161729912964)) (node (lf 136352328261814) (lf 9371900858127027437632) (lf 136352328261814) (lf 136352328261814)) (node (lf 139653010940118) (lf 720657306387382280) (lf 139653010940118) (lf 139653010940118)) (node (lf 3522871) (lf 1071967769371410506) (lf 3522871) (lf 3522871))) (node (node (lf 18143619751945) (lf 918828887084269612) (lf 18143619751945) (lf 18143619751945)) (node (lf 125908377182403) (lf 8855419056655101018196) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500755045) (lf 6272559594774731063308) (lf 66527500755045) (lf 66527500755045)) (lf 3482023)) (node (node (lf 2886000675) (lf 7114014772) (lf 2886000675) (lf 2886000675)) (node (lf 7449862223) (lf 1130485979774369812) (lf 7449862223) (lf 7449862223)) (node (lf 2023603) (lf 8191327227616722354196) (lf 2023603) (lf 2023603)) (lf 7113965592)) (node (node (lf 130304007577741) (lf 139650191573046) (lf 130304007577741) (lf 130304007577741)) (node (lf 53332287348821) (lf 1130514568285077542) (lf 53332287348821) (lf 53332287348821)) (node (lf 3318163) (lf 7969786163542802956324) (lf 3318163) (lf 3318163)) (lf 774704904928591900)))) (node (node (node (node (lf 1597573) (lf 954848888547131420) (lf 1597573) (lf 1597573)) (node (lf 62125695672361) (lf 17046683706) (lf 62125695672361) (lf 62125695672361)) (node (lf 1794139) (lf 1130522265537675312) (lf 1794139) (lf 1794139)) (node (lf 3260687) (lf 7969786164642314584102) (lf 3260687) (lf 3260687))) (node (node (lf 1812111379) (lf 119852807700520) (lf 1812111379) (lf 1812111379)) (node (lf 69823216705591) (lf 131955623329876) (lf 69823216705591) (lf 69823216705591)) (node (lf 15504023779) (lf 792721498568917000) (lf 15504023779) (lf 15504023779)) (lf 3244369)) (node (node (lf 18143888236565) (lf 1008900880973905964) (lf 18143888236565) (lf 18143888236565)) (node (lf 15436792007) (lf 1080983764853407834) (lf 15436792007) (lf 15436792007)) (node (lf 1957999) (lf 8191093036038052151308) (lf 1957999) (lf 1957999)) (lf 3441023)) (node (node (lf 94569074278532) (lf 1144026463994478644) (lf 94569074278532) (lf 94569074278532)) (node (lf 14698569923) (lf 1130512368188047382) (lf 14698569923) (lf 14698569923)) (node (lf 7986667575) (lf 7969759134248457289750) (lf 7986667575) (lf 7986667575)) (lf 15033171992))) (node (node (node (lf 11074117765) (lf 131951865233436) (lf 11074117765) (lf 11074117765)) (node (lf 100067571941522) (lf 1080983764853276730) (lf 100067571941522) (lf 100067571941522)) (node (lf 14832853197) (lf 138001863278660) (lf 14832853197) (lf 14832853197)) (node (lf 3178785) (lf 101166881767472) (lf 3178785) (lf 3178785))) (node (node (lf 46732801187861) (lf 16107044904) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115691323553) (lf 136354072559706) (lf 106115691323553) (lf 106115691323553)) (node (lf 130307497435301) (lf 972868784883023880) (lf 130307497435301) (lf 130307497435301)) (lf 3277151)) (node (node (lf 4228128799) (lf 9371864818334892130348) (lf 4228128799) (lf 4228128799)) (node (lf 1679437) (lf 137998641561608) (lf 1679437) (lf 1679437)) (node (lf 17114718439) (lf 675621314945531924) (lf 17114718439) (lf 17114718439)) (lf 126450682773515)) (node (node (lf 22542605918217) (lf 1080987063388209204) (lf 22542605918217) (lf 22542605918217)) (node (lf 9003002018649834406084) (lf 137999044706330) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905708437720) (lf 7969732114849716273178) (lf 136905708437720) (lf 136905708437720)) (lf 1144031961552699416))) (node (node (node (lf 352267) (lf 9371927859933582409756) (lf 352267) (lf 352267)) (node (lf 101717107859607) (lf 1144046255204073530) (lf 101717107859607) (lf 101717107859607)) (node (lf 69825364451359) (lf 1130534362850115672) (lf 69825364451359) (lf 69825364451359)) (node (lf 3178801) (lf 104460584615998) (lf 3178801) (lf 3178801))) (node (node (lf 84023517546408279781031942) (lf 1080990361923141672) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 14161600707) (lf 16107044970) (lf 14161600707) (lf 14161600707)) (node (lf 127008828350631) (lf 909834881834975240) (lf 127008828350631) (lf 127008828350631)) (lf 3359083)) (node (node (lf 87045020344130017658339344) (lf 1035927976698888244) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1062970472097464460) (lf 16845176840) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 974931) (lf 7969759133148945661972) (lf 974931) (lf 974931)) (lf 327704)) (node (node (lf 11544125602) (lf 1144014369366425654) (lf 11544125602) (lf 11544125602)) (node (lf 135804250415303) (lf 1130494776941264932) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204310257855) (lf 972865487422292000) (lf 140204310257855) (lf 140204310257855)) (lf 954848888546983964))) (node (node (node (lf 647185) (lf 1116987273641295912) (lf 647185) (lf 647185)) (node (lf 3959840795) (lf 1144019866924957760) (lf 3959840795) (lf 3959840795)) (node (lf 53332689952801) (lf 101165002031112) (lf 53332689952801) (lf 53332689952801)) (node (lf 3350935) (lf 999917871512141912) (lf 3350935) (lf 3350935))) (node (node (lf 10330573015638421438472) (lf 1008900880973856812) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 125908377182341) (lf 9372026969911710318676) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500754985) (lf 7231790286609372577804) (lf 66527500754985) (lf 66527500754985)) (lf 3473779)) (node (node (lf 15235063971) (lf 954868679756480564) (lf 15235063971) (lf 15235063971)) (node (lf 101553901350691461298487312) (lf 1130494775867523092) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1859795) (lf 6493974572352735019030) (lf 1859795) (lf 1859795)) (lf 12214255640)) (node (node (lf 1062946280693907596) (lf 9371981917422762115126) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 53332287348761) (lf 137999850209318) (lf 53332287348761) (lf 53332287348761)) (node (lf 3514795) (lf 101166076461092) (lf 3514795) (lf 3514795)) (lf 85765799706652))))) (node (node (node (node (node (lf 286725) (lf 1008892084880834588) (lf 286725) (lf 286725)) (node (lf 1564849) (lf 1080969471201902650) (lf 1564849) (lf 1564849)) (node (lf 66526963769369) (lf 1130512369530224682) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227913) (lf 8191246171619522560036) (lf 3227913) (lf 3227913))) (node (node (lf 1140957193) (lf 112155286732840) (lf 1140957193) (lf 1140957193)) (node (lf 483357) (lf 126457528238156) (lf 483357) (lf 483357)) (node (lf 123710025179297) (lf 720658405899026440) (lf 123710025179297) (lf 123710025179297)) (lf 3162439)) (node (node (lf 85231410240267290920763402) (lf 1144008871808237612) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1026937276964839556) (lf 9371972927815693402198) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 61030076604459) (lf 8191020978444014092300) (lf 61030076604459) (lf 61030076604459)) (lf 3424633)) (node (node (lf 8338730055520019054755) (lf 14362001460) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5704933443) (lf 1130514567077117972) (lf 5704933443) (lf 5704933443)) (node (lf 2007269) (lf 6272631657866327261206) (lf 2007269) (lf 2007269)) (lf 126450682773528))) (node (node (node (lf 1089541) (lf 1144000075715264540) (lf 1089541) (lf 1089541)) (node (lf 11216124826914660876304) (lf 963886874261880890) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1558295504352788506) (lf 134704671424600) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211543) (lf 855775195645329446) (lf 3211543) (lf 3211543))) (node (node (lf 14161191059) (lf 131948912001064) (lf 14161191059) (lf 14161191059)) (node (lf 11732696719070832541726) (lf 125358687682646) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 1035953273856082082) (lf 765702099425329160) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3473749)) (node (node (lf 88521223397517) (lf 1144008871808286764) (lf 88521223397517) (lf 88521223397517)) (node (lf 58829979607107) (lf 8855473108646722584676) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826572574799) (lf 792710507210866700) (lf 69826572574799) (lf 69826572574799)) (lf 85764591550475)) (node (node (lf 125355869642884) (lf 1080980466318344244) (lf 125355869642884) (lf 125355869642884)) (node (lf 1531272257522516036) (lf 1130534358420930582) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 17114783975) (lf 101165136936982) (lf 17114783975) (lf 17114783975)) (lf 17046683672))) (node (node (node (lf 73735) (lf 918820093004709916) (lf 73735) (lf 73735)) (node (lf 34638307581975) (lf 1080987063388209210) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832804045) (lf 138001997496390) (lf 14832804045) (lf 14832804045)) (node (lf 3211559) (lf 972874283515314224) (lf 3211559) (lf 3211559))) (node (node (lf 954848892909928580) (lf 1035947767908483112) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115624206496) (lf 136354475212896) (lf 106115624206496) (lf 106115624206496)) (node (lf 1099008066820014244) (lf 101166881308680) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3490145)) (node (node (lf 4228112407) (lf 8486466138791496826924) (lf 4228112407) (lf 4228112407)) (node (lf 1495239061920104460) (lf 137999849668616) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 62129454063665) (lf 720657311219318804) (lf 62129454063665) (lf 62129454063665)) (lf 774704900767711256)) (node (node (lf 26940786647049) (lf 136347495776308) (lf 26940786647049) (lf 26940786647049)) (node (lf 1761367) (lf 1130493677161185312) (lf 1761367) (lf 1761367)) (node (lf 2056411) (lf 7969732118148251156512) (lf 2056411) (lf 2056411)) (lf 123152416636952))) (node (node (node (lf 81000834017446539126980612) (lf 1144000075715657756) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9076653869361651925142) (lf 123158187999296) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123710025195735) (lf 738667307118723080) (lf 123710025195735) (lf 123710025195735)) (node (lf 3391797) (lf 909835983359918150) (lf 3391797) (lf 3391797))) (node (node (lf 14362787991) (lf 139646433312808) (lf 14362787991) (lf 14362787991)) (node (lf 1613893) (lf 139654620758136) (lf 1613893) (lf 1613893)) (node (lf 1108016365720846534) (lf 118754235842568) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3285391)) (node (node (lf 15033704604) (lf 112155286782004) (lf 15033704604) (lf 15033704604)) (node (lf 6376005711) (lf 1130493675819008012) (lf 6376005711) (lf 6376005711)) (node (lf 1666396739890462770) (lf 972878684514615316) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 11543085080)) (node (node (lf 24741897609229) (lf 117659958689846) (lf 24741897609229) (lf 24741897609229)) (node (lf 9076798002144061571270) (lf 1130512369127571492) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3162371) (lf 7969741127546529169444) (lf 3162371) (lf 3162371)) (lf 774704901304713244)))) (node (node (node (node (lf 548875) (lf 1080949679992504348) (lf 548875) (lf 548875)) (node (lf 1958059) (lf 14630469690) (lf 1958059) (lf 1958059)) (node (lf 136904298930389) (lf 1130525563669954602) (lf 136904298930389) (lf 136904298930389)) (node (lf 3195149) (lf 8191327236412815376420) (lf 3195149) (lf 3195149))) (node (node (lf 3288473609) (lf 136347495333928) (lf 3288473609) (lf 3288473609)) (node (lf 434221) (lf 139651667968076) (lf 434221) (lf 434221)) (node (lf 123709958095008) (lf 101165136265224) (lf 123709958095008) (lf 123709958095008)) (lf 3342663)) (node (node (lf 120407060603027) (lf 8412535047308448284716) (lf 120407060603027) (lf 120407060603027)) (node (lf 12027736546106338197510) (lf 1008926170412744794) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175177957) (lf 6124994649384040972300) (lf 16175177957) (lf 16175177957)) (lf 3539321)) (node (node (lf 29140078370853) (lf 15435874356) (lf 29140078370853) (lf 29140078370853)) (node (lf 14430150867) (lf 1130488178931875862) (lf 14430150867) (lf 14430150867)) (node (lf 8121147495) (lf 6494001593950499291158) (lf 8121147495) (lf 8121147495)) (lf 1026926274868150296))) (node (node (node (lf 4630585349) (lf 9150449837458353291292) (lf 4630585349) (lf 4630585349)) (node (lf 16174686381) (lf 1080980466318344250) (lf 16174686381) (lf 16174686381)) (node (lf 122610245001371) (lf 1130514569895690302) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326231) (lf 91266445082662) (lf 3326231) (lf 3326231))) (node (node (lf 12013756563) (lf 105560230330408) (lf 12013756563) (lf 12013756563)) (node (lf 139650863194294) (lf 136353804124246) (lf 139650863194294) (lf 139650863194294)) (node (lf 57731139018789) (lf 972867685371379720) (lf 57731139018789) (lf 57731139018789)) (lf 3408215)) (node (node (lf 720662262378037388) (lf 119858310889516) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 120410282221763) (lf 9150666050922397696102) (lf 120410282221763) (lf 120410282221763)) (node (lf 69826438291535) (lf 5903633724897170210836) (lf 69826438291535) (lf 69826438291535)) (lf 3489988615)) (node (node (lf 10847144904496058220550) (lf 1080981565829988404) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 119311307530437) (lf 1130496975293464602) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577781943) (lf 882787995705966614) (lf 16577781943) (lf 16577781943)) (lf 1035944469373550616))) (node (node (node (lf 22541666230281) (lf 8486457122796149047324) (lf 22541666230281) (lf 22541666230281)) (node (lf 11437512780695877238806) (lf 1144039658134208570) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332690034775) (lf 1130522267282505802) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326247) (lf 111063023288394) (lf 3326247) (lf 3326247))) (node (node (lf 1237015) (lf 1144034160575987752) (lf 1237015) (lf 1237015)) (node (lf 5033730115) (lf 131956697071716) (lf 5033730115) (lf 5033730115)) (node (lf 61029942616103) (lf 96764002959368) (lf 61029942616103) (lf 61029942616103)) (lf 3424613)) (node (node (lf 53328528793629) (lf 100059450884148) (lf 53328528793629) (lf 53328528793629)) (node (lf 112713566560397) (lf 138001460477960) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192107185) (lf 7969732111551181389844) (lf 132507192107185) (lf 132507192107185)) (lf 1026906483658555416)) (node (node (lf 1400875) (lf 918834384642457654) (lf 1400875) (lf 1400875)) (node (lf 52232641470487) (lf 1130507970812559392) (lf 52232641470487) (lf 52232641470487)) (node (lf 137455329968348) (lf 747685506053357600) (lf 137455329968348) (lf 137455329968348)) (lf 136347495776280))) (node (node (node (lf 112711552966797) (lf 94561892663336) (lf 112711552966797) (lf 112711552966797)) (node (lf 136902151184567) (lf 131954281152576) (lf 136902151184567) (lf 136902151184567)) (node (lf 123160269373654) (lf 909804095508938760) (lf 123160269373654) (lf 123160269373654)) (node (lf 3359031) (lf 1071965570348154950) (lf 3359031) (lf 3359031))) (node (node (lf 18143619768329) (lf 819749693805723692) (lf 18143619768329) (lf 18143619768329)) (node (lf 11953940561512599404548) (lf 8855419052257054507084) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1108016365720617126) (lf 5903624713299868942348) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3408241)) (node (node (lf 1335331) (lf 123151745237044) (lf 1335331) (lf 1335331)) (node (lf 7449731147) (lf 1130507969470382092) (lf 7449731147) (lf 7449731147)) (node (lf 2056439) (lf 882786897804951572) (lf 2056439) (lf 2056439)) (lf 426008)) (node (node (lf 130303739125925) (lf 12214681654) (lf 130303739125925) (lf 130303739125925)) (node (lf 9076798002144061472918) (lf 138001058676774) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3227907) (lf 765702103586127908) (lf 3227907) (lf 3227907)) (lf 8043555121041219354652)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7822239228152575868956) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1450033) (lf 868410) (lf 1450033) (lf 1450033)) (node (lf 136354006221012) (lf 1130512369932877872) (lf 136354006221012) (lf 136354006221012)) (node (lf 3162383) (lf 828759099599880230) (lf 3162383) (lf 3162383))) (node (node (lf 5436219409) (lf 475176) (lf 5436219409) (lf 5436219409)) (node (lf 35738356244535) (lf 125358553464916) (lf 35738356244535) (lf 35738356244535)) (node (lf 6913040483) (lf 82470351585288) (lf 6913040483) (lf 6913040483)) (lf 3391821)) (node (node (lf 119857237680274) (lf 918828887084318764) (lf 119857237680274) (lf 119857237680274)) (node (lf 14362927298) (lf 1035947768177016922) (lf 14362927298) (lf 14362927298)) (node (lf 15906676909) (lf 7453160222693544607756) (lf 15906676909) (lf 15906676909)) (lf 3359103)) (node (node (lf 88253503491431971867082756) (lf 17046683700) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14698602707) (lf 1130496975025029142) (lf 14698602707) (lf 14698602707)) (node (lf 8523800663) (lf 7969741119849947774998) (lf 8523800663) (lf 8523800663)) (lf 14227767320))) (node (node (node (lf 4630683653) (lf 119857237147676) (lf 4630683653) (lf 4630683653)) (node (lf 3959873587) (lf 1008926169741606970) (lf 3959873587) (lf 3959873587)) (node (lf 9224362949183415074970) (lf 138001460822078) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3277083) (lf 7969786166841337839658) (lf 3277083) (lf 3277083))) (node (node (lf 29139004497941) (lf 15301640232) (lf 29139004497941) (lf 29139004497941)) (node (lf 35738356162593) (lf 126458467762266) (lf 35738356162593) (lf 35738356162593)) (node (lf 1603338648727093284) (lf 101166210138120) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3440987)) (node (node (lf 990879889489035404) (lf 131952938975276) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 14631403723) (lf 1144050653250650218) (lf 14631403723) (lf 14631403723)) (node (lf 140203907735783) (lf 828744804740546580) (lf 140203907735783) (lf 140203907735783)) (lf 126450682626059)) (node (node (lf 15503646887) (lf 1144034160575987764) (lf 15503646887) (lf 15503646887)) (node (lf 121510599237781) (lf 1130511268944838682) (lf 121510599237781) (lf 121510599237781)) (node (lf 206716307161192) (lf 82470352060438) (lf 206716307161192) (lf 206716307161192)) (lf 981902372551442456))) (node (node (node (lf 9740061028098951421958) (lf 8265105201110486532124) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 105015777091751) (lf 1144040757645852730) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909938767) (lf 138003608223824) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260715) (lf 1071978769453793374) (lf 3260715) (lf 3260715))) (node (node (lf 84023517438318590189256710) (lf 1117018059967332392) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 14161584323) (lf 131956831289446) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798886) (lf 130854232637448) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3408231)) (node (node (lf 53328528777233) (lf 981884780365135924) (lf 53328528777233) (lf 53328528777233)) (node (lf 1062970472097464516) (lf 16844980232) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16175186096) (lf 7969741118750436147220) (lf 16175186096) (lf 16175186096)) (lf 94560953106456)) (node (node (lf 10994736873683535806474) (lf 1035927976698921014) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 119311441748167) (lf 1130522264463933472) (lf 119311441748167) (lf 119311441748167)) (node (lf 1720444884563640382) (lf 1071957877122252832) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 85765396955164))) (node (node (node (lf 112161730035853) (lf 1035922479140667432) (lf 112161730035853) (lf 112161730035853)) (node (lf 16644571321) (lf 9371927879724791709760) (lf 16644571321) (lf 16644571321)) (node (lf 139652943790294) (lf 738671705165299720) (lf 139652943790294) (lf 139652943790294)) (node (lf 3244351) (lf 118754235842640) (lf 3244351) (lf 3244351))) (node (node (lf 48930482233365) (lf 954857684640104492) (lf 48930482233365) (lf 48930482233365)) (node (lf 125908377247941) (lf 8412724220483030745172) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731273498665) (lf 6493920523659648335884) (lf 57731273498665) (lf 57731273498665)) (lf 3359091)) (node (node (lf 11208532131) (lf 131948912001076) (lf 11208532131) (lf 11208532131)) (node (lf 62128917192781) (lf 1130488178797658132) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056419) (lf 972858890352525332) (lf 2056419) (lf 2056419)) (lf 131948911951896)) (node (node (lf 130303739076749) (lf 8855392018564662329398) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526426882133) (lf 137999850012710) (lf 66526426882133) (lf 66526426882133)) (node (lf 3350935) (lf 792723701350400036) (lf 3350935) (lf 3350935)) (lf 8855211860285916020764)))) (node (node (node (node (lf 1335443) (lf 1008892084880883740) (lf 1335443) (lf 1335443)) (node (lf 62125695672337) (lf 1026932871938015290) (lf 62125695672337) (lf 62125695672337)) (node (lf 52232909905995) (lf 1130525564072607792) (lf 52232909905995) (lf 52232909905995)) (node (lf 3293455) (lf 792724800862027814) (lf 3293455) (lf 3293455))) (node (node (lf 1812127763) (lf 123151745237032) (lf 1812127763) (lf 1812127763)) (node (lf 69823216705567) (lf 136353669906516) (lf 69823216705567) (lf 69823216705567)) (node (lf 15369789635) (lf 101165807435784) (lf 15369789635) (lf 15369789635)) (lf 3342673)) (node (node (lf 1946378261) (lf 1026915279751823404) (lf 1946378261) (lf 1946378261)) (node (lf 126458200121538) (lf 1144034160576118874) (lf 126458200121538) (lf 126458200121538)) (node (lf 62129856929895) (lf 738667311682322444) (lf 62129856929895) (lf 62129856929895)) (lf 3473791)) (node (node (lf 125355869642914) (lf 1008922871206674484) (lf 125355869642914) (lf 125355869642914)) (node (lf 14698569875) (lf 1130514567211335702) (lf 14698569875) (lf 14698569875)) (node (lf 17114800375) (lf 7305703369191469744150) (lf 17114800375) (lf 17114800375)) (lf 15301640216))) (node (node (node (lf 13221601413) (lf 136349911810076) (lf 13221601413) (lf 13221601413)) (node (lf 3557072917) (lf 1144034160575987770) (lf 3557072917) (lf 3557072917)) (node (lf 14832853149) (lf 1103500669115629636) (lf 14832853149) (lf 14832853149)) (node (lf 3244321) (lf 855780693203468336) (lf 3244321) (lf 3244321))) (node (node (lf 83417800140907063963435012) (lf 16643981352) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 106115288670369) (lf 139652607492186) (lf 106115288670369) (lf 106115288670369)) (node (lf 1099008066820260036) (lf 91266444738568) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3318163)) (node (node (lf 6375612447) (lf 7896161321232462676012) (lf 6375612447) (lf 6375612447)) (node (lf 44535388921925) (lf 137998775795720) (lf 44535388921925) (lf 44535388921925)) (node (lf 139654084813030) (lf 6493974571253223391252) (lf 139654084813030) (lf 139654084813030)) (lf 1035945568885194763)) (node (node (lf 57727112241189) (lf 125351439925300) (lf 57727112241189) (lf 57727112241189)) (node (lf 9003002018649834406036) (lf 1130522264061280282) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905708437688) (lf 882790196339834906) (lf 136905708437688) (lf 136905708437688)) (lf 1008926169741606936))) (node (node (node (lf 614411) (lf 8412724189696705167388) (lf 614411) (lf 614411)) (node (lf 135802102669479) (lf 112163071557696) (lf 135802102669479) (lf 135802102669479)) (node (lf 69825364418639) (lf 138003608305758) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211569) (lf 972885277557784644) (lf 3211569) (lf 3211569))) (node (node (lf 118209782145171) (lf 1117019159478976552) (lf 118209782145171) (lf 118209782145171)) (node (lf 15235342531) (lf 16643981418) (lf 15235342531) (lf 15235342531)) (node (lf 135805726941383) (lf 107757508788232) (lf 135805726941383) (lf 135805726941383)) (lf 3391851)) (node (node (lf 87046201075363972919820304) (lf 100062672109620) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8707854107422429315212) (lf 138004682096648) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974899) (lf 765693307493105684) (lf 974899) (lf 974899)) (lf 125351036780568)) (node (node (lf 1417261) (lf 105565330604086) (lf 1417261) (lf 1417261)) (node (lf 119311441649815) (lf 1130496975964553252) (lf 119311441649815) (lf 119311441649815)) (node (lf 1148555360443678942) (lf 1071944679627227168) (lf 1148555360443678942) (lf 1148555360443678942)) (lf 1008892084880736284))) (node (node (node (lf 253963) (lf 1144008871808172072) (lf 253963) (lf 253963)) (node (lf 34638576050203) (lf 116561923440716) (lf 34638576050203) (lf 34638576050203)) (node (lf 1585320401457315920) (lf 855765297221763080) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3547567) (lf 1071975465952804952) (lf 3547567) (lf 3547567))) (node (node (lf 1269787) (lf 1026915279751774252) (lf 1269787) (lf 1269787)) (node (lf 1026937276964839618) (lf 8412697199984778100822) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 66528037642341) (lf 7305577262904345001996) (lf 66528037642341) (lf 66528037642341)) (lf 3506547)) (node (node (lf 12013854883) (lf 105560230330420) (lf 12013854883) (lf 12013854883)) (node (lf 12396716473473078771728) (lf 1130496974890811412) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1859763) (lf 828750302432985110) (lf 1859763) (lf 1859763)) (lf 954863182198259736)) (node (node (lf 1062944631225090188) (lf 1144014369366818870) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 66526426882073) (lf 1130534359494672422) (lf 66526426882073) (lf 66526426882073)) (node (lf 3547567) (lf 7969849213937586257956) (lf 3547567) (lf 3547567)) (lf 864776894657495068))))) (node (node (node (node (node (lf 548869) (lf 1026906483658752028) (lf 548869) (lf 548869)) (node (lf 1958065) (lf 13690830906) (lf 1958065) (lf 1958065)) (node (lf 123709622509781) (lf 1130514568553513002) (lf 123709622509781) (lf 123709622509781)) (node (lf 3260681) (lf 909817291662245924) (lf 3260681) (lf 3260681))) (node (node (lf 3288473613) (lf 123151745187880) (lf 3288473613) (lf 3288473613)) (node (lf 532533) (lf 13691076684) (lf 532533) (lf 532533)) (node (lf 123709890961569) (lf 738672804676943880) (lf 123709890961569) (lf 123709890961569)) (lf 3211591)) (node (node (lf 85232590831888008332066826) (lf 819749694074175532) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1630279) (lf 9371981935014948159574) (lf 1630279) (lf 1630279)) (node (lf 1630363545429098570) (lf 666609717644263436) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3449251)) (node (node (lf 1351717) (lf 14630469684) (lf 1351717) (lf 1351717)) (node (lf 5704933395) (lf 137998642053140) (lf 5704933395) (lf 5704933395)) (node (lf 2007253) (lf 6493992586751244533782) (lf 2007253) (lf 2007253)) (lf 7114014744))) (node (node (node (lf 872488965) (lf 105563585773596) (lf 872488965) (lf 872488965)) (node (lf 11216124835161333661712) (lf 1008922871206674490) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 122610379350219) (lf 138003608961118) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227927) (lf 7453376409769309945894) (lf 3227927) (lf 3227927))) (node (node (lf 10403111059) (lf 136347495383080) (lf 10403111059) (lf 10403111059)) (node (lf 12953575607) (lf 126458199326806) (lf 12953575607) (lf 12953575607)) (node (lf 1876069) (lf 792723697592205320) (lf 1876069) (lf 1876069)) (lf 3490133)) (node (node (lf 86322065875085) (lf 105564659515436) (lf 86322065875085) (lf 86322065875085)) (node (lf 99739700883462732043010058) (lf 9150621013826612281444) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438324327) (lf 76972793921548) (lf 69826438324327) (lf 69826438324327)) (lf 85769020735495)) (node (node (lf 1368103) (lf 1144030862041055284) (lf 1368103) (lf 1368103)) (node (lf 1531272257522515988) (lf 1130491477735243802) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 17114783959) (lf 1071957876451164182) (lf 17114783959) (lf 17114783959)) (lf 1080976068271767576))) (node (node (node (lf 188423) (lf 7896161312436369653788) (lf 188423) (lf 188423)) (node (lf 65425170161703) (lf 1144037459110920250) (lf 65425170161703) (lf 65425170161703)) (node (lf 14832803997) (lf 1130525565549002822) (lf 14832803997) (lf 14832803997)) (node (lf 3227943) (lf 1071953475720249392) (lf 3227943) (lf 3227943))) (node (node (lf 116558702747794) (lf 119853881704488) (lf 116558702747794) (lf 116558702747794)) (node (lf 106115221553312) (lf 139653010145376) (lf 106115221553312) (lf 106115221553312)) (node (lf 1892455) (lf 855780690384781320) (lf 1892455) (lf 1892455)) (lf 3514795)) (node (node (lf 6375596055) (lf 9371972904725949218860) (lf 6375596055) (lf 6375596055)) (node (lf 1495237412451287052) (lf 138000118136840) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1657386792662138960) (lf 6125057704176870785044) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 85765396856856)) (node (node (lf 57727649128485) (lf 139646433312820) (lf 57727649128485) (lf 57727649128485)) (node (lf 52232775721031) (lf 1130494776672829472) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056429) (lf 738678306798600224) (lf 2056429) (lf 2056429)) (lf 1080987063388209176))) (node (node (node (lf 95118293049477) (lf 9372026939125384740892) (lf 95118293049477) (lf 95118293049477)) (node (lf 9076626847213796245654) (lf 125357211287616) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 140202833862875) (lf 765688905285599240) (lf 140202833862875) (lf 140202833862875)) (node (lf 3473717) (lf 8781560015069509140550) (lf 3473717) (lf 3473717))) (node (node (lf 18143619768341) (lf 1117024657037197352) (lf 18143619768341) (lf 18143619768341)) (node (lf 55531042086981) (lf 8855392030659290234956) (lf 55531042086981) (lf 55531042086981)) (node (lf 1108016365720846502) (lf 130849266532360) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3309935)) (node (node (lf 123158188531868) (lf 116553870164020) (lf 123158188531868) (lf 123158188531868)) (node (lf 7449747535) (lf 1130494775330652172) (lf 7449747535) (lf 7449747535)) (node (lf 2023669) (lf 7969849205141493235732) (lf 2023669) (lf 2023669)) (lf 954857684640038936)) (node (node (lf 26941055082509) (lf 119858981978166) (lf 26941055082509) (lf 26941055082509)) (node (lf 8191327264458147414166) (lf 1130534359360454692) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3187075) (lf 747687705076613156) (lf 3187075) (lf 3187075)) (lf 774704901707366428)))) (node (node (node (node (lf 286739) (lf 1116978477548339228) (lf 286739) (lf 286739)) (node (lf 1564839) (lf 15033172026) (lf 1564839) (lf 1564839)) (node (lf 1117015867454570708) (lf 1130534359763107882) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3244301) (lf 972867686445547556) (lf 3244301) (lf 3244301))) (node (node (lf 5435957257) (lf 139646432870440) (lf 5435957257) (lf 5435957257)) (node (lf 434205) (lf 117661971955796) (lf 434205) (lf 434205)) (node (lf 123709958062240) (lf 855766396733407240) (lf 123709958062240) (lf 123709958062240)) (lf 3195211)) (node (node (lf 10470252690) (lf 9371765739143089799212) (lf 10470252690) (lf 10470252690)) (node (lf 12027736550504854511622) (lf 8855446081551400173658) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16175177933) (lf 6272568601973985820684) (lf 16175177933) (lf 16175177933)) (lf 3187075)) (node (node (lf 55528357437477) (lf 868404) (lf 55528357437477) (lf 55528357437477)) (node (lf 14698586323) (lf 1130491477466808342) (lf 14698586323) (lf 14698586323)) (node (lf 8121147479) (lf 7231871356900223533078) (lf 8121147479) (lf 8121147479)) (lf 1080969471201902616))) (node (node (node (lf 1409392645) (lf 112160655638556) (lf 1409392645) (lf 1409392645)) (node (lf 16174817457) (lf 1144030862041055290) (lf 16174817457) (lf 16174817457)) (node (lf 9224371956933029675210) (lf 138001460625470) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3522841) (lf 8191327237512327004198) (lf 3522841) (lf 3522841))) (node (node (lf 14161240211) (lf 13690830888) (lf 14161240211) (lf 14161240211)) (node (lf 1581121) (lf 139652339056726) (lf 1581121) (lf 1581121)) (node (lf 1603338648727339076) (lf 90166933094408) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3424599)) (node (node (lf 990879889489084564) (lf 125355869110316) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 119860459299010) (lf 9372026979807314968678) (lf 119860459299010) (lf 119860459299010)) (node (lf 13503521126143666995278) (lf 6051207677487115059220) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 3489988619)) (node (node (lf 10847144912192706764806) (lf 1144031961552699444) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 119311307530389) (lf 1130500273828397082) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577650871) (lf 7969876227838769135638) (lf 16577650871) (lf 16577650871)) (lf 116555346771992))) (node (node (node (lf 79790579942186610048679940) (lf 954848890023739420) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 105015777091763) (lf 126450951569466) (lf 105015777091763) (lf 105015777091763)) (node (lf 69825498701915) (lf 1130525565817438282) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162411) (lf 12348883024) (lf 3162411) (lf 3162411))) (node (node (lf 30238650343447) (lf 1117015860944044072) (lf 30238650343447) (lf 30238650343447)) (node (lf 5033746499) (lf 136354743648356) (lf 5033746499) (lf 5033746499)) (node (lf 57731273252903) (lf 1071953475719790600) (lf 57731273252903) (lf 57731273252903)) (lf 3457381)) (node (node (lf 53328528793625) (lf 12214255668) (lf 53328528793625) (lf 53328528793625)) (node (lf 130305886871693) (lf 138001863180296) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175186156) (lf 8191093040436098662420) (lf 16175186156) (lf 16175186156)) (lf 1035913683047514136)) (node (node (lf 58827831877675) (lf 954863182198292534) (lf 58827831877675) (lf 58827831877675)) (node (lf 52232641372183) (lf 1130512368859136032) (lf 52232641372183) (lf 52232641372183)) (node (lf 2089087) (lf 792721502327144480) (lf 2089087) (lf 2089087)) (lf 1117024657037197336))) (node (node (node (lf 94568470126724) (lf 11543085096) (lf 94568470126724) (lf 94568470126724)) (node (lf 12886417590) (lf 136352327729216) (lf 12886417590) (lf 12886417590)) (node (lf 1144037465621479638) (lf 76971182751752) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3408183) (lf 111057654382666) (lf 3408183) (lf 3408183))) (node (node (lf 48930482233367) (lf 94561892728876) (lf 48930482233367) (lf 48930482233367)) (node (lf 117111747289283) (lf 9371927886321861476428) (lf 117111747289283) (lf 117111747289283)) (node (lf 9076870067985174806694) (lf 6051198665889813790732) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3441009)) (node (node (lf 2617548835) (lf 125351036928052) (lf 2617548835) (lf 2617548835)) (node (lf 6375989319) (lf 137998105182220) (lf 6375989319) (lf 6375989319)) (node (lf 2023651) (lf 909808493958610964) (lf 2023651) (lf 2023651)) (lf 125351036878872)) (node (node (lf 97318390243469) (lf 131953610063926) (lf 97318390243469) (lf 97318390243469)) (node (lf 9076798001593970114710) (lf 1130507971215212582) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3252619) (lf 828759099465662500) (lf 3252619) (lf 3252619)) (lf 8412490002516081475612)))) (node (node (node (node (lf 1204357) (lf 864776894657544220) (lf 1204357) (lf 1204357)) (node (lf 35737416605737) (lf 16107044922) (lf 35737416605737) (lf 35737416605737)) (node (lf 136354476007638) (lf 1130514568956166192) (lf 136354476007638) (lf 136354476007638)) (node (lf 3211535) (lf 7010555472807673069606) (lf 3211535) (lf 3211535))) (node (node (lf 1204243) (lf 112155286781992) (lf 1204243) (lf 1204243)) (node (lf 69823350956091) (lf 126458065109076) (lf 69823350956091) (lf 69823350956091)) (node (lf 7181475939) (lf 738678302235164680) (lf 7181475939) (lf 7181475939)) (lf 3178833)) (node (node (lf 14631002258) (lf 954857684640153644) (lf 14631002258) (lf 14631002258)) (node (lf 15436669122) (lf 8855473103149164445786) (lf 15436669122) (lf 15436669122)) (node (lf 15906480301) (lf 675616915288408076) (lf 15906480301) (lf 15906480301)) (lf 3383707)) (node (node (lf 125905692565667) (lf 1008918473160097844) (lf 125905692565667) (lf 125905692565667)) (node (lf 14430134467) (lf 1130500273559961622) (lf 14430134467) (lf 14430134467)) (node (lf 8523800631) (lf 747680008495218710) (lf 8523800631) (lf 8523800631)) (lf 14362001432))) (node (node (node (lf 4630814725) (lf 123155772080156) (lf 4630814725) (lf 4630814725)) (node (lf 12282388643) (lf 1035947767908483130) (lf 12282388643) (lf 12282388643)) (node (lf 15101305051) (lf 1130534361105285182) (lf 15101305051) (lf 15101305051)) (node (lf 3293467) (lf 792726999885283370) (lf 3293467) (lf 3293467))) (node (node (lf 46731190542357) (lf 15435874344) (lf 46731190542357) (lf 46731190542357)) (node (lf 106115691389105) (lf 14630600794) (lf 106115691389105) (lf 106115691389105)) (node (lf 130307497681093) (lf 855775192826560520) (lf 130307497681093) (lf 130307497681093)) (lf 3473755)) (node (node (lf 2214846491) (lf 136350985551916) (lf 2214846491) (lf 2214846491)) (node (lf 119860459299010) (lf 9372063014101892137072) (lf 119860459299010) (lf 119860459299010)) (node (lf 16175194343) (lf 7010438369321756573716) (lf 16175194343) (lf 16175194343)) (lf 112155286732807)) (node (node (lf 126456052375714) (lf 1026943867054456884) (lf 126456052375714) (lf 126456052375714)) (node (lf 119311307415701) (lf 1130512368456482842) (lf 119311307415701) (lf 119311307415701)) (node (lf 206716307161176) (lf 8191327228716233981974) (lf 206716307161176) (lf 206716307161176)) (lf 1008923970718318616))) (node (node (node (lf 106507) (lf 8265123215508996046876) (lf 106507) (lf 106507)) (node (lf 105015777091735) (lf 131948912394298) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825364451415) (lf 138004682096720) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309867) (lf 130854232637544) (lf 3309867) (lf 3309867))) (node (node (lf 84023517546404981246148614) (lf 1144039658134208552) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 15235326147) (lf 136354877866086) (lf 15235326147) (lf 15235326147)) (node (lf 131407143526599) (lf 972881979022753800) (lf 131407143526599) (lf 131407143526599)) (lf 3424615)) (node (node (lf 53330676293661) (lf 1008906378532012084) (lf 53330676293661) (lf 53330676293661)) (node (lf 990904631520952460) (lf 138003205521416) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175169712) (lf 8191102047635353419796) (lf 16175169712) (lf 16175169712)) (lf 3489988632)) (node (node (lf 10994736881380184383498) (lf 100062672142390) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 122610110881991) (lf 1130525562998865952) (lf 122610110881991) (lf 122610110881991)) (node (lf 1720444884563509310) (lf 87967910199328) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 10469310492))) (node (node (node (lf 918828892453707908) (lf 94565113888808) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 4228341803) (lf 8412724209487914467392) (lf 4228341803) (lf 4228341803)) (node (lf 1843297) (lf 747678904554258440) (lf 1843297) (lf 1843297)) (node (lf 3277119) (lf 122052770775120) (lf 3277119) (lf 3277119))) (node (node (lf 48929945329673) (lf 963864884029063212) (lf 48929945329673) (lf 48929945329673)) (node (lf 117111747289221) (lf 8855446078252865290324) (lf 117111747289221) (lf 117111747289221)) (node (lf 66528037642343) (lf 828743704692031500) (lf 66528037642343) (lf 66528037642343)) (lf 3391859)) (node (node (lf 11476967587) (lf 139646432919604) (lf 11476967587) (lf 11476967587)) (node (lf 12396644407632502292496) (lf 1130491477332590612) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2056403) (lf 6051252714582900473878) (lf 2056403) (lf 2056403)) (lf 136347495333912)) (node (node (lf 792728653582860428) (lf 981884781439172662) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48934106603545) (lf 1130522264866586662) (lf 48934106603545) (lf 48934106603545)) (node (lf 3449251) (lf 8781442902787499622436) (lf 3449251) (lf 3449251)) (lf 9371720694350722990108)))) (node (node (node (node (lf 1597587) (lf 1026906483658801180) (lf 1597587) (lf 1597587)) (node (lf 62126769446953) (lf 1035940071326974010) (lf 62126769446953) (lf 62126769446953)) (node (lf 52232909840411) (lf 138000521297968) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326223) (lf 891813892429758502) (lf 3326223) (lf 3326223))) (node (node (lf 10134659219) (lf 125351036928040) (lf 10134659219) (lf 10134659219)) (node (lf 11732417495893935570974) (lf 139652204838996) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 15369789603) (lf 972865486348091400) (lf 15369789603) (lf 15369789603)) (lf 3375445)) (node (node (lf 2214830101) (lf 1035922479140782124) (lf 2214830101) (lf 2214830101)) (node (lf 1663051) (lf 9372026973210245202010) (lf 1663051) (lf 1663051)) (node (lf 69826572574827) (lf 7969759128750899150860) (lf 69826572574827) (lf 69826572574827)) (lf 3506559)) (node (node (lf 1026915284114751620) (lf 1026937269984591924) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8043744303020015894674) (lf 137998776270870) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130791) (lf 7969786155846221561878) (lf 16712130791) (lf 16712130791)) (lf 868376))) (node (node (node (lf 11074183301) (lf 139648446742556) (lf 11074183301) (lf 11074183301)) (node (lf 1387137825643986964) (lf 1026943867054456890) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101305045) (lf 1130525565414785092) (lf 15101305045) (lf 15101305045)) (node (lf 3277089) (lf 8191246178216592326704) (lf 3277089) (lf 3277089))) (node (node (lf 117108525670547) (lf 112157300195368) (lf 117108525670547) (lf 117108525670547)) (node (lf 869299194036617376) (lf 126458870415456) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1099008066820260004) (lf 1071947978161569800) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3342687)) (node (node (lf 2080595991) (lf 8265096202707324796972) (lf 2080595991) (lf 2080595991)) (node (lf 44535388921869) (lf 137999044263944) (lf 44535388921869) (lf 44535388921869)) (node (lf 1974385) (lf 828750302298767380) (lf 1974385) (lf 1974385)) (lf 1144034160575987719)) (node (node (lf 26940786663433) (lf 1144039658134208564) (lf 26940786663433) (lf 26940786663433)) (node (lf 9002984002601856041108) (lf 1130525562596212762) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1121531563521802424) (lf 8191327230915257237530) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 1117012562409111576))) (node (node (node (lf 1155085) (lf 8855446047466539712540) (lf 1155085) (lf 1155085)) (node (lf 100617327796375) (lf 116561118134336) (lf 100617327796375) (lf 100617327796375)) (node (lf 105785658228184424664121374) (lf 1130534363252768862) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244337) (lf 107759119499332) (lf 3244337) (lf 3244337))) (node (node (lf 12215050386) (lf 1144040757645852712) (lf 12215050386) (lf 12215050386)) (node (lf 14161633475) (lf 17046683754) (lf 14161633475) (lf 14161633475)) (node (lf 135805726941351) (lf 111056043720712) (lf 135805726941351) (lf 135805726941351)) (lf 3441003)) (node (node (lf 87046201075363972919787536) (lf 1080963973643681844) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1062970472097415308) (lf 1103463281961631756) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 811091) (lf 7231916391796985692180) (lf 811091) (lf 811091)) (lf 7113867288)) (node (node (lf 26941055131685) (lf 864791191127326774) (lf 26941055131685) (lf 26941055131685)) (node (lf 122609976631495) (lf 1130500274499485732) (lf 122609976631495) (lf 122609976631495)) (node (lf 1148555360443678910) (lf 6494001601647080685604) (lf 1148555360443678910) (lf 1148555360443678910)) (lf 1026906483658653724))) (node (node (node (lf 253959) (lf 100059182432296) (lf 253959) (lf 253959)) (node (lf 532539) (lf 117661435084876) (lf 532539) (lf 532539)) (node (lf 1585320401457315872) (lf 972858889278226440) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3178821) (lf 1071978764487688286) (lf 3178821) (lf 3178821))) (node (node (lf 32437673631771) (lf 1035922479140732972) (lf 32437673631771) (lf 32437673631771)) (node (lf 954875284410613892) (lf 8412724221582542372950) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 62129454227497) (lf 7453151215494289850380) (lf 62129454227497) (lf 62129454227497)) (lf 3252619)) (node (node (lf 15235080355) (lf 1116998268757737524) (lf 15235080355) (lf 15235080355)) (node (lf 1728595) (lf 1130500273425743892) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 7969714098252183502870) (lf 1728691) (lf 1728691)) (lf 475160)) (node (node (lf 1062946280693858444) (lf 9372026953419035902006) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 66526963769429) (lf 1130500274902138922) (lf 66526963769429) (lf 66526963769429)) (node (lf 3383707) (lf 855774096133701668) (lf 3383707) (lf 3383707)) (lf 10469408796))))))
set_option maxRecDepth 524288 in
private def p27742 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bfc3134f1f8c4e3c7637f86189e373a9c06942279e1a2d5404185430c3a089c330c5f30cc13c6678b8bbf028e2e3278bc13f02862e8a78ac00706193c4e2828b9c9e23016402d8bac9e1b02540468b549deb2ebc09f8b969dcf2eb409f8b9490f704a443d4ee58e1e188a75bc08311433b9c3004875812202545e946358dca18d23f6c5c3039e22a429388a08be3170c43b887d0a4e21d203fc07f040a308203fc5f100fe171c10a872b841607e2394c0490b86020c7758619055e17bc1568647048206aa2f8c20f0e52046461485f117b20ae40b145f19e1a01fc0f78c2116ba07ac6078bfd00921cac02d81dd0b8617c43f682ad055e3b922ddc5bb0c851cae786807f03de30841078eb68e531ca41208f0d00fe07bc6108b5d011a011477a8bd903d6303c3958163041e04a45fe8b8b037e03fc01486430bce18040278c2901d2095c5d2472b9dea1caa77bc1251df51ca677a8bd90b861ca41564ef596ba3c3403f820f17fa07bc61085c30fda0ab41578ef68fdb3c3403f81ef184206fc0f58c0f02e6090477a87ec9e1f1c3c3214f0d80fe3c2e1028f069e131c443184f078b8e3c1610581fa9e071c3c3424f0186c6012c0a180830c2a18642f385ef0d2e1a241bb844d06153bfe04186310e22185a03fc07f18513bf6048815b01063b9c31d4efb8b8a044a5f3c5c3055a081416348fd8bce1804027407f80fe082c60785c3041e08145fe8c2103be078c5f38b71007601bc08c88fd055a0abc15c8bd916ba3bde77b80f301da2e2c5d28ef9813e037a77bc1bf012217c4024815b0c7a17bc302805491fb082c607807f040a30840ef8be703c62dc401d806f041e2ff40b9824104ae23f45d24ef5809206ac32185e70c0202342f88ef501da000c02748fd8076066c00e8945178604fc04e88fd02522f645ae8ef5809203b40df80d303563bc631486e50c9123f65e1809d027e01245c58b5d01d200a40df808d10e7034c02786230b771c3c300407f80fe16ec107820517fa30840dc819d17cd1cae5ec8729857230a22ecc7170de907462f9864a80ff21dc436820b181e07442dd88fd092e1ca439585c510e6170c43e807f05263bc41568241041e08145fe8c210356191c2f786190bb2020c0468b5c8bb321e419185d90a0e3bce38c86dd8e261b72778cc29055e1ca4395807f056e3084772cee518ad3bbe12b80de9dc3192c04185f30c3906962e28eec80ff17c45ec807f178604fc5d2819f185106760ce80190349067e2e1825705720ab203fc5f117b201f403c85bb11fa17140898117024604640928017003a025c0538b8b16e22e9401780610c1e17bc310807f033e2f9c0c880bd01d22d722f8c5c5026e04e477740ff82e606aa03fc07f0b8a170c107820504163bc45fe8c21181e317c0b9847508e20f1407f82ad048206ac32485f10c523b845e18117012e029c0508ba5171604e406b8bd901d6121462d4ee1827e1fb67708ba481ff01f403c85c5055e3bcc1118bc30cb604dc2f38bd90c9e05840e9810301fe1fb2779c5c50226045c0b080a717b204e45d24ef18b8a051c0a18eef974a2f0c776c0a7022d3bae1118ee98106196c773c70f0c293b962e280950446196c2f3861501060d841b1887090f700e403748798b8a0dbc1b5887198923abc62845bb8b76171c2e185750ada0a4c107820517fa3084438887b10fa3a2c2a884e710f213dc43a4eb797fa21c60df8b5c8b77170c2dd82ad0b8e15d42b68569097e12f463085bd00860adc0cd8c210aa205d45fe81c110f2151462b45bb96ba21c42dd85c70aea15b42b484bf097a31842de804304ae09545d28bfd0336070c00e875501d22e2c1db80c88de31c742a485f98bf21bc2743c58b0baa3a1c2d948718b8e24dc438854f126921c675b8c608b7715b42b488710b7624da771c01b0042066a438cee110e125162e2811690e33b8c62d85c70aee15d42b68569174a12f463084e710e23a5c1f548718b8a170c43883c908ea317a438c94509f621c2745c58b1d153b8e12a8c289dc3095c6144edf8a6a177a2fec5fd0ce53b762c384090b7d05fe0be817f0b0117ee1d386a70b6e17ec38545ff9d9e17fc38a4edb8b16175a76cc7030ccb1c4c33245ff8bfe1c042db491d8b46160c13685be91fb247414088fc9daf160c2dd4ed58b1616da769c17b00453b4635183a69d9f165c2eb466d8e2e19b2766c6a10e261b02765c383074d3b26068824a8df31be42b246a38e0e1a8a763c5c30b3a177a762c69f0d631c5c3584ec382c212422fbc5f70ce2092a355c7170d553b0600e801f09493afe06883d09d7b174c2a387150e2e1baa75dc47d0d871c1438386c29d73161425e85cb07753ade281886e9d6b0e041d24eb3802e007c17f43df87c60f7c0584eb18146030a757c2d906713ab6061801d03413aae11286430e1e196a754c5c30b993a9e372862882f705e40bd858087cf16ac18b83e69d4b16742d0846e9d4702941cf437b86c20dea750c44106bd17062c185c09d3f160c2ce85be9d3b1a1474dc70f0d2d0fb61f6857107cd3a665a9841f16b1120e0b284830b993a5e16883169d2b11242e64e938b6a12c4748c7030d971c4c365456b8aee15ac28b8e8f88821732746c32108493a2e2da8e898baa3a1e3808e858e2e1c52088c0af02213a0e1c8839300453a0622683890841) (q (ReplayFast.packedGroup 6 0x284093811497af03b40748b771dee2d823f6c7170e2a3b6a0cfc19f0fd92f3e5d685051771067e107819f17da06fc5a5494b9d322cfa22dc10308b62efa0cfc19f12952d961b7836b1ef5252e10a821302b923660e28bda90ef02844a247ed90da0a0443447e185021f9a0cfc213033d17c65e88139173917be49082811201067e0cf8877037e17ba0cfc75f00fe069c024820b0b8a15d42b685c3033e1d8428285f10fda251400e8017033625243f047ed9ed22e3409b8b8e8be301fc105875f033e1d8428281a70b8a15d42b685c3034a1fb40a1813717ae2d0423a83e3037e17c23f6c1a70b8a15d42b68b3f177206fc75785f189de17c23b0cbc9026e04e45d681a51729067e3af807d00f201fc105819f0ec23b9c5a381bf12951d860d380490b8a15d42b685c30a0a1d840df87e18be221f426384ef0a3e3abc75547618b8a2cf45a9813f06722cfc00f89448ebf08542f3452d9e36012430d8649010614b40d847438502241239ac7e116ca2da22f5ceaf1895179e2f5807f02ba1d0c2f38f2900fe05743a185eb0bce02441058b4700b61ca42f7c1c116b5179e10581bf0b8617bc2f3836706da0dc47b68b9d01da1d84295875e8e4717146038eaf180917be02d872301da2e522f3c1bf012201242e180830c2a18642f385ef0c02191c3948b9501da013c3b0875f000a149c0d647298092020c30c85ef0c8e18542f3865b0b8605cc79f80ff0e52131c12087ed055a23941578523045117ae0ae804900fe083c2e285c30aea15b42f58875168206fc7978bd11d5e13bc5e7837109a21cd446c88df0416147c5e487ed1dd13cbe024805d06da020c30a86190bce17bc32d86471e5e082c5e44f2f8092170c28280ff1e7e23941208523055a0abc11445eb8572058c2f5836706da0dc47b68c4a8bd7170c15c82ad0482082c02485c50bd60c7c75783391e1a007c4a28f11010618642f786471e5e06fc5a387271ecf05cc26881b09e5f012407f81af09a230122f5c5c305720ab4120820b009217ac5a98c07011a06fc02d80831e3a03fa58ec6ff0c8d17ae08c85c305720ab4120820b0e8601747978ef71e1a2c740df8b3d167e027402485c50b86020c58e8f770c2e06fc1e285eb167e11d43188e99020d3cbe02e811900922f1c04186170c3217ac2f786510c4e191c7b78b951e5e3dac0918f669edf0174024817301fe14140df81d503c62ce27b3cb9516fa2d1c5eec0e901a52f1e046808716712c767888049010618642f7864701fe2e547978f6b180d25260dc81bf16851f860f381e317b91d0e2e18257033e0ab4157820b10ea069478885c90fc22eb45e480df013e2df40978b47023606fc079874290b318f4302c6ff0c091f860d287e1174e06942e280df003e027c19c8b75167e2ee40df80f30a0a1d7a3f0c1a50b92171406f80e5003e027c19c812f1292179c300863b178e216459d87e11709216642c8b1c978f17145a08bd10fc306fc28288a3118e04043f048598b8a046c07980f516a62d5c28283d91d32216258ec5f31682046c0ad49498092170c30a864301060db41b88727037e3cfc294852d11c91c9e2e28b531d5e2d422f9c049037e3d9a0aec07f041e170c7ba8b1d0be6095c0cf82ad055e082c5f480df034a2eac5e381371ef217242e285c3003e027c19c8b7b025e2fcc08d85050e4e2164041841f0c2a2fe42f384710c7611dc0ae45f3841e2c747ba807f0b8e17145c985f3027204fc5e38bab128a3bdc105801f1e0e2d9c2a98bf517d20ce40f1854317e614144a44b1d80b63dfa2f9c20f17263dbc023807f1ef2171c2e285c30106185430c861d0bce17bc2f9863b0c4e1b9c1058be9163a2f1c15c82ad04823ddc1e28f7308ea2fc45fc8eaf17e614142a98bf50a8614c422b8b1a963b3df47b780470b8a170c06980d504820f1415682af02be11dc2378bf9079e11342288bf1163a3abc7c0c50517e53dfe1058be89efb03b45a24f7b97e63abc5f84f7986ce2fd27bbc04701063c7c06d4f75811a2d127b7c097013a3dba7b9c5c50b860f141e7847517f13dc604a80829edf25145d54f6d8b8a3abc6224f6b80ba17142e18ee7175a020c30b86190bd617bc3188627020e036c20f83c508ea30324a5c20b128a02845be8efb023201242e182b91dee0ab45b48241005e0184305860d0bce17ac321865d035e089428e852312953da609c813f174d2d960ef8b649ecf00a40274f6597e613446214ee99dd208927b1c5c517562ee42688eaf176d3d861ee84889ebf3a143644f5d988a3cec62a4f5b896217662b285d90d913d66291851d16393d5e01d806e9eab016c02481731e7e07543228f538e22194278ecf1d0c8d3d460b082c69e9f012479f4f4d8a3e2c62755cbf316a63cfc0468eaa9e97170c52a851f149d3d261b68371188517d634680830bea187a78ac6430c96179c2f986010d163c527a3c5ef1e8b18640414f438106185430c85e70bde18043448f159e2a014a7a0c6ff0d11309e5eb819f184d3cfe0b981ac9e7b134416783109e7717142e18f369e7313441864f358b86090479a82ac97973bdc5e54f3787c611d279ac2b918213cce60b8eaf18293cc67578c469e5f025c04e894517593cb65db8eaf17713cae027800301a5089e1138f2986ce2d52793c06104461834792c7110cb93c8e78f80829e43) (ReplayFast.packedGroup 6 0x3f3e7e780829fcf050c02c8045011e0d947f2c0830c2a1c3c34b83789fc7050c02c8fe317ea306462281bf011a0dbc7a14fe382860164022808f06ca3c045f88c1502e63f860df8f7e9fbf01142e18c4b182e2fcc047836502e606fc7eec0831efe1854263870f0a7a196c29f81e104493f56106841f1fa93f6e1858fd9878a03827eacfd50e453f5e0ef819e9fab107c2e28fd1066a0ce419d82c91e023f4e1068c089e0301640478f009fa308346034fcf8c3218140294fcd8ba22af27e5c5c50b862af27e4cc5f079e2e927e3cba5186e027413e810a9f8b0d9c7b64fc397322e74192832a9f0f17447c34fc18c3e020a7dfc27d0a0a0a440eb4fbd9746107c5ce4fbb974a0db45ce4fb986c2315a7dbc6ff0bd921c62e288709f6b17146158c331d5e107c6164fb38e46107c606497d9e2217142e18fb3147a042c04e897c9f673d5c13e8b95181a17441e784629f630cec19a4faf86760dda7d6c0e901a93eae02280ed01a93ea62f78bcf979e2f0a195c50506553e9e1b8836318ad3e9628281d903ae003c1488104864b09f4008801302160c940ec4fa383963d0e0228f429f433abc62749b981da26e27a4cf4918920da46284f9f8b8e155a7cec61501053e6e7888bad02e63dfa796c5c506d60dbc7964f9984fa28d2798cf31189d3e5e344830c9f2b13445fa42b38ba209f415982a09f27141451c4f7f9dc206b2600cf7f01052f8660081e917c11bde38986f70ac93e4614b89ca93e7272c14b89f29f0717142e18f83052a0a6451e4f8f807e030a7c6c27d053d3ade75b80549f1703b404581bf10e53e2602280509f0f14146274f85804e00a45b3811516f52d962e28b6490e7011479586bd0c9606ac007800510e53cae02286090c563caa43cc37310f13c7678e81ae9f0717142e189f9052e27427bfc61b1efb1b9433b4bc5979207a45e24c35838630d27b4cc13048a2e5a32bc6bd0cad3d5e7ab8bc283d305dc0f44f5784fa303a341c6ff0d053c2e0d08edb82ee07ea346c67b0d19308e35e863698230a0440c4be7807607ac0bb819a97bf185c0414bd781060df474d86148f972ffc13e8c1283d307a40ed47218f961c825eac28114952f06022808500c20144302860e976309f40e94ba7932a0a0450d4b79889a2c825bbc3830749277e02d81d293630a1c4b145ef8ad209942f789df13612dd613f8a6a93bf06942bc856d0b8e3bdc785826b0412080c0fd45ef8bde26c23b9c945014204d22f7c265034a17bc4ef8b910b8a044c0918b7901d21dca4efc26513be3b9c0cd49fd81ee03c45b949df8b8a005c08b49c5850229622f7c9b1111217bc0c6828312e517be13281871dee27142f749c7850224824e2c5c7137b07fc10081fc93730114045813902b6034c790863c936309940d285c90b8a21dc089813500be1dcc5eb8b7301e62e3a4d5c1a50b8a26ac07980ed0f5e2dca4d5c1a50b8a2e3c0748b770f5f028408b4265967e09945d7888903962f02132cb3f135627f44d585690af215b43d78b8d04ca0af45d380ed0ee51ebe3d78888935722244d587af8f5e15a412d8bb09357081410189de8c27195c35e861290470a0441149a383de3d5a427c205175d1ebe5d581c317811dce3c382810ee51d463a88773134602dc40547518ea202d405c884e8ea31ebc05d875092fb2e8c2e88ba49143020c45080508f971f2c5c780f916791f2e07880ef16811c865d08bd501da2d5a2b4ca150e4228542b485c30536271a2fdc383080617ea2f3c6c308fd15a644485690bce3dac5d98c2310ee2e043c3826f01ce1f2c15e8bcc8f9725cc2e38c13058a25f477b8be303fe063449045e79112083c10285e70f962fb460881b917c1179e2e1856913ae25cc1568889135626c42f38786936317245d88b75057204bc41180b50f0d26ae43b8bb110ee25745d7820f13562eaa4aec5c3056e0ab22b4c5690e430a044ae47158b1616d22b4c27f0e2a15a43908c230f972f9c5d88205128a3bdc00e80171e0e066a390c8890aea15b439082b7041e084c0ae81a9136221dc2f384e70f9526c65d789ab837e2cfa390c56911122ecc4be8c13057a171408b81130b92007400b80a10e42066a4bec5c50b8e085416281171dee007400b819b03f62d340df820917dd1c860f7813482bb05745f5456984fe15a438ac28112f91ace38c86738e261aca2b4c2811efa1c544e28597046a222433982490ad207040de8be117c60adc5ef45699efa1c544e285690ada2f0461a85bd10ee179c3b946738b8a26c42cb85c90ce619f439085d7050a112c22b844f101626ac4dc81610816122a38ac597111217242e28281136226f42da87010e2e1c5476d82850896113c40589b902c212324dec5690aea171c28084bf1379179e0d285c90b8a0ae415b8113026a084c02f8f69019e2f5c2f38b489ed32e3c7b480f316793df62e189c78502271a7bdcf210ca53dd623f86c30b6d1c1638387049edf18740414f6b976606945cc4f699ed2069412b80df013e2dd27b4cb8d10ee2dca350c7130d4122264518281111129ee2a18a5693bf2eac5d985790ada2e34135824513be275a4fec2b71761277e2e189df052a0a6c53d49df8b8627f414b89de9e5f05841624f298b2a11442eb4f1b83b63b9e00e89449d3305b40ed41158b8a04525edc5c5004e00a45b68b81022b))) (q (q (ReplayFast.packedGroup 6 0x114010816d035a3c062638316983701147b48c1b172e03c406c4c5d8c321bfc32386150e1e196c0228c15037e31740ee81db003a05b40d58241048a037c5cd4c5d844a150c6224c55832a0a1c11148e580b2050402280830c321bfc3238689060e23945f98f65182e06fc0d681af0026090412283111ec22e72472c059008a020c30c86ff0d1217142e182cf11c9219616780450106186437f86890b8a170c2688865062130fe02c8141008a020c30c86ff0d1217142e18c0717d231546028f3b187e2e5262ac4d11f2e3022620c10106de31447dc8c0f04122ff40a08059008a17142e180830c321bfc3448c2718923cec5d28c3f88ea027412283c51eed309e1678a57808a17142e188e5861621961e284748a630804607436f842217142e184750282081c1b785311e760f5c1068be918162ffc5ca80f1037e218e12288728a63116c62183611889116e1b4836318950dbe0a08059008a020c30c86ff0d120dbc22d85c50b8611d41e2814100b23cec1068be905422e5222dc20d18090dbe2e285c308ea0f140228fd1059e0c2a150c09d048a3dda080c5c5187e04041508eaf188e218c22d886518660dbc78b8137184d0dbe62f836f06e201640228173040a13442988f7e90cb116c02c814104fa317c2e28eaf188e0dc44328c1d11ca315452ac5c30b8e150c2a98a5b0a4e295a472cfa318b921962e28eaf18be311c1b880450106186437f86890c8e080c62f8c4706e201145fc817309a206c41878241048a0f140728ba290c730fc0808c5f0b8a0a847578c4706e20164606820917f21344432820b1866050443148658202303404682011839218e1048bf90b8a3abc62382011e8614c60df8c1c85430404150845b811e3152159c4d1149d0a8661f810118be313c1b682a11866082c606850505660dbe1078bf8856730fc0808c5f0416303402c80fd0b86081460e81bf11ca1ca422d88a2854330fc0808c5f06da016402281410106185c38886310ca20a841048c0d0a0a09f47df81d9001e0412150cc3f0202317c1b680590282011404186170e2219445fc82a1181a141413e817303b10a860808bf9187e317c1b68059028201141008c1d037e0a842a18c548543020c30a870f0cb60ac41144101987e0acc080836f054214c4047861d841e30ba298c101187e0acc1b782a1186e21e40a18059008a020c30a86190c3a1c3c37f86bd0d2e1a243738a55041e304c7da8c2f10ca150c431853094ab080c1b74863808a171452a851d10c5295602285c51e01218e1be8379089a0cec18582c9066d0a860a1805904fa080c431820310f201140418c410c2a186430d85d10e1e1bfc37286970d1219dc1508faf0b86171c2a98a5518313ebe2e18a590b8a3abc43c80450b8e154c52d851d0a863054780cf47061e0b242268faf066d310643c80450106186c37286770c321bfc34486150e1e1a5c2e28eaf0b86171c6248c2118ae21942a982a114ab296c10f88a886df04041598c3f14aa2fb461f82b30202295461b85c506720b2475788790286016402280830c321bfc3448c41040a3c041b784d102b9310661f8c37008a3ed479c8bee94ab171419c82c9066a0cec2b68eaf0aea13bc43c814300b201142e1827d1882020c0478f6d18ae17447ca8a54988315b42ba84ef0286170c30d86e50cee31042e882a514aa296428e8fe7115206a45fa4c418c361b9433b86190dfe1a242b6857509de21e40228bfd1892310422b830a97db02340478c2f040a30620aec15d17d93c0661b8c2b17e22f4460a4865808a2192620c5c314aa0a940d488a890cb171422b844f06160ddc164833b066d040608088650412083c6014865987e040461b887902860164432820b04023ed45f78c1309a202340df8f42986f01fc61b48659f660acc2e2833506720cec164886482030acc2e2833506720cec164810104123ecc432cf011811040615985c506720084432820103b60404431c08d011e3062080cc3f0ada17141598eaf0aea13bc19c82d3066a21e40a18059008a020c30a870f0c02219c2e885c90b86171c1af855300da218c0808a5914aa147452d48638b86218a433c04517fa308462081bf005a014a432cc3f1f7a303a431c86710ca14744314fbd8ba230fc2b685c505663abc2ba84ef0b863ecc5f484d104f229527b0c3c501c90ace61f841f18a221e40a18059008a312c04780830c361b9433b8f61180e0acc616820f040a2fcc60b8bd1837e1ca2159c41f189631442e185c704fa1744159820317a10ace20f8c510ba209f42ba856d0b860acc2778f6514a93d866258c510b86171c1058201185a154c60b85d10a8609e452d4bd18aa6305c2a18a5a856709f40a185d1054a090415082af083e17245f982b3048a2f447de80e51ec205a261fc5c51faa3f747578339188e0b4c61f802d18aa0164022808f06c6081c1088213183a2fe461981bf02823f3a7eecfd5189e016402285c318aa023c1b082070422084c1068c1d17f230cc60681bf02e605047ee41e18a7a14fc0f08ee89f2f0d8402282cf06193d1e022830c86df01141b78f471f2d2dae046808516d53e5e0228f968c9f014c300870f0c9e07840e94fd58422081c20f814300b201142e285c31faa3f7c757833506720cec16482d31fc6131c29e853f1fce2fd460c8c45187606fc046836f005a) (ReplayFast.packedGroup 6 0x1b9431886890d760ac41e283090672007c10080e112f90c2630c86ff0d12185c388868f0ada0c1c2ba84ef06c6040402c83091e8e18747b284d1065630e230ec1010b8a14c413e8a0c861317142e182cf0612313c62885d116310cbe2e4848d0202171462f8bd90a6211ec7cc42b1860e0c2c18782c9059e30ec7b28c5082030ac45f68101041e1e1a080c61d065e040422588e10f0e296402c85c517ea30646228faf037e3abc09f8c4b06da1ca45ebc20b18112966102878691c30ac461b82130f0f0ac4617861d856218741088c3706ce083c3c3461d865e171408085c308e211dc23a83c5056217242e3861d186e0d9c3c382050aa6219c79d83d7092223842a18a59027e040c5c981bf114929662a1836700b201145eb4a558d2e0df2470c05901fa3bd45cb809d1e6a3dda433c5c70aa615d42b685c317e2305427781bf0a86219a3c3c32f020217142e18475078a0ac402c80450c8730ac79d83d7173230c404e813f01e2187e0418f1f01a918761588207065e17141098c2b0c3a3abc1b08c2c8c3b0cbc08085c50b8611d41588059008a2fbc6158c13037e3cec1eb8b99186204fc0788eb6865f0ac4197861d065e2384158810100b2011430f8c3706e223a434486ff0c32020c081856d060e15d427785c717ea154c268845a8c3f0cbc1588213185d0cbe47085c50202170c238847708ea0f141588059008a0d8c1978211186e083c609854306fa1a6c34e86ff0cf61a2430f830f0106040c52a432f86c623842e281010b8611c423b8475078a0ac402c8045189a30dc321810301061e1c19746438ada0c1c2ba84ef0c862962626c363008a084c1068c0317de304c0b981bf18820c2c16482cf187630b2620c5c30d0a1a2c38786bd0d2e192c1be81ad0a7e131c29e48e18406238252bc4c714ad238615888e1040a30ba474c371060e17142e18475078a011447482c9059e30ec7b2830e9877171419c48e986e217142e18475078a01147ca831091c30ac41038c3711c213441028bee91c3011408085c50b8611d41e2847108ee0ac41838207186e238419783710ada15d4277805911d2296261cc20117d129661b88f4b14af0c3c74e837c865f0dc418385c50c2a186438786ff0d2e1a241bb830b061e0cec164832f1ec923861588307040e30dc1b8856d0aea13bc2e281010b8611c423b8475078a016402282cf06161a14344870f0dfe1a5c30c837d06ee0c8447088e98206020a470c53f0b862964291845a90cf236c470852711d11e1e30c86ff0d1218543878697008a17142e182cf1f2e0c2c26883c517d611bc2a188668c87134452a8bea88b73d2c52842b182020ac4046808f18320dec13e845b04063db4321464f848a14144eb46438526112c2bc856d18963d747d78bf504d6091410389d70a0a315a22dc2b1011e023460c837b04fa15d42b683070406081c62b84ef17ea1344509437b84023022158c2b104fa0dec18f845b0c86193c7b6865586ce0844438464f8b8a0ce41698eaf187201645f88655040e30540df8173005a01143274655863e3102321c45b06f60ac41b8836318ae08442f2c5c506720b4c164801f040e01640228bf5183230ec0b981bf005a014c300870f0bca190c00a80ff013a090406f8b9e88b7171408085c306f611c423b8475078a0ce416483350676050402c80450106185430c870f0dfe1a5c3448a5706ee3db21bdc2b104fa05040808059008a17142e1837b08ea0f1422d878718863cec1eb8b9d189a027407880d50c521b9432a8c53042231441b38c4a98a72e7414985790ada170c5f9826b02e609140ec89db10e614ac0df8c51040e305a3c3c10105620dec22d827d06c20c8c2e285c308ea112c62283d70f0e3ebc0788c5286f70ac40a0810100b201142e285c30106185c30c87110dfe18c432886271f460dec62e8c431e762e7423a809d078a0f5c06a80f118990dee7d180590282011404186190dfe189c08085c50b8611d41e28c5b04222fdc1bd82a118863cec5ce4c5b8b8a170c23a83c5008a31247d283d7013a03540788c5a86f7171408085c308e211dc23a83c5056201640a080450106186437f86270c2e1c4432886150e1e1a5c13e844b17ee05cc0ec832105423e941038fa70a7a14fc1bd8faf9eba2e7a7d3c045098e3dfc0df81c3183d3e966248f3b17490a860a0805905413e8e15880590282011404186190dfe1a2430b871104fa04042e285c308ea0f1418586510c6201640088013020a3c5e14881d298bb09f40a080591f49219e23b837c85630504080805905620c7c4338c27041a3e9c620cfc510e1309e18f872311cb0d8c60448678b8a170c23a83c506720b4c1648eaf008a2394104820d0402020c30a86190e1e1bfc300868910ce295c62e8bf094af011418548e58b8a170c238847706720b2419a833b063e1c8c52b86850e1e1a5c1bb8c0885633104158836706da312a158c1410202016402285c50b86020c30c86ff0d12189c1588209180e309c6028f3b172a11d404e83c507ae03540788c0a856331040808c3f04022394080814100b2011404186190dfe189c1588bf7808a17142e18bf11e762e4c23a809d078a0f5c06a80f117ed0ac602280830c321bfc31386150e1e196c14985c50b8611d41e28c5d1e760f5c60d81bf1e2e076c0ee82b104453c5e30c86ff0c8e)) (q (ReplayFast.packedGroup 6 0x2c440df84c71dd23dfc0ee8e98800f042402c80450106186437f86270c2a1c3c32d837d00a2171c2a98011020217142e180070a8628dc58f8a3b052e08a40df8bf717f1001e0848059008a020c30a870f0c0200441be887117fa06fc0298059008a020c30b87110d1e18c40808025000e000c0028027064e041c52a8b71067604640ee807693ef171461b8c2b1806150c75789f692fb303c7ab897c94ab016402280830c321bfc3238101037e3bac0d582411f0528de2e285c30a86174458f48e98aea15b462484ef16210df602885c70212154c008810100b201146098c15184223a40a0820901062fac30c86ff0c4e28dc1be8c1c946f17142e1847507c60f141eb8c1a86fb04042e88fca8213084c10880110b8a170c0848141027e0c9461583299e6e2e62084c01106fa01440808059008a17142e18a3718562fbc757820d037e30b4601808302e6185c7d387110a7a18c4347853f1dd207740f181df16da2f8c01d807300de0cec08c8329039e042251bc0510b8e155c02c804506fa020c30b87110ca218c430a870f0c02295451b437d80a201642e185c718260504106821117fe2fac0b98fa70aae14f2008c051020217142ba856d0b86171c18380110aa60df4107807f09de2c443948beb09a21f2e7a68b1486fb01442e380110aa6040402285c50b861f2c10488e906fa05041928c3708ea11c42a18b11078a11dc52b437d80221f2c104810100a2171c2a988e900b201142e280830c2a185c38787110d2e1a3c1be8c371806150c19583791f6230b21bec0110f96082402c80450106185c38886510c62185438786970c02040402885c70aa623a41be8a5584fa25f21bec5c50b86303c2a18b1f06fa174423b847118191f2e02885c70022154c183810100b201142ba856d09de1f2c0418141186e2c4460947cb860e15b42ba84ef0b8e154c2e285c30c2a186438786ff0c021a2432382b1078a11d43e58a551623150c3944a55878a01145fe8fc9037e014c00281ab048203923e5c3070ada15d427785c50b86304c5f58c21183a17442688b188023084c02882110b8a170c0088141064a11d423883c508ee3132008c059008a28dc04186150c321c3c37f86010d12191c00887cb04fa2fbc0df80ff00a60154120800706160f1406880e517311f2e08085c51419004602c804500a2020c30c86ff0d12185c3888631039a04043e5810b012e004404e830b1fb22e5a51bca37041a016402280830c321bfc32386170e2218c430a870f0cb6180408085c317d2300c0df8bc500a6131c00180050a7a042c0d5853f052a08a251bc051041a2ffa4fbcc2d0a0a2c6a4bec10100b201142e2810b1476000c00780530436074a474c5c50b861f2c6108a39147a238628f8a3a8f0f30741e78b968e5317142e18b1f1636149c58b464384fa226a028c20300a118761e28045180a0f8c1eb8b951816027407880d48a6317146238c0d18be3abc13e8f93189d0cae167832a864b05040a18c3280a3081402843099e3a020a028c051185e014408085c50af215b42e18309064a081c2988c451d5e3cec1358fbb18ae3de412289f90a5627da298c37118ad0c962e2820710f2317c1b8836d1f422fb2184c14100a201640228309040e020c30c86ff0d12189c62b88e917ee0c24028814100b2011410380830c321bfc3448c5711d217142e18475078a112c1508fae861301445fa814100b201140288207010604042e285c306123abc62b837b04fa28e47c38a3c861304042e285750ada170c2778bed0612134451b8b1904fa17443c343098c2e1c4432886310282040402c853104fa05cc78b810880a30c941848bef00a2040402c80450b8a170c23a8471040e0f1423b8c370c8617142ba856d0b860c1c15884d109de1a1458c8b150e1e147c52a430986120c961b1836706c2081c4384309828201440808059008a17142e18475078a081c04186170c321c4437f86310ca21a3c344862705620c2462d8bf71d5e3cec1508fc3040230fa184c5c50b8611d41e2820700b2050402280830c321bfc34482b10c2e1c4434786510c62185438786970c0211c423b8bf118920ddc19d8309066a310a184c10100b20c941958be48563011415840518202016402285c506120cbc0288c3317de30ac0a18eaf185a081c61b80830c2a185c38787110c021a3c4be8b10865f17141b283611e61014618481010b8a170c1038bed00a22fe45fe85d1147a09f461c405180b2050402280830b8a3abc30b87110d1e18c40a0810100b2170c028861d04fa28f40848119065e0cac470432f865e1ca4614461d8b8a04042e185311f9a1e1a028c6170e2218c430a870f0d2e18040a0810100b20114003801100a2014c0858107037609f408c8be10a621ca430e4bed8b8a170c6238c490ba228f413e8be5840230125e2c04501061854387860100a600147bf4b11865629661008c0292fb01140038c3500a523862e88c4e8f0f080460644638ba2118a394c2bd02c518762e485c50b8612345e2815316222c3428f837c864b050402c8045000e0c940298c05037607a45f243098202016402285c50aea15b42e1830706c6081c277830918662fbc61b814309a2020c58c8b150c2a186428f870f0dfe1a5c344837d08a20ac2184c20706c6040402c80fd008a17140a080830c2e186430d87110dfe) (ReplayFast.packedGroup 6 0x6fc12280fe8203171408b80a1034a2ffc5be8b9502022fa22fac00717720844167836901a6001c5d7808d175606fc1068bad02e617d42e285c308e211dc23a83c5000e01141858c41177517d60038bab037e08345d6817306d2017404685ef008a17142e1815d01063dfc30a8619098e1c3c37f853d0cb61a5c323853f044a08a40d58bbb039e0a641bc832114790ca61bd8bf5173e2e1c60c810181d217ca069c0070bde171410380d3176630dc08b801f02021414158c3391859040652c80d38406001c2e2810101a63abc0f4c339176e007c08b40d38202081c00385ef008a17142bc856d0b8607a40d2811704d6007c04b80a10402034c23a83c505da0ca42828bf318862e745c28173048a03a415880d6865306946038b95028a091a176c045174a303c5fe8c49028a09140b98783056318a437286491e0206c2069c2010b8a045c0508097034a001c2f780450b86057412182470e460ca45f98b9d170a05cc2e8824501d2276c06981cf0c52243c372822d0c9227fc28e81b0848f171408b80a1012e069400385ef008a01741b6850517d22df45ca80e9048a034c31486e50c36020c045808517923bdc5b44243800e05742e281170142025c0d28045181e317c3c1805b10f218a4372861b0562020a0f4c20110e104061038007008a17142e1810108ea0f140f4831f066a0ce419d801f05920b4c4a28bb517862eac7b1802d06e20c4434286870d161c3c38886bd0cfe17a432582ed05d6080400385ef092e01147888bad02e63cfc7b38015038606ec1238243070e3d6a0f4c5c50b86040423a83c508e20c1c10385790ada15dc0f481a504d617ae1f584851356170c3bd87a505361dfa0f4c3071e92001c0228bc317562ee443884d1059e07a41888ba90d1605bc0dd86bd0c9606b2080c56d040e15d418384ef000e01142e285c302ba040418f8339003e0b244a28bc3177e3d8c1b885d1061a1d0434486ff0c320dec04141018ada081c2ba830709de001c2f785790b8615dc7a481010f96069413583ef0402179402d852d0a0a3d946278b9d0ba217aa296c5c5022e025c0d2800702ba2e947e48bfd048a3ddc158c08b010a17d2080c207060e3d24003815d0bde01142e285790ada023c08081a5022e09ac04b80a104021794296805b0106186437f86890c4e0ac43c183cf1e25040604783071e92001c5e18bab177213440804871800e3ea2433c05b1eed1f2e0038bba8bd70f3c58345e58ada15d418384ef181a17ac2f24783808a2e945c5861d17f91ca65ce8b8500b600a407488a08d1f05145d28b9d0c8714145ca461d848a2f722facbd91dee2dc2296c00702ba0c1c2b6857509de01142e18c5f181a2fe45d18b8900b613440b9824501d214b44fd45eb981e13445f445e58b86303c5f48b950ba209144fd437d879e3eb21bdc007011602140478bd316de3bdc5dd436f86160cbe781860082bb05140a48ba3034a2efa080c04500ba17d47cb4007800e02340478c19040a0402084cbef186e17142ba856d09de30ac2688b148203001c047808d0202171460c8c2f06f609f444d8007020217140268782800f001c0ae4051982e0dac60e4007842605740848051000e04042e285790ada30bc108827d17ea0cbc6228eaf18960dac7d78f5d048a09ac4e8432f80a2084400383690bca312a084c10902b90ca62e28f3082bb014400385c518ae0dc41b685eb18890426028820d18062394391831f06d60dbc606405180a204041948109065e01fc107837d02ba01142e285750ada170c44d88cd118e149c0e785050a3e23147558eaf09dd0df6084800717ad0cbe1098109800e30bc084832f000e0144080827d0b86171451e8a390b8e154c4708c5682130424104800718110cbe1088109800e0cbc1948059008a042404186150c2e186438787110dfe196c318864706fa18746178101000e171413e8a391eda190c7c08bfc8c87001c1978059020209f408580970b8a170c51e8045037e03fc79f82410c86037c7e3461d800e30bc0038bf5000e0cbc02c804502120ca40288101037e1872321c5c50a4e148c51c8297045118762e285c30b8e30242a98c570c3a131c7ac87288c3b020c30a870f0cb60c247bf824102da3e0c0ed81dd04450df6003810900a204041be453183b60774774437d8ada15d418384ef0b8a170c2e38bf50aa6315c26887cb162d0cbe0a08c2e82130cbc1948007020217145fa8109185d0cbe0038fd28653001c0288c18800f014408085c50af215b4003836306ce0d8419788710caa084c008837d1d5e3cec6168bf306520dba1bec36706c60d8443881010b8a2fc46158c43037e08343218c26865309ac5ce827d048a2742084c1bf0c8500462e28f32800f014408085c50b8e04242a98007041e01fc0088543119205760df815c802300440288109000e083c03f88670652082c5ff43298b8a3abc60b81010a0a2ada003c0510b8e04242a980110202016402285c50b860df4003820913ee050404186190dfe189c1948543146e28ec298827d0c3a11d2194c109000e082402c80450202004402885c70aa60df44fb81410106185c38886510c621854387860101fa25f2003c37d00a2171c0848553002204042e285c311d2001c0a0813f06520c92003c10906fa01442e385530022040402c8045000e30dc5f789f70a86)))) (q (q (ReplayFast.packedGroup 6 0x824108806500f202040ae847518760cd43e583c505920cec0d28baf176e2f0c1858bbb0d0a3a6c12340658b8a3abc00381e90b8a01940f58242848f150c1bc4243800e01142e285c3175e2e347888bc3011a0dc404186190dfe1a2461d82c906160f141e78475177d01960038045034a2ebc7888bc3011a0dc404186190dfe1a2461d801f05923f6a008c5c500523abc0698007008a170c00880790102057423a8c3b0f960f1416482d3034a2ed45d78bb7175600b40df836f00a5004606985c500523abc18f800700ca00445db8bf1011a069408b81bf0142231a032c0d30052171403281eb822e01f600f833880cb014418f8007008a2f0c5d78bab1ec60dc404681bf178a3c5400581ac80a317147578007008a083461d801f05a625145da8baf176e2eac788802d011a06fc02986010e1e18540418363177500a600385ef00a201941048871034a1a3c0288065041221c42e281170142025c00f80d30ef6069403e80450052310c5ce8b85180e03a402d81eb0106195462541eb808a186437f8627048500a60288065041221c42e281170142025c00f80d30ef6069400385ef03c201f4022805d005207ac0414029800e17bc104829d008a186437f8627005214146028b7d01d2090e06a804f878a0c52014c6150e1e18040228b8b005203a402781cb18c1019603e805101a6001c2e485c50b86171c12181a5022e02840328145027605745cb8ba517362e745c784751dee0f5c2a98b9f06b62d8c5d08543067e27f43d3406581a6014403e82430b8a045c050877b034a019444d801080cb0144069807d048606942bc856d04d6091c03281eb86da3ee2032cf1b03ba01742e281170142025c77d81190ef6069402280830c2a186438786ff0c161804313878305da01947c28b9316f601840748b67009e07ac46c406580ba011404186190dfe191c30a870f0cb6182c0ee80070bde06fc1128eeb0a3a3e0c7bf81af064200140b7824500ca2e440f58b6285db01145cb8b7f0c3a2faa123c5c5022e028404b801f034a091c1764243800e2f0c4388baf17722edc5d5805d06da090c0a2815d1e762e32121c1bf011a001c2f780450106185430c870f0dfe180432d864704862e341228309035614740b68530848706fc0468007048600740ed81dd044a150c5dd4243808a037c12081ab000a014a03ec05101a6001c2f7807d041221c40d2877b0d1e21c42e28117014206941838f49008a090c1948729180d0ca62e28117012e069418380070bde01142b685c30aee017414e80830c321bfc313847508e20f141f5848513560352121c8710b8a045c0508097034a0c1c7a480070bde0114121805d0106186437f8627053a0ca42828fc91f5a2e2a194c04516fa0df4606429d8c862e92121c045180e2e745c28c4f00b603a41e7861e83c3305c5ff8505184101f6183805101a601f40d287cb01a6014403e85c50af215b40d2826b060e170c2bb81e108ea17ac23841e180a2034c03e81a50ef6171408b809701420c1c7a480450652020c30c86ff0c4e1d0402880d300fa069419485c5022e025c2bc856d04d61dec1838f4903c2090c78d81dd05390ca62bb856d060e0fbc2ba84ef00ba31445ce8c4f1eca0f3c39e429d837e0c1c2b6857509de01142968eeb1dd213447a582950611090e60b8f69172e1e1c02e8f7683c301f40d2877b060e3d2402286970bca090c60b805b02e63d947f0407d860e15b42ba84ef1e92001c2e185c717862ebc5dc8bab09a201f42a98bbb08b6150c14e8b2e80fb134402e8007175e06fc04685c310ca2efc2e888de80a308442fa80d3000e17142e181e1034a3bec08b811901420834028807d028a04ec0ae87cb172e2dcc5ca8b8f08ea0f5c0148ef717422d8c4fe81e31781014606985f503c206943bd85c5022e02841068097008a170c0288475078a21e45f48b9316f62fcc02d80e901aa188c314870f0dca180430d8329010521e62e280d30bea07840d2877b022e028400f8879114206fc18b88c691430c5c60a48798b8a170c0288475078a034c2fa81e1034a1dec08b80a1041a025c02284c710f206fc4628f3f00b605cc3258fa70d7a18243158329173a091406d432981a60d84194487981a63da45cb8b7f183e03a40e1887280a3034c2fa81e1034a1dec2e2811701420834022805117d62fa47c28b9316f62fe402d80e916ca020c5fd8615039623f2028c0d30bea07840d2877b0b8a045c050820d012e007c02881bf118a231c18b88a1173a21e45c248c7973621e45c148a182e6016c02284c71f4e3cfc1b5864b17462e2435e824501d23caa028c0d3182e30547b48b9700a201747bb88a1078a0c72462cb7d10f22e52450cbff00a205cc7d341e1800e17142e18baf17722edc5d5808d037e078423a83e307ae2e345de8145048a03c443941e1800e08345d6817300ba2ebc0df808d008a170c0ae8bbf1e5a3e9c0f045f584220c1c2fa81a50f96034c3bd85c5022e02841068697182e226e5f98b9d170a06fc43cc24501d221ca3e5c0070b8a15b42e18577028a04ec0ae8b8f08ea11c424283ea8ef7022c0468bcb16d51a5e167836900ba171408b80a1012e069402280830c2a185c30c870f0e221bfc30085e90c4e191c08086970e832e4c5bd8f731f591a5e2e281170142025c0d2804502e600540148b7f16e6) (q (ReplayFast.packedGroup 6 0x1c5c2f6461f8e2e1b6a30ec7170da5186e33d86e88c3319ec35f46178cf61a7230ac6bd0dcd183e37286ba8bd31c442f4460d8e221a02305c7110c81159637e85648c071bec2b245ed8dea159200ac5ed002917a62f480148beb09f40a0829e81ff012407f45f38b423b722f8c5c31dbd17be01f8eb0897f161425f45e38b86178a2efc5c30bbd17762e185dc8bc3170c2f043bd8b0e0ef2218c5c5086110ce2e28432886b171421a442f8b8a10ba25ec585097913162c284c48983161426044c38b0a130a1e1c58707850efe2c383be8777161c1dd43c18b0e0f022dec5830b7916fe2c185be8bd70c7c02845e5800e1c9a298c59f1dad14b616c83148a53001c5ac445f800e2d5a22dc00716a911660038b5088ab001c5a7437d800e2d121bdc00716850dbe0038b3c8653001c59d4325800e2ce2176c00716b50ace31e815a8563144c2e642a18a2e07e2132cf250ca1089e00f831683d707ac7bb80db08b218ac0bb82a483d7115c22a8c01054907a6242816a82ef1af433c415d9846192a041c14104fa03fc15286470dfe19d2032c67b0d250146102802f82020194028800701062d4c5a6805d1df6048c08c8ef7034a001c5a48b3d178e2ce459d8047028a00bc0bb80610c1a1c4430b815d16a905de00381dd03c63c6c5a34083800e2d340038b5300ca05dc10482c500a206940038b4910ea2cf45a08145056a07a459d809901ce001c0d28b3d008e01742e285c31df604640ad863d0c7e1bfc37286270c36035404183c506d611d45ac41e9800e2d1c5a485c7022a2ce40fd81e304ee24420bbc051034a15e42b6826b00ca0b14137406584060192080c0071695019602881a50af215b4135806481370644749406581fa15a40038b53040e2d742828201168d0146084810300ca01441048211000e2d245a985c716ba154c04d406f84120042032c20300a30424081800716a6001c5a28059028201940f480510b8e154c121836d00de0784080804906da170c00385790ada3c345aa80830a86186437f868902ee09ac59e824513b20a5c4ff4177800e01241b68f3b16a20b3c79c4101800e2d147868b550092020c2a182270c2a077438781db0cb605dc4a482288137001c5a38b5504fa141453d4051800e2d4c02881eb03d20194003824303c22d641b68141083e174402c80070202058c0b48119025211dc59d845f01361afc083867b0c7104062e285c30e7e2f1c04181690c3611dc37286bb08bd01460038b5300ca07a40038051168a090c0f082af00920404003894b16b217442e285c3119a2f9c4a4410186da07840a08059000e252c5ac8bc70ba2020c30d86e50cee1aec151846304820f14072810080a307a42bc856d00a209ac080405183d2014400841eb800e2d4c03281e903c207ac132829d800e2d02132c007168a090c0a08059012201241b680830c321bfc34480070b8a170c23a83c505422cf479d8f3d16a1090e0038b5c83d7019416281e9000e17142e18b5d1682252c5ac82b50ba229d20f4c20d000e01bc5a941e1800e2d220e9c61b010501be032806e82bb0d847b8406f828201640038b4516aa2d1c5a48049012a0d8413e81730106185c30d87110dca18c4328867703a607740f181df16722d0c01d815d10f62cec037809b023204120aec27d0282001c2e485c50b862d040ae82b508e211d47c68491048a0f6459e4101800e17142e18b45167a2d744a58b59048a04020aec5c9091a001c2e2894b16b22d545a0847b146904260038b3e8207001c5a6406584020192069c0151f6e183a032c5750ada034c1038065028204fc1928c2d17de300c61b8b991e7614142778c2b021213440818a4e81a7001c069820700ca00445a685790ada09ac2e285c304fa05745f98b9d18a201240b9809d048a276c4eb85d10a4e313c0d884750c960f1435e862b01b5057613e85790ada09ac0038b45167a193c5ae41018ba227e2069c011040e0144032cbcf04c9014600385c50aea15b45a28b4d16a62d7413e85051472252c79d84ef05662d42014c00716a500465a380078022083c2e2806503d60044003802904162eb2014c029000e2ebc5d581bf0b8a01947578bb7063e0144040807900220114080807f1ec63c5479f40658022082c2e28065022e005c00e81a50052004400385ef020201fc0f080d31dee3c1c0cf819b0e69034e02880070bde1d8428285f080a300441bd820f01a617140f580d3005217147578011000e01145d58bb7175e06fc028807f06e213441058f9a81a70044107801101a60574102877a82bb02340088007109d034e008820b01a600a400880070bde01142e1810100fe07841b8836d1ef214a4290852b0e4606fc45481cf1d550406109801081a7004410580d300b6017460340d3800e17bc014801100ca082c10981e100fe011404186150e1e1804080850517a22fca032c0110416084c4384029840a004600385c500222ecc08b801f0562001c00885ef00522fbc1048c030a0a084461b402980ba001c0088f6b1766171408b80a1170203a477d811901a61dec5ed8c130be6180c388860d005204e45e68c2f1dee2db419f80628053034c0088c13000e3dac5d985c5022e02845c080e90ef617cc300870f0c46185402e8097008a170c04180d506d60f1423a8c328023034c00380450b8a170c0148eaf0022) (ReplayFast.packedGroup 6 0x326a5d9c1c3039637225d8c43d0b992ebe6b18c790386354a5d4c59d0b792e960df81bb1bdd2e8e24d84ea8d5f143c357472382761c8a33dc67b03592e8621e8134973f032406186a7888e0eea348c6a70d351a0e1b0833d064e0bac3418690973b373c0df8dcc8c230b4c198442b8b52177a082c42b022d000e13e81e30c220414001800f14e9184631b86350cae184433c800500c1107e20f810a96ab04fc04e80da940b0e5c32cc2e10b01088600c80c2843b010418040cb824e032a10cc14501b5075602e850502e6075433e81ad1eaa193410e861b0a5d075610c81d50cb23d4c30d8bdf044214ba10cc21b04322d54297499f8b22267c2348b9d173e28141438974973f2e144ec4b9d8b22267c36c827f13de0aa45364b9b82621ebc3894b9985c20cca518c469080e12224cfc58f133d26b631486b6933f28c414089ac9097267c5cc874d0172212a5ccc0b501761eaa4cfc76f100e02dc4cf4b979a9635341e58d2e972b1c0c36584ae972714d45c8c5a50bb92e3e1c68b8d8b5e16025c5c561047d2e2624b84ae970f110c2464b858b520aa42f04b83872a10bc47283ee8abb13f42ae8623096215642b085b51db208fa2aec6670e1208fc2ae85b48c63113c318855f0ab62e062838ef30ba501fe109807e8c63113c3188b7a96ff162c2d94b7d8a3e238624b88e10a0d2dee227842096e7125c364861f0a0d2dc628e84990a0d2dbe28b806d03f501de01e807696db08542a446478c8e1bba2ddc5bb00a52d1605b8b448be316942f84b6b81660e9a5b4cb691a2e0cf46894b69867e0d046d64b678b3e16f25b2c23b0b0116fe20585be96c73a142ea45658aca2d7631583a496b711241ad4b598b9607ea5abc43f080e21e25aac6151edd2d4e0c78b51892e12c25a7c5030b692d3628a81a096970c842834b4989fe12c25a3c59b1d912d161c083f7074d1c3624b81cf0642142a31fc63f0d5117de2fb871a8bfb092c2fe870c9687113c21145bf8b4216fa5a0c6550e352cfe01e8072830706040c18580967b016c7b74b3b890a11ca23cc333067210ec48840d981e20362230c47908c12ce62c985d48fdb1fb43804b2f89fa12d458cce910b69184e19f833d19f509ce3098272962b1524588c5f90e11184e2d08612960f340c0788ce88c272c1c0b441d78c26075a583c40b09af09bc2df42dd87ae0b742ee84d7062d1a7615c869c94eb078c53a4a7b807e032253ac0610c26277a52cc099013a33aa52bc0ad022d29562508a4f8b5a1602132c22304ca277a51ec37109960c3251bc543045128d609c8f2301b118c6318871f0d6e18a428f85070ab2174a4ffc1f300e517fe14d85fe93fb1124036813492ef25dc146892493f725b4146891a93f3125425849f788fe276e31e871e93571a8c38d497d887e17324a5c43f077524461ca84308197028408740c78196005c063490f8a3e175247ec5831dae15b42e648e9871e0eea472c2d9062d238625786470dbd0c16286855685fb0bf400d830491bf15d42e648d99dae15bc25f48cd889e11fa464c439071e0ef2463c6a10d9612bc2af83a4918b16142e648a1871e0f0244dc38d077d0b562bd84bf097a010c16a82fe90f30e341de487185ea130a432c1610585213e24f80228f970e0c76886b48d33183434c47a78e0616da3c3c0c107811e0e24f849d00451dee1ff83a505ca0d7a3b0c38f085d1cee11882c48e731ce4140873a868b08c42a9405780ba015c1a247418e0a1b7a1a2c37506891a2e024868b1e8207447a2800b03591cfe00b819a8e7b0b4418a4735807a01c2394c33506720b4c7504727807e0682197c30d065e014a391c2b5053d1c5e15a8f6f02ee0a7a389c44302691c46053810e86bb145c1ae411188560442387c5a70bbd1c1e0508123021d1bfe1f1831489bb135c26e85808dfb12942c046fb888a161c2e646f9888e173237ac46909111bce16e82db0b0116ee2dd81ac8dd31a2417f46e7871a0eea372c6550d6a1082370cf7b03b11b6e10385de8db3169c23485e08daf143c2e646d384fa0504082430b85960c2a367c4cd0a8214ba366c44507791b1e16882fe8d8b008418046bf8b06173235ec3cf01b5058e09481628d770f14263831c8d7307d42e646af888a17320d1c17b03451a9e30280528d3b090413746978b4e177234ac6b108411a4e16883028d1f04ac2e6468985ae0b542c046858b4e11a42ee46818c7a11f2134c0870062079c340426184c215cc13441eb829207aa340c0571e4d19f60248f7e86130124184467b80963c521f3c3e707d1020e02480828cf3016c5d8432b80ba0caa231c37308c519de01f8eac8ce304e47d5466b82723e2a003c0071295196e01f819a80a701140294055808a0152082c059020906ae02481aa83ab016c0ea410780b2041a085c05902150c36025830c80c3015c030430b80960c2a188c04b06210c3e025830e836301240d841ad809206b20d7c049035d036e02380da81ab011c06a40d7808e035a06cc04701b10c9e02e832680c7015c03141d980b607620ebc05b03ad195638386f88ca31c1c36b464f8e0e1aba325c7070ce1191e38386cc8c871c4c34a40158dfe0052310c6ff0c4119063878f9c8c7f19f4335462f8cfa18ba31ec6c70d8918c636386b88c571b1c35346298de61b82313c6f30db1188e37986ce8bdb))) (q (q (ReplayFast.packedGroup 6 0x26a44da844d135d26a6228844f13513d9620b83ba9ec7264428188829ebb10141fc87969eb71e6c1fe8aa29eb3147c5f54631864218c27abc37515713d561ba8ada8d0311441fc868117d53d3658a87149e97148c27b85469e930c542754f4788ae174a79fc17b0335109607e84249017144c74a464f8c9e1ad23f9c7f31015240628786be901724044054afd889e2bf22a8c2030aa13cf62d684a30b013cee2d584169e6f15ec2b88f369e730a344934f37836613ba57fc45715fd223e0c7888e9e6b3a442d94f3388720e3c1dd88c905a60872798c5ab0b012fd60488bf49e5b10e41c78f2b808600fc1e04f278a1a153a1a2c51106892c6658c8b889e4b2e245aecb5d0da13a0674085b28fe70a3414787f29e4702e41d34f1f80860c0a78ec5270b26174a3d3c2330dee1e9a78dc2e7118d3a4e0c78e92900723d414888029e2f037c1f74ed19da21b4243ec19110f93c5630e8700909f0fc45df46a9898a12fc17c884e8c5f02e43a54289851223c207dc6a90c5e03ea789c59d0bb93c462ee851b0a0d3c0677488029deb146c2a9465985be1962779c4990a4e141a774c28d0fd5240614889009dbf0bfc2614edd807601c276cc21503f13b4631583aa85c30b842524ec985ce3ad275bc2d906653ac62e185a70b013a0638186731d013ab60ab81510f853aae5cd8c11851e3042750c2850ffd20b674183bb077a0b4c05f80228f1b13f44c8428b905a0a2a361c78d105111fe23f86c30b652bf62288afc9d333a645dc4787888a0bdc3c34e9d8b8a1afa74dc0a101853a66143828114013a1e1408a148ef70ffc3bd85b89c33045c0994791850e1e426f7c233047d378e1cb80228bf702e42fd4a73850e29ca6e7c4490d7d372e2cb82990ba9372600f801b01911dee22487030d421dea5f7c4990b1a2fba6d6c62b0da1360e17082d309791d062c6874116e11c16382871a9a970ffc561497f8ac60e9a416c28f050e20b2407c4fd0a910a2e407828b12fd34be38185b8940b281419c4c6f893631ba3e5c7cb16f5345e36e8d138dda151a66fc5930a46174a666c49716912eb65d6854903721352637c59f09c9318628f852715a92f0e2008bc296f70e0c5bd4c5f8732160262ec8c70e05316e04a8fe49407125c04dc501013525ee00d81a092c325841408287140525864b3827f12f51fb63f685b69047208c4b04c2198422b6a62bc51f1d0d314e0cc84c28e0b1c1438a4c518caa1b7a59cc5231671313e38185b2902f205c3fe478d82a61e32626c3f314c1312e13882c2986716742f04be987fe0fcc5564bc387e61e5a4b9c973103b0a3c140881c92e725b41428804903725cc140828f103525ce401828512cd208e1478822902f0a1c1478281102d201e4b78285100d1ff63fe828b04fe1fea4b0c973050a202a3fec7fd050a25825dcc979176709fc4b1477787fe10043bb4b9b8ffe0a144b14b9588862e6a16ec3db05b917fe2cb85fe8d0713cc5ca42cd859a1a0a53ac08714e92e765d98b9c946f025451b446186ca1182318c51f0c61107e0a1841e971f161c5c7432b86d20caa231c14908c505f60be8c32864f0d841934bb788922fa25d6c4f113f12eae05380de8e7301642e2805d17723abc5db805b175a08245d5820d178615d42b6873898930cd4199838f05a60f02623c4d100091ce626884ef0e7131161eb873c98870dd423e4b8782c22e1a620c20f09cd2d260c88b48987f163c2d94c398ae23b5a61bc51b08570aa42154c35803a005c0d04c3384a206da618c175036d1d063a085b6985f15f4275467b8a962c442dc4273857209ca002c0050cf530b60b981b09857169c1ca846b07c930a62358910984f10fc1de4c2398422b6428e8ade9843148c28f8ad2983f16b424d84e4981b303427b8503116d303645e84f915ad2f4e56785031169041605781048fdf0e3c21847df8946008a193c2cd067a0c9a34dcbd3037e303234cc0a71ddd1a1e34386990fca06443f74699831a063c40346878fa61f7c0c987d48c1b027c12980de86ef148c2ea871b0c961944124856109a902261a1803301120d8c165869906161a1c7a0860d0d360bac20083768d330d0c019808907ee0fec175869906ed2be61fb83fb07fa2be25cac58d092a2e542da4bef97de16d260ec4d10359306e2248134983311141e04c178a26161460ac4411d512fd60b78bf49827277c32b8b3c81a70b3c0694c0f85120892606c1bb1be11b5e22086d6981712f42bd83c09813106420b8c07888a0e341e04c05848a19aa601c5ab07dd300624d84bc97ff1c242dc4bfd820217325fdc2ed0b992fe60b9867c97ef1fb438a465d8c1619725fac1b90cf92fce7eb801097e3337c1a08c6e97df17b43804bed893612fa5ddc57b0ade0faa276cbbb197913a6276856f09d12fae2c585d2946b091451a4be98a2e01b41af45e78bce16e2197c4390b9900160098005065d2f9e28684bc97cb12542574be384620b1a5f0c5151d512f762d1826d0b792f6e28a85cc97b302e41d54bc784662f1a5ebc3cb1b052f4e6f181c51c312f460dc81bb19952f3e6c48cad01da37125e6c1bf01ee35225e5cc8b01d631e25e4cd9501da372a5e3c49513f216642ec4bc18b423b5a5dfc59d1dad2ef666880ef19191c7e0d88ef101b50ed61da85cc8d031a0438f4bbb837233325dacc990382) (ReplayFast.packedGroup 6 0x8412e81b6a02f051c1e490168d7b051c35e4d3381e603b469947ef88721fba827c2a904e13e260768d889e5316542fb8f28871702641c583d090b3105c1de415b8116056c42c8f88a09b16a41384f7587fe3dd25b6c5f916d92c4658885b4a09703a40738ca0a08f15f42b7826693f31b2c36e89f91fdb3efc0c381cd03f13d2e10a82c0975b125438c871b0e3a1b2c32885f917592dc6291858d16e212642848f4b1e9a0dac26a817318252fa62818be8982702546094fa58b42411a1aec06d06b921c6289887082c70ae40b14a35887a3fb224fc515093d23a621c88e8946310fc51841eb808e07aa38bc049146904ee09d8716979b06ec5e643598b3e3e921abc3590b960d5a246c437091941260208eb30189411e2058ed68a77169429d85dea08b010417f5043855641062ef8207058140fe15585df040e3cba246c467091933466b28cd101d2368a81ec22b03fd40ee2278ecea01b0374806503981ba099a7fcce251ff140de2b88573016140d624e82f30979000e04380029ffb3ff42624297852e258a819c0f301ce322a26fc4df0b011c4e0b08712a0630e3c1c98116a05f0cdc017449f893e065c25f502d826a04c40508a7aa0572834814c281130d3b7e24f8ede85c70e5c1714f9ba04e1dda7c9c5af1f352dee7c98b7aa04f0a0480e432589f629a20cfc1e1033e0c92511c2811445406680c8e9898bf16ac62f4edf8a1a3b7a71ac5c5204d348e68f8e351a4607946f94d1fa052077c0f38d1ea05334640f18deaa04f38945c64bf383c200bc5f9837a9fdb04347f64b8d872a2e32812c2931d15408e02184bca043143425f419f8416067c0f18010a03f1dcc2e64fab8afa05e47d5473f803a1cfa3b9c7730261403e169802293f7403c4fd501d941e0ffc504501b866e127416984c29fdf0a347f7474385061d0a80cc50d045e155a76fc01900423b7a6a1d0131a8631fc0768d38a02f026406a5015846207fa809cc9f192603cc6bf4c9f81ce03a464f5011846207e410582c4a01f0a0414188fa97e7082c5f9500d862e0faa805c2310aad402661d802ea00f0e3420b50058aee1732718c585176119ae6ed8ce51c8a36e43358e30a00710f48014bb18b8a2ec2801c39d021a400619984349ebb3bd47454d67879e2a8a2fec58b0bfa3b523dbc7b71acd33162d68e250b012e966628ca9174a37827adcf5d1eb5289e4ce8281144d3ffe13380ab0b013fe62d78c5e9c4b08dc7124fef8502246a71ec3951fdd33167fc8cc49c4b08e40114cd99c7a33640df8e249ed33da47b5cf6b0f2a10145494e898b163a224d4c9a913112ff613a8bfc9ffb0bfc24e84be9ed33da454e4ffb850226527fcc1c5037232d271dccd31c7606fc7104ff78b5e0e6411c858091530a044544fa99432385614089929b531ef4143877699af0ffc4e747bd94de297c1ff8a648f6f36a40748cd68f6b1ed43de84570f6d2f0e5e18fa88f831f0422687ba998b38545d28cc49feb08ec34440c9808203227f9c06d16b5192e325871a9fe3110c35f40a3814602942c042638472098a7f4cfe91c2a070c662435d88920d727f7c43d085d3fb61ce84309fd70a044534fe98382072c65a47919eae2a02382c70517d51de63c88778857f09c415f4fe7888617323c5ca5f07ea297c201878a9d7b147c75e4fe581be0faa79cc2871e713f8e0e6831f0a1529d60b88a7486330b4418c4fe1892e141a7efc50109fa22ea689c4571a253afe28f8b1516fd344e1c48ebe96d70b9c54546ad8d96344a327c3810b36034432783d101fa1ab409786a116d53f762258b869fb70b9c5404fd9888e0ef27ebc5ab0b021f7e25087de9fab0ff43e44fd385de0f027acc4fd0e0a3d62749c4971d251fb62c587ec97ff2ffc2584fd1812a3baa49ec3f907fe24f2749c5011d252d0e11985970ca91ace2278b430d663b3a2a7c5350a9d2ffe3118bfe9d233a442dc47a78b221e9a748ce9116a1193e2cd80d10c9d2d8e1738a828c9f193c21146958d2a1b22375cb630dd53f362368c329f9703f40974fc9881221e24fbc9f70bad3f1e28f84ff0ba6223e7af8b5090fb21f4146888e90fb21f448243f387e63b227e2c44912013f0e0748d9e8f6b113c22887b49f7f125c2844fbd831e1d5a7ddc4ff11553ee624c85990a3a3ede0d484d48c9f193c1e849ad935a141a7dac021073d3ece4c5828714cd0a261448f3912f10a26143828889af167426b4fb18de60c727d7c2e71e493eb60978131007203227d5c4bd0086066a7d4ca8f07f61e527d3caa307ee1e6a744ce890b6d3e9624d8c409f47146c2258f128bc70834387846d0bc53e8605580e29d630e5c7584f9d843615227cdc3970b0119ee1ba8503043619ea7ccc51f1e993e5e18f82e506a93e562de85c10b4210427c9c6b50d462dda7c6c411177d3e2e1ba8a9a9f0f00f40994f858896141c28d8f129f07147c2cb85d29f03146c2ee4f7f893613027bdc50d17d93aee75d85b69ef301cc0994e8d87063a327b9c3751ee3147c2a34f6d8032008417f4a4f8b0a126c5274b4387062d0a7b4cf690f453dae1ff84030f353da62008ac497d3086c7a643778b2e0dda57cc2330b2209223bbc9890eee260a578ce751bb611ec73d47b39ed22fa47ae87b315f22bc27b4ca93158a0fd4551426181c209827b3c4050ed926be1ba89809353)) (q (ReplayFast.packedGroup 6 0x3aba007c145008e09140048f451eee2c7400781b080130024005871e980b083c2148cf08dc70c4c3714bf9862628f468483c507c633a419984c7085a33ac6028cf500b60cec5fc8d00980b080c1028cf119f205cc1228c0497f304fc0238bf8980b06c47788b5497f3150c62d4a3d835e34220eac36d03a9036667484c7078a05cc68180d919f2081467a82131a12050c68340d9828a09140d886491d4e03646314a3781be33a2473c3e31a0921ce2678d0690c7016c7a246cf811e014a34cc1df03720892326c05b17f110a6680842918c5185e26883711e822c741868013183910a604a81bf11cd109e1b18d00859f02546804247885a3aba0a1c4cd03823d3c326861b048e14140a18cfe848f1b3c0d7c3671a01050e0e08d01059e33f475781af028633e20d7c149028234142168cea828734041678cfd05b213340408b6116be1a64675813f028633a468283e30852109c59c80e101ca005c1208cc5035e19345a086170676091a34cc42d1a0a051c674869919ed16ee68084c700022f141b1836706ca33f46848d050cc633b41098cf9180a33a41f1852c8003000400585ba8cc7131c2708cf11a0e07046808c630d3a198c67f469d80ba0d845e246639a0e318c2708cf1038238a429683e319d2197c583887319f21a7467b465f99d22c1c431427384e633da167c2cf0cbe198c51b465f8cbe198e0e58c628cbf0b3c2a18095181d0b3e1b1865f0cc63d0430b8a3d048e0b24167833b066633fa139cca919da037c05380e519d605041398cf8995304dc5d58cea8dc70d9c18a8317078a0f8c1ee84c71a0a340c2e881490a66118430786e295eb100c2028af487b70f6c1ea8580993b374464e80f11af9329e07880f701f234b2426c28112291fae3f581e503be34423f5cd0b03c6361a3b3c5af07d11a4634887670fd602e43f24767816a02dc47a46918ece1d1405d87628c27184c6b543418d2235bc1a08d008d230d0c19e8cfe86f3023c348833d06f106f60de8dfb1c4206ec66941bd909a070c0de8ca8909b37840e48cb48e9f1d3c42680b910112ed67f48e3a973b2e745da8ca099473eac0ce4c99837a070c6584c6798ce370c0e18c9698cf07240de8c98975f2ebc6338c83037e3562633ccc1038231da111c2231966319c65182231966319c6534f1185323e42659c223038e07240de8cb2994707046514f0394d209fc50949ab93562dda76cc38d1e613a561ba8480874f0e041fa83a69bbf110c75449ad864226b42104cc18386072c6a94c698a2e3a522b9c5730afa1392633c1c3039607246ef4c6598ce330463281df18d133060f181e5194d30be2b98c2e994b0edc1814c6798ce32940f38cc08d53144c3544e738042007c11d4e678a2612f2629c5110d7d2df679a8b8886b70d7c1ad82e5063e2df2462c51511891f2628a82fb18a51df603881fc8d2f11ac34b476b85ce2e223a4c76b0efa02ec3a447c1885a11b2245c161091517662ec84ae8cff3c0c33f46938b0a161c34947b58f6a1f043e44e658b5a09aa447c88f121d38ae2cc8fb6839b073476c46f98b0e1be2714c3d70a590b7e16f84290671099e2c382671ffe2e3c0704e27918e313a30fc49706422e2434a86c90896187c78846c580321b1270ec51503fd324628a84be86b30d647634c55888a0bd41dd47279ff2008a32ec5351e4d13b62c2868f06a6145459f4223844613b46574223844606fc0dd8df48447379c0e28e1c80970114023804b1921065604681710056077c0e282230cba06520bac1750e4d0cbe2c385c5065d2fae2278bea97d3111c5f44c478b162c6234ac383092e0b9c25783210d292ca65ab843f080e2c9e02083ba8a13147c2844b258b222d3a305c645163a182c32f8c5496230284052843092b3111c1e048e786e2311a46ec2ab0bc1236e22283c291ab103476b48d391a638a473284d11ce5234e4698e27099638aa469c4cf099a399a27bc4f7164e235447384f111b92346588854a89ef2c9446d88d309ee2342486cb2912b206344864b298322063c47648db89e613f446d4b2589f614042818b24964f419459484f9164d419627a84ff1659368e0e58054977b2ef407c80ed1b45418e39f80c29f13418c07c8f88a0c732b40778c86a0c300740614061804e018282fc17b0e4d041e04e810682b704e4076815aa0bb163c4c2505b8b22163c4f25033802e416a491c281124534ce699903318f109960b881df04c9416e00f83009feb008400f8ff4a0b3145425e5057814e038259cc2d90639003600680130cf91bc62918b3909f2087c378505586e60d9c23e424d808e012412645d38a2207e2292c43708ce10c2229c52508a6174a829c09f01c530a621c8c2886f30d841bc50518b42102476b502589422e6618984ea968315ec5cc84348baf2d042eb4f4d8b8a10f435f40fb81f60eaa356c51f0d5a2d427a5c5470c8e12ba745ce8b1e963d327e8c51f16323f8419e85469e970a4c7a54be99d060eea5b8c36502923f4238ec6270e391c161cc83ea89a7147c2c584990e2a3a2c3828be90e061c240a486dd0c4e17e428484d3009609dc5b84fed892e188c3148fed09613f3e28f9025058a08547a64d179a2e141a7d8c46b1c79392626884cd1c913b3e36586a1096a08f41d445f78b2e17dc7674247812a091a12ec0451f9d05f60be831d1f62) (ReplayFast.packedGroup 6 0xf2c68184850f8211b467f841b065501361018cf5059e0124674820f19f205141048cf300b6025c00e8142801b0034678820f19f2002467e8097009233a402686bd1e4200346788147008e32cc431861a809b00346788241009233a40a380090896004c67580af003a06dc6018094801b003467a800919fa013468484d1001233f40248ce9012e08041028cf319f2091405386bc809b00341038cf4801b318c167804919d2051c0048cfd079e06fc439868b001a0c42009c04d0026036a026ccf5059e004c684804d19e20124674800919fa084c1068cf919e60914213804e80270134678800919fa01e40268cf1009233a41028cf9048a32cc0094079885233d2009c00919fa0dc40248ce9027e01640238fc10d1a3dbc0e8804d19e213440d880130619013602682cf040633d2026c04d00f20074104820f040633cc67c8cf50152013a03cc0091981013e0048cfd009233a402c813f012e3ddc1e58d03079e34140238f6f02ee2f7c78486d304fa17d408c813b055e07a4676404d8092002407e8211206e15cc272857b016100266318227098e00240248ce9009a33c41228cf9009e01e4067820b040a33cc67a8173037e06b4787860100a9013e0248ce900120134678824519f2318c0278227098e08141058cf519e60b3c0df864c809b318c027822700120124674804709c2080c1048d091a0e33d4679820f0a820b3c0e58cf9028a013459e82950cc208a2027cc6300120124674807b009e2c1c33e8d09042233c4122821319f101ee68381cb0386042c67a404f809e01ec02a404f803e025c040804919d21804772804f01a9023e2a1853280133404631800902ba33d2004c01f062a002468283d70092035c7538b070c0e06ba004c08f003e0c5c263831507320f140248ce9012e2d845af814706ca3ddc02c800919d633c405684e2835f0b3c6d18d0681af01246748097078a0f5c58380d68003070c000830882bb01246748097003e080c102820119e233e46798315062e0f142638219014f3bc4616404d809a33d4053810b840633c2053c04919d209140b9804d19ea051402d8047012e007c05386530cea3d140ec82a50a56036e1038d08809b0124674814500b6011c04b801f01b633fc0268cf1048a029c7a283611a0101365af8b61009a33ac05680af09c6089a06dc04d19d602bc056801f16c22d7c06d8cf109c60c5a06dc04d19d60124674814500b6011c04b801f02e6091405386530cea3d144ef829f054a085c12380ff1a0a192422e8ea70431029e7908b1d01b61aec616404d809233a40a28097009a042c20d8ca9012e01246748145009a042c02d841b014e33c412281eb1a0a05cc023801f02ba0c741e28f7716aa0c8c370415d898e07546168d090c92198c7be872319d9029e02d804919d2051402380a7167a18541088d0902ba131c7578d0719fe1504282852e82bb01246748145012e007c00e831d078a050e7bb80a9848206da053c2111a120db4654404d809233a40a2805b008e18d40e9804d19e2084451e404d8c6e05dc32b8633163a05cc12286790356085c2fa4049812e007c0538ceb00b2050c0268d09040e084c106821119ea33e46798cf1059e09f402480a902ba33f465a8d0508f233fc20f836b1dfd05760268d09042233c40ae820d19e605cc1038cf51ad621cc0d6415d809a34241088cf10092029c675821319f20834679827d040e33d4167814300b2025c00f8645163a3c246888f4481530134684821119e208346798173040e33d4167821319f2029c67580ab01522d845af84c709ba33f468381c11a5a05740d6404d835e33d4100820319e633c41398645009a131c7a78c0f18c501361398645035e33d41018cf10092029c675820519f20804679827d02e6050c02c83df17be089c67e84d1183a318c026878484e7029c67581af19ea081467c820119e609f41018cf102e6050c04b801f1ea63c240ec810b0a0a342a0d7c0ab0152007c00e8b6116be06bc678827319fa138c18e80dd036d09ce0d78cf1059e318c37f8cf7014e33ac05480ab003a096c13981b68dff072c68341af9ad60b3c0d78d0506e6318c0a18049014e33ac02c8f451e823dbc0e886ff19fa134460e8309002609047b083108dff050c0538ceb00b22f1412e84c70c2f00b438f41af835e0b3c0a18049014e33ac02c8f45003e1bfc30b8cfc8287029c6758081028233e41098205041e34246318cf519e206fc0a18d069ad706fc6314d2d8282025c00f827d0c9a344608583691a17106c19c8cfe88630ce4199843b086111e623c831c9983109c67e4cb587c60c72659c08f1a010f7e05480a706e60dc41b68d0519fa33fc1ef8b3899533abc67f44e389b6138c2c0427396be2d8426f8d0906e2131c02c82731e85137e26c84de98b708dc79b8f3c811f023c6314c0f8386341a5fcc8e519fd29661b28d008cfb0dc41b9836d19fa34147148cfe8c37082467941438416083c1028cf319e233d402d81730c3602340a1867c8e3f0c5c1688cfa8c371334299c2131a1102562638d01041233cc02d820319ea08446848047012a0d9c2a18fc117be186c784852f0a6614142e785d119fe341423a841b085a33ac52c827d02151b8e684854306ce025426383c50dc633a40238145001e33c41048cf3167a185429785330a0a174467f8d0517f2))))) (q (q (q (ReplayFast.packedGroup 6 0x17ca1d3c5110df10e2e06883e2863b170c37c42298a2208c4114901485670aa416040bd8b3e31bc1088ba281270c7475a40358702163c1ff85b71eea1c0c380870b0d421aac31e83a71d6a0f441c5847d006a04e407380bd01261884159441b887624021f1c29b046a3ca21efc1b303090f3e2918bad19bd0de611a8b4686e32c542da436d88863b0a1b3c0b31f950d9602a83008657110c2454323892a38aa18ecdad095d0c461888b2d0a4e2cca188c51f0a462caa0f3cb31166e147459a40879baa369c0768cd4806306e40b781e7010e00c4305430f8b560faa186c4990a4e1352184c6eb0a8d0bde5e18fa715250b5e22283ba859f0edc0e942b5808232920e8c1d10fd6343a152c49b1e610a8e478828112250a7e27c8fb884e709b4154904084bb0e3443c83bb00820c0400f82d705a60b441f58eef01be18340178b8e848f1bbc3288e2a848b02e44a04229833a06842888eda844f100c3ce422585022292110c281113d08664e4828114b5085e50b81eb850226420f4c54d0b9907961ec80e483bf01542528ec10441076666e833f19b507565b48daa83a701046e4830283a3017c3f58d8503ce36620d8c6f3062906be00e80211eda1aa418141ab931605de4c082e7130505ce3a78173016e02ec3b841738f5a02d44d041679f063d7c5c4415f8a3e3efa0aec5a50bc1051614a829b14e1050e0988039025d04ee01f803b026502960528de2821b1444197410b807201c207fc8b709e222d206dc02103b503663c184c081af0dd42a340d58d9619945c584b0819f111448040a9815238cc70981bb19cd02a664c8cbf039237a2053c5112015025617384ae811f0bdc60c408389420c4c27240818a2e07fa03dc2d3067101e621f849080b70aa436c4055803e006c061405380a602dc05c880c80a7214405a89a4800b00146928d1d03be3482027ccd1009e34d407b8c8c809f03c40758c7a809b13c424a8f4a80932ef464e40458a2a130a009c29b046a03441fe85fc801f111c7b2400d850625b2005c5171fe500260488f44800b001471b81e51be900160f381e31bd900060028cfd18c600040298cf1037e00240078ce9028a33e41098d091a02150c1058cf300160b3c00686010c123c3c3308f4f044a1a6426381dd19de3b8c18e400f8016013a006c00b1a02001467e8c630002014c67881bf00921cf467d400b800a33f4631800100a633c40df82cf001633e41058cf3001a131c7a78f0f0c02003c1ee8d03009a0152007c05319e2001467e800b19f2082c679800d001233a40a38d0507ae0362006c00b19f234040028cfd18c600040298cf11d2e004a005c009000a33f40a2814900f10026680800f0002014c6788c63037e0b3c004804519e6016c67d802d00920974300800b1e1e06ac120820b0019016e0028cfd05a201146798d01000a33f4000831704160c5467c820d0dc50116680800f000a33f4000805319e2318c0df82cf008a016c3268f45098e181438f8049805a1b3a007cd010002014c67882cf18c606fc0418049001e33e41b38532809301ec0028cfd07ae34046318081000a33f4000805319e20d8467f80491671020e0028cfd001203841f1807b94b23412002cd010002014c6788c63037e0b3c1b188730009014e1088d09000234042a1821518c6341c2aa81cb1175000667a80011a0d003667c8245146d00060858001099a036a000cc6300f6081c6848c6300a6080c67884e9040233cc65982051e9e33e43248f0f0c1e180402a800d19d22c1c0a282450cfa0002029c10b040e3424631820119e632cc7a78f0f0c02014c67e83710009014e631861700a501ee0e1810a80f3239c674404f80120382026c3f100122c1c7778cf6809306fc16784c70d3a16ec67f401399f600b40df808f06f22fe2007cce9028a197a006c00901c2037c1e283e3048234142e884630106106c08b8cea8013002467e8427001a0134678800919fa01246748cb300263424268800f19f208146028cf4802700340268cf1009233a404b8213041a33e46798145048a219a006ccb3001233f40248ce90796340c1e2800d1a0a004c675804f027205146768cf9090a2cec23682ab021a059a027c04d19e2002467e804f19f208141098cf508523422027c04919d201346788245001a34140098ceb003e013c02e8cff085a0ce2027c04f19ea0134678804919d2011c7a28b1d00f234241068cf31ad603fa03cc009085233f2027c04d19e2002467e804919d2011c10382011a1233cc268805b1dc230b2026c00d1a0a002467e804919d2011c104820f040608446798cf919ea342402d8145059e3f04032804f00f233b402683c5079611b42428d02809b0134263804919d2011c1018cf5059e0824679805b041e33e40a28f451e8200241878cfc80f30034682820919e60844684805b040633d4167804919d2011c1078cf9028a3f04032804f0c8218ec7b781771e8a3c8404b82b500f219c4631404d801a34141048cf30422342402d820319ea0b3c0248ce9008e083c67c81451f82019402786410c763dbc0bb8097003a013467682b5028601e60a283c508da11d423b85cf02be0344151404f802633ac0048cfd083610b41958cfe809b0824679805b040633d4167804919d2011c1078cf9028a3f0403282111a120034682801319d6002467e804d078a) (q (ReplayFast.packedGroup 6 0x125411a8599109e159213dca0d0c5a285213cc929044e118413d8279055617c213cc50704f22a4455d8fdb156a1254279858d012610a45508ab108d22e1c41a86450f3109e62838279153a2a5c2c684c905060d1449544c99532125c190851b1fc21b7c26483890a722a3a264c61f135909e61c1850b15ba2b5c24b82790b12146c264842b068a27c449b823518a21c322c4c497064226b47f0844b0dbe2e144f882350b32195213cc49707060b9c5c482790d9216242d485ed046a27c2285c60307060b9c30c86951f5e09e428d83f50b52169c2858aa68c330b9c56984950b1a024c2ec8429155208d4560805b13d9180e28084f3116d142e17384950b1a024c2ec8429046a27a434289e48a0f2acc54a8acb0a0e2b2429a865e8a0f0c841c18acf09321634283851b085627ac11a86030c52142c0e786188a0f0c844d6850708961b7c5c28655046a27aa32fc2830c330d14497427b88c2250c23082270c3224fc1c1827b1726112c13f8a6b0642108435b854f0c521444386892684f70b9c13f8a6f14d629a432f84f30f7a1e2c13d86958642238230cc93d08c3089c5088a09141a28641738383142a0c842308a130a6a2e4c51b844b16ee3b14210446185ce024c2798a0b0b4e09e2113c929044e118430c90288c3f19542258235170a278a30cc2270c32187c31689c108c11a0e7c58a928c5b0c841738383177e0fc45bb86a50d3e18a43588fe11f46108230fc22708c20a044c74619844e2284230ca15142228245068a1708c214ce27f889488c30b9c19086951f462382113c929044e272213cc32105ce1182113c27920520bf4113827911420a0435e82e70b4a187c4c744618d2a2154470442388962e421e4c2130bc109e650a8a11141a285c50c832105ce0e0c27e88e11f5e146c51b422789ee118411382e704f22ae456d8ae115aa0c84049865f11c22aac6a5827b8a361a1213cc2e704f22aec3418ab484f30b9c13d838304f22b4c56b86951f5e0ffc22583f1050a2afc195883884f30e0c17385cf0ee209e46de83c91dda36c213dc27b04fe298c13f8a6b0642108a113cab315962b3c5668ac90642089c3a04461942a28445068a1714260c8417384238a3a23821e4c6d10c561b24358838316ee108c1d483c9028e14cc316861908c2397a528c01d1f6928f678d8d2e946f282480e83f50d0a282a13cc49517ca09e4364427b84fe29a213cc27b04f217b472c858d0b320aa44f849df942228644e58a0f0b2210a24e4ca0913830a044c149a1850609fc493496d93160fc4791879c92832504503494384fe298a496c28312591c8e3918a10928309fc52e493f84fe297a49ec27f14cd24a650388e78502260245eca1111430a044c5489f92520a344c04873953a2dac567464988ce12222eec4670bb91906324864081ff03fc45d4871882a169c4888bab1705219e04d889490c710dc23383f109111c6e17782d683b30764635463f96861c6a175c63f1bdd0b2e16582ea90c3112c19548579886035c42ac44b1f0121467068ce3037638ba1bbc1a909f20dda015c02b02b5191620180b70c8920b66a98c7903763522413c21b11a11fd621c88a08fd73f0c6b047e1991206e464347c7837636320e8cc651a4603c40e847c191aa10342b88c268f5b319c6e38ca1037637323c7c5150df11e362328b828f0b03446bf408180da02023bac1c519751dc624a84f1095d1d860208f868ea71fd414789028e9f22f456b84f5159d1c8e141892e8e3f281c1ba8a168e1f144c17a844518151bfe76b856f09811bbe22383c28dd71474371c6610a8d14e629c82ab0e1d1b8649e894307ea24fa369c85710aa115c43046cf8502245a35ec6bd1fbe2f4c56646bd95c22f4c27f88bc8d770a044c2469989f61a62357ce8307811aa67c987268d3b0f2c1e48e3e8d33294414089c08d1b08240fd468b8b8a16041ce839b004507565b481d51a2a0d0c6d9467d8816122233cc03b034119d61db80c68ce32bfc5904663889e11345574661867a141a32fc4f30b1a2df232bc28d0fc1194e72b8e491c411946029875301761dd2326c64d0259193e0968135087a045a326cba11dd919261e28f5b158a0fec3d141e78622079a322c2e71da20252320cf5b155918ee02a8c48836306c4277463798aa15ec438463586ea152a319cf11143518864c684fb1105186e63e80f11a6d185e0778c708c2b082410181f68c1f15f42bd80b181ba02c2306c8ab0a02299a305c317177518261c6894a8c0f1a8476546058f1a264a300cd45209636022fec25307d5055e3e3878f02ae1d4a2fac82702b220da2f1c39508d630a42d3852b0e22174e75b83ee8b77043c21a43638b0e1aba186c593061905062c38ed880070504001430b86c60c2a041c5ab010515ce2228fd2833f3c1c0cf454d8462174a2a1c5ab204914ce07590168a5f144480a452b88721d82291c129021514161c68b2889cb170c2b685750a7a13ac2e28eaf042600ba26ec3f70c9d1356288901089a3165468944b18556178a250c4471059122e0758c9e88f317145c64477846e3cf216dc2d105b60f02231caa1157a1144558445d807e3b4a0f1c0c3018e0104474406183c601821a6c03d05a60d34180442d818202fc3ef4093892a13cc1fa809288530b9c1ff8e26884f31742dc441f8bf2035a1e8c40904ba) (ReplayFast.packedGroup 6 0x2282358c5c3082e1a5c2368b848d4b024c34a85c31d32111c2c385cd0a4607cc15582c48d2b191c04984470d2a15c42d388588d4714ac08b46958126191c34a88c9082e111c35146958c8e024c22386950782401c37746958126111c34a81332066045a34ac2e50b863a6404984470b0e173403381f503e60c047fa8689055210ac820851b0d7a094411188b5115e22e434a88b28d4731247d8469f850218b2323c21701263a6451888bd0d3e191c4c0469f812628c41408a19141628542c7849710cd191e34f8985132618144c7858f0c8e2df424b87030e121b742fc86eb131a169481f469f93261db41fe89848d2f111c2c383bd07760304342cff50601197e0c9886e8c931d841804647932630fc4c24645837a15962b288948c5f161c2e18ff51ce61bcc0078ef907dd09ee13d8a188aff284450c8e91142906c62bd857f036118a65ff8fa88ba70a3c409454f817618ba29ac28d1269142e147882e845b08b4147847f852223c2116c6570ffd089e41e828f132507ae36a8e2a817702ec05b876c8127024c29a41ab931a0a3c41c40938b8607ac0d5822701263f142998f8d08d611fa049c227012607ac0d5843d0b86314c4d041ab812613cc0d581eb045a142a0d5c1ab0a6b13cc04941ab9d3207ac113843d0356169c2358b93170a28d406f8b828357024c283822703d63a6404985330f66103c21e82fd0a223aa461e8281035514ce2338b8687e70b342a341eb87e607ac11385c308761664285c5070125106e140898887e7024c4e0841b07e607ac04982270a6611ac4508ba905fa09b428582f7082203942b288e705ce14d46d787a101a22aaa299c1eb07e614cc049822708fe13ca29ac4ff050218a44c4447f872a2e142ce8a3508fe3ec2299c1eb08363e3223fc0df0ba5106e1f981eb0126089c233841b170e0a14418441b8c920fc445088e7086e153c35d859d08ce17841498b851d921a7c336850b046a0a045a3876c87e7024c29983f303d6024c113841b08ce11ac13f8a5f14ba29946268fbb0c51106e1f981eb0126089c789851b083609fc52f8a5d14ca0b9c53584971f7612bc32380d6883719241f8840b04fe297c52e8a6105ce0e045358fbb1e4907ae04981eb1c290c8e28b8ea883d7024c0f585350646024c113841b1d32197c225846b0f660a044e089890c8a0aa4215851b20ba13f42d9847f0e12052c2fc82c5042a203a322d05b0c89197e32f8b85050227043228591129d191627e85b309e6141c38188c705ca2eda20dc2270a6a10ec2338e990836119c5c28871091114d629a89c1012514d617e86450a6a2a2c5708873158a0dd435e8e5e8a6b191419180930a6a2a245618d4b0d7a156229ac5350cbf0a043bb4535850214d2322c323044e19241f8864515122b844cf86bd0c3d192621b86488c8b089c74c832301260a041428993086e119c29a83f107ea1bd419588328a6b260427e8a3c8a6709fc536441b8b4a23721f9c93d01250c8e4508093844e170c0498533083614cc0498e99112a089c5048a11140e19144b18191064613d45df8a130a6a1a5c20843238c8a283c1738895096a1b24368861d0c560fcc505846b170a0c8c4e546558322225204ac55f01290c8e7898b930a360c8c509464588ce10dc3248b9307e2102c5098a1514160e047d784f5112914ce0498a091422089c2e18a170a66281c21d89630b3218b614689128b33145c35f45338a661664507862908021dfa314c2e7118e1b043768c431f46035a2ccc4370a9e192450583f10702225450a84ff1f5d024e2cc809312c60a34489822d051e2062049c2271422166474c8a191412281c3148a0905ce2864233843717262e145098093141621c437a4629941e40742ac855b8a0222522acc2e7085215642ad8b5d095d166650c8a11044e285c13d85990c5218b44e582a9170a10ac225846708d6146c507901d1416163c23f85b302961c245b682c48c5b10ec50485c30b22258c2da828d0e06244c3658517051e173440c806d0c5a283c3bd855f16922252316c56708ce2372314c5991432285c13d8a091422089c17e8a0705ce18a45c2846708d6283c80e840f06ea3972314ca191422277c4e5859110c6187e78d8c4e8c33100c51e4279832213d45e342278b12089c13c822d09e6089c13c8461045b170c6348567045a2dbc2f8c20d0416177a212c06d06ba04cc18f84248b3326c4500427984f2162628384c88acb0a04441454f88161bd2285c281129d141e141828111e11326489828d12c509e613c8583044e170c63484c909e70a0475044c98b86160c634846190321086147896284f3272435e827884f7284427e8a1684f33a64113827b1c2a089c74c827b0502261c14282810506089c1c188f10ffe145c03682790ef6262213dca19141a0e0c4b1828d051e244c40c851700da1dec507827982c22e52139c51700da07f2113c929139209e411384c90b3a1084139827b0a0e0b9c4f384f3156a11841c085391541141e173862d0a0e2f744f6450787061184569854f0a220a0c49944219566284456583830642142c22584210d6a1a8c2b284990a0e26b461b89ea8acb2b244b685308a172e4c5c28ac913d6141e24c85068993250426489608a0f08d42cc86550dca1b7c7c244c984f213247d944f38a9e144449644c984f6250c3168b7488c3))) (q (q (ReplayFast.packedGroup 6 0xa0c48443e793d23b543808e8513ce2fac141851b068a2422125c0131f3609ec74c82c308ca092c14d8e890a360a0c140834511e1092e13d8e9900260b0c232859114222824507824b09a2225410582050a0215645038b6f0991092e5078a091daa1c2c31e814b1eea23342258451141a282c21e8911072a0f9c71e40139d3209ec25582c308ca092c00983cd87e20db2125c59102c20a4c14d873b1422109450a40139daa1c0433685910fda112c19584070ab608d4125857f00261e7c3cb876d092e0f343d3401380261aea2bfc79d00262a922adc77f14162d1c28cc23312c512ae74c827b058611942558161088614641f884908a333f742ff44ab82c2009c50884ab0526134639d84c8895712ac2ad851889573f743f64465804e2e9a1f6c463089e115c55143e788322eac1f683e706262392212c9131d26225219fc06d089204c213dc27b1f510a5606884570bed09ee75582c3004e3a6413d8281132a262c4c8829b0c0a0a541f884251ece262214ac29b095509ee2c482c3052a009c5088a1712c6286c13d846507e2134419f806d025d119638a870b0c7a1c043558a170b22119450684d1071e285c4ac82e50caa2cba232ca1708ca134605986550ab911962328a0f16ae282c268877e88cb113c466847d029627f438f42959f52009c74c829509e60a044ca898b1322253c302829b08ca12ae62b898e88cb0fc42128776852b162474c80271422282450b89cb12c6286c13d8597051e08cc38a88190e061c0414a8a0d09560fc41fa901d1416119419544ab8dba187c4638a0705ca0d7418f8a150a3e3f8214ac673070617b476784ab05ca0b9c06a8a0701660a5228cc3f1203a286c212c86117ed0a562248424828b0a544ee8295028a280214ac633052a27ca210c63b06650d5e3eb828f11050d3e0c181da81270a344844027869e141c013834f0126170c1d384f286a7219c4b1434f88c2009c04985c3074e13221a5c4fb15910cee2d3846b0bc10b0e4a781e38502272a0d1c813051e253a013c027050a1082013c02702db13cc40c404b9622078a013c02700962efa097c44711920ef41c98e1880d33e240348dc501e235da082c18d031e262a034cf89192d012e74c816d00960b1c10282c28097024c74c8027009605b403485c3088e16642c380c10b3a0ebc0d182a30676083c15b822306ad01a602585c30126111c2c385cd02da306c097806906a60d3c35783c1003a0414351416d81263a64013840d08120d2c1c7816c86973a64013859d06960aec36d434b81263a6401384470096170c2c387870b3a16640d1834b17510d5e141889486970ae4763821105bd012e74c802700960aac19dc6471d8d0b7e111856485670a0444a404b8126009c2ce84471d320f442e181610096247474f869705720e3c7e6404b9d32009c2ce8093088e012c2e185870b9a0ebc82185230b3a170c15c82bd20be3b1c10681f70a3107660ec8bf1067a0d0c636404b804e3a64049844700960e3c1c982b3022e04ba159c0931d32009c223804b071e0cfc206859d07a205b67e680db85722ea2069c77f00c70a043b6404b92b240cc36285870b3a170c15590430a7609b47fa823b0df9009e74c8093056618a43358027076215c446e82df06ad009e0498e99056618a43178027009616a42d385a520a6105c320800f09ee0c647358db900c6176c625406395e2359c73d4059800a0a8a025ce990cbe009e33580931d320acc31480bf0c5e030422385870676170c2e681190e0e036c2d485a70b4a414c20b8641001e13dc18c8db91b8233947358d2905de0d2c0258059013a021401380231ce2018c0b680d281b7024c74c82b30c5219ac05f80c10b86111c2c383230346036c1dd82ef0556177c10680930b0e170c01186db02fe14ec34a40db81263a6415986290e0e15fc61485c30b0e03042238323034619ac1db835706722814155904301b639cc29d86db04a21a5627b8005044621ba2bfc5c30126161c74c82b30c52111c383862f0b9a003c1a584350afd19ae0498e99056618a431784470b0e0c8c43d866b0ae2197a335c5c3088e161c2e68353064621ec00785a70cbf0aac2ef8647840e0b12317c2ab207e413443246298b86111c2c385cd0c52191c4ac862f06a60d2c2d381331f62045c52b85811d821926155853a8c8f170c22385870b9a18a41c783931c320d4c60486ee8c5f111c42c4629888e0584389812f06a60f040828b868567170c04984470b0e173415985188943197c441433f888e23241de83c307260e4408b86488567191c2e18e990126111c2c385cd055e046434a80c1056615c42d485a70b4a414c20b8641001e13dc73a8db90d8a128473886291a520cfc3c98a7f01a22782314c52303ea376c672802b1c1d0ace04986951d32191c159838f0c5211ac7d88b850c5e0cca314c09305660e3c34a80c10c8e3a6422385870b86105c320800f0d2e3ccc1808241055210d434490410d7a048c82b8251045619aa159c0930c8e3a64159838d0aff0aac236c46d0bc112c6162904f058d0ace04986950c8e3a6422385c30d4a1ac411584b104ba0acc34b44b1812602fc22384b1022e04c2258ce990126161c2e184b10856083482f81f689633a641f890431d32024c05f85c30b0e0ae4258853b03ee13dc0c3845d0afe39cc75884930c52) (ReplayFast.packedGroup 6 0x1144042475b98422b7a123c24701ad1d4e3c18e25171d1c1e36586dd17123e5c7f042d3871e1c1c16984348e9f29543ef8cc48e9b009c4ca47438abe0ea204ac0951d9d152e1ba80d71d2a310c2a59055027a3bf2361c49716321b0c5a847278932149c71547139f623adc61545d98a2a38c200ac4970bb1002600a80088e1b0a6c62b4707871e4002375c1510d491b964d789888db7030405f87828db30a3c343465196e2151a029c65100a61ec236ac51d01ad153e05d854f0ffd1b460138a9e8d87061c17286b08d770a3477546b78b860e9a352c82b02b2217a2acc6a51d5a1b0c53b430f89360c3a26cc56f09b10f3e1ff855886970d2c3a740858b260f3a030c08500c11ad600f90028ae717243b9453b804e2b4224ec49d0a7513ee1c8857287a316841e843cf89fe0f3a0d7c019035d134e27d84d28d6309cc7f1835c8d4b20a43a6815910b90fd635283f514151a963c083fd14490d7e035804106bd0ec62c086890762411234cc0e91b710e562e283951fad1a5e03d802e8d2b1a5447a828312cd1a5614686ce8c97192c487407383de01ca1c9c0e320a60e4c613448f88d21b6415c848e88ff11fc3f282830ff51a361478ee88c072bf4301468b8d161fc4142891e8d170a4414188208cab19543e9828d0fa919e657a86788d070a44492412f8dde2cfc09746818e8625da212c425120e0a344a64083872a28d478b401380261a5c041440f8a2a103a2f0c281142516de34a81f8881f02040ff80671ff90d46159846080273a641a8840f009e16c400985b70a2a1a022dbc3511d56111c2078587009e16c400985b70a2a127c2f090351d52029c0118f6320060a045078a15142e281c50d863114191a062c385b1087e197e2e68271020116ee2dd88c88c67145c37d45358a6a18ca32ec95f050227622dbc49b0b6d18ce481828312e90d4634b863309c2126c34b840f1ec632440c3804f0cba140c448859106a21d6a32ec49b1922061c4f7859106a21e82319ca9b0a0622c2317c03d0e25103e34b840e89a31d4c2688291101918a62d88da88c4316c400943ad8b0a12e41d6453b85e2399a062c0a3018908be01d803f0269013e027822f0c41013e117804f09c219747b140d9817e030406c432587321a8a117c53b010613842868557045e0a1c192460d85e618ca2dbc2f51ccd14ee02784e10cba0a1c34182a90a751346146875286a302e4201835088c323fc141897085670a34140891e844b352c57b84050f61025e4cc898f064226ca027c6970106138434b8225009e10fc15980970a2a103e7b1865f0a0614d204bc4e1093616b481a85e1097a3d2471282f5036618ec04b8632856710fc27085850b5e0e342038505010631544a5849b05e638d46628611005e18a412a84d0844b1a5c04182250a061a5c27082b30a2a2644281869715361e845718935080602e42c5818d06a10ace34b82250a062644270849b0d2e08942818a9b0f422b8c20180b90b160aca1a8c5b70e061a84332897f047d0ace2db87030d4212f417283aa844b1a5c1598f62809f1a5c027808282371304262857b08c102be112888a810716c460686991175013e270849b0b5a162428a849f097a020c027903505ea3d2431985c5012f0cdc306404f8106138424d85890a2a12f42d686970b0a16c43d9840f08be025c1788dc905a21a2460f8ba304a2097c28d804f0f2e1e943c9879b0f420dd434040978b62020c20787b309c2162428a845f093632440cc84bd093e16b42c282411e92008c17f8e25198a025c051868b015602bc3528275055e046c15e85cd06a21a3208dc46f0c5e37646df8d731b6e338c08d89b88107162427080830b0a126c64881990a2a40d41c68cc51c6a12f417a8337005e16b41098c4081071624270849b1922066428a84bd093e16142d884191ed2020c22f82f10e4d1a0e455850314d918ce24d82fb0c65178600b82fb0d0640d42c284bd0af615d42b785e08d5f1a8c061419f833e00ba355c2230ab51a96237804f0f6a394229bc5ad0a6e06d427346a38b5e40321d6c3ad0b011a5e80c84e08d2b3b740fd4325864a22aa323c5af071a191a341c4c5097e154617d878287cb08442a8430f893a182a0cdc0a70335020e2d6858505fe0b5420c854301060c4c18783e48cf31f0c1ff87aa8ce310dc2e6466b871a0fba301c67116110d2e301834b116916ee1c784390b76028421a455b8ab6197e140828d10d9156e440828310d11386270855b014e162232ac285052221b2323c5870b0217241de463b8b0e17141c78580833f01440cf46338b0e3a0c662462f9d46350c3da460d805e095408045ff816a054469f44e184fe183226dc1f90cf207ea13fc27f136113662bd84db07dd11e628285fe861f138426c830f04be11e423846298b0e187c0808cc48c3f2c9c1de46098b16113c75d46058a0a101c2ffc3010c11178622e83c08aff15fc58184050f7515fe1fc8fd48ab716c435e44d189ca139a255c281149911862e583ba887b0e5c7eb441b8d0629f21a9c067060109ee1388e528497004c7d4416d8a1e155a031c4070c11004e009816d050a1184009ce9904f6004c125835307ce10143bf840500c50f9e20d8a0e86a7119476a87011d0a0f9c1a9829b083640ec814810d0b110d4e2328a11142a125c2c5835287cf272c1f3810d084b)) (q (ReplayFast.packedGroup 6 0xb9400985b30e061a845bb85150ff63d5c558437381223a6408f85150b0a025c0a7901b002616442d987010cda12047f387030d4240641ff837305ca01142b785f1045607e21ffc0130b2216cc381823307fe0b9402284930936142c37b43ff802616442d987030d420ffc290450b802616442d987090c4e174c1c18afb0a162b9a2e9cb1f16361c9c58b45218f762bb21ffc0130b2216cc38186a107fe142c5bb8ab88a172bdc5798f8b0c111206017829315f204044a4895d03c10dce140837287ff2c7c5bb8afa86e728ec5bb8a2c829f047c2ec8090823f025c009811f029e0a041468fef122e0ffc1b9414fa03214d208fc11f01223a6404b828d02c2110c00983cd0b2216cc38186a10ce6271c367884d029e0d9e1408918823f025c146811f2032024404b80130a6a0dcc1f886e10e26004c04b90190b2214d45a78367138d0dce2c889c70fa616cc384870b0bf218f41b9884d1fde108e15985a510ad0dce2c885b306cf213438485f91fde0d5e7b98680823f025c14680911d3214cc04b801306ae3a641408681023e24821abd0191246025a148c28d138d025e2c8901901223a64148809710050a4680c8591002605344c886e5104e23c20a6c0911d3216c41388865040a3d4204bc515131e004c2c281611fce19c46ef901b029a00bc2da82930e0200a474280970642243c4cd415591e60a0c4b2414f9d1a0d9c765414d93663f3c4da411d9f9e2652006c00d11f5024640b835701223b7c08e847f110608c47bd81b70b621f7208ec81706ae02441478f7b1dbe06dc2d8865704621f743eb4091823a0a3c0488990823b20ec048c1a3023a0a3c1ab80911061047e2d8851f04e23a2a048c11d0b220a04146828f01221f9c2c285150ce220d42fd874a8123164408e8091051e0d5c3ed8841023e3c02048c11d002616442da828f0e12189c04887d9108a0a3414f87e91086048628a8bec8123047400985910b6a0a3c11987010cda0934385863d0e1217e440b82af02421c9428583ff01ae18d474a8c430a960dcc048814f0d75048608e8591051e08b408fc0130a2a1fec1ba8836823b004c2c885b50e1217e440b82af131e174c08e814d0fa6047c400880510120dd406b8f7307fe3aec28d84231021047e4c78013102e0abc2c885b50ba604740a687d3002616d41ab82910b621ddc4c6849b023e0b9402288f0823f1c2c31e87030d42190c1d5811f024205544cb89af090105563728348829b263c385863d0e1217e4396872f0faa142c442829107fe035c31a8e950a4205540a68eea823b04743ff8291050a131428a88ee823b174c2c887ff05ca260400985b505221c0c142898f0ce61a842c288ef0a2a19c44c383831d1a04741d445d386ae260a28ec95712be25444ad898f0a3a2552285c747110d0d5e2d88817045a142c2a6820906ae08c43ee450b8fee174c3fb850b0026164411685150fee0d5c3a2881d051e20ec1ba87fa8fef253c3a28357102e08b42d885910fee200e28a801313221b943fdc8d1042a07e410482228fef153411882090fbb09c45d24747851e1f723a2c585045a14544be8671203615d40228735005217ac0ff468d8e8a100c34688028e8b1d1c147828d0e891d1e3b182910e8d1fc62d7858107d6095c01747ed8e6a40f23f5c2ed07611efe54f84030f491a0e3df868310491efe14182850fed0eb61d687f4830b06142c047a9843637ca0c2c1851d051d063df83210f511bf634d8cb90372332233dc17b0df9107e09d8f788713004c1c4841f0e821f4c48f867b143d1d06490867b1441107e20f8a408107169c7d8846b01051b0636086ed10ad107e3e98a4280e700ec03943718b222c941b887091236107c48a434193a227341a0874113ad1f963f28a288a3b126428e47e5945628b43e989ce8853226444e8429112d147628e832106ea345a1c4c9d713a6273436a89d487030e04423838910911f4e5928f15053d07ae27a849713f207aa3a0c3210e810e061c1838110a500d622680348fa3371c6c580ed195d0dc610d83708f9f059416247c596020ff43e240839d6e020a3e1c52309211ef636286890949029601180a5013e0fa23ddcb7715cd1e5e6998d3d193603a46bd434199ae274a0eccf1d0a4e27e438c41d58682076407481d48dcf1f343e7851f0fa118063008797190519061f886e70c8119c62e286708f67167c79d44d996f22c4a1f7cef908e20fba21ec4d908791ec66698dd301da36923d5c6f307d511e65b18a92834b101c03182d108f104e629e84cd1cad04de09b8139021206941b747a78d7a0bb234ccd750d3233923d0c3d71d6e14aa03eceaf00fa3f923b8c77111c5184e5e781bb1791180630080f301da34ea21ecc5f087a008a1a0c3410c2635a23cfcc75037231da043c4cd010d1e766db80e91ae51e6e5708a8b06ea2b123ccc44708920bf23cbd04b19291d864a4837c8eb7010c18044cd8ec21d6a265c4cb099a133c72544cb9c3e132c71147938a9a08341a2478b9bb633940768db88f03080c10782c48eeb1dd45e88cad037e37ca3bace1b0eea3792062c04101890c0e02083028ef7383472181c519c5198e33181bf0fd5198e6aa80e91b29118e296805087db0fb42318663158d1dce5b98b508ec3308c3b043098a3e0c2237dc5130df51dc6461832111951d866308ae2810b) (ReplayFast.packedGroup 6 0xdb47b48f5b088e190443c80bf0119011600083f1008a16c41b68009002616147b584471eb619042d7887905f60bcc05f8e250f061faa022c0450091035e1c682f30d46023617d82f30ea501260248025011a111c00083f1001216c406b8f5b0c8216bc43c82fb05e602fc71287830ea618ec2e3811e8093000400985b101b2012428a81ff0e6a1312024c001002616c402480d99ed20fc4797832b0526112c5fb87be80931a34000c00900020124103842a809303640098049088e04bc28a858517f5017e223801701823862024c0d92032000410a80130b0a04bc28a84c505ca3acc09e903d00be2ec40248ba6812f27144c7404996fe1c0c32186a100923afc04b413d8a2a161422181611fce25147d6412fa032000410a80130a6a1a0475f81218522263a06cc001008b08ac116400180121614000849b0b5a04f406c851503f207fc022806702420bcc1048e250c76184409781430202099a0a1c2b9005e1e3a097c447098e17340f0837b00520a741be845b00ba04dc1b08bf4824316b417f82d10412083427740d980120364089c2a70581036609e80090002053409085b10b5a126c2c28143098a171c06c8113025e105c1c681411fee256412880c117321d4a097c12f01822fa20a1c2fb05e616b424d85851c4a18ec3088bf30c1a03640894121888e16b424d85851ea20584797824f04aa082c09085c7030a293c8188142829b00047bf813d0b0a002400085ad029a16c408c82af0026106459f8ce51c1e391469481c504d1053675984431ea205847978fad049e03244a2864f007a1ba209ec001093608b428a81ff0e6a0112090c5850b9a19c408fd01b17e5044e11b83de81b316b4105820903b608341a7818118b639941f081b08003000401280d9011b1454223808c81b30094004800101ae4064009800d0b71035e2238f511e5e093c12c82550416023406b84c10af603644ac40d78b8e161417d84b7030900960128588811b161446f84be80ef0e3443c861f00aa1aba000c001081e1622006c7090bf2003429a405384c60982000c001004b14543f684c48003000400985b10832031c012850d1c8a35d4029869104361952012c0c70b62000420c8013098a06bc7228d7500ee076c68f8690800b11ac5c240018002103c0048f511e5e095435540018b62035c09080c70a2a171c0098585098215ec2b7834f000210546ba80751a461a42000c00901ae0484063808d098215bc2c285c70a2a15ec1a781130f06009403a80c7002600143488d5d000235446b1847f05020a3c53a408d81ae13042b785850242031c2e385150af60d3c2e58b410e2201d408f808c8243035c262411f886e1e32089c1130c1d035e00485851d66035c2218f5102c23cbc7d6824f04b203244a2862f0dd1035e06b85150fd9035e06b80130b623db40ed80772092001420a86911ae9035e80c800900b619543f984d10d06134c345408d855e16c420a8d230d22358463f8d4d1ab602340e2819505020992048c2a90b524102004c0910b62002406b8515088e161432f400980120244009814d2032035c2ec865d02421474140834113a9035e21280098012159204bc98f012e0a0451040978a7e0d247aa8ac0809308942908347069201241908791161d01267aa8b22801b0034140828d1fde0acc49086d5122900364c7800d02aa1b5423040098b22024400980970012053402480d7027a145480d85b50e0219b408f413d851a3fbc202876481af01240a680910012406404b8591002616cc380866d01ae145480d811f89021e3a06bc5910b661c2c31e87090bf20a3429a89c71fde1f4c06b84231099035e2c885b30e1217e41ab893b0e1a2452024c0910012111c04b85b101ae0fc447488c905a6048c1388bab00920a043bf40d7801202442e2814d2032025c009878f0b2216cc385863d0e1217e414685350502248448a891b07120dc46218f730a36112c5c8892480af0a045224009812e16440488585023e14540a7901b0012015c5a787010cda12047f3902680af406400483f101223a641b682248013047c80c8097039a011424d800905021f92004c0130b2216cc38180970466047c0e6804509261bdc24d85850a2a053c80d80910e0219b424083731fce0e0c14f800915d61f4c5744009870e0e142c88233002616cc380866d049a1c2c31e87090bf21c0c35086430cca16c411e82e9074608fc0c48e950c6a035c6218057027a4154004429f961a1f4c585423d875608f41388df8839b0dcc0a78091023e14542c280972036004c2c885b30e0219b42408fe720320e9474c81cd05ca0dcc0a780130b2216cc38186a116ee0a7c57587d30c922ba214fc2e5002616442d987030d422ddc0e68373029e024408f85150b0a025c80d87010cda12047f3870b0c7a1c242fc829f0b4a215c558429f812e0b9400985910b66053c0488e99023e14542c2901b0e0219b42408fe706e60abc08c849f036e0a7a0e6c373029e024408f85150b0a025c80d80130b2216cc380866d09023f9c80c81cc853f16442d987090c4e1c0c3508bd907562ddc1ff8ae9053e2baa1ffc591046616cc380866d049a1c2c31e87090bf208f47038de700ba06a42a58b0a839b004c28a81cd074b106c3fd41cd85ca004c2d987030dba1a8428a83a516ee157c1ff8aeb15de3afc0e6850887ff)))) (q (q (q (ReplayFast.packedGroup 6 0x40e02b87708023004410b85750ada170c176810309ca090c2738c228207080c0f082110a82090a008c10105da07041be8011112a069c1ef401185da07041be85c50aea15b42e18f9f12ba080402885eb0206004475785e5028a09f427584cf046215a40e789308383171c1f241a78aea15b40d381c10a8613ac23181e087bf272c44a81a914250f3e743898e879b16142e1880a878f100411e43ab8936167c7a48211062a31ba1d4c4cd01510e966008c4501790e8e3478482812309b4048439187222612124c5970c9609221c8c28114150e260098f98804b009403187be870f16d438a858d15b10a5e14b8978833306640cb8022870b1d64140875686e73fac4464371951a278414d8a06838733641b881cb0386385a1b8ccc7038232da0d6c5e1131900c60b78031037206b21b2c6a502a61bac53c4363894e13840af4361808600f44de415f86ca14441b18361088e161c0af85b90e061b2c1b882e5200a0f021b8c4b51712061c4c78057050e0644456415f8d6e1444223858707e23f6437788790aee0b947f3857f188e057a1b2c361094e067402b828886c70624216853686c30bb41b1435784b212821a0c3410c062c121a7c0ef01e232821a4c3f91d010c66296831906a90bc62c282f0868f29440bd43418c06136219ace430d3a36841e38d9c85d30ba419a834103721bf41e58c88868332ac1e58c86866b1a6c0e281bf17ad03de07b8bcd01e234c207acd43194e0cd424580f519090cd6653861718e50ba617483cb1b0e1f1c645432b81c63e8400b801f04410c966ad8cc301d2366a17fc7b70c3603dc0758c8e827b009c29d813d15190bee5d782fb05fe03ac07b8c8b0382322217fc6631976070466542fb8d3203ac07b8c9485f330e41df42f18a263a3a174c6fd1be10b4e10782111d8d039e3cb8601175e2e740e581c101ce3222166c1a901a234c20a8c5f502a6054453242cb94de20f43d185ff1325014e2d482a900a50aee237853d099a0fb472a42b3857616da14fc5c50876166211ec8cd1d9a3b2a06bc5af047902c611c80b080931714474804901ad0a461c785c50b0e3cb479f428588fa276c66f40098aa2002213bc4bd097e010c35442699dce3eb2133c4490a26407a132c2f105f23892131c7e3050a229a130cbb700160b9418f8b7a84b306440c788f0849b11bc29441db83b61d540c88762847b08e481c42258cb20cda110c6cd06020efa10cca8505ce2a5a0ffc79b09ee39da0edc1931f79073633f82ca81630e6405841b188323da461241af859a3f820cac02108b9028e0518fac804300844bd418b8d7240b20c4c4a70c41042e08589bc830b0b9c1d4418180ae205a0a7c85d051e26da0a4c3bd0c3e0d941dd413d894e04f20a1c43905a5035600f8324815f0e4438d40978b8a3abc028404b8872012c464405780ae000401340958312201a02bc14300ae025427e8501014e02ba04ac0010286015c0a480a70442140c5ea40578292000402b8095095622a40c88281012e291c24b8bff080a1e2204ac057029222a406a814f0286052404a80570b6206440c28281012e08643c484970aba2ffc0598b5707fa28ca0a7c0d5012a015c0a48a23050228bc17383cd084d035602b8149051e0a04412409580ae052400084aa80af05240a181dd055e000438a87030d96076c0c08195029e015c0d8818b0e2a1c242fc87030d9602541ba8f7311120a040c884b501aa0b9405986ef0fea0fc43048a3880af1c5438186cb00ae0a0444e8ccd1485053e5ea81af0e2a1c242fc8281029d06c61408a16835f0a0450e41958302076c38a8703029200040b08281032a06c40c881ae8363228c7e788a4835f1b2c5a88a14832b292c7e78a488303076c0a18511046206041d3810d066a00bc1498f5c830306040ed8143029206c438a87030d96162c04a81af0399025638a87030b1602541408429140628aa0c0c1430292076c0008195030208820cac14303b605240d8854d046200042d88679044208240ca41db982205220e6c2810851062e0c581af850206445a88a2083171c543808e850e1217e42c588c1117e1ccc398890f1f323d6428f8650812b1b2c04a418985020a3c40f4181846215340c083a6829305244ca418582c208c45f1873b04e20954111418184121d840f0415f8f8a0fe420287b88293004c0c0814303ba1c5438187090d961b742fc81af039a263c5c48b51006e05241d0815f132e26647ac851f089e0fcc7f0415f8e2a1c0c3658b890dba125c38485f90309052638a87030d962d443808e850e1217e436e858b0312221439b89971332062c2298f5902be147c4878f990292151c13b8c12839b06bc5cd8161131e3f3c4c841af828606040d7898e836308c479782931fba2fda0c2c185132106be38a87090a2208c477a8fec83131dac0c48f731339065620c8774831326ec1e789a4830b147c37141818002262a0a7ca3f1ee629220a6c2b703ed050e340814d0286053c2ad804f051a1c5438186cb050206445a88920829f050c0a688f10ab6013c38a87030d962d4c4c7414d80021c8a0a1c0010c4102561738094827b0b9c368412f84e20b0208fc20f058103667398658809316142e2838f11d211dc30640458b861e3a000c0011d31009655783fd0f4900262bd86db12b1000600485b100020fc402285c3004a) (ReplayFast.packedGroup 6 0x1704001876d0aca0af443d8775041207420c6c5c102520674001876d0aca122c48e80f5032603ac15c82bd08a611fc10482ff064a0a6c0e7821b12e9056e057891d09160f1407280030eda012c063816501e902be094848b00061db44c483fb015e0f7c0ce891d078a03942b2814500d224340688db7004e26a20a2c48b0b821db44c483fb0aca0f1415e845313521dea057c48b00061db44c481290aca0f1448e80af20a6031c0a2865b0c6e05941fd80690d0e24340a98784815f122c2e080030eda26241fd81290aca0f1448e80e5048a03d405788db057a114c18a82f513520cd40ce8ce3038a3832094c00309160f1448e829f0252056c2248445031a0394122c0c709161db44c483fb078a247407a845313521e74122418d82b6112422280c70b92145c001876d09160f1448e858301ca120c07a415b8916000c3b6812913120fec14f83c50b060c8c2cc89a908de3162094c29f0a2e160c2208c1502b5000e2c18003088204a414f832302b7122c1e28475091104a6116836d000502ce220848b078a24740ce873f0a62144c071802d86320bc422f836f07961162001c0b3005a000c094856509160f1417b815b04ce063405d8d4c831b06343488d61038a31fa133c0030b820af424583c5123a034c07280f482b7122c1e285c1123a1cfc071815b057a03d4069415b8a62247461882670ac902ce01680030252159448e815b1dae167c61880b304cf02ec5d740b3853e3b5c752856f0b820d0c5df848b078a0bdc48e82bd04ce3c7c05983ed1ae5099e7338c3501a6038c07a4245878a11bc6718c7f19261ed406883fe83b7034c05d866318fd056e28b829f005a000c094848b078a056c5df846e82b723640ad41d38412080c0fc415b8aca122c48e8ed70b3e074c425815b09ea05ca0e9c59f0b3a159424583c5123a074c150819104060d041f241d389160f146a78d4d0f6a0fdc1fd8a2682b70f1442583ff0ea206442cd8233092e2d4414786c9070217b2016c0030252170422482a3005a27f414f806d057a386461a8080805b034c2e0856502520a8c48e848b00060f14072802d02b6067405c8a2707f6117c6c490131f8a034415e890b0f5227d20adc18d032209140ed402d833a0f1401682f71a99000e09480c70546160c133844909160f142b282f703a6117c2cc815b00050a8e24583c505ee0f7a133c0c714f61cfc1338c3482b706341514129888a247424583c501ca04a406980d106de166434f412989162474094846b084904a606983fb13d100b60c88722800738042e0848b078a24748298d89023215941578cad005a056c6e282b9057a04a40918dfd0eea37cc68c8dbb0412000c6f5446b88be18ca07ccc9501f236020fac1f50d1d064e0ce8d391a9a03440c943df88be0f7a078c217043623c205bc7ff0e9a260c05b898681df3e240788cbb01de3222078c1c501e21dd415e861281e303c407c8d79057a3632075c0f5057a03aa150c47d041206dc23582a1003201c21ffc74907fe205405c87f8891b11ac116429b91da23bc14d890485d30644173823f0cce19a431182e881d703ac3ba448b97820e42240c6c10172181a23dc29b12c51136278821687fb034c1fe8390886b113442d438f932602d441e40f7871e1fd41a6843481d711f407b847b01d61f8223fcd9f01d2332a23ec82d0f3e07140df8d4688f703dc5e544779b2e37340768cbc880b263c0098b508687127401040338742018c1e28e6301a639e401983431cda2a2c541847b080a39fc1eb8e7c88c3110c37a438984da040210fc21f07110f1e23085be816f02dc1e343498b1e0d22235cc310c29041e09f8106875b17141d64397872e1eaa123c4f9048d119e2d188d488c71714008902e88c3102c24743ab875612747718515206a0f8222ec04f0e2910de13685f2886712645a5436597520d921cec26f16cd0e6e2c28be085d702e41758bd88667379c10882030aa9047e101811e821f3a64087848d034f0584116410f8a66043c21b81a70645043e21b846707360e742178333003e043a1cec39d021d0e6e23384370a4a10cc1cd856b0665114e74f82b91865014e108805288532e1440b44278a4e1c9c38e8dca88471d043e6441ba04612fa20ac43f080e1242207c4cb0ca50a962c282a488033c7438e830c8327243443f886b0326224a185c87d11ae251c0c689be83b7076c185435b8892145c1ad43ff816e02d44a943f9931e004c58c43f3893612f439e80bc87cb353c6ab81bb19010f866008bed017a010c363430b8ed21dbc0c6875c839b110422181808393081c11141c78392071c67381c51c25071e0e581c7196107267238ccf039237da006c58d002600342da4033861600cc1a181cc86b701b41ad43df8b0a202a160cf0505810d9629e8e56860b174470840b3879202cc38780ba82af0d940ab429d8aea0f2424e8c91053a268c18281e108b60bb42a28216853b171419c819e826f04dc14e43c98b0a099e036826700da14545ad83c90a2a16145d88728879305a41e4822b16dd0f2624e858504164024405426984d2294a1e3c153078d0ba6259862b0e8509f64d5903a84d30a044e142018b2a147c7a3418b986a08bc0c582690341062e0c5819c817708043ff80bb130508062a78831016a1e520e0c2e90ee9069e2338567079217720a2c01920c1)) (q (ReplayFast.packedGroup 6 0x93c6708e6f1cb639a46eb8db51c5a022c02e836901da1c5a038c05f046e08e401182d1014a017c11b82390162008c2bc808d05a20bbc13a80d5074e01c2075c27501c70e9c06ac02701c602d2064c055082902c62d780b1071a017c11b823900460b441f5825304be03240108644819308e42bc808c8163161c2bc83b300be102402a83b7026a02c406485cc812b013c04a8e911045032611b8b4c816326f428b809280bf01540358041008600f41b080b30b96102409a809280ab017c02a85050a22032202fc05500d6017c01e80b080bf0154035805f016610242be87c909ee14141c680d50b963cac07583b70c2a0b7c042816881d7015403580b081ab01540358361016101ae1c6851700d6023c01f89bc80bf015405980b1007a035402f87a101c706d461740d580aa02c402180b30812024a058c055016610241c680cf01620f02067c4471d5502ce1c6861f0b96111c1b0889b0bde042a02ac239046e008c0598b5700aa058474c40b589ee04e2059c1690af202d428880cf016610dc2bc863301aa07c402b80d78d7a022206ac113019f10dc05982370472008c2bc863304a20af4010805704460dca064c579016b1be40b240b38a2a08e411b9035004502c601f80c1012502be11c8116814b16bc1c684090bfa17ca049c181044d02263cd8e4e810b015c118879b1c1633847168d711c9e06ec15e838501e6375a03bc4ad11790076238823901ba16bc1358203009202c41048efb04722e3c2d7822d1192005c00e82f5075a12dc3be401d803a40cc28b84da809319d403b80d50b5e007c00b801d014a037438286930112031c042820b055230d439f84bb05ea0124159841508e102261cc8239003e16bc80482a520bd021606e85af0e0a035400b8693011214c413a407781ba007c00e85af010a0c0c81982b50e0a01dc2e38097201230ec10584db17e501de2c380dd0b5e1c14222807701120e6411c84e304d602cc10282a7044609d4067838508ce02bc04940b3857209d4233816a815f15943d6855909fe055a049c78b069e03e2044c3990472035c08084e2810b161406e82390b5e031c33a82f50e0a0c3c75b83b11922025c5f94079809e16e203ac23f0d2a02e40694069970a170c2c2822b0a2a07ec1d182c4809704ac16340038a62012c0168079000615942458069078a0bdc17e88bd042e13fc7308479027a021410c40699dae15bc016800309160f1448e80d300ea30c40348515097a3acc06480e3016501d62e0848b078a000c069802d0aca247437f8eb31eda032407181b701d501a6016848b078a2474618873f01c629ec059404b805a000c025850d1dae23642b7841b17ce3db40cd404b89160f1448e80e50096159448e80a7117a253c4c6819d020a13d40d48332809700b403c856509162474053819d078a0bdc06988bd04b236240688092805b012c044891d0b82122c1e28565000601d476b856f0b3e00b407286c501a622f40db8223057a01a43d6819101de26340d4894e805b2efc810853d099a00b203ac04b088e01d461c83bb097623f203ac0750096022661c86a680eb0084001875a809701d40258ed70ada022448e859f1862122c1e2891d01a6039405940898cee0ee425d86be80eb012c76b82f90ae215bc75c86768097034c0888bbf0b8202bc02580790006159424583c5123a046c1e183bf0b9617242bd8fa10986050c07580f5041203c415e85b70db201d45cb80b5025238247028e0d1a360224701411b8222046c0a2848b078a24748298565015e012c5df814300d21e040c88079068221441fd814e828b01e40b2414380f2122c1e2891d131226a41fd8db701a21fe40a981451bb104a61e286d308a210d2088c91d0222080c24583c5028604a47d0832b077a172c46c4143923a000c2e08111056e118c2988203177e15942c18055077208742e684b7204214f41d441298aca170407580d282230b7c03c820f0f9d03c62c1853102f902be03c80af0872056a057cc39015e000c1dd814300f2056a057c1110c3e3a6c1de4079815e10fc244836d0b8202bc21f848b078a24741c980030aca01e415c82bd08c603c429888c50636108409481c10e7e3e3c3e0412985a616ec23a40f1815e10fc001836d1872052203cc079015f0db424583c5123a0394298848b078a0c6c0d585c1018e000c2b2891d015e034c05d80f5057a3b741508074815f031c001891d015e3db40db80d3016717042b280f5057a0bea057c5c1018e159448e80d30166170406385650916247461880f5015e0b3415e89e307ee076a059c48d01d502be1ff8173035203446ca8d911b1e34340448d92805b02a410181c68007247424583c5015e110407280030a62144c0164003831a1704001876d123a122c1e280af01ca03d415e8565025202cc2c1810506f603c20c6c129015e02cc2e0818d018e18dc48e848b078a0394001876d0aca160c082806906f60af4078c6d7129e03440788d86831b247424583c5015e039409480b300061db42b281610e4201a41788105820a23c2057c48b078a02bc5df847282b73a9476b40af8916000c3b6898907f60f1448e80af0b8a03940ad83df1f8a263c0c68bbf0252000c3b6848b123a063c47788ed071624120c7c129033a122c001876d07f6159448e819300d22434185818f01a20f8c4b741938252) (ReplayFast.packedGroup 6 0x3cac0fb820b025d00b61c68959088e3f245ab80190b0e08c401683010d7a3cac1018084805b09c4015c10117b500a674c84471f92161c28b83c9005208c401e4029871a1e1c03683c90a2e3c2c04040238c6623141e8401d80320074204802d09ad007600c85a71d3209c482140198b0e0e342d7802b0052006400e8055008e008433d401d819e00742c385af00320e340bd80291e56068200ec019003a00a401185c50aea16bc08084eb04aa1a5a011c5c90aea16bc1c683c102ea13aa00ec5c90b8a170c120838d078a0c1c1898eaf2012007403183c1077611c443b83dd0e723c641b785e5020214a4084836b013a067c028816303c221d47bb401d871a00642e48f2b00520c0480485c51d5e0c1c2e18241078a00742388023059e0f741b785e5065214a404c805d028e0dac02881e11e1a3dda011c38d0b5e0fa406e807a803b0e3400c85c91e562d5c02f820504162dba00cc02900aa00ac1c6858700322d5c0198041003a256460383c10fea17240c08023014e035a011c5af044a060401187930d7a1e6c0428e6f0446040a011c4df04b60d1421586bd0f36012200ec041006600645ab802900aa00ac1c685870062007402b802309be0d1421586bd0f36012412d8e4e809335c46708db51cf203a437340238f261e9a00ec033006206cc020802b00322d5c0148055071a161c2228517011e13ec191802301ba01ac0248255069a01b4017801d087901ae0808632806300cc02084c70052015400c8b570b0e150c01884450a2e029c01e4049845200f63d385cc8063015c180803d0a5e1af43cd80851c5a382c72080311a4d01060148055005600645ab838d0082171c2e585170a222e3c1e083bd09260b941f882750d7a393c3cd85b90e061b2c25788bc808300645ab805500821114223816b030209d4165404180aa161c5fe403986a62562019c0330c6600a402a80468067006402a838d00660104288900b00710106014805500560104023c34b05d901062d785870f7a2e3a01cc959012900ce00c8b570052015401585af071a161c27b82ed171e1ef401384cd12b214f473c81810f350066014802b0b5e0e342c380410b8e2e3c00c817f0066129400d85110a2e1854108802713fe13340e38564806700ac02085c70a22145c0148055071a161c52a86050d7a22f42b2803300ae1e6c4c981911c1500ce02085170a2200a41c6802b0b8e161c52a860500aa1af45c7842d04ea06040444019803200cc27481c90ac900ce014802705be00a401580410b8e2e3c2d780550a2e144400c81df0b9607cc01c8b41024602d429e84f704ba09d4167805703ce00ca01cc587044a00e402b8275016900e629e826903ce103c46980a9020609d200cc587071a16bc01580290082171c5c7804700aa145c0d285cb0de608741dd83dd05ba1e8400c83d7007227fc2918049085a088c0c082628093144428b84f7044601c446588cf11d6113c0ff40478de605fc27184a480730e342d7802b00aa00a402085c70a2e2e3c2e585870de608741dd83dd0032411c135803909460c5a019cddd006634aa01cc047004602fc04a40198b0e1bcc00c80c1007212940c084e3208e09ac145804784160532020c06b00de01040248077008e008c05f80a102160e3422282d706aa0f5c2184047808200ac0238b8f00de161c25183b50c1501de02085af008e0e342c383b507d501be0158047008216bc2c383b5072d011e02080490052015412083c506f611541b78037008e01dc16489bd022a1ce40848b55013a18942f4816f02e201bc1be40778b8a0ce4017821300a2154c3d34049805616bc1c683b707d60b4418b8049012e1cac8044049871a161c5c7874f085a0122020c029005616bc1c6858701ba01dc020807b0d120c04011818304e6017a03dc5c500f602ba03bc07701ba042c04580c280ef03741c686a707b2029403b86f9015f0404777802e80ef00a401585af0b0e26f4036822506f6115403b82ec814b030422380dd005200ac2d7838d0b0e171431d8395085e1fbc17080cb030607f204ac1810515022e222835e80d700e44de402980521e3c7554029820201ac2038055078a022c017829d0052067c028852303c2024e09b808d84261d7a045c29d0b8a14546c183368053040401780290bd6078412b836f00ba17142e182410652026413a82b9026e21d47bb836b08e214a2035c5c90aea0a742e285c300560e342c386470776184401781010fe2095c3b3809708e21f0c783405f8092030a02ac4090b5e3b5a015c57d00be4164015806b00be08e41c6840901662e7c44d402b80d6017c11c85790b5e0e342c3808b12b20654046802b00ae03aa015c08d00d6022c1c6805f12b208e42c385790b5e065408c806300aa038c1298275055e135435e879b1bae382c670802b1b690236035808b00aa08dc11c838d00be256406080230b0e15e42d7819500c61a9c1ee83d71d6e1e84189834b00e2023413a84d5170a1e6c0f3853d1cf102363d884231c9901c602b82750f62034a035c05f047208dc0358070811708dc0498187034202cc1f88095044d01ae0358c070046030c16c835c80e3017c02a8239046e15f40358c070046030c171833f065a02ba02fc055047208dc2bc805f201e008c04682ef05a203240388437078a008426a805701aa1e6c35e825304a2))) (q (q (ReplayFast.packedGroup 6 0x40538217174e1c5438485f91ee2014414080491311007645e8fa90026406410b8025131e008c144822d00020072011cfa9131e406410b85850a2a3aac6ef8565132a087c0118978804b22f480c821705022854012828d1f52004c79c822d000205847e78938804b3aac28a8281142a406410b85851d32008e6ef8fa9002605847e78ba6801b006438186cb17120b943808e850e1217e436e83a100c60e44011800d042d008e5c4851f1ee208040d7401d82c20472006c02501a500265d480270006003424285c305720af476382d3041a059400484ed05be16742c185c3097612e400e82d503f6328c2c0400980060034242859d004e0ae40b28ec7041a09b40f282d3057a160c2e1856501a6088c00e8f8d06760f4c00480230a2a07d40fd40238b3a160c01f889f00ca00ec0ea401d8b3a102402282911f99003606d8c328013170c0174001855600242d8812f04560002004c2a9004e000403485a90be10006013805b05560002002c49b005a1b1c25e4001800200342ef820700ad00061168005004e000400685c31dc61cfc00482a9170a112c08b801d088e11b409d8752803b009c00085b114f6008c0a584b100e604b2004c02700021cfc0c3800d0052002480c801c80530014013800100261cfc0068585022e00a4223813b083e01941d7838d07fa01b2014c005004e000439f8187001a16142e1801d0a720d1c02f8b64803b004c7b585b90e061c2438585f90c7a00a400e82168053199403a82330849008e0098f6b0bce0f9a006c22d006a009c0148001001a161400284431bbe08bc01189ff170e176c7974035834e0032014c027182e003611680130b4e009c00680670b52169400282af02320f34212835113f61a54014898f02aa00e41418969006a25aa01cc8f911ee0c841a44029802600e41408233051a0e0c5f78920801b16941a88027045a0f34006402382621ebc09a4005804e01ac08785b10052013c1e685d90046004c35a8a7b000a104c070806f00ba0152037c04f002601ac2d88023021e0f34002841300db16c413d404f80d6043c2d8841900d6031c2d8806d00de3594138804f1ae901be03580ba80db043c7b540298b0a170c014800080d7170c03586fb000101ae79684390736170c03588c911d212ec37c906280d716c42e1806d0fea12ec37c806a80db16c4087806d079a105c002c005010501b679684390736418a035c10f05ea178c20b404b8b0a126c275804b07b500fe01f806480cf143418e822c80cb170c79f405f9dc61cfc1cf405d85020fd400c87030cca061c350807501a6158c791869480b70f3411640579e5e08b202ac6990ed900764c4885702a9006600c804f0039006602a80190b11015602785b900aa18a402b8469009e16e41f884610851015e027871500aa16e402b84030ef1015e0278715134e013c38a8a7300ab01540278f6b0b710156027871500b61efc2dc405388f6265200fc8bd01ba062406980ab013e007c00b80bb044210241c740518e3e283a012c02500a2129c013805500a626544c7845d0b161c0c1fc82e506ae015c0c0836302ed015e36e849702da1ac411887fc80ab009402881cd009e015402684a7004e0e1c38189951306263c4c686190a4e2604287870680ab129c013804f070e1c0474287030dba1b2c0298995131e26345c48f1d1de60b94225831f00c614ac1c88457130d014e012804d83221592012c4a7004e013c026802500a501462538027009e061c028804d00a71c0c1c34051830e00962538027009e0134381845d00f20ff43df802502be2d5c282805e809b1b2c2028b511d0d012e1838c3b0bca40242f5819f04ae07841b7804b021204fc046404b9dee024a024c9af1321006e1188be3009604043478c530035011e173819105d215842b184b31b5a0612020cc3103a500f62f98409000609ba01cc28d06cd00ce215826d00a500c61408a0c805f0364198402d8b562e8a015c02b16ce2f742de85a11752029c07280308057047c01e80030b7a15b42c1802b005a07c42e6848716ce029c2d08ba91f2a0cbc15d402d96ce047c2de856f014e06f464880fe8057029c5b38ba9099a0d92014c43b0561008e0878f68803b0ff42dc401b8b0e06c2003c4470b0e00a4015801b088e001c01185ab026601b41c6895916ae007400c8039206603dc16d80df08e219aa014d0510059008e828801904e2111c2c3802b20a2007408083a70169001e828801900661be400d801d00320e340118407076e008c2e2856d07de115408485c502320c1c1ee83d71d5e17941b78007020e18e422d8065064d008e2e2856d00fa00bc77c82ad07d20db4238401b888e006c0938123005215cc01140298036049c05f80c100320e342c3802d005216ac3ef8101028208ec0bc818303fa00ce28a824a805300b4014801b024600645d5801d006314f404380d2805b00641384029803602fc016401b8052007c00d802d821a045a00dc38d12b200a417984fb0036007c7ec8b570032161c01687b3128a1a12016cb57005213ec223838d12b20bcc1728fc90032007445e82170c422b94188879b009a09a2014ce99071a25642238fc9003200a40168031060200cc0cb8199097202b41388101028206dc01ecbb50ac900ce28a8e1d03f2049410582be8063006474c8029005a0e342238fc900ce) (ReplayFast.packedGroup 6 0x400180170812159400a8191094e160c00e85c9020200641bd401d9d32000400380150d7e006c224801d056e155c00fc5650322085c27f828100a2382a00dc0010b06001c5d886bf089200742538021066e006a00ec00116ce004a00dc0011d32000c00b8409094e067461a8a7b000e1afc3cc80d30aca006c00e82b71dde083c073401d8e760b1410b81ef09fe1934300401b80023a6400386bf089215940078583057a0ae40fa80df16b208240ea83710385006615c818a802f000474c801501a6000c00780070b060e44208801717621be41f6824c802f003c4b981e3051e034441f83e3103100560698e990002000c00789951312253c00a840907220e2c4b14015802600040078e991312253c00a8983132a000c1f880070b06014c00b8bb1130e09f40bb82610b11005e4c480d30ffe02ec063815302ca34fa00ac995094e034c00085650b3e001c0298963046a005405b80171d3900564c1859701a6000400183f1000e160c5d88987089e09f4359801513ee17dc0bb84a901fa124c0a580cd08920bb40518600802f00040018983094e034c1f887ff0176031c05b815308760bf40bb80fb1a8235b40e582bd1abd00562278014801f00240078f0300020e74007c00f003200040018007002e0c7420840198002009c00383f2802f00240d5400f80260004013835916ce08440074013801206b2007c00100061674013803d0aca170c003858307c230041d2849b079a03140ae80bb002500365a287fe80133aac004800d0b12001c0078e9917c608c40b0801b0581003e000826d1d31002600684c70012005c0008217099a159427c801d04da003c143800d0002131c00b80090a7a133410b856509f20074136800704863fc42c18a6b00322ec4012401d86ca0002006c009098e007429e84cd0486001c0008dcf0002001c7f8801f003a085c00b8023001a009437c8029150e2a04541898114fa126422783830c7e337a014c00100060fc400484c7099a085c00b8029156e2b042278f55050900a610b849900522ac412385648053126431884331312289c36f8383168500965358a6314ca18c452e400d801a005a011c0071e9a000200fc009098e00742668217002e001c000858313da00644f0801f1fe227a43188bb113cd007e03f8462803b005c00380011e9a007c4f3801d0896113c22b89e90722110c33e401d8002001c2c48f4d003e279c00b801d0a4e159480c88bd09ea12542c98b8103b20c842f58fc513c1007e00b801d0a4e000426385890aca406445e84f5000e01047a681a903d6109c1be84010462298c7f8844f14c9007600084c70b12159480c88bd000e01047a689ed156e06a41be83a715320e0c13c898e8033085c00b8589079222f4226835a802f00245d340158706175a004ce990002009c80c82170b86001c2c180030aca13e400483c7081a3f9c01980bb018e0b4c00a81a280130024003831d1d5500260008eab0122001c0008583176240ac01383cd0002009c16980092032085c2b284f901a600640d480171b9a03cc65e40198002000c1f880272032085c2ce894f13d2278c24089e0802f0b4c0d480151df211da00ac1a91ab1004e15b8bae801f25e414b86f0801b0a641bb8564800f3a640008003000e003c28a8517131e2a1c45e85650026103454c800d01a5004e00085c70b96003c62982170a2a22f400385170aca13fc4c78191150e07742c18ac105020dd41478e0b19c207b40f886b91c72390469381d700c1003e0038120801b02e402340078b96171c000800f000e085c6298506800f003c2e58007004e0e6c2834007801e001c28f8ffa800f003c00380130aca005414184ff05022654478894f00a6165c28b8235111e092400681b9056e084c7234015801e172c2e388bd118a141a009c0010056141c007c565001e172c2e38013042e13fc45e88c50b11004e00085cb0b8e314c2c4400f800e00042e585c7001e085c80c890118a622f40098565033a0d5c00a8b6701a6006415e8caf0446082400e8d5101d2362c07280df1756005c7bc801e803b148c02c40198b96171c6299019033a000c2c180190b96171c00e40158002000c003800f042e15942e585c718a640640ce88bd06ae37ec5a886c90c3a004c2c180d3002a006400ec2b703d237fc3e88e1303ca0c1200cc2c5041e088a00ac565057a32bc6fa81bf061a284a009d019004e004c3a6400f8b96171c00788c50991004e1468938801f003c0138a1a801f258c00788bd0b8e172c462862c801f001c4e58565092e147c2cb8013001e0a4c2ea888f06121c640c886cb0dba26043308b888027147c28b825916a21b2c3768f9d1225003e2b28519001b165c2e58001001a2604009800f08963af419e81668027125c28f800311c2345c0bb840d0dc9003e4c0831f0642261c217852b06fe05dc00a400d8b2e125c28f853f0b96064466686ad0ee63f1c36486cb051e0c7c22585ed0dda0dfc20e8549085e085441a87911e5e2ac2003cbdd000300040038eaa80033ea4000818900321c0c36584a7004e004c3a68adf009a2d42003c01d00023ea40c480190e061b2c00983cf16a22e2401b82e50b161c242fc86dd0b121b0c4c081771fa2001c0068217001e15dc1d3401d80023ea41e784970b16026c2b24001879e3aac7d4801d0b1222f400983c91d32)) (q (ReplayFast.packedGroup 4 0x13744e54009800a00240068ad90002170c00385831fce06aa006c005000e00040068464801700040028009000e2634005874d001b3e941f9400b800a000400583910816000c5dc400b800200140058983081a000c74c400b8016253c2e78001000e160c029896301a608d41bc82950cde261c3508bb10019002e0008005000e09fc4bc896309e60e247f84005801e000400283891d31001600280070df23aaa002c3e700160014232400b9392004400a8031002a16240098005117a003c0008b670a62159413680d307e202e43e5823d008e0c7c0ac81510016297200acbb3001e00045ee8978800b00240d6800116ce0004298800700022fb40078c01008600442d185830822005412882650009005624d80150366095434b8276802b150c0254011800e00042c18bb11d55003e0008e9900060fc4009859f001e001c2c18011117a0b0c6008bed0936106c05e82e5075641441ea86c7002a26544c4898300a609f44c385c5053e3cfa00ac0011d32004c00888bd000e2fb4600818705ca0b0c069800307e20bac0008013002222f40038bed07564144146849b0836300405e86c712560f2440d40119d56000474c8003002e10242b280150322129c003801900221afc00d8449003e155c118869e802300441bd84631e3e2edc0ce40199d32) (ReplayFast.packedGroup 1 0xb05023aac00280011d32000c205839101a6103400480070b06110c7f3816117622824506838908ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27742 : (runProg 6 (evenMask 217) (s27742,get4 s27742 0) p27742).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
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
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h64 h68 h76 h84 h87 h90 h93 h100 h104 h116 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s27742 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4941 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u87 (R u71 Z1158 71) 87),(R (R (R Z5509 u36 36) u93 93) u100 100),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2255,(R Z6456 u28 28),Z2255,Z2255⟩,⟨Z3351,Z7542,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z5074 u84 84) u90 90) u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5655 u36 36) u100 100),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6745 u68 68),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3633⟩,⟨⟨Z609,(R (R Z5204 u90 90) u117 117),Z609,Z609⟩,⟨(R Z1761 u100 100),(R Z5798 u117 117),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2681,(R Z6896 u104 104),Z2681,Z2681⟩,Z3858⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5352 u36 36) u90 90) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u57 Z2086 57),Z6136,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2964 121),(R Z7200 u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4816 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4974 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1201,(R (R Z5538 u93 93) u117 117),Z1201,Z1201⟩,⟨(R (R Z2316 u46 46) u61 61),Z6532,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3415,(R (R Z7595 u28 28) u116 116),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5110 u84 84) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1577 u23 23),(R (R Z5672 u36 36) u100 100),(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨(R u121 Z2547 121),(R (R Z6791 u68 68) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3708⟩,⟨⟨(R u30 Z669 30),(R (R Z5231 u93 93) u117 117),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1879,Z5842,Z1879,Z1879⟩,⟨Z2828,(R Z6980 u116 116),Z2828,Z2828⟩,Z3886⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5377 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2136,Z6220,Z2136,Z2136⟩,⟨(R u121 Z3047 121),Z7245,(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R (R (R Z4846 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5002,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1341,(R Z5567 u93 93),Z1341,Z1341⟩,⟨(R u126 Z2388 126),Z6628,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3489,(R (R Z7725 u104 104) u116 116),Z3489,Z3489⟩⟩,⟨⟨Z484,(R Z5145 u84 84),Z484,Z484⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R (R Z5689 u36 36) u100 100) u117 117),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2610 u116 116),(R Z6818 u68 68),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3759⟩,⟨⟨(R u7 Z719 7),Z5271,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1931,(R Z5972 u68 68),Z1931,Z1931⟩,⟨Z2885,Z7074,Z2885,Z2885⟩,Z4707⟩,⟨⟨Z977,(R Z5409 u90 90),Z977,Z977⟩,⟨Z2187,(R Z6288 u116 116),Z2187,Z2187⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7393 u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,(R Z4882 u76 76)⟩⟩,⟨⟨⟨Z268,Z5041,Z268,Z268⟩,⟨Z1388,(R (R Z5589 u36 36) u100 100),Z1388,Z1388⟩,⟨Z2426,(R Z6712 u116 116),Z2426,Z2426⟩,⟨Z3550,(R Z7813 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),(R (R Z5187 u84 84) u117 117),(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨(R u65 Z1704 65),(R (R Z5705 u36 36) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2658,(R (R (R Z6876 u68 68) u104 104) u116 116),Z2658,Z2658⟩,Z3806⟩,⟨⟨Z800,(R (R Z5327 u90 90) u93 93),Z800,Z800⟩,⟨(R u7 Z1981 7),Z6032,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2946 57),Z7124,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4767 u76 76) u84 84)⟩,⟨⟨(R u30 Z1078 30),(R (R Z5443 u36 36) u100 100),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2230,(R Z6364 u28 28),Z2230,Z2230⟩,⟨(R Z3260 u128 128),(R Z7491 u28 28),(R Z3260 u128 128),(R Z3260 u128 128)⟩,(R (R Z4917 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4947 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u87 (R u71 Z1167 71) 87),(R (R (R Z5522 u36 36) u93 93) u100 100),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2271,(R Z6476 u104 104),Z2271,Z2271⟩,⟨Z3357,(R Z7558 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5660 u36 36) u100 100),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z6751 u68 68),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3645⟩,⟨⟨Z623,(R (R Z5210 u36 36) u100 100),Z623,Z623⟩,⟨Z1779,Z5817,Z1779,Z1779⟩,⟨(R (R Z2741 u54 54) u61 61),Z6900,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3862⟩,⟨⟨Z866,(R (R (R Z5356 u36 36) u90 90) u100 100),Z866,Z866⟩,⟨(R u57 Z2095 57),Z6160,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3018,Z7211,Z3018,Z3018⟩,(R (R Z4825 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4985,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1207 u23 23),(R Z5546 u93 93),(R Z1207 u23 23),(R Z1207 u23 23)⟩,⟨Z2332,(R Z6568 u28 28),Z2332,Z2332⟩,⟨Z3427,(R Z7621 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5114 u84 84) u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1586,(R (R (R Z5676 u36 36) u100 100) u117 117),Z1586,Z1586⟩,⟨Z2563,(R (R Z6796 u28 28) u68 68),Z2563,Z2563⟩,Z3715⟩,⟨⟨Z689,(R (R Z5247 u36 36) u100 100),Z689,Z689⟩,⟨Z1895,Z5860,Z1895,Z1895⟩,⟨Z2837,(R Z7032 u116 116),Z2837,Z2837⟩,(R Z4121 u84 84)⟩,⟨⟨Z926,(R Z5382 u90 90),Z926,Z926⟩,⟨(R (R Z2161 u46 46) u58 58),Z6240,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3057 121),Z7261,(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4857 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5013,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1363 u28 28),(R (R Z5573 u93 93) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2394 126),Z6652,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3503,(R (R Z7752 u28 28) u116 116),Z3503,Z3503⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5169 u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1659,(R (R Z5693 u36 36) u100 100),Z1659,Z1659⟩,⟨Z2618,(R Z6832 u68 68),Z2618,Z2618⟩,Z3775⟩,⟨⟨(R u7 Z725 7),(R Z5307 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5988 u68 68),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7084,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R Z4736 u76 76)⟩,⟨⟨Z986,(R Z5416 u90 90),Z986,Z986⟩,⟨Z2196,Z6304,Z2196,Z2196⟩,⟨(R u126 Z3198 126),Z7412,(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4888 u76 76)⟩⟩,⟨⟨⟨Z291,(R (R Z5057 u84 84) u90 90),Z291,Z291⟩,⟨Z1392,(R (R Z5593 u36 36) u100 100),Z1392,Z1392⟩,⟨Z2433,(R Z6720 u68 68),Z2433,Z2433⟩,⟨Z3569,(R (R Z7825 u104 104) u116 116),Z3569,Z3569⟩⟩,⟨⟨Z548,(R Z5191 u84 84),Z548,Z548⟩,⟨Z1730,Z5727,Z1730,Z1730⟩,⟨(R Z2662 u116 116),Z6884,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3825⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u79 79),(R (R Z5331 u90 90) u93 93),(R (R (R Z809 u72 72) u76 76) u79 79),(R (R (R Z809 u72 72) u76 76) u79 79)⟩,⟨(R u7 Z1990 7),Z6056,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2950 121),Z7146,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4778 u76 76)⟩,⟨⟨Z1103,(R (R Z5447 u36 36) u100 100),Z1103,Z1103⟩,⟨Z2238,Z6404,Z2238,Z2238⟩,⟨Z3319,Z7500,Z3319,Z3319⟩,Z4926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4951 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u87 (R u71 Z1174 71) 87),(R (R (R Z5526 u36 36) u93 93) u100 100),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z6496 u28 28),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3376,(R Z7564 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5090 u36 36) u84 84) u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5664 u36 36) u100 100),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z6757 u68 68),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3665⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z5222 u93 93),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1791,Z5822,Z1791,Z1791⟩,⟨(R u126 Z2813 126),Z6906,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3868⟩,⟨⟨Z879,(R (R (R Z5360 u36 36) u90 90) u100 100),Z879,Z879⟩,⟨(R u121 Z2117 121),Z6180,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3022 57),Z7220,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4837 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4992 u36 36) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1223,(R Z5556 u93 93),Z1223,Z1223⟩,⟨Z2344,Z6588,Z2344,Z2344⟩,⟨Z3443,(R Z7628 u116 116),Z3443,Z3443⟩⟩,⟨⟨Z436,(R (R (R Z5128 u36 36) u84 84) u100 100),Z436,Z436⟩,⟨(R u30 Z1608 30),(R (R Z5680 u36 36) u100 100),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6805 u68 68),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3733⟩,⟨⟨(R Z702 u94 94),(R (R Z5253 u36 36) u100 100),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1919 u69 69) u103 103),Z5868,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R Z2849 u23 23),Z7040,(R Z2849 u23 23),(R Z2849 u23 23)⟩,(R Z4145 u84 84)⟩,⟨⟨(R Z943 u23 23),(R (R Z5393 u90 90) u117 117),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z2171,(R Z6256 u28 28),Z2171,Z2171⟩,⟨Z3071,(R Z7270 u116 116),Z3071,Z3071⟩,(R Z4865 u76 76)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z5018,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1369,(R Z5578 u93 93),Z1369,Z1369⟩,⟨Z2407,Z6672,Z2407,Z2407⟩,⟨Z3519,(R Z7763 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z503,(R Z5178 u84 84),Z503,Z503⟩,⟨(R u65 Z1689 65),(R (R Z5697 u36 36) u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2632,(R (R Z6844 u28 28) u68 68),Z2632,Z2632⟩,Z3782⟩,⟨⟨Z770,(R Z5316 u90 90),Z770,Z770⟩,⟨Z1968,(R Z6004 u68 68),Z1968,Z1968⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z7093 u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,(R (R Z4747 u76 76) u117 117)⟩,⟨⟨Z1041,(R Z5423 u93 93),Z1041,Z1041⟩,⟨Z2212,Z6328,Z2212,Z2212⟩,⟨Z3231,(R Z7449 u28 28),Z3231,Z3231⟩,(R Z4903 u76 76)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z5064 u84 84),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5597 u36 36) u100 100),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2451 u79 79) u103 103),(R Z6731 u68 68),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3575,(R Z7838 u116 116),Z3575,Z3575⟩⟩,⟨⟨Z555,(R (R (R Z5196 u36 36) u90 90) u100 100),Z555,Z555⟩,⟨Z1744,Z5759,Z1744,Z1744⟩,⟨Z2667,Z6888,Z2667,Z2667⟩,Z3829⟩,⟨⟨(R u1 Z817 1),(R (R Z5335 u90 90) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1996 7),Z6100,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2956 121),(R (R Z7165 u104 104) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4794 u76 76) u90 90)⟩,⟨⟨Z1115,(R (R Z5452 u36 36) u100 100),Z1115,Z1115⟩,⟨Z2242,Z6424,Z2242,Z2242⟩,⟨Z3324,Z7515,Z3324,Z3324⟩,Z4932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4967 u36 36) u93 93) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1194,(R (R (R Z5530 u36 36) u93 93) u100 100),Z1194,Z1194⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z6516 u104 104),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3385,Z7581,Z3385,Z3385⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5105 u84 84) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1560,(R (R (R Z5668 u36 36) u100 100) u117 117),Z1560,Z1560⟩,⟨(R u57 Z2518 57),(R Z6780 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3690⟩,⟨⟨Z652,(R Z5227 u93 93),Z652,Z652⟩,⟨(R (R Z1815 u67 67) u100 100),Z5831,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R Z2821 u117 117),Z6955,(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z3882⟩,⟨⟨Z909,(R Z5370 u90 90),Z909,Z909⟩,⟨(R u121 Z2125 121),Z6200,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3033 57),Z7227,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R (R Z4841 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4997 u36 36) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u121 Z1277 121),(R (R Z5562 u93 93) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2380 126),Z6604,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3449,(R (R Z7680 u104 104) u116 116),Z3449,Z3449⟩⟩,⟨⟨Z456,(R (R (R (R Z5134 u36 36) u84 84) u100 100) u117 117),Z456,Z456⟩,⟨Z1638,(R (R Z5684 u36 36) u100 100),Z1638,Z1638⟩,⟨Z2596,(R Z6811 u68 68),Z2596,Z2596⟩,Z3739⟩,⟨⟨(R u7 Z710 7),(R (R Z5257 u36 36) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z5956 u68 68),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u87 Z2860 87),Z7049,(R u87 Z2860 87),(R u87 Z2860 87)⟩,(R Z4295 u90 90)⟩,⟨⟨Z971,(R (R Z5399 u90 90) u117 117),Z971,Z971⟩,⟨Z2180,Z6272,Z2180,Z2180⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7288 u116 116),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,(R (R Z4872 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5032 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1374,(R (R Z5583 u93 93) u117 117),Z1374,Z1374⟩,⟨Z2415,Z6692,Z2415,Z2415⟩,⟨Z3525,(R Z7774 u116 116),Z3525,Z3525⟩⟩,⟨⟨Z518,(R (R Z5183 u84 84) u117 117),Z518,Z518⟩,⟨(R u65 Z1698 65),(R (R Z5701 u36 36) u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2652,(R (R Z6854 u68 68) u116 116),Z2652,Z2652⟩,Z3789⟩,⟨⟨Z777,(R Z5321 u90 90),Z777,Z777⟩,⟨(R Z1973 u104 104),(R Z6020 u68 68),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z2939 57),(R Z7105 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R (R Z4754 u76 76) u84 84) u93 93)⟩,⟨⟨(R Z1049 u23 23),(R Z5428 u93 93),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2222,Z6348,Z2222,Z2222⟩,⟨(R (R Z3235 u61 61) u64 64),Z7483,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,(R Z4910 u84 84)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z5070 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u30 Z1450 30),Z5635,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2459,(R Z6737 u68 68),Z2459,Z2459⟩,⟨Z3611,(R (R Z7848 u104 104) u116 116),Z3611,Z3611⟩⟩,⟨⟨Z564,(R Z5200 u90 90),Z564,Z564⟩,⟨Z1757,Z5772,Z1757,Z1757⟩,⟨Z2673,Z6892,Z2673,Z2673⟩,Z3837⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5340 u36 36) u90 90) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z2053 u36 36),Z6116,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z2960 121),Z7189,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4798 u76 76) u90 90)⟩,⟨⟨(R Z1124 u94 94),Z5487,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2248,Z6440,Z2248,Z2248⟩,⟨Z3335,(R Z7523 u28 28),Z3335,Z3335⟩,(R Z4937 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4942 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u87 (R u71 Z1161 71) 87),(R Z5511 u93 93),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2258,Z6460,Z2258,Z2258⟩,⟨Z3352,Z7543,Z3352,Z3352⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R (R (R (R Z5076 u36 36) u84 84) u90 90) u100 100),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5656 u36 36) u100 100),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2484,(R (R Z6746 u68 68) u116 116),Z2484,Z2484⟩,Z3635⟩,⟨⟨Z615,(R Z5205 u90 90),Z615,Z615⟩,⟨(R Z1762 u100 100),Z5801,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2684,Z6897,Z2684,Z2684⟩,Z3859⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5353 u36 36) u90 90) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u57 Z2089 57),Z6144,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7202,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4818 u76 76) u93 93)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4975 u93 93) u117 117),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z1203 u23 23),(R Z5541 u93 93),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6536 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3422,(R Z7596 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1578 u23 23),(R (R Z5673 u36 36) u100 100),(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨(R u121 Z2548 121),(R Z6793 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3710⟩,⟨⟨Z679,(R Z5232 u93 93),Z679,Z679⟩,⟨Z1885,(R Z5847 u117 117),Z1885,Z1885⟩,⟨Z2830,Z6988,Z2830,Z2830⟩,(R (R Z3979 u76 76) u84 84)⟩,⟨⟨(R Z915 u90 90),(R (R Z5378 u90 90) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2145,Z6224,Z2145,Z2145⟩,⟨(R u121 Z3048 121),(R Z7253 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R (R Z4847 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5007,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1352,(R (R Z5568 u93 93) u117 117),Z1352,Z1352⟩,⟨(R u126 Z2390 126),Z6632,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3498,Z7727,Z3498,Z3498⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5146 u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5690 u36 36) u100 100),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2611,(R Z6825 u68 68),Z2611,Z2611⟩,Z3760⟩,⟨⟨(R u7 Z720 7),Z5278,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1937,(R Z5976 u68 68),Z1937,Z1937⟩,⟨Z2888,Z7078,Z2888,Z2888⟩,(R (R Z4733 u76 76) u84 84)⟩,⟨⟨Z980,(R Z5410 u90 90),Z980,Z980⟩,⟨Z2188,Z6292,Z2188,Z2188⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7398,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R Z4883 u76 76)⟩⟩,⟨⟨⟨Z269,Z5050,Z269,Z269⟩,⟨Z1389,(R (R Z5590 u36 36) u100 100),Z1389,Z1389⟩,⟨Z2427,(R Z6713 u68 68),Z2427,Z2427⟩,⟨Z3551,(R Z7817 u116 116),Z3551,Z3551⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z5188 u84 84) u117 117),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1706,(R (R Z5706 u36 36) u100 100),Z1706,Z1706⟩,⟨Z2659,(R Z6878 u68 68),Z2659,Z2659⟩,Z3822⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R (R Z5328 u36 36) u90 90) u93 93) u100 100),(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,⟨(R u7 Z1984 7),Z6036,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2947 57),(R Z7126 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4768 u76 76) u90 90)⟩,⟨⟨Z1079,(R (R Z5444 u36 36) u100 100),Z1079,Z1079⟩,⟨Z2233,Z6368,Z2233,Z2233⟩,⟨(R Z3261 u128 128),Z7494,(R Z3261 u128 128),(R Z3261 u128 128)⟩,(R Z4919 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4948 u90 90) u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u87 (R u71 Z1169 71) 87),(R (R (R Z5523 u36 36) u93 93) u100 100),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2274,Z6480,Z2274,Z2274⟩,⟨Z3372,(R (R Z7559 u104 104) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z5085 u84 84) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5661 u36 36) u100 100),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R Z2503 u128 128),(R Z6753 u68 68),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3649⟩,⟨⟨Z625,Z5212,Z625,Z625⟩,⟨(R Z1787 u36 36),Z5818,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6903,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3863⟩,⟨⟨Z868,(R (R (R Z5357 u36 36) u90 90) u100 100),Z868,Z868⟩,⟨(R u57 Z2099 57),Z6168,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3019 57),(R Z7213 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4829 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4988,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z1210 87),(R (R Z5547 u93 93) u117 117),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨Z2334,Z6576,Z2334,Z2334⟩,⟨Z3428,Z7622,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5115 u36 36) u84 84) u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u87 Z1588 87),(R (R Z5677 u36 36) u100 100),(R u87 Z1588 87),(R u87 Z1588 87)⟩,⟨Z2570,(R Z6799 u68 68),Z2570,Z2570⟩,Z3716⟩,⟨⟨Z693,(R (R Z5248 u36 36) u100 100),Z693,Z693⟩,⟨Z1897,(R Z5864 u117 117),Z1897,Z1897⟩,⟨Z2839,(R Z7036 u116 116),Z2839,Z2839⟩,(R Z4123 u84 84)⟩,⟨⟨(R Z938 u23 23),(R (R Z5386 u90 90) u117 117),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6244,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z3058 121),Z7266,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4862 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5015,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1364 u28 28),(R Z5574 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2401,(R Z6656 u104 104),Z2401,Z2401⟩,⟨Z3505,(R Z7753 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5170 u84 84),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u1 Z1663 1),(R (R (R Z5694 u36 36) u100 100) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2619,(R Z6835 u68 68),Z2619,Z2619⟩,Z3776⟩,⟨⟨Z758,(R Z5309 u117 117),Z758,Z758⟩,⟨Z1956,(R (R Z5992 u28 28) u68 68),Z1956,Z1956⟩,⟨(R (R Z2904 u54 54) u64 64),Z7088,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R (R (R Z4739 u36 36) u76 76) u100 100)⟩,⟨⟨Z989,(R (R (R Z5419 u36 36) u93 93) u100 100),Z989,Z989⟩,⟨Z2198,Z6308,Z2198,Z2198⟩,⟨(R u126 Z3207 126),Z7419,(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R (R Z4894 u76 76) u117 117)⟩⟩,⟨⟨⟨Z292,(R Z5058 u84 84),Z292,Z292⟩,⟨Z1393,(R (R (R Z5594 u36 36) u100 100) u117 117),Z1393,Z1393⟩,⟨Z2439,(R Z6723 u68 68),Z2439,Z2439⟩,⟨Z3570,(R Z7828 u116 116),Z3570,Z3570⟩⟩,⟨⟨Z550,(R Z5192 u84 84),Z550,Z550⟩,⟨(R Z1734 u36 36),(R Z5728 u117 117),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2663 u116 116),Z6885,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3826⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R (R Z5332 u90 90) u93 93),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨(R u7 Z1992 7),Z6060,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2952 121),(R Z7147 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4784 u76 76) u90 90)⟩,⟨⟨Z1108,(R (R Z5448 u36 36) u100 100),Z1108,Z1108⟩,⟨Z2239,Z6408,Z2239,Z2239⟩,⟨Z3320,Z7508,Z3320,Z3320⟩,Z4927⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4954 u36 36) u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u87 (R u71 Z1175 71) 87),(R (R (R Z5527 u36 36) u93 93) u100 100),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R Z2291 u76 76),Z6500,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3378,(R Z7566 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z343 7),(R Z5096 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1553,(R (R Z5665 u36 36) u100 100),Z1553,Z1553⟩,⟨Z2507,(R Z6760 u68 68),Z2507,Z2507⟩,Z3670⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z5223 u36 36) u93 93) u100 100),(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨Z1805,Z5827,Z1805,Z1805⟩,⟨(R u126 Z2815 126),Z6909,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3875⟩,⟨⟨Z882,(R (R (R Z5361 u36 36) u90 90) u100 100),Z882,Z882⟩,⟨(R u121 Z2119 121),Z6184,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3029 57),(R Z7222 u104 104),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R (R Z4838 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4993 u36 36) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u57 Z1239 57),(R Z5558 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2345,Z6592,Z2345,Z2345⟩,⟨Z3445,(R Z7632 u116 116),Z3445,Z3445⟩⟩,⟨⟨Z440,(R (R (R Z5130 u36 36) u84 84) u100 100),Z440,Z440⟩,⟨(R u30 Z1609 30),(R (R Z5681 u36 36) u100 100),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6807 u68 68),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3735⟩,⟨⟨(R Z703 u94 94),(R (R (R Z5254 u36 36) u100 100) u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R Z5869 u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R Z2850 u23 23),Z7042,(R Z2850 u23 23),(R Z2850 u23 23)⟩,(R Z4147 u84 84)⟩,⟨⟨Z958,(R Z5394 u90 90),Z958,Z958⟩,⟨Z2173,Z6260,Z2173,Z2173⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7278 u104 104),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,(R Z4866 u76 76)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5021,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1370,(R Z5579 u93 93),Z1370,Z1370⟩,⟨Z2409,(R Z6676 u104 104),Z2409,Z2409⟩,⟨Z3521,(R (R Z7764 u28 28) u116 116),Z3521,Z3521⟩⟩,⟨⟨Z514,(R Z5180 u84 84),Z514,Z514⟩,⟨(R u65 Z1692 65),(R (R (R Z5698 u36 36) u100 100) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2634,(R (R (R Z6846 u28 28) u68 68) u116 116),Z2634,Z2634⟩,Z3784⟩,⟨⟨Z771,(R Z5317 u90 90),Z771,Z771⟩,⟨Z1969,(R Z6008 u68 68),Z1969,Z1969⟩,⟨(R (R Z2928 u104 104) u128 128),Z7096,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,(R Z4748 u76 76)⟩,⟨⟨(R Z1044 u23 23),(R Z5424 u93 93),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2216,(R Z6332 u104 104),Z2216,Z2216⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7451 u28 28) u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R Z4904 u84 84)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z5065 u84 84),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5616,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2452 u79 79) u103 103),(R Z6733 u68 68),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3579,(R Z7842 u116 116),Z3579,Z3579⟩⟩,⟨⟨Z557,(R Z5197 u90 90),Z557,Z557⟩,⟨Z1746,Z5765,Z1746,Z1746⟩,⟨Z2668,Z6889,Z2668,Z2668⟩,Z3830⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1997 7),Z6104,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2957 121),Z7167,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R (R Z4795 u76 76) u90 90) u117 117)⟩,⟨⟨Z1118,(R (R Z5453 u36 36) u100 100),Z1118,Z1118⟩,⟨Z2243,Z6428,Z2243,Z2243⟩,⟨Z3326,Z7518,Z3326,Z3326⟩,(R Z4933 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4969 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1195,(R (R (R Z5531 u36 36) u93 93) u100 100),Z1195,Z1195⟩,⟨Z2295,Z6520,Z2295,Z2295⟩,⟨Z3386,Z7584,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5107 u84 84) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1566,(R (R Z5669 u36 36) u100 100),Z1566,Z1566⟩,⟨(R u121 Z2535 121),(R Z6782 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3691⟩,⟨⟨Z653,(R Z5228 u93 93),Z653,Z653⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),(R Z5832 u117 117),(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨Z2825,Z6956,Z2825,Z2825⟩,Z3883⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5372 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u121 Z2126 121),Z6208,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3034 57),Z7234,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R (R Z4842 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4999 u36 36) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5563 u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u126 Z2382 126),(R Z6612 u104 104),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3469,(R (R Z7695 u28 28) u116 116),Z3469,Z3469⟩⟩,⟨⟨Z459,(R (R (R Z5135 u36 36) u84 84) u100 100),Z459,Z459⟩,⟨Z1640,(R (R Z5685 u36 36) u100 100),Z1640,Z1640⟩,⟨Z2605,(R Z6814 u68 68),Z2605,Z2605⟩,Z3754⟩,⟨⟨(R u7 Z713 7),Z5267,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1924,(R Z5960 u68 68),Z1924,Z1924⟩,⟨(R u87 Z2869 87),(R Z7051 u116 116),(R u87 Z2869 87),(R u87 Z2869 87)⟩,(R Z4403 u93 93)⟩,⟨⟨Z973,(R Z5400 u90 90),Z973,Z973⟩,⟨Z2183,(R Z6276 u104 104),Z2183,Z2183⟩,⟨(R (R Z3118 u116 116) u128 128),Z7316,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,(R Z4875 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5035,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1375,(R Z5585 u93 93),Z1375,Z1375⟩,⟨Z2417,Z6700,Z2417,Z2417⟩,⟨Z3545,(R (R Z7789 u104 104) u116 116),Z3545,Z3545⟩⟩,⟨⟨Z519,(R Z5184 u84 84),Z519,Z519⟩,⟨(R u65 Z1700 65),(R (R (R Z5702 u36 36) u100 100) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2655,(R Z6857 u68 68),Z2655,Z2655⟩,Z3801⟩,⟨⟨Z779,(R Z5322 u90 90),Z779,Z779⟩,⟨(R Z1974 u104 104),(R (R Z6024 u68 68) u116 116),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z2940 57),Z7114,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R (R (R Z4756 u36 36) u76 76) u84 84) u100 100)⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z5430 u93 93),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z2223,Z6352,Z2223,Z2223⟩,⟨Z3256,(R Z7484 u116 116),Z3256,Z3256⟩,(R Z4911 u84 84)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z5071 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u30 Z1453 30),(R Z5649 u117 117),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨Z2463,(R (R Z6738 u28 28) u68 68),Z2463,Z2463⟩,⟨Z3613,(R Z7849 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R Z572 u28 28),(R Z5201 u90 90),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1758,Z5787,Z1758,Z1758⟩,⟨Z2675,Z6893,Z2675,Z2675⟩,Z3839⟩,⟨⟨(R u65 Z847 65),(R Z5342 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2054,Z6120,Z2054,Z2054⟩,⟨(R u121 Z2961 121),Z7191,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R (R Z4801 u36 36) u76 76) u100 100)⟩,⟨⟨(R Z1126 u94 94),Z5502,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2249,(R Z6444 u116 116),Z2249,Z2249⟩,⟨Z3337,(R (R Z7529 u28 28) u116 116),Z3337,Z3337⟩,(R (R Z4938 u90 90) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4945 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u87 (R u71 Z1163 71) 87),(R Z5518 u93 93),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2261,Z6468,Z2261,Z2261⟩,⟨Z3353,Z7549,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5077 u84 84) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5658 u36 36) u100 100),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2487,(R Z6749 u68 68),Z2487,Z2487⟩,Z3642⟩,⟨⟨Z620,(R Z5207 u90 90),Z620,Z620⟩,⟨(R Z1764 u100 100),Z5806,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2735,Z6898,Z2735,Z2735⟩,Z3860⟩,⟨⟨Z859,(R (R (R Z5354 u36 36) u90 90) u100 100),Z859,Z859⟩,⟨(R u57 Z2091 57),Z6148,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7203,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4821 u76 76) u93 93)⟩⟩,⟨⟨⟨Z35,(R Z4978 u93 93),Z35,Z35⟩,⟨(R Z1205 u23 23),(R Z5542 u93 93),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6554 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3424,(R Z7603 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5112 u84 84) u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1579 u23 23),(R (R Z5674 u36 36) u100 100),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨(R Z2556 u117 117),(R Z6794 u68 68),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3712⟩,⟨⟨Z680,(R Z5234 u93 93),Z680,Z680⟩,⟨Z1888,Z5854,Z1888,Z1888⟩,⟨Z2833,(R Z6990 u116 116),Z2833,Z2833⟩,(R Z4051 u84 84)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5379 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6232,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z3055 121),(R (R Z7255 u28 28) u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R (R Z4848 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5008 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1358,(R Z5569 u93 93),Z1358,Z1358⟩,⟨(R u126 Z2391 126),(R Z6636 u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3500,(R Z7728 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R Z488 u76 76),(R Z5167 u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5691 u36 36) u100 100),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R Z2612 u116 116),(R (R Z6829 u28 28) u68 68),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3762⟩,⟨⟨(R u7 Z722 7),Z5280,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5980 u68 68),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2897,(R Z7080 u116 116),Z2897,Z2897⟩,(R Z4734 u76 76)⟩,⟨⟨Z982,(R (R Z5413 u90 90) u117 117),Z982,Z982⟩,⟨Z2189,Z6296,Z2189,Z2189⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7407,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R (R Z4885 u76 76) u117 117)⟩⟩,⟨⟨⟨Z270,(R Z5053 u117 117),Z270,Z270⟩,⟨Z1390,(R (R Z5591 u36 36) u100 100),Z1390,Z1390⟩,⟨Z2428,(R Z6717 u68 68),Z2428,Z2428⟩,⟨Z3564,(R Z7821 u116 116),Z3564,Z3564⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),(R (R Z5189 u84 84) u117 117),(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨Z1712,(R (R Z5707 u36 36) u100 100),Z1712,Z1712⟩,⟨(R Z2660 u116 116),(R (R Z6879 u68 68) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3823⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),(R (R Z5329 u90 90) u93 93),(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,⟨(R u7 Z1986 7),Z6048,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7133 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R (R Z4772 u36 36) u76 76) u100 100)⟩,⟨⟨Z1082,(R (R Z5445 u36 36) u100 100),Z1082,Z1082⟩,⟨Z2236,Z6376,Z2236,Z2236⟩,⟨Z3317,Z7497,Z3317,Z3317⟩,(R Z4921 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4949 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u87 (R u71 Z1171 71) 87),(R (R (R Z5524 u36 36) u93 93) u100 100),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2280,Z6484,Z2280,Z2280⟩,⟨Z3373,Z7561,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z5086 u84 84) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5662 u36 36) u100 100),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R Z2504 u104 104) u128 128),(R (R Z6754 u28 28) u68 68),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3651⟩,⟨⟨Z632,Z5216,Z632,Z632⟩,⟨(R Z1788 u36 36),(R Z5819 u117 117),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u126 Z2809 126),Z6904,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3864⟩,⟨⟨Z875,(R (R (R Z5358 u36 36) u90 90) u100 100),Z875,Z875⟩,⟨(R u121 Z2112 121),Z6172,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3020 57),Z7216,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4832 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4989,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z1212 87),(R Z5548 u93 93),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2336,Z6580,Z2336,Z2336⟩,⟨Z3430,(R (R Z7625 u104 104) u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5123 u84 84) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1602 u79 79) u93 93),(R (R Z5678 u36 36) u100 100),(R (R Z1602 u79 79) u93 93),(R (R Z1602 u79 79) u93 93)⟩,⟨Z2576,(R Z6802 u68 68),Z2576,Z2576⟩,Z3718⟩,⟨⟨(R Z699 u94 94),(R (R Z5250 u36 36) u100 100),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1902,Z5866,Z1902,Z1902⟩,⟨Z2842,Z7038,Z2842,Z2842⟩,(R (R Z4125 u84 84) u90 90)⟩,⟨⟨(R Z940 u23 23),(R Z5387 u90 90),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z2164,Z6248,Z2164,Z2164⟩,⟨(R u121 Z3059 121),(R Z7267 u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4863 u76 76)⟩⟩,⟨⟨⟨Z158,Z5016,Z158,Z158⟩,⟨(R Z1365 u28 28),(R Z5576 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2402,Z6660,Z2402,Z2402⟩,⟨Z3506,(R (R Z7757 u28 28) u116 116),Z3506,Z3506⟩⟩,⟨⟨Z493,(R Z5171 u84 84),Z493,Z493⟩,⟨(R u1 Z1666 1),(R (R Z5695 u36 36) u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2620,(R (R Z6837 u68 68) u116 116),Z2620,Z2620⟩,Z3778⟩,⟨⟨Z762,(R (R Z5313 u90 90) u93 93),Z762,Z762⟩,⟨Z1957,(R Z5996 u68 68),Z1957,Z1957⟩,⟨Z2908,Z7091,Z2908,Z2908⟩,(R Z4745 u76 76)⟩,⟨⟨Z1023,(R Z5420 u93 93),Z1023,Z1023⟩,⟨Z2202,Z6316,Z2202,Z2202⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z7421 u116 116),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,(R (R Z4899 u76 76) u117 117)⟩⟩,⟨⟨⟨Z293,(R (R Z5059 u84 84) u93 93),Z293,Z293⟩,⟨Z1427,(R (R Z5595 u36 36) u100 100),Z1427,Z1427⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z6725 u68 68),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3572,(R Z7832 u116 116),Z3572,Z3572⟩⟩,⟨⟨Z551,(R Z5193 u90 90),Z551,Z551⟩,⟨(R Z1735 u36 36),Z5729,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2664 u116 116),Z6886,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3827⟩,⟨⟨Z811,(R (R Z5333 u90 90) u93 93),Z811,Z811⟩,⟨(R u7 Z1993 7),Z6068,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2954 121),(R Z7150 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R (R (R Z4787 u36 36) u76 76) u90 90) u100 100)⟩,⟨⟨Z1109,(R (R (R Z5450 u36 36) u100 100) u117 117),Z1109,Z1109⟩,⟨Z2240,(R Z6412 u28 28),Z2240,Z2240⟩,⟨Z3321,(R Z7510 u116 116),Z3321,Z3321⟩,Z4929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4956,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1182,(R (R (R (R Z5528 u36 36) u93 93) u100 100) u117 117),Z1182,Z1182⟩,⟨(R (R Z2292 u76 76) u100 100),Z6508,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3382,(R Z7578 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R (R Z5103 u36 36) u84 84) u93 93) u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1554,(R (R Z5666 u36 36) u100 100),Z1554,Z1554⟩,⟨(R u57 Z2509 57),(R (R Z6762 u68 68) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3672⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R Z5224 u93 93),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),(R Z5828 u117 117),(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨(R u126 Z2816 126),Z6911,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3880⟩,⟨⟨Z885,(R (R (R Z5362 u36 36) u90 90) u100 100),Z885,Z885⟩,⟨(R u121 Z2121 121),Z6188,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3030 57),Z7223,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R (R Z4839 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4994 u36 36) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u57 Z1248 57),(R Z5559 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2346,(R Z6596 u116 116),Z2346,Z2346⟩,⟨Z3446,Z7639,Z3446,Z3446⟩⟩,⟨⟨Z452,(R (R (R Z5132 u36 36) u84 84) u100 100),Z452,Z452⟩,⟨Z1614,(R (R Z5682 u36 36) u100 100),Z1614,Z1614⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z6808 u28 28) u68 68),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3737⟩,⟨⟨(R Z704 u94 94),(R (R Z5255 u36 36) u100 100),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),(R Z5871 u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨Z2856,(R Z7043 u28 28),Z2856,Z2856⟩,(R Z4171 u84 84)⟩,⟨⟨(R u87 Z961 87),(R Z5396 u90 90),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z2175,Z6264,Z2175,Z2175⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z7285 u104 104) u116 116),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R Z4868 u76 76)⟩⟩,⟨⟨⟨(R Z166 u36 36),Z5022,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1372,(R Z5580 u93 93),Z1372,Z1372⟩,⟨Z2412,(R Z6680 u104 104),Z2412,Z2412⟩,⟨Z3522,(R Z7767 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z515,(R Z5181 u84 84),Z515,Z515⟩,⟨(R u65 Z1694 65),(R (R Z5699 u36 36) u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2635,(R (R Z6847 u28 28) u68 68),Z2635,Z2635⟩,Z3786⟩,⟨⟨Z773,(R Z5319 u90 90),Z773,Z773⟩,⟨(R Z1971 u104 104),(R (R Z6012 u68 68) u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z7103,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,(R (R Z4751 u76 76) u84 84)⟩,⟨⟨(R Z1046 u23 23),(R Z5426 u93 93),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2217,Z6336,Z2217,Z2217⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7452 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R (R Z4905 u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R Z5068 u84 84),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5631,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2453 u79 79) u103 103),(R Z6734 u68 68),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3609,(R (R Z7844 u104 104) u116 116),Z3609,Z3609⟩⟩,⟨⟨Z559,(R Z5198 u90 90),Z559,Z559⟩,⟨Z1755,Z5768,Z1755,Z1755⟩,⟨Z2670,Z6890,Z2670,Z2670⟩,Z3833⟩,⟨⟨(R u65 Z840 65),(R (R Z5337 u90 90) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2044,Z6108,Z2044,Z2044⟩,⟨(R u121 Z2958 121),(R Z7168 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4796 u76 76) u90 90)⟩,⟨⟨Z1121,Z5470,Z1121,Z1121⟩,⟨Z2245,(R Z6432 u104 104),Z2245,Z2245⟩,⟨Z3328,(R Z7520 u116 116),Z3328,Z3328⟩,Z4934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4972 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1198,(R Z5536 u93 93),Z1198,Z1198⟩,⟨Z2306,Z6524,Z2306,Z2306⟩,⟨Z3388,(R Z7586 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5108 u84 84) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1569,(R (R Z5670 u36 36) u100 100),Z1569,Z1569⟩,⟨(R u121 Z2541 121),(R (R Z6783 u28 28) u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3696⟩,⟨⟨(R u30 Z658 30),(R Z5229 u93 93),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z5834 u117 117),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2826,(R Z6957 u116 116),Z2826,Z2826⟩,Z3884⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5375 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u121 Z2128 121),Z6212,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3045 121),Z7241,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R (R (R Z4843 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5000 u36 36) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u30 Z1305 30),(R Z5565 u93 93),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u126 Z2384 126),Z6614,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3471,(R Z7703 u116 116),Z3471,Z3471⟩⟩,⟨⟨Z461,(R (R (R Z5136 u36 36) u84 84) u100 100),Z461,Z461⟩,⟨Z1649,(R (R Z5686 u36 36) u100 100),Z1649,Z1649⟩,⟨(R Z2607 u116 116),(R (R Z6816 u68 68) u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3756⟩,⟨⟨(R u7 Z714 7),Z5268,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1925,(R Z5964 u68 68),Z1925,Z1925⟩,⟨(R (R Z2872 u103 103) u117 117),Z7071,(R (R Z2872 u103 103) u117 117),(R (R Z2872 u103 103) u117 117)⟩,Z4603⟩,⟨⟨Z974,(R (R Z5404 u90 90) u117 117),Z974,Z974⟩,⟨Z2185,Z6280,Z2185,Z2185⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7375 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,(R Z4876 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5036,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1376,(R (R Z5587 u36 36) u100 100),Z1376,Z1376⟩,⟨Z2418,(R Z6704 u116 116),Z2418,Z2418⟩,⟨Z3546,(R Z7808 u104 104),Z3546,Z3546⟩⟩,⟨⟨Z535,(R Z5185 u84 84),Z535,Z535⟩,⟨(R u65 Z1701 65),(R (R (R Z5703 u36 36) u100 100) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2656,(R (R Z6858 u68 68) u104 104),Z2656,Z2656⟩,Z3803⟩,⟨⟨Z782,(R (R Z5323 u90 90) u117 117),Z782,Z782⟩,⟨Z1975,(R Z6028 u68 68),Z1975,Z1975⟩,⟨(R u57 Z2941 57),(R Z7116 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4762 u76 76) u84 84)⟩,⟨⟨Z1076,(R (R Z5431 u36 36) u100 100),Z1076,Z1076⟩,⟨Z2224,Z6356,Z2224,Z2224⟩,⟨(R Z3258 u128 128),(R Z7488 u116 116),(R Z3258 u128 128),(R Z3258 u128 128)⟩,(R Z4914 u84 84)⟩⟩,⟨⟨⟨(R u7 Z308 7),(R Z5072 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1461,(R (R Z5653 u36 36) u100 100),Z1461,Z1461⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6739 u68 68),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3620,(R Z7851 u116 116),Z3620,Z3620⟩⟩,⟨⟨Z599,(R Z5202 u90 90),Z599,Z599⟩,⟨(R Z1759 u100 100),Z5790,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2677,Z6894,Z2677,Z2677⟩,Z3840⟩,⟨⟨(R u65 Z851 65),(R (R Z5348 u90 90) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z2055 u36 36),Z6124,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z2962 121),(R Z7192 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4803 u76 76)⟩,⟨⟨(R Z1127 u94 94),(R Z5505 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2252,Z6448,Z2252,Z2252⟩,⟨Z3339,Z7535,Z3339,Z3339⟩,(R Z4939 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4946 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u87 (R u71 Z1165 71) 87),(R (R (R Z5521 u36 36) u93 93) u100 100),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2269,Z6472,Z2269,Z2269⟩,⟨Z3355,(R Z7555 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5081 u84 84) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R (R Z5659 u36 36) u100 100) u117 117),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2493,(R Z6750 u68 68),Z2493,Z2493⟩,Z3644⟩,⟨⟨Z621,(R Z5208 u93 93),Z621,Z621⟩,⟨Z1765,Z5810,Z1765,Z1765⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6899 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3861⟩,⟨⟨Z864,(R (R (R Z5355 u36 36) u90 90) u100 100),Z864,Z864⟩,⟨(R u57 Z2093 57),(R Z6152 u104 104),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7204,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R (R Z4822 u76 76) u93 93) u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4979 u36 36) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1206 u23 23),(R Z5544 u93 93),(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨Z2323,(R Z6560 u28 28),Z2323,Z2323⟩,⟨Z3425,Z7612,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5113 u84 84) u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u87 Z1584 87),(R (R Z5675 u36 36) u100 100),(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨Z2560,(R Z6795 u68 68),Z2560,Z2560⟩,Z3713⟩,⟨⟨Z683,(R (R Z5235 u36 36) u100 100),Z683,Z683⟩,⟨Z1893,Z5855,Z1893,Z1893⟩,⟨Z2836,(R (R Z7029 u104 104) u116 116),Z2836,Z2836⟩,(R Z4105 u117 117)⟩,⟨⟨Z917,(R Z5381 u90 90),Z917,Z917⟩,⟨(R (R Z2159 u46 46) u58 58),Z6236,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z3056 121),(R Z7256 u28 28),(R u121 Z3056 121),(R u121 Z3056 121)⟩,(R Z4856 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5012,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1359,(R Z5571 u93 93),Z1359,Z1359⟩,⟨(R u126 Z2393 126),Z6644,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3501,(R Z7732 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z5168 u84 84) u117 117),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5692 u36 36) u100 100),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2613,(R Z6830 u68 68),Z2613,Z2613⟩,Z3763⟩,⟨⟨(R u7 Z723 7),Z5302,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5984 u68 68),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7082,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R (R Z4735 u76 76) u90 90)⟩,⟨⟨Z983,(R (R Z5414 u90 90) u117 117),Z983,Z983⟩,⟨Z2194,Z6300,Z2194,Z2194⟩,⟨(R u126 Z3197 126),(R Z7409 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4886 u76 76)⟩⟩,⟨⟨⟨Z290,Z5055,Z290,Z290⟩,⟨Z1391,(R (R Z5592 u36 36) u100 100),Z1391,Z1391⟩,⟨Z2430,(R Z6719 u68 68),Z2430,Z2430⟩,⟨Z3568,Z7822,Z3568,Z3568⟩⟩,⟨⟨Z547,(R Z5190 u84 84),Z547,Z547⟩,⟨Z1729,Z5714,Z1729,Z1729⟩,⟨(R Z2661 u116 116),(R (R Z6883 u68 68) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3824⟩,⟨⟨(R (R Z808 u72 72) u79 79),(R (R Z5330 u90 90) u93 93),(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨(R u7 Z1987 7),Z6052,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2949 121),Z7141,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4774 u76 76)⟩,⟨⟨Z1088,(R (R Z5446 u36 36) u100 100),Z1088,Z1088⟩,⟨Z2237,Z6400,Z2237,Z2237⟩,⟨Z3318,(R Z7499 u116 116),Z3318,Z3318⟩,(R Z4923 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4950 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u87 (R u71 Z1172 71) 87),(R (R (R Z5525 u36 36) u93 93) u100 100),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R Z2289 u100 100),Z6492,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3375,(R Z7562 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z5087 u84 84) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5663 u36 36) u100 100),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z6755 u68 68),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3663⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),Z5221,(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨(R Z1790 u36 36),Z5820,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u126 Z2812 126),Z6905,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3866⟩,⟨⟨Z877,(R (R (R (R Z5359 u36 36) u90 90) u100 100) u117 117),Z877,Z877⟩,⟨(R u121 Z2115 121),Z6176,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3021 57),Z7219,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4835 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4991 u36 36) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 Z1217 87),(R Z5550 u93 93),(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨Z2342,(R Z6584 u104 104),Z2342,Z2342⟩,⟨Z3439,Z7627,Z3439,Z3439⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5127 u36 36) u84 84) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1606,(R (R Z5679 u36 36) u100 100),Z1606,Z1606⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z6804 u68 68) u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3719⟩,⟨⟨(R Z701 u94 94),(R (R Z5252 u36 36) u100 100),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R Z1918 u103 103) u117 117),Z5867,(R (R Z1918 u103 103) u117 117),(R (R Z1918 u103 103) u117 117)⟩,⟨(R Z2848 u23 23),Z7039,(R Z2848 u23 23),(R Z2848 u23 23)⟩,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨(R Z942 u23 23),(R Z5389 u90 90),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z2166,Z6252,Z2166,Z2166⟩,⟨(R u121 Z3060 121),Z7268,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R (R Z4864 u76 76) u117 117)⟩⟩,⟨⟨⟨Z162,(R Z5017 u117 117),Z162,Z162⟩,⟨Z1368,(R (R Z5577 u93 93) u117 117),Z1368,Z1368⟩,⟨Z2404,Z6664,Z2404,Z2404⟩,⟨Z3517,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3517,Z3517⟩⟩,⟨⟨Z499,(R Z5176 u84 84),Z499,Z499⟩,⟨(R u1 Z1672 1),(R (R Z5696 u36 36) u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2623,(R Z6838 u68 68),Z2623,Z2623⟩,Z3780⟩,⟨⟨Z765,(R (R (R Z5315 u36 36) u90 90) u100 100),Z765,Z765⟩,⟨Z1960,(R Z6000 u68 68),Z1960,Z1960⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),Z7092,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩,(R Z4746 u76 76)⟩,⟨⟨Z1032,(R Z5421 u93 93),Z1032,Z1032⟩,⟨Z2207,Z6324,Z2207,Z2207⟩,⟨Z3211,(R Z7442 u116 116),Z3211,Z3211⟩,(R Z4901 u76 76)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R (R Z5061 u36 36) u84 84) u100 100),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5596 u36 36) u100 100),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2450 u79 79),(R (R Z6726 u68 68) u104 104),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3574,(R (R Z7835 u104 104) u116 116),Z3574,Z3574⟩⟩,⟨⟨Z553,(R (R Z5194 u90 90) u93 93),Z553,Z553⟩,⟨Z1743,Z5731,Z1743,Z1743⟩,⟨Z2665,Z6887,Z2665,Z2665⟩,Z3828⟩,⟨⟨(R u1 Z814 1),(R (R Z5334 u90 90) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1995 7),(R Z6084 u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2955 121),(R Z7158 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4793 u76 76) u90 90)⟩,⟨⟨Z1114,(R (R Z5451 u36 36) u100 100),Z1114,Z1114⟩,⟨Z2241,Z6416,Z2241,Z2241⟩,⟨Z3322,(R Z7512 u28 28),Z3322,Z3322⟩,Z4931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4966 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1193,(R (R (R Z5529 u36 36) u93 93) u100 100),Z1193,Z1193⟩,⟨(R (R Z2293 u76 76) u100 100),Z6512,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3384,Z7579,Z3384,Z3384⟩⟩,⟨⟨Z387,(R (R Z5104 u84 84) u93 93),Z387,Z387⟩,⟨Z1557,(R (R Z5667 u36 36) u100 100),Z1557,Z1557⟩,⟨(R u57 Z2512 57),(R Z6779 u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3689⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),(R Z5225 u93 93),(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z5829,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨(R u126 Z2818 126),(R Z6912 u104 104),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3881⟩,⟨⟨Z897,(R Z5366 u90 90),Z897,Z897⟩,⟨(R u121 Z2123 121),Z6192,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3031 57),(R Z7225 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R (R Z4840 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4995 u36 36) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u121 Z1276 121),(R Z5561 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2377 126),Z6600,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3447,(R Z7641 u116 116),Z3447,Z3447⟩⟩,⟨⟨Z453,(R (R (R Z5133 u36 36) u84 84) u100 100),Z453,Z453⟩,⟨Z1637,(R (R (R Z5683 u36 36) u100 100) u117 117),Z1637,Z1637⟩,⟨Z2592,(R Z6809 u68 68),Z2592,Z2592⟩,Z3738⟩,⟨⟨(R u7 Z707 7),(R (R Z5256 u36 36) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1922 u69 69) u117 117),Z5872,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u87 Z2858 87),Z7044,(R u87 Z2858 87),(R u87 Z2858 87)⟩,(R Z4269 u90 90)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5397 u90 90),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2177,Z6268,Z2177,Z2177⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7287,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R Z4869 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5029,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1373,(R (R Z5581 u93 93) u117 117),Z1373,Z1373⟩,⟨Z2413,(R Z6688 u104 104),Z2413,Z2413⟩,⟨Z3524,(R (R Z7768 u28 28) u116 116),Z3524,Z3524⟩⟩,⟨⟨Z517,(R Z5182 u84 84),Z517,Z517⟩,⟨(R u65 Z1695 65),(R (R Z5700 u36 36) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2651,(R Z6852 u68 68),Z2651,Z2651⟩,Z3787⟩,⟨⟨Z774,(R Z5320 u90 90),Z774,Z774⟩,⟨(R Z1972 u104 104),(R Z6016 u68 68),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),Z7104,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩,(R (R (R Z4752 u76 76) u84 84) u90 90)⟩,⟨⟨(R Z1047 u23 23),(R (R Z5427 u93 93) u117 117),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z2220,Z6340,Z2220,Z2220⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7481 u104 104) u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R (R (R Z4909 u36 36) u84 84) u100 100)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z5069 u84 84) u117 117),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u30 Z1449 30),Z5632,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2454,(R Z6735 u68 68),Z2454,Z2454⟩,⟨Z3610,(R (R Z7846 u104 104) u116 116),Z3610,Z3610⟩⟩,⟨⟨Z561,(R Z5199 u90 90),Z561,Z561⟩,⟨Z1756,Z5771,Z1756,Z1756⟩,⟨Z2671,(R Z6891 u28 28),Z2671,Z2671⟩,Z3835⟩,⟨⟨(R u65 Z843 65),(R (R Z5339 u90 90) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z2052 u36 36),Z6112,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z2959 121),Z7188,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4797 u76 76) u90 90)⟩,⟨⟨(R Z1123 u94 94),(R Z5484 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2246,Z6436,Z2246,Z2246⟩,⟨Z3333,Z7521,Z3333,Z3333⟩,Z4936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4973 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1200,(R Z5537 u93 93),Z1200,Z1200⟩,⟨Z2310,(R Z6528 u116 116),Z2310,Z2310⟩,⟨Z3390,(R Z7590 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5109 u84 84) u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1574 u23 23),(R (R Z5671 u36 36) u100 100),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R u121 Z2542 121),(R Z6789 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3707⟩,⟨⟨(R u30 Z664 30),(R Z5230 u93 93),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1871,Z5836,Z1871,Z1871⟩,⟨Z2827,Z6978,Z2827,Z2827⟩,Z3885⟩,⟨⟨(R Z913 u84 84),(R Z5376 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2131,(R Z6216 u104 104),Z2131,Z2131⟩,⟨(R u121 Z3046 121),Z7244,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R (R (R Z4845 u36 36) u76 76) u100 100) u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5001 u36 36) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5566 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u126 Z2386 126),Z6620,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3472,Z7715,Z3472,Z3472⟩⟩,⟨⟨Z473,(R (R Z5144 u84 84) u117 117),Z473,Z473⟩,⟨(R Z1653 u94 94),(R (R Z5688 u36 36) u100 100),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2608 u116 116),(R Z6817 u68 68),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3757⟩,⟨⟨(R u7 Z716 7),Z5270,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1928,(R Z5968 u68 68),Z1928,Z1928⟩,⟨Z2878,(R Z7072 u28 28),Z2878,Z2878⟩,Z4645⟩,⟨⟨Z976,(R Z5407 u90 90),Z976,Z976⟩,⟨Z2186,Z6284,Z2186,Z2186⟩,⟨(R Z3120 u128 128),Z7392,(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R Z4881 u76 76)⟩⟩,⟨⟨⟨Z247,Z5039,Z247,Z247⟩,⟨Z1381,(R (R Z5588 u36 36) u100 100),Z1381,Z1381⟩,⟨Z2425,Z6708,Z2425,Z2425⟩,⟨Z3547,(R (R Z7810 u104 104) u116 116),Z3547,Z3547⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R Z5186 u84 84),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨(R u65 Z1703 65),(R (R (R Z5704 u36 36) u100 100) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2657,(R (R Z6869 u68 68) u104 104),Z2657,Z2657⟩,Z3805⟩,⟨⟨Z783,(R Z5324 u90 90),Z783,Z783⟩,⟨(R Z1976 u104 104),Z6030,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z2945 57),Z7120,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R (R Z4764 u76 76) u84 84) u117 117)⟩,⟨⟨Z1077,(R Z5439 u117 117),Z1077,Z1077⟩,⟨Z2226,Z6360,Z2226,Z2226⟩,⟨(R Z3259 u128 128),Z7490,(R Z3259 u128 128),(R Z3259 u128 128)⟩,(R Z4915 u84 84)⟩⟩,⟨⟨⟨(R u7 Z311 7),(R (R Z5073 u84 84) u90 90),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z5654 u36 36) u100 100),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6744 u68 68),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3632,(R Z7852 u116 116),Z3632,Z3632⟩⟩,⟨⟨Z602,(R Z5203 u90 90),Z602,Z602⟩,⟨(R Z1760 u100 100),Z5796,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2679,Z6895,Z2679,Z2679⟩,Z3854⟩,⟨⟨(R u65 Z853 65),(R Z5350 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2083,Z6128,Z2083,Z2083⟩,⟨(R u121 Z2963 121),Z7198,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R (R (R Z4814 u36 36) u76 76) u93 93) u100 100)⟩,⟨⟨(R Z1128 u94 94),Z5507,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2254,Z6452,Z2254,Z2254⟩,⟨Z3341,(R Z7537 u116 116),Z3341,Z3341⟩,(R (R (R Z4940 u36 36) u90 90) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27742 ok27742)
