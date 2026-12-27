import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s24270 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1080980466318344203) (lf 155653) (lf 155653)) (node (lf 12013887651) (lf 1917114) (lf 12013887651) (lf 12013887651)) (node (lf 56630151028807) (lf 828750301761896460) (lf 56630151028807) (lf 56630151028807)) (lf 1080995317913796814)) (node (node (lf 1695889) (lf 9150503878454858579992) (lf 1695889) (lf 1695889)) (node (lf 24741897609229) (lf 8855473099850629562452) (lf 24741897609229) (lf 24741897609229)) (node (lf 114362968211596) (lf 720658410730946582) (lf 114362968211596) (lf 114362968211596)) (lf 3260687)) (node (node (lf 10256524826167014998022) (lf 9150611967044938924060) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 20669964324) (lf 12349243412) (lf 20669964324) (lf 20669964324)) (node (lf 117112149942421) (lf 792721502327144480) (lf 117112149942421) (lf 117112149942421)) (lf 3244369)) (node (node (lf 10537361557) (lf 7527172400960118521908) (lf 10537361557) (lf 10537361557)) (node (lf 864793395117523100) (lf 6272631650169745866760) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 15504007363) (lf 936857586492899398) (lf 15504007363) (lf 15504007363)) (lf 1080949679992307723))) (node (node (node (lf 872488965) (lf 1080990363466727526) (lf 872488965) (lf 872488965)) (node (lf 1026919682631049378) (lf 9150503904843137646664) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57729796874311) (lf 792710507210866700) (lf 57729796874311) (lf 57729796874311)) (lf 16175186096)) (node (node (lf 3288604689) (lf 125354526933016) (lf 3288604689) (lf 3288604689)) (node (lf 3288719399) (lf 9150612004428334268512) (lf 3288719399) (lf 3288719399)) (node (lf 14966972619) (lf 7453277321781414592534) (lf 14966972619) (lf 14966972619)) (lf 3490077)) (node (node (lf 48929945346069) (lf 98967589650476) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015777091751) (lf 13959364688) (lf 105015777091751) (lf 105015777091751)) (node (lf 135254830006422) (lf 1071944679627096096) (lf 135254830006422) (lf 135254830006422)) (lf 3506533)) (node (node (lf 10805829783) (lf 1026940573888315444) (lf 10805829783) (lf 10805829783)) (node (lf 35738356162593) (lf 7010528434717234380808) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369535652) (lf 107759119564868) (lf 15369535652) (lf 15369535652)) (lf 11543085067))) (node (node (node (lf 1368199) (lf 8855139800492854706200) (lf 1368199) (lf 1368199)) (node (lf 11208532105) (lf 9150620998433449492552) (lf 11208532105) (lf 11208532105)) (node (lf 114362699792580) (lf 720657310145576980) (lf 114362699792580) (lf 114362699792580)) (lf 2023607)) (node (node (lf 1812111379) (lf 1053936881274028060) (lf 1812111379) (lf 1812111379)) (node (lf 16040452263) (lf 9150666049822886068324) (lf 16040452263) (lf 16040452263)) (node (lf 132506252353743) (lf 6051252716781923729434) (lf 132506252353743) (lf 132506252353743)) (lf 3440941)) (node (node (lf 828750302635278484) (lf 7822338316140471222316) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12953526455) (lf 6493920521460625080328) (lf 12953526455) (lf 12953526455)) (node (lf 122060489244874) (lf 999889283538681892) (lf 122060489244874) (lf 122060489244874)) (lf 3506553)) (node (node (lf 87046200935750735069642768) (lf 131953475846196) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5033746499) (lf 936849886690279432) (lf 5033746499) (lf 5033746499)) (lf 1071983720075411622) (lf 109963646132296))) (node (node (node (lf 42333143965709) (lf 8855247886883911794712) (lf 42333143965709) (lf 42333143965709)) (node (lf 1342097980609806346) (lf 15705145420) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 1053955576194228418) (lf 1071957876316946452) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 3318163)) (node (node (lf 46732801187861) (lf 9150449837458353291292) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953460881) (lf 81373255860236) (lf 12953460881) (lf 12953460881)) (node (lf 1745107) (lf 6493992592248802672672) (lf 1745107) (lf 1745107)) (lf 3350935)) (node (node (lf 981871590655615122) (lf 15704883244) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12550758555) (lf 7305604282303086018568) (lf 12550758555) (lf 12550758555)) (node (lf 53332287299617) (lf 999900283755282474) (lf 53332287299617) (lf 53332287299617)) (lf 1008889888475185176)) (node (node (lf 8264866511433774596240) (lf 13423296584) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 97926681079912863791333380) (lf 909801897425715208) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 131407411765419) (lf 1026930675263766600)))) (node (node (node (node (lf 155659) (lf 131956026171504) (lf 155659) (lf 155659)) (node (lf 29140078338083) (lf 109964048269376) (lf 29140078338083) (lf 29140078338083)) (node (lf 127007083520195) (lf 7231862344203410636812) (lf 127007083520195) (lf 127007083520195)) (lf 1076488969238724782)) (node (node (lf 1433759) (lf 8855392002071987912728) (lf 1433759) (lf 1433759)) (node (lf 1351104630041640972) (lf 15705210964) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449747535) (lf 828752501456273430) (lf 7449747535) (lf 7449747535)) (lf 3227927)) (node (node (lf 100615582834835) (lf 9150620974244193681436) (lf 100615582834835) (lf 100615582834835)) (node (lf 12148170917) (lf 108862389141536) (lf 12148170917) (lf 12148170917)) (node (lf 117112082825364) (lf 101165807894560) (lf 117112082825364) (lf 117112082825364)) (lf 3539285)) (node (node (lf 720662262378037388) (lf 109963242962996) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1432179319744348190) (lf 7305649318299359805448) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 8634112179769926238370) (lf 114361558040656) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 810742499986800684))) (node (node (node (lf 1409392645) (lf 1916939) (lf 1409392645) (lf 1409392645)) (node (lf 10846928735012479320070) (lf 9150539933640156676168) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729259986953) (lf 1071957875780075532) (lf 57729259986953) (lf 57729259986953)) (lf 2023651)) (node (node (lf 10805715085) (lf 1117021360649863192) (lf 10805715085) (lf 10805715085)) (node (lf 7449468971) (lf 126458870415456) (lf 7449468971) (lf 7449468971)) (node (lf 16040845519) (lf 936849887629803542) (lf 16040845519) (lf 16040845519)) (lf 3277089)) (node (node (lf 18143619751945) (lf 1116994973712973868) (lf 18143619751945) (lf 18143619751945)) (node (lf 100617327796375) (lf 5682227753418909384712) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287332377) (lf 7231889378995314442276) (lf 53332287332377) (lf 53332287332377)) (lf 3228009)) (node (node (lf 12819095707) (lf 8855446060660679245876) (lf 12819095707) (lf 12819095707)) (node (lf 175926222913568) (lf 765686709349597192) (lf 175926222913568) (lf 175926222913568)) (node (lf 57731273252903) (lf 936857581124190278) (lf 57731273252903) (lf 57731273252903)) (lf 954862086109429812))) (node (node (node (lf 9740205138888510980100) (lf 7084324427007554584600) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416589989) (lf 131954818023496) (lf 12416589989) (lf 12416589989)) (node (lf 114362699792520) (lf 738671708655091732) (lf 114362699792520) (lf 114362699792520)) (lf 25233924184)) (node (node (lf 12013707411) (lf 981883685282676764) (lf 12013707411) (lf 12013707411)) (node (lf 35737416605713) (lf 15705358438) (lf 35737416605713) (lf 35737416605713)) (node (lf 123709085556881) (lf 7453205266386399789082) (lf 123709085556881) (lf 123709085556881)) (lf 3211569)) (node (node (lf 1269787) (lf 9150539918246993887276) (lf 1269787) (lf 1269787)) (node (lf 136901614297241) (lf 5903633718300100444168) (lf 136901614297241) (lf 136901614297241)) (node (lf 1826911) (lf 101166210678822) (lf 1826911) (lf 1826911)) (lf 3416479)) (node (node (lf 106113677910169) (lf 8412580088802280210486) (lf 106113677910169) (lf 106113677910169)) (node (lf 15235326147) (lf 7305766411889671651336) (lf 15235326147) (lf 15235326147)) (lf 66527500755045) (lf 125356808921188))) (node (node (node (lf 81000834017446539126980612) (lf 864793393237590040) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 102816082649251) (lf 14631469140) (lf 102816082649251) (lf 102816082649251)) (node (lf 1679437) (lf 891794097059708948) (lf 1679437) (lf 1679437)) (lf 3178761)) (node (node (lf 117108525670547) (lf 8412670146501176623132) (lf 117108525670547) (lf 117108525670547)) (node (lf 8855301943827497320592) (lf 91268860657676) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1794259) (lf 738678305724858400) (lf 1794259) (lf 1794259)) (lf 3547567)) (node (node (lf 1286173) (lf 7822239241346715402292) (lf 1286173) (lf 1286173)) (node (lf 102816351084699) (lf 6125039683181291503624) (lf 102816351084699) (lf 102816351084699)) (node (lf 1585320401054597152) (lf 891806191687614506) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 1080947482513244184)) (node (node (lf 8265006124671490523280) (lf 1035944475010842708) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 117111747289283) (lf 74773770731528) (lf 117111747289283) (lf 117111747289283)) (lf 130857655943338) (lf 1117002667811340360)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15033491552) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773348923200854310916) (lf 8412724209487914467392) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15503777987) (lf 6272640659568023879692) (lf 15503777987) (lf 15503777987)) (lf 62129856716849)) (node (node (lf 1187857) (lf 8412724187497681911832) (lf 1187857) (lf 1187857)) (node (lf 11611234469) (lf 15034171488) (lf 11611234469) (lf 11611234469)) (node (lf 6375989319) (lf 738672809240461334) (lf 6375989319) (lf 6375989319)) (lf 3490073)) (node (node (lf 12282175639) (lf 9150666010240467468316) (lf 12282175639) (lf 12282175639)) (node (lf 101716973625493) (lf 11006705700) (lf 101716973625493) (lf 101716973625493)) (node (lf 16577716423) (lf 855771896036704288) (lf 16577716423) (lf 16577716423)) (lf 3408225)) (node (node (lf 4228128799) (lf 981901279079596084) (lf 4228128799) (lf 4228128799)) (node (lf 105015911309471) (lf 6272640657369000624136) (lf 105015911309471) (lf 105015911309471)) (node (lf 195720049893412) (lf 130854232637544) (lf 195720049893412) (lf 195720049893412)) (lf 900814492534374444))) (node (node (node (lf 4630814725) (lf 16643981323) (lf 4630814725) (lf 4630814725)) (node (lf 12282355879) (lf 1053965471529566280) (lf 12282355879) (lf 12282355879)) (node (lf 57730333810761) (lf 76972793987084) (lf 57730333810761) (lf 57730333810761)) (lf 1859763)) (node (node (lf 11879456905) (lf 136349643374616) (lf 11879456905) (lf 11879456905)) (node (lf 11879702699) (lf 131956428636256) (lf 11879702699) (lf 11879702699)) (node (lf 62128917192781) (lf 855766398478565398) (lf 62128917192781) (lf 62128917192781)) (lf 3260711)) (node (node (lf 88520954929301) (lf 8265006130714777223212) (lf 88520954929301) (lf 88520954929301)) (node (lf 9076653869361651925158) (lf 6493884492663606050824) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769417) (lf 7231916400593078714404) (lf 66526963769417) (lf 66526963769417)) (lf 3457393)) (node (node (lf 14966841503) (lf 8855464075059188760628) (lf 14966841503) (lf 14966841503)) (node (lf 106115691323553) (lf 7305703361494888349704) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407143526567) (lf 999907975907491910) (lf 131407143526567) (lf 131407143526567)) (lf 1026919680147488820))) (node (node (node (lf 13490069641) (lf 1053936881005592600) (lf 13490069641) (lf 13490069641)) (node (lf 828759099600830600) (lf 123158993305676) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 120410416455883) (lf 828755799856988180) (lf 120410416455883) (lf 120410416455883)) (lf 16712122552)) (node (node (lf 12013756563) (lf 9150395794262824747036) (lf 12013756563) (lf 12013756563)) (node (lf 11216124835161333678096) (lf 1117024664687673456) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 132505178546321) (lf 792718202718519322) (lf 132505178546321) (lf 132505178546321)) (lf 3375413)) (node (node (lf 87421711769747) (lf 1053965469650518060) (lf 87421711769747) (lf 87421711769747)) (node (lf 16711622837) (lf 828744803935240200) (lf 16711622837) (lf 16711622837)) (node (lf 123710025195679) (lf 891803992664358950) (lf 123710025195679) (lf 123710025195679)) (lf 702645113813434392)) (node (node (lf 106113677893785) (lf 123157516910646) (lf 106113677893785) (lf 106113677893785)) (node (lf 15235375299) (lf 7453367386077380771848) (lf 15235375299) (lf 15235375299)) (lf 66527500755017) (lf 1523723))) (node (node (node (lf 112160656195725) (lf 8412580072309605793816) (lf 112160656195725) (lf 112160656195725)) (node (lf 837765199746654370) (lf 8855446078252865290324) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1495239061920055308) (lf 8191048005539336503318) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 3293449)) (node (node (lf 117110136316053) (lf 116558702215196) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148170899) (lf 104463000387596) (lf 12148170899) (lf 12148170899)) (node (lf 14698569875) (lf 7231889376796291186720) (lf 14698569875) (lf 14698569875)) (lf 3227975)) (node (node (lf 18143888187405) (lf 918836590645182516) (lf 18143888187405) (lf 18143888187405)) (node (lf 1532077) (lf 7010483398720960593928) (lf 1532077) (lf 1532077)) (node (lf 123709957996704) (lf 1071957878195994672) (lf 123709957996704) (lf 123709957996704)) (lf 810733703893778460)) (node (node (lf 2886000675) (lf 1117015865373425760) (lf 2886000675) (lf 2886000675)) (node (lf 125907840344261) (lf 6272559594774731063308) (lf 125907840344261) (lf 125907840344261)) (lf 1648379043718479918) (lf 954875276826345483)))) (node (node (node (node (lf 1335443) (lf 1117018060974129252) (lf 1335443) (lf 1335443)) (node (lf 125905692565667) (lf 125357211287616) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166964805) (lf 765688908372852748) (lf 48933166964805) (lf 48933166964805)) (lf 1657386792661942320)) (node (node (lf 5435957261) (lf 123155503644696) (lf 5435957261) (lf 5435957261)) (node (lf 11879686285) (lf 1917146) (lf 11879686285) (lf 11879686285)) (node (lf 14027448519) (lf 7010528442413815775254) (lf 14027448519) (lf 14027448519)) (lf 3326235)) (node (node (lf 6715326495144419672198) (lf 7822230229749414133804) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638307581975) (lf 11812012080) (lf 34638307581975) (lf 34638307581975)) (node (lf 135254830104774) (lf 909815091565248544) (lf 135254830104774) (lf 135254830104774)) (lf 3514795)) (node (node (lf 4228112407) (lf 8855392017465150701620) (lf 4228112407) (lf 4228112407)) (node (lf 864796144299262110) (lf 747672310840082440) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 125909316706469) (lf 7453376426261984362564) (lf 125909316706469) (lf 125909316706469)) (lf 1035922481355735084))) (node (node (node (lf 319495) (lf 981870490874511384) (lf 319495) (lf 319495)) (node (lf 127005875364007) (lf 8855464086054305038408) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912455614661) (lf 675621313871790100) (lf 114912455614661) (lf 114912455614661)) (lf 2040055)) (node (node (lf 14027202705) (lf 7822194192156302082076) (lf 14027202705) (lf 14027202705)) (node (lf 11745452199) (lf 9150621013826612281444) (lf 11745452199) (lf 11745452199)) (node (lf 123709085573325) (lf 7674737329858134196246) (lf 123709085573325) (lf 123709085573325)) (lf 3244331)) (node (node (lf 88520954912905) (lf 7822320301741961707564) (lf 88520954912905) (lf 88520954912905)) (node (lf 9076653868811560468630) (lf 630578720528236552) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691900407449987383320) (lf 7231979450987862016036) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3408249)) (node (node (lf 53328528777241) (lf 9150620987438333214772) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115288670369) (lf 855785093397463048) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143297191) (lf 122052770775128) (lf 131407143297191) (lf 131407143297191)) (lf 1116991672695062580))) (node (node (node (lf 221195) (lf 7379508360984463310872) (lf 221195) (lf 221195)) (node (lf 101166882275464) (lf 125358016593996) (lf 101166882275464) (lf 101166882275464)) (node (lf 129207314784459) (lf 882806691967041556) (lf 129207314784459) (lf 129207314784459)) (lf 3227907)) (node (node (lf 29139004465171) (lf 954865386053599260) (lf 29139004465171) (lf 29139004465171)) (node (lf 132504104607919) (lf 76974940848136) (lf 132504104607919) (lf 132504104607919)) (node (lf 8855378520966094717072) (lf 891797394520850458) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3506485)) (node (node (lf 120409073885339) (lf 125355869110316) (lf 120409073885339) (lf 120409073885339)) (node (lf 9150449853405433594008) (lf 675614717875765256) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 14967070879) (lf 792726998811541546) (lf 14967070879) (lf 14967070879)) (lf 102264783036440)) (node (node (lf 123705863905425) (lf 119859653853248) (lf 123705863905425) (lf 123705863905425)) (node (lf 55530505183301) (lf 7674737322161552801800) (lf 55530505183301) (lf 55530505183301)) (lf 66528037642313) (lf 12886007872))) (node (node (node (lf 81605370723245044590002182) (lf 8265042148516679974936) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1053944579064422562) (lf 8855464092651374805076) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 114912724033677) (lf 6493974572352735019030) (lf 114912724033677) (lf 114912724033677)) (lf 3244301)) (node (node (lf 954862087250813074) (lf 123155772080156) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12550824099) (lf 122055186694156) (lf 12550824099) (lf 12550824099)) (node (lf 186922882998292) (lf 7231916398394055458848) (lf 186922882998292) (lf 186922882998292)) (lf 3391821)) (node (node (lf 1279039888305586188) (lf 12483723316) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1581213) (lf 7674566185375712411656) (lf 1581213) (lf 1581213)) (node (lf 15772459235) (lf 96764003287088) (lf 15772459235) (lf 15772459235)) (lf 954848891969896476)) (node (node (lf 15235063971) (lf 15302344804) (lf 15235063971) (lf 15235063971)) (node (lf 1026932878649893058) (lf 828744804203675660) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 132507192058063) (lf 1008922873824018516))))) (node (node (node (node (node (lf 286725) (lf 1117009264881107028) (lf 286725) (lf 286725)) (node (lf 15235113123) (lf 1117024661466447984) (lf 15235113123) (lf 15235113123)) (node (lf 98531217785703672605851654) (lf 7305631306099873546252) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1080995317913796782)) (node (node (lf 1302663) (lf 8265096191712208519192) (lf 1302663) (lf 1302663)) (node (lf 26941055082509) (lf 9150621005030519259220) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465227) (lf 8781370837496880168982) (lf 5436465227) (lf 5436465227)) (lf 3293455)) (node (node (lf 10256632912558071889926) (lf 125354795368476) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 20669964308) (lf 108861583835156) (lf 20669964308) (lf 20669964308)) (node (lf 14295908548) (lf 8781442900588476366880) (lf 14295908548) (lf 14295908548)) (lf 3342673)) (node (node (lf 88521223348365) (lf 7822320306140008218676) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564735) (lf 6493992579054663139336) (lf 1564735) (lf 1564735)) (node (lf 15504007331) (lf 108863999901766) (lf 15504007331) (lf 15504007331)) (lf 1116978478555529244))) (node (node (node (lf 1409359877) (lf 1117019160485757030) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 112163608428616) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 891813890684928012) (lf 44535120453641) (lf 44535120453641)) (lf 132507124760752)) (node (node (lf 5436088337) (lf 1053968766843273240) (lf 5436088337) (lf 5436088337)) (node (lf 4228259887) (lf 125359358771296) (lf 4228259887) (lf 4228259887)) (node (lf 16040714443) (lf 792716003695263766) (lf 16040714443) (lf 16040714443)) (lf 3178785)) (node (node (lf 18143619768329) (lf 8412535047308448284716) (lf 18143619768329) (lf 18143619768329)) (node (lf 135802505339063) (lf 13959495760) (lf 135802505339063) (lf 135802505339063)) (node (lf 1108007568218308758) (lf 1071944679627227168) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3539301)) (node (node (lf 12819112095) (lf 1080983769416859700) (lf 12819112095) (lf 12819112095)) (node (lf 175926223028272) (lf 7231889363602151653384) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892455) (lf 909835982286176326) (lf 1892455) (lf 1892455)) (lf 102266661404683))) (node (node (node (lf 1630343) (lf 9150287705672744402968) (lf 1630343) (lf 1630343)) (node (lf 12416589991) (lf 126457259802696) (lf 12416589991) (lf 12416589991)) (node (lf 936859236700815496) (lf 6272631656766815633428) (lf 936859236700815496) (lf 936859236700815496)) (lf 2039929)) (node (node (lf 1812127763) (lf 9150359765465805717532) (lf 1812127763) (lf 1812127763)) (node (lf 16040583343) (lf 131956697071716) (lf 16040583343) (lf 16040583343)) (node (lf 123709085556937) (lf 6493974574551758274586) (lf 123709085556937) (lf 123709085556937)) (lf 3457325)) (node (node (lf 828746454143238280) (lf 112161729380396) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288719513) (lf 828743704423596040) (lf 106115288719513) (lf 106115288719513)) (node (lf 122060489244826) (lf 90166933520420) (lf 122060489244826) (lf 122060489244826)) (lf 3539321)) (node (node (lf 87046201075363972919787536) (lf 136351522422836) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13356277955) (lf 101164197281800) (lf 13356277955) (lf 13356277955)) (lf 1108012517094375590) (lf 112162668904459))) (node (node (node (lf 42334217805837) (lf 9150395792063801491480) (lf 42334217805837) (lf 42334217805837)) (node (lf 129204361732267) (lf 9150666036628746534988) (lf 129204361732267) (lf 129204361732267)) (node (lf 1053962173398221003) (lf 855765298966937620) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 3449251)) (node (node (lf 86321931657363) (lf 105563585773596) (lf 86321931657363) (lf 86321931657363)) (node (lf 16174817457) (lf 84671790792716) (lf 16174817457) (lf 16174817457)) (node (lf 14698586323) (lf 828752502127362080) (lf 14698586323) (lf 14698586323)) (lf 3440961)) (node (node (lf 981886983952629915) (lf 9150666019036560490540) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 105015911276715) (lf 693629115311538184) (lf 105015911276715) (lf 105015911276715)) (node (lf 1585320401457315920) (lf 101166479114282) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 1026904286984699928)) (node (node (lf 8265006124671624773784) (lf 1080976073238118476) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 112713432342723) (lf 909801898499457032) (lf 112713432342723) (lf 112713432342723)) (lf 129207851638955) (lf 1035937874518523976)))) (node (node (node (node (lf 286739) (lf 131956025982987) (lf 286739) (lf 286739)) (node (lf 55528894275619) (lf 1053954475876253760) (lf 55528894275619) (lf 55528894275619)) (node (lf 13893181639) (lf 7674584201973245181964) (lf 13893181639) (lf 13893181639)) (lf 1974385)) (node (node (lf 1695903) (lf 9150539907251877609496) (lf 1695903) (lf 1695903)) (node (lf 1351106279510409228) (lf 9150666041026793046100) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5302214727) (lf 7010501420816051503126) (lf 5302214727) (lf 5302214727)) (lf 3277079)) (node (node (lf 10268893331) (lf 126454307012636) (lf 10268893331) (lf 10268893331)) (node (lf 12148170901) (lf 10738139168) (lf 12148170901) (lf 12148170901)) (node (lf 14295793812) (lf 999900283084193824) (lf 14295793812) (lf 14295793812)) (lf 3342681)) (node (node (lf 1302559) (lf 8265060178308352278580) (lf 1302559) (lf 1302559)) (node (lf 106115691372719) (lf 7453223270889304653832) (lf 106115691372719) (lf 106115691372719)) (node (lf 1876069) (lf 114361558171728) (lf 1876069) (lf 1876069)) (lf 810742494416699403))) (node (node (node (lf 2483134469) (lf 16107233392) (lf 2483134469) (lf 2483134469)) (node (lf 10847144907794593103878) (lf 116561655005256) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57730333745221) (lf 7305766414088694906892) (lf 57730333745221) (lf 57730333745221)) (lf 2023635)) (node (node (lf 11879456909) (lf 15704719384) (lf 11879456909) (lf 11879456909)) (node (lf 4228243495) (lf 1117021365481701472) (lf 4228243495) (lf 4228243495)) (node (lf 1712209) (lf 101165136805910) (lf 1712209) (lf 1712209)) (lf 3195173)) (node (node (lf 48929945329673) (lf 12483657772) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015642742935) (lf 5903588682303826657288) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426865737) (lf 765702102512386084) (lf 66526426865737) (lf 66526426865737)) (lf 3211631)) (node (node (lf 14966579355) (lf 9150593965840568942644) (lf 14966579355) (lf 14966579355)) (node (lf 12953575609) (lf 765686710423339016) (lf 12953575609) (lf 12953575609)) (node (lf 61029808136231) (lf 999907975236354118) (lf 61029808136231) (lf 61029808136231)) (lf 954862082686615563))) (node (node (node (lf 9740205143286557491204) (lf 7379472332187444281368) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11879620745) (lf 136352864600136) (lf 11879620745) (lf 11879620745)) (node (lf 114362699776136) (lf 738671709728833556) (lf 114362699776136) (lf 114362699776136)) (lf 206716307046488)) (node (node (lf 14161191059) (lf 8412526031313100505116) (lf 14161191059) (lf 14161191059)) (node (lf 62126769446957) (lf 9150666050922397696102) (lf 62126769446957) (lf 62126769446957)) (node (lf 132505178579089) (lf 6272631660065350516762) (lf 132505178579089) (lf 132505178579089)) (lf 3244337)) (node (node (lf 10404098780955983101962) (lf 116559775957036) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12953526453) (lf 6051207670890045292552) (lf 12953526453) (lf 12953526453)) (node (lf 192420910841886) (lf 1071957877524906022) (lf 192420910841886) (lf 192420910841886)) (lf 3383707)) (node (node (lf 123705863954585) (lf 8412634131997808754742) (lf 123705863954585) (lf 123705863954585)) (node (lf 13624729795) (lf 855758701897170952) (lf 13624729795) (lf 13624729795)) (lf 57731273498697) (lf 125356808634379))) (node (node (node (lf 81000834017453136196747268) (lf 954865385785163800) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 129204361715875) (lf 8412724220483030745172) (lf 129204361715875) (lf 129204361715875)) (node (lf 44535388872717) (lf 81370840498196) (lf 44535388872717) (lf 44535388872717)) (lf 3211529)) (node (node (lf 117110136283283) (lf 8486457122796149047324) (lf 117110136283283) (lf 117110136283283)) (node (lf 12282405043) (lf 93467883945996) (lf 12282405043) (lf 12282405043)) (node (lf 1728707) (lf 738678306798600224) (lf 1728707) (lf 1728707)) (lf 3342661)) (node (node (lf 18143888236565) (lf 981884786404933684) (lf 18143888236565) (lf 18143888236565)) (node (lf 855786745484361882) (lf 6272613635771236352008) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123710025113761) (lf 8781541985277836836906) (lf 123710025113761) (lf 123710025113761)) (lf 1116976279532273688)) (node (node (lf 1335331) (lf 14228602964) (lf 1335331) (lf 1335331)) (node (lf 125907840311491) (lf 1071931485487562760) (lf 125907840311491) (lf 125907840311491)) (lf 129207784521898) (lf 13422362631)))) (node (node (node (node (lf 1204359) (lf 15033171979) (lf 1204359) (lf 1204359)) (node (lf 11611185315) (lf 9150593972437638709312) (lf 11611185315) (lf 11611185315)) (node (lf 15503843527) (lf 7305658327697637818380) (lf 15503843527) (lf 15503843527)) (lf 62129454063665)) (node (node (lf 1140957193) (lf 8486511163792654336024) (lf 1140957193) (lf 1140957193)) (node (lf 95119232770189) (lf 128658163056740) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731143) (lf 7305658333195195957270) (lf 7449731143) (lf 7449731143)) (lf 3195163)) (node (node (lf 100615985488019) (lf 131951865233436) (lf 100615985488019) (lf 100615985488019)) (node (lf 12148056213) (lf 12349390886) (lf 12148056213) (lf 12148056213)) (node (lf 14966907031) (lf 7453367399271520305184) (lf 14966907031) (lf 14966907031)) (lf 3440993)) (node (node (lf 2080595991) (lf 8265096207105371308084) (lf 2080595991) (lf 2080595991)) (node (lf 7084410014100092207262) (lf 6494001586253917896712) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1603338648727093284) (lf 891817185730150462) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 954857688062918700))) (node (node (node (lf 1105927) (lf 6346382606463792283672) (lf 1105927) (lf 1105927)) (node (lf 15503581351) (lf 9150593976835685220424) (lf 15503581351) (lf 15503581351)) (node (lf 48933703852041) (lf 5903633724897170210836) (lf 48933703852041) (lf 48933703852041)) (lf 1728691)) (node (node (lf 14026940553) (lf 6641602571436743295004) (lf 14026940553) (lf 14026940553)) (node (lf 11879702695) (lf 136354475212896) (lf 11879702695) (lf 11879702695)) (node (lf 62128917192777) (lf 8191210135125922136086) (lf 62128917192777) (lf 62128917192777)) (lf 3309863)) (node (node (lf 84122774184073) (lf 8412580083304722071596) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653869361651925142) (lf 828739306377019400) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287234073) (lf 792723700276658212) (lf 53332287234073) (lf 53332287234073)) (lf 3482023)) (node (node (lf 8191210140627843104918) (lf 9150611980239078457396) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953526449) (lf 7453277314084833198088) (lf 12953526449) (lf 12953526449)) (node (lf 127008828350631) (lf 1071965570348154950) (lf 127008828350631) (lf 127008828350631)) (lf 1035926879402246196))) (node (node (node (lf 13490135177) (lf 8855211858086892765208) (lf 13490135177) (lf 13490135177)) (node (lf 101166882275492) (lf 8486529206778466173004) (lf 101166882275492) (lf 101166882275492)) (node (lf 129206509478091) (lf 765693306419363860) (lf 129206509478091) (lf 129206509478091)) (lf 2039992)) (node (node (lf 14161240211) (lf 98966515908636) (lf 14161240211) (lf 14161240211)) (node (lf 11879702701) (lf 16108044400) (lf 11879702701) (lf 11879702701)) (node (lf 132506252353681) (lf 101165405241370) (lf 132506252353681) (lf 132506252353681)) (lf 3391797)) (node (node (lf 120407194837147) (lf 9150593961442522431532) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953526425) (lf 7010438362724686807048) (lf 12953526425) (lf 12953526425)) (node (lf 15101321423) (lf 8781541983078813581350) (lf 15101321423) (lf 15101321423)) (lf 774702707851493400)) (node (node (lf 123705863938201) (lf 8855464076158700388406) (lf 123705863938201) (lf 123705863938201)) (node (lf 1613893) (lf 882780299661443080) (lf 1613893) (lf 1613893)) (lf 66528037642341) (lf 954868683179196480))) (node (node (node (lf 112161729937549) (lf 9150449835259330035736) (lf 112161729937549) (lf 112161729937549)) (node (lf 1053937981860438178) (lf 9150593983432754987092) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 114912724082885) (lf 6051252714582900473878) (lf 114912724082885) (lf 114912724082885)) (lf 3326217)) (node (node (lf 117110136348821) (lf 14631010332) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550856883) (lf 107761535320076) (lf 12550856883) (lf 12550856883)) (node (lf 1744981) (lf 7453250305681208459296) (lf 1744981) (lf 1744981)) (lf 3260743)) (node (node (lf 1279039888305635348) (lf 954865387664212020) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1532061) (lf 7231844327605877866504) (lf 1532061) (lf 1532061)) (node (lf 123709957996704) (lf 7305766433879904206896) (lf 123709957996704) (lf 123709957996704)) (lf 102265050595339)) (node (node (lf 11208532131) (lf 15033909344) (lf 11208532131) (lf 11208532131)) (node (lf 125908377215173) (lf 6493920523659648335884) (lf 125908377215173) (lf 125908377215173)) (lf 132507192090855) (lf 1035940073541779532)))) (node (node (node (node (lf 1597587) (lf 15301640199) (lf 1597587) (lf 1597587)) (node (lf 125906229436579) (lf 126456722931776) (lf 125906229436579) (lf 125906229436579)) (node (lf 57729259987013) (lf 765688909446594572) (lf 57729259987013) (lf 57729259987013)) (lf 1657386792259289136)) (node (node (lf 2214731785) (lf 8486529178191163850776) (lf 2214731785) (lf 2214731785)) (node (lf 11611185293) (lf 16107913328) (lf 11611185293) (lf 11611185293)) (node (lf 14966989007) (lf 7231889371298733047830) (lf 14966989007) (lf 14966989007)) (lf 3391773)) (node (node (lf 1253401) (lf 981883686356418604) (lf 1253401) (lf 1253401)) (node (lf 170428463505446) (lf 1507432) (lf 170428463505446) (lf 170428463505446)) (node (lf 122059885166742) (lf 936836690403262496) (lf 122059885166742) (lf 122059885166742)) (lf 3391845)) (node (node (lf 6375596055) (lf 9150539922645040398388) (lf 6375596055) (lf 6375596055)) (node (lf 864796144030826654) (lf 747672311913824264) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15369781444) (lf 891820484265033796) (lf 15369781444) (lf 15369781444)) (lf 128654403534855))) (node (node (node (lf 581639) (lf 8264843990133075312664) (lf 581639) (lf 581639)) (node (lf 8486322024707295297670) (lf 9150611991234194735176) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 110514274869385) (lf 828747003763834900) (lf 110514274869385) (lf 110514274869385)) (lf 16712130743)) (node (node (lf 7674638256168252833928) (lf 981879287236100124) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819226795) (lf 126459138850916) (lf 12819226795) (lf 12819226795)) (node (lf 132505178595533) (lf 891795195497594902) (lf 132505178595533) (lf 132505178595533)) (lf 3260715)) (node (node (lf 101715631349909) (lf 8265042159511796252716) (lf 101715631349909) (lf 101715631349909)) (node (lf 106115288719541) (lf 630578721601978376) (lf 106115288719541) (lf 106115288719541)) (node (lf 122610245066955) (lf 7453367401470543560740) (lf 122610245066955) (lf 122610245066955)) (lf 3424633)) (node (node (lf 53330676293661) (lf 126455917625396) (lf 53330676293661) (lf 53330676293661)) (node (lf 869299194036617376) (lf 882806691161735176) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 135805189808295) (lf 130849266532440) (lf 135805189808295) (lf 135805189808295)) (lf 12080701492))) (node (node (node (lf 352267) (lf 7822230218754297856024) (lf 352267) (lf 352267)) (node (lf 101166882259080) (lf 8855473095452583051340) (lf 101166882259080) (lf 101166882259080)) (node (lf 129207314800843) (lf 936849887495585812) (lf 129207314800843) (lf 129207314800843)) (lf 3252619)) (node (node (lf 29139004497941) (lf 119859250954268) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953460909) (lf 81372987424776) (lf 12953460909) (lf 12953460909)) (node (lf 8855446076609906966672) (lf 891797395594592282) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3522869)) (node (node (lf 120409073901723) (lf 8855473077860397006892) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325099) (lf 5903651732698609958920) (lf 12819325099) (lf 12819325099)) (node (lf 1008928926708908190) (lf 792726999885283370) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 900803497418096664)) (node (node (lf 123708011454617) (lf 12886425664) (lf 123708011454617) (lf 123708011454617)) (node (lf 55531042054213) (lf 891787498916200456) (lf 55531042054213) (lf 55531042054213)) (lf 13282196226605860044900) (lf 12885426187))) (node (node (node (lf 1187975) (lf 8412616101106624823320) (lf 1187975) (lf 1187975)) (node (lf 1417261) (lf 9150611997831264501844) (lf 1417261) (lf 1417261)) (node (lf 114362968260804) (lf 828750302432985110) (lf 114362968260804) (lf 114362968260804)) (lf 3162383)) (node (node (lf 954862087519248530) (lf 8486529180390187106332) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12550824083) (lf 9396092940) (lf 12550824083) (lf 12550824083)) (node (lf 1531272257522401300) (lf 7453277327278972731424) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3457357)) (node (node (lf 88521223397525) (lf 7822284277342989189172) (lf 88521223397525) (lf 88521223397525)) (node (lf 1482925) (lf 720650713075810312) (lf 1482925) (lf 1482925)) (node (lf 15369789635) (lf 104465953390654) (lf 15369789635) (lf 15369789635)) (lf 954848888546885643)) (node (node (lf 11476983971) (lf 1080990366889279590) (lf 11476983971) (lf 11476983971)) (node (lf 1026937276696404162) (lf 7305586270103599759372) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 132507192058031) (lf 1026937272333533268))))) (node (node (node (node (node (lf 548869) (lf 14228185172) (lf 548869) (lf 548869)) (node (lf 8338730055520019054755) (lf 16107651184) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027736546106338197510) (lf 720652912099065868) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1080995317913600174)) (node (node (lf 1433735) (lf 8412670144302153367576) (lf 1433735) (lf 1433735)) (node (lf 1351106279510458404) (lf 126458065109076) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5436465223) (lf 6272631657866327261206) (lf 5436465223) (lf 5436465223)) (lf 3162391)) (node (node (lf 10256632915856673923078) (lf 1053968767111708700) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 169328347742228) (lf 9932832788) (lf 169328347742228) (lf 169328347742228)) (node (lf 14295908500) (lf 891813892027105312) (lf 14295908500) (lf 14295908500)) (lf 3391829)) (node (node (lf 10805813397) (lf 8855337974269622157364) (lf 10805813397) (lf 10805813397)) (node (lf 35738356211759) (lf 828752500516749320) (lf 35738356211759) (lf 35738356211759)) (node (lf 15772442819) (lf 108864000032838) (lf 15772442819) (lf 15772442819)) (lf 10470088732))) (node (node (node (lf 2483101701) (lf 15436144742) (lf 2483101701) (lf 2483101701)) (node (lf 30239724199971) (lf 8265096218100487585864) (lf 30239724199971) (lf 30239724199971)) (node (lf 57730333745223) (lf 101164465717260) (lf 57730333745223) (lf 57730333745223)) (lf 132507124760752)) (node (node (lf 5436219409) (lf 8855473066865280729112) (lf 5436219409) (lf 5436219409)) (node (lf 3154468903) (lf 8855473106447699329120) (lf 3154468903) (lf 3154468903)) (node (lf 14966972615) (lf 792716004769005590) (lf 14966972615) (lf 14966972615)) (lf 3211553)) (node (node (lf 48930482233367) (lf 119859251085356) (lf 48930482233367) (lf 48930482233367)) (node (lf 101717107859607) (lf 852056) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287332425) (lf 7305658340891777351716) (lf 53332287332425) (lf 53332287332425)) (lf 3457383)) (node (node (lf 14966595743) (lf 14631206964) (lf 14966595743) (lf 14966595743)) (node (lf 175926223028256) (lf 7305676339897124077576) (lf 175926223028256) (lf 175926223028256)) (node (lf 61029942616135) (lf 909835983359918150) (lf 61029942616135) (lf 61029942616135)) (lf 900818890580885556))) (node (node (node (lf 9739988966106397196292) (lf 85772107743256) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879637129) (lf 15705112648) (lf 11879637129) (lf 11879637129)) (node (lf 936859236700815496) (lf 6493992585651732906004) (lf 936859236700815496) (lf 936859236700815496)) (lf 206716307046488)) (node (node (lf 10134659219) (lf 94568469331996) (lf 10134659219) (lf 10134659219)) (node (lf 1450033) (lf 136354743648356) (lf 1450033) (lf 1450033)) (node (lf 132505178579145) (lf 828750302701420570) (lf 132505178579145) (lf 132505178579145)) (lf 3522861)) (node (node (lf 828750302635278472) (lf 981901278542725164) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416639129) (lf 7305577260705321746440) (lf 12416639129) (lf 12416639129)) (node (lf 122060489179290) (lf 7010528451209908797478) (lf 122060489179290) (lf 122060489179290)) (lf 3187075)) (node (node (lf 88521357631641) (lf 1026922981836488758) (lf 88521357631641) (lf 88521357631641)) (node (lf 13624713411) (lf 999900281473581064) (lf 13624713411) (lf 13624713411)) (lf 1108016365720617126) (lf 116560715898964))) (node (node (node (lf 80999653353768227677749252) (lf 98966247473176) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129204227498147) (lf 131955086458956) (lf 129204227498147) (lf 129204227498147)) (node (lf 1053962173263995074) (lf 882786897804951572) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 3482023)) (node (node (lf 99516071190675) (lf 109961632350236) (lf 99516071190675) (lf 99516071190675)) (node (lf 16174686353) (lf 87970325725196) (lf 16174686353) (lf 16174686353)) (node (lf 14295916739) (lf 7231862355198526914592) (lf 14295916739) (lf 14295916739)) (lf 3506497)) (node (node (lf 981886983818403986) (lf 131952938975276) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 105015911276699) (lf 693629116385280008) (lf 105015911276699) (lf 105015911276699)) (node (lf 1585320401457315872) (lf 882798991359115306) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 1035911486239457304)) (node (node (lf 8265006124671624773776) (lf 13691732044) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 117111478853827) (lf 936823495189987336) (lf 117111478853827) (lf 117111478853827)) (lf 130857656139978) (lf 128656283328584)))) (node (node (node (node (lf 548883) (lf 136354072682616) (lf 548883) (lf 548883)) (node (lf 55528894341157) (lf 112163071557696) (lf 55528894341157) (lf 55528894341157)) (node (lf 127007486189767) (lf 738667310608580620) (lf 127007486189767) (lf 127007486189767)) (lf 62129856913489)) (node (node (lf 1695919) (lf 116558433779736) (lf 1695919) (lf 1695919)) (node (lf 97318390292645) (lf 131955623329876) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989323) (lf 7231862349700968775702) (lf 6375989323) (lf 6375989323)) (lf 3293463)) (node (node (lf 100615985504407) (lf 1080992563899269148) (lf 100615985504407) (lf 100615985504407)) (node (lf 99517816152213) (lf 10738270240) (lf 99517816152213) (lf 99517816152213)) (node (lf 14967005383) (lf 101165808025632) (lf 14967005383) (lf 14967005383)) (lf 3277151)) (node (node (lf 2214846491) (lf 8855355988668131672116) (lf 2214846491) (lf 2214846491)) (node (lf 106115691372703) (lf 738665111585325064) (lf 106115691372703) (lf 106115691372703)) (node (lf 57731139018789) (lf 122058139484248) (lf 57731139018789) (lf 57731139018789)) (lf 819749699241558060))) (node (node (node (lf 2483200005) (lf 16107044875) (lf 2483200005) (lf 2483200005)) (node (lf 12282290339) (lf 14631370824) (lf 12282290339) (lf 12282290339)) (node (lf 48933166948361) (lf 891789697939456012) (lf 48933166948361) (lf 48933166948361)) (lf 2023603)) (node (node (lf 14026940557) (lf 9150666008041444212760) (lf 14026940557) (lf 14026940557)) (node (lf 7449468967) (lf 15705309280) (lf 7449468967) (lf 7449468967)) (node (lf 53331750395977) (lf 101165136936982) (lf 53331750395977) (lf 53331750395977)) (lf 3162407)) (node (node (lf 48930482233353) (lf 7822284272944942678060) (lf 48930482233353) (lf 48930482233353)) (node (lf 135802505322663) (lf 6051162634893771505672) (lf 135802505322663) (lf 135802505322663)) (node (lf 48933972287513) (lf 765702103586127908) (lf 48933972287513) (lf 48933972287513)) (lf 3285391)) (node (node (lf 12819095703) (lf 123157382692916) (lf 12819095703) (lf 12819095703)) (node (lf 12953575601) (lf 7010555456314998652936) (lf 12953575601) (lf 12953575601)) (node (lf 1612349146718330918) (lf 108858631192646) (lf 1612349146718330918) (lf 1612349146718330918)) (lf 119858848129076))) (node (node (node (lf 9740205143287027277830) (lf 7822194189957278826520) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12416491657) (lf 116561923440716) (lf 12416491657) (lf 12416491657)) (node (lf 1663051) (lf 747678907909849108) (lf 1663051) (lf 1663051)) (lf 2040054)) (node (node (lf 10403111059) (lf 8486313007608072929308) (lf 10403111059) (lf 10403111059)) (node (lf 11215908654132681342992) (lf 131956831289446) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 132506252353737) (lf 7231862351899992031258) (lf 132506252353737) (lf 132506252353737)) (lf 3260721)) (node (node (lf 10404098780955983101962) (lf 1008926174841929772) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 106115288703129) (lf 6272568599774962565128) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101321435) (lf 7453376409769309945894) (lf 15101321435) (lf 15101321435)) (lf 83571943604235)) (node (node (lf 123708011454623) (lf 116560447045686) (lf 123708011454623) (lf 123708011454623)) (node (lf 15235342531) (lf 855758702970912776) (lf 15235342531) (lf 15235342531)) (lf 66528037642343) (lf 1523719))) (node (node (node (lf 112710479126669) (lf 1026922979823222808) (lf 112710479126669) (lf 112710479126669)) (node (lf 129205167055019) (lf 8486511196778003169364) (lf 129205167055019) (lf 129205167055019)) (node (lf 1495239061920104516) (lf 7010456384819777716246) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3227913)) (node (node (lf 99516339658901) (lf 8855392004271011168284) (lf 99516339658901) (lf 99516339658901)) (node (lf 12550840499) (lf 96766418878476) (lf 12550840499) (lf 12550840499)) (node (lf 1728659) (lf 828753601639006240) (lf 1728659) (lf 1728659)) (lf 3162439)) (node (node (lf 18143888236557) (lf 8412535051706494795828) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581243) (lf 6493974564656153624584) (lf 1581243) (lf 1581243)) (node (lf 15101313232) (lf 101166881636400) (lf 15101313232) (lf 15101313232)) (lf 10201653272)) (node (node (lf 2617548835) (lf 123159933567072) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182403) (lf 1071931485487693832) (lf 125908377182403) (lf 125908377182403)) (lf 1071985919098699946) (lf 13422878792)))) (node (node (node (node (lf 1335431) (lf 1035953267681312868) (lf 1335431) (lf 1335431)) (node (lf 12148056227) (lf 123158187999296) (lf 12148056227) (lf 12148056227)) (node (lf 8486430125394151096454) (lf 828755799320117260) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1657386792662138960)) (node (node (lf 2214731789) (lf 8855446045267516456984) (lf 2214731789) (lf 2214731789)) (node (lf 11611234445) (lf 15302606948) (lf 11611234445) (lf 11611234445)) (node (lf 7449862223) (lf 747680007421476886) (lf 7449862223) (lf 7449862223)) (lf 3244315)) (node (node (lf 12282159251) (lf 136349911810076) (lf 12282159251) (lf 12282159251)) (node (lf 828761849185206420) (lf 11140923430) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 16577716375) (lf 891800693055733792) (lf 16577716375) (lf 16577716375)) (lf 3473761)) (node (node (lf 4228112411) (lf 8412670159695316156468) (lf 4228112411) (lf 4228112411)) (node (lf 864796144299327662) (lf 828753600028393480) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 195719848296484) (lf 891817186803892286) (lf 195719848296484) (lf 195719848296484)) (lf 954857684640038923))) (node (node (node (lf 73735) (lf 837755302798655512) (lf 73735) (lf 73735)) (node (lf 15503646887) (lf 123158724870216) (lf 15503646887) (lf 15503646887)) (node (lf 57729796874249) (lf 6493929535256949604372) (lf 57729796874249) (lf 57729796874249)) (lf 135255098540210)) (node (node (lf 11879587985) (lf 7084324429206577840156) (lf 11879587985) (lf 11879587985)) (node (lf 12819243183) (lf 1053968771943546980) (lf 12819243183) (lf 12819243183)) (node (lf 101553310987325458780586000) (lf 855766399552307222) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3162411)) (node (node (lf 101715094462613) (lf 1053947877464211500) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076626847213796245654) (lf 7305541231908302716936) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526963769369) (lf 792723701350400036) (lf 66526963769369) (lf 66526963769369)) (lf 3252619)) (node (node (lf 1318945) (lf 125356405981236) (lf 1318945) (lf 1318945)) (node (lf 12953526433) (lf 792708307113869320) (lf 12953526433) (lf 12953526433)) (node (lf 135805726941383) (lf 111057654448202) (lf 135805726941383) (lf 135805726941383)) (lf 1080962875676033076))) (node (node (node (lf 900803498022609030) (lf 9150359763266782461976) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 96768164659336) (lf 8855464088253328293964) (lf 96768164659336) (lf 96768164659336)) (node (lf 120410282221763) (lf 828759098391920660) (lf 120410282221763) (lf 120410282221763)) (lf 3187075)) (node (node (lf 7748434236364146507923) (lf 8412535038512355262492) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460911) (lf 16644915320) (lf 12953460911) (lf 12953460911)) (node (lf 8855446076609906966728) (lf 8191210137324945391642) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 3424565)) (node (node (lf 102814874558611) (lf 123156845821996) (lf 102814874558611) (lf 102814874558611)) (node (lf 16711688377) (lf 7305586267904576503816) (lf 16711688377) (lf 16711688377)) (node (lf 15101321375) (lf 91266445148198) (lf 15101321375) (lf 15101321375)) (lf 810731504870522904)) (node (node (lf 123705863938193) (lf 125356540198966) (lf 123705863938193) (lf 123705863938193)) (node (lf 55530505150531) (lf 882780300735184904) (lf 55530505150531) (lf 55530505150531)) (lf 62129454227529) (lf 1035933476472012864))) (node (node (node (lf 918828892453732493) (lf 105563317338136) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1053944579064430763) (lf 123159530176596) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 114912724082829) (lf 6125039690877872898070) (lf 114912724082829) (lf 114912724082829)) (lf 3178765)) (node (node (lf 810733705035423890) (lf 8412724189696705167388) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12282388643) (lf 108861046964236) (lf 12282388643) (lf 12282388643)) (node (lf 48933972254741) (lf 765699903489130528) (lf 48933972254741) (lf 48933972254741)) (lf 3293511)) (node (node (lf 1279039888305635340) (lf 119859251150900) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1581237) (lf 7305631303900850290696) (lf 1581237) (lf 1581237)) (node (lf 15101198496) (lf 891809489148756016) (lf 15101198496) (lf 15101198496)) (lf 900805696441352220)) (node (node (lf 11476967587) (lf 1035953271103864932) (lf 11476967587) (lf 11476967587)) (node (lf 125908377247941) (lf 828743704692031500) (lf 125908377247941) (lf 125908377247941)) (lf 132507192090831) (lf 1117004866834595916)))) (node (node (node (node (lf 1597603) (lf 15301927012) (lf 1597603) (lf 1597603)) (node (lf 15369347237) (lf 15705047104) (lf 15369347237) (lf 15369347237)) (node (lf 40136939708425) (lf 7010555458514021908492) (lf 40136939708425) (lf 40136939708425)) (lf 132507191877809)) (node (node (lf 3288473609) (lf 8855464059666025971736) (lf 3288473609) (lf 3288473609)) (node (lf 792728653582860428) (lf 16644784248) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040730831) (lf 7453250300183650320406) (lf 16040730831) (lf 16040730831)) (lf 3440925)) (node (node (lf 18143619768341) (lf 8264952087519248678956) (lf 18143619768341) (lf 18143619768341)) (node (lf 170427993604118) (lf 12751536190) (lf 170427993604118) (lf 170427993604118)) (node (lf 135254830104726) (lf 8781587015776552484896) (lf 135254830104726) (lf 135254830104726)) (lf 3424613)) (node (node (lf 6375858207) (lf 116560312827956) (lf 6375858207) (lf 6375858207)) (node (lf 860289795624386718) (lf 6494019600652427411464) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15369781412) (lf 891820485338775620) (lf 15369781412) (lf 15369781412)) (lf 1116987274648551468))) (node (node (node (lf 1122439) (lf 8412417942723020161048) (lf 1122439) (lf 1122439)) (node (lf 11879637157) (lf 125357748158536) (lf 11879637157) (lf 11879637157)) (node (lf 114912455614601) (lf 6493974571253223391252) (lf 114912455614601) (lf 114912455614601)) (lf 2023655)) (node (node (lf 1204243) (lf 8264916049926136627228) (lf 1204243) (lf 1204243)) (node (lf 16040452267) (lf 1080992568731107428) (lf 16040452267) (lf 16040452267)) (node (lf 123709085573321) (lf 891795196571336726) (lf 123709085573321) (lf 123709085573321)) (lf 3309867)) (node (node (lf 6789122479188201341064) (lf 9150485875051465343020) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12416639157) (lf 5534689829625983565832) (lf 12416639157) (lf 12416639157)) (node (lf 122610245066907) (lf 891802892078989348) (lf 122610245066907) (lf 122610245066907)) (lf 3449251)) (node (node (lf 53330676293657) (lf 15704948788) (lf 53330676293657) (lf 53330676293657)) (node (lf 4765294659) (lf 891813890416492552) (lf 4765294659) (lf 4765294659)) (lf 1108016365720846534) (lf 12080021515))) (node (node (node (lf 614411) (lf 8412526029114077249560) (lf 614411) (lf 614411)) (node (lf 1400875) (lf 9150621000632472748108) (lf 1400875) (lf 1400875)) (node (lf 129207314768067) (lf 101165002588180) (lf 129207314768067) (lf 129207314768067)) (lf 3260675)) (node (node (lf 46731190542357) (lf 12483526684) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686289) (lf 108860778528776) (lf 11879686289) (lf 11879686289)) (node (lf 8855446076609906933904) (lf 84669375381530) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3359031)) (node (node (lf 120409073868947) (lf 9150620983040286703660) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819325083) (lf 6493947543058389352456) (lf 12819325083) (lf 12819325083)) (node (lf 1843297) (lf 936849888971980842) (lf 1843297) (lf 1843297)) (lf 918817895927611416)) (node (node (lf 123708011454609) (lf 918844287629230152) (lf 123708011454609) (lf 123708011454609)) (node (lf 55531042086981) (lf 891787499989942280) (lf 55531042086981) (lf 55531042086981)) (lf 13282160193960349040712) (lf 954873081225707592))) (node (node (node (lf 1302673) (lf 9150485864056349065240) (lf 1302673) (lf 1302673)) (node (lf 26941055131685) (lf 125358553464916) (lf 26941055131685) (lf 26941055131685)) (node (lf 114362968260748) (lf 7010483406417541988374) (lf 114362968260748) (lf 114362968260748)) (lf 3211535)) (node (node (lf 954862087519273109) (lf 1053967667600064540) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 6863008549520194945170) (lf 130851279847436) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 186922681532436) (lf 7674638256163890004000) (lf 186922681532436) (lf 186922681532436)) (lf 3490125)) (node (node (lf 10805813403) (lf 981890283963154484) (lf 10805813403) (lf 10805813403)) (node (lf 1482909) (lf 720650714149552136) (lf 1482909) (lf 1482909)) (node (lf 15369789603) (lf 104465953521726) (lf 15369789603) (lf 15369789603)) (lf 119857236639755)) (node (node (lf 12013854883) (lf 15436562534) (lf 12013854883) (lf 12013854883)) (node (lf 1026937276964839618) (lf 828747003226963980) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 131407411994831) (lf 1035944471588290644))))) (node (node (node (node (node (lf 286727) (lf 14227767307) (lf 286727) (lf 286727)) (node (lf 1351717) (lf 16644522104) (lf 1351717) (lf 1351717)) (node (lf 13490512067) (lf 7010501415318493364236) (lf 13490512067) (lf 13490512067)) (lf 1080995317645164718)) (node (node (lf 1695879) (lf 8486457120597125791768) (lf 1695879) (lf 1695879)) (node (lf 1351106279510458380) (lf 1080992567657365588) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 6376005711) (lf 6493992586751244533782) (lf 6376005711) (lf 6376005711)) (lf 3211543)) (node (node (lf 10256632915856606773254) (lf 8855473069064303984668) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 169328347742228) (lf 12349341728) (lf 169328347742228) (lf 169328347742228)) (node (lf 117112082825364) (lf 936849888300892192) (lf 117112082825364) (lf 117112082825364)) (lf 3490133)) (node (node (lf 10805813389) (lf 9150485879449511854132) (lf 10805813389) (lf 10805813389)) (node (lf 35738356211743) (lf 7010501413119470108680) (lf 35738356211743) (lf 35738356211743)) (node (lf 15772442787) (lf 1071965575314260038) (lf 15772442787) (lf 15772442787)) (lf 10469212171))) (node (node (node (lf 4630585349) (lf 15435874315) (lf 4630585349) (lf 4630585349)) (node (lf 56628540137507) (lf 1053958874459701320) (lf 56628540137507) (lf 56628540137507)) (node (lf 48933166964745) (lf 101164465848332) (lf 48933166964745) (lf 48933166964745)) (lf 16174940336)) (node (node (lf 9731940489) (lf 126454038577176) (lf 9731940489) (lf 9731940489)) (node (lf 4228243499) (lf 9150621011627589025888) (lf 4228243499) (lf 4228243499)) (node (lf 16040714439) (lf 891813891356016662) (lf 16040714439) (lf 16040714439)) (lf 3244321)) (node (node (lf 48929945346057) (lf 1035930180420157484) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015642841255) (lf 5534653800828964536328) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526963769429) (lf 6494019616045590200356) (lf 66526963769429) (lf 66526963769429)) (lf 3178857)) (node (node (lf 10671579287) (lf 8412724202890844700724) (lf 10671579287) (lf 10671579287)) (node (lf 1441187619047604256) (lf 7453250292487068925960) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 61029942616103) (lf 936857580050448454) (lf 61029942616103) (lf 61029942616103)) (lf 918833285130780683))) (node (node (node (lf 79791760533807327459983364) (lf 6641602569237720039448) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12416508041) (lf 9150666034429723279432) (lf 12416508041) (lf 12416508041)) (node (lf 110514207752328) (lf 828752501322055700) (lf 110514207752328) (lf 110514207752328)) (lf 25233924200)) (node (node (lf 10403094675) (lf 7822230220953321111580) (lf 10403094675) (lf 10403094675)) (node (lf 35737416622125) (lf 1080992568865325158) (lf 35737416622125) (lf 35737416622125)) (node (lf 132506252353741) (lf 7305631313796454940698) (lf 132506252353741) (lf 132506252353741)) (lf 3178801)) (node (node (lf 828750302635262088) (lf 8265096202707324796972) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 16711622839) (lf 666607517547266056) (lf 16711622839) (lf 16711622839)) (node (lf 120410617757850) (lf 7305676356389798494246) (lf 120410617757850) (lf 120410617757850)) (lf 3219847)) (node (node (lf 123705863954589) (lf 12483739702) (lf 123705863954589) (lf 123705863954589)) (node (lf 14161584323) (lf 101164197412872) (lf 14161584323) (lf 14161584323)) (lf 62129454243941) (lf 116560715481099))) (node (node (node (lf 81000833945388945089052676) (lf 8412535036313332006936) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 129205167038635) (lf 136353133035596) (lf 129205167038635) (lf 129205167038635)) (node (lf 1053962173398212802) (lf 891794095985967124) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 3514795)) (node (node (lf 117108257235091) (lf 112160655638556) (lf 117108257235091) (lf 117108257235091)) (node (lf 132504104607889) (lf 90169349013516) (lf 132504104607889) (lf 132504104607889)) (node (lf 14295916691) (lf 7453223284083444187168) (lf 14295916691) (lf 14295916691)) (lf 3522881)) (node (node (lf 981886983952621714) (lf 136350985551916) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 105015911211163) (lf 6051252706886319079432) (lf 105015911211163) (lf 105015911211163)) (node (lf 1585320401457250336) (lf 891806190613872682) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 128653062103064)) (node (node (lf 8265006124671624741008) (lf 1008922877246570580) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 125907571876035) (lf 936823496263729160) (lf 125907571876035) (lf 125907571876035)) (lf 130857656139946) (lf 1080973870792310856)))) (node (node (node (node (lf 548899) (lf 1117015861950873696) (lf 548899) (lf 548899)) (node (lf 55528894275589) (lf 116561118134336) (lf 55528894275589) (lf 55528894275589)) (node (lf 15503794375) (lf 738667311682322444) (lf 15503794375) (lf 15503794375)) (lf 62129856913457)) (node (node (lf 927837191354318982) (lf 14630977560) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879686315) (lf 136353669906516) (lf 11879686315) (lf 11879686315)) (node (lf 7449731147) (lf 738672808166719510) (lf 7449731147) (lf 7449731147)) (lf 3326231)) (node (node (lf 10671562903) (lf 15704752156) (lf 10671562903) (lf 10671562903)) (node (lf 12416622741) (lf 12349374500) (lf 12416622741) (lf 12416622741)) (node (lf 14161600663) (lf 7453340377673756033056) (lf 14161600663) (lf 14161600663)) (lf 3318163)) (node (node (lf 2214846487) (lf 112162266251316) (lf 2214846487) (lf 2214846487)) (node (lf 105015911309487) (lf 738665112659066888) (lf 105015911309487) (lf 105015911309487)) (node (lf 195720049893444) (lf 12348883032) (lf 195720049893444) (lf 195720049893444)) (lf 102266124468235))) (node (node (node (lf 4630683653) (lf 16644104312) (lf 4630683653) (lf 4630683653)) (node (lf 15503515811) (lf 8412724213885960978504) (lf 15503515811) (lf 15503515811)) (node (lf 57729259970569) (lf 891789699013197836) (lf 57729259970569) (lf 57729259970569)) (lf 1859795)) (node (node (lf 10805715081) (lf 131951596797976) (lf 10805715081) (lf 10805715081)) (node (lf 7449600047) (lf 9150666047623862812768) (lf 7449600047) (lf 7449600047)) (node (lf 62127843418185) (lf 7305766419586253045782) (lf 62127843418185) (lf 62127843418185)) (lf 3211559)) (node (node (lf 10330573015638421438472) (lf 981890283426283564) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 7010591510958326464662) (lf 6272523563778688778248) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426865689) (lf 7010555471708161441828) (lf 66526426865689) (lf 66526426865689)) (lf 3441009)) (node (node (lf 14966579351) (lf 8486529193584326639668) (lf 14966579351) (lf 14966579351)) (node (lf 106115691389089) (lf 7231916385199915925512) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407143526599) (lf 1071965570348023878) (lf 131407143526599) (lf 131407143526599)) (lf 119858847449099))) (node (node (node (lf 10268844169) (lf 8264916047727113371672) (lf 10268844169) (lf 10268844169)) (node (lf 12416589961) (lf 9150593979034708475980) (lf 12416589961) (lf 12416589961)) (node (lf 12175202411205714526218) (lf 6494019607249497178132) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 16712122552)) (node (node (lf 12013723795) (lf 8855247889082935050268) (lf 12013723795) (lf 12013723795)) (node (lf 11216124826914795126800) (lf 136354877866086) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 123709085524113) (lf 765696604954247194) (lf 123709085524113) (lf 123709085524113)) (lf 3309873)) (node (node (lf 1270031589404983306) (lf 14631141420) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 12416622745) (lf 6493929528659879837704) (lf 12416622745) (lf 12416622745)) (node (lf 123710025195727) (lf 891803991590617126) (lf 123710025195727) (lf 123710025195727)) (lf 94567060045835)) (node (node (lf 88521223381137) (lf 8412724203990356328502) (lf 88521223381137) (lf 88521223381137)) (node (lf 14161633475) (lf 7305793433487435923464) (lf 14161633475) (lf 14161633475)) (lf 62129454243913) (lf 1523847))) (node (node (node (lf 94568470151309) (lf 12483493912) (lf 94568470151309) (lf 94568470151309)) (node (lf 129205167022243) (lf 1053965472334872660) (lf 129205167022243) (lf 129205167022243)) (node (lf 1495237412451287052) (lf 7305604289999667413014) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3260681)) (node (node (lf 117108525703317) (lf 9150539909450900865052) (lf 117108525703317) (lf 117108525703317)) (node (lf 12148170915) (lf 12349177868) (lf 12148170915) (lf 12148170915)) (node (lf 14698569923) (lf 747685504979615776) (lf 14698569923) (lf 14698569923)) (lf 3211591)) (node (node (lf 15944730714125) (lf 864793395116638260) (lf 15944730714125) (lf 15944730714125)) (node (lf 1532085) (lf 828750301493461000) (lf 1532085) (lf 1532085)) (node (lf 15101313184) (lf 101166881767472) (lf 15101313184) (lf 15101313184)) (lf 774704900767711243)) (node (node (lf 2885984291) (lf 1786042) (lf 2885984291) (lf 2885984291)) (node (lf 117111747322053) (lf 6051198665889813790732) (lf 117111747322053) (lf 117111747322053)) (lf 1957999) (lf 13422362635)))) (node (node (node (node (lf 1597575) (lf 1080989263955099748) (lf 1597575) (lf 1597575)) (node (lf 15369281699) (lf 1053967670015983680) (lf 15369281699) (lf 15369281699)) (node (lf 1646665) (lf 7305676342096147333132) (lf 1646665) (lf 1646665)) (lf 1657386792662138928)) (node (node (lf 3288473613) (lf 9150593950447406153752) (lf 3288473613) (lf 3288473613)) (node (lf 97318390243469) (lf 15436824678) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448523) (lf 6494019608349008805910) (lf 14027448523) (lf 14027448523)) (lf 3277083)) (node (node (lf 12282224791) (lf 7527082324569524437036) (lf 12282224791) (lf 12282224791)) (node (lf 1499191) (lf 12349423658) (lf 1499191) (lf 1499191)) (node (lf 16577519767) (lf 891800694129475616) (lf 16577519767) (lf 16577519767)) (lf 3490145)) (node (node (lf 6375596059) (lf 8486457135990288580660) (lf 6375596059) (lf 6375596059)) (node (lf 864796144299327646) (lf 7305658325498614562824) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1603338648727093284) (lf 104460584681534) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 1026915282100977708))) (node (node (node (lf 188423) (lf 7822122132363240767512) (lf 188423) (lf 188423)) (node (lf 127005875298467) (lf 8486529204579442917448) (lf 127005875298467) (lf 127005875298467)) (node (lf 57730333745161) (lf 828744804740546580) (lf 57730333745161) (lf 57730333745161)) (lf 16712130791)) (node (node (lf 14027071633) (lf 7527046286976412385308) (lf 14027071633) (lf 14027071633)) (node (lf 16040468655) (lf 8855473108646722584676) (lf 16040468655) (lf 16040468655)) (node (lf 101553901283135817486237712) (lf 7305793441184017317910) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3195179)) (node (node (lf 88520954929289) (lf 105564659515436) (lf 88520954929289) (lf 88520954929289)) (node (lf 9076653869361651826838) (lf 7453115184498247565320) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426767385) (lf 1071957877390688292) (lf 66526426767385) (lf 66526426767385)) (lf 3375481)) (node (node (lf 35736342732825) (lf 8855473082258443518004) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953460897) (lf 792708308187611144) (lf 12953460897) (lf 12953460897)) (node (lf 135805726941351) (lf 114356189331536) (lf 135805726941351) (lf 135805726941351)) (lf 1080962874132037643))) (node (node (node (lf 106507) (lf 94568200896536) (lf 106507) (lf 106507)) (node (lf 101166211170440) (lf 9150611993433217990732) (lf 101166211170440) (lf 101166211170440)) (node (lf 129206375243971) (lf 792714904183635988) (lf 129206375243971) (lf 129206375243971)) (lf 3195139)) (node (node (lf 1220629) (lf 1053942378832248860) (lf 1220629) (lf 1220629)) (node (lf 16174686383) (lf 136355548954736) (lf 16174686383) (lf 16174686383)) (node (lf 8265082710607389065360) (lf 7305793443383040573466) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3473717)) (node (node (lf 120407060603027) (lf 1053967668673806380) (lf 120407060603027) (lf 120407060603027)) (node (lf 16711622809) (lf 675614716802023432) (lf 16711622809) (lf 16711622809)) (node (lf 14967070927) (lf 7231916403891613597738) (lf 14967070927) (lf 14967070927)) (lf 819738704125280280)) (node (node (lf 106113677861009) (lf 954868686601748544) (lf 106113677861009) (lf 106113677861009)) (node (lf 46734412161093) (lf 7453376393276635529224) (lf 46734412161093) (lf 46734412161093)) (lf 66527500738633) (lf 1116998269764829248))) (node (node (node (lf 112161730035853) (lf 7822320290746845429784) (lf 112161730035853) (lf 112161730035853)) (node (lf 1053944578930204834) (lf 8486529211176512684116) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 112713566560397) (lf 6272613643467817746454) (lf 112713566560397) (lf 112713566560397)) (lf 3195149)) (node (node (lf 954848893111279762) (lf 9150593952646429409308) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12282388627) (lf 114358605185036) (lf 12282388627) (lf 12282388627)) (node (lf 186922882998340) (lf 765699904562872352) (lf 186922882998340) (lf 186922882998340)) (lf 3195211)) (node (node (lf 1279038238836817932) (lf 128655344173108) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1581229) (lf 7453205256490795139080) (lf 1581229) (lf 1581229)) (node (lf 15504023779) (lf 891809490222497840) (lf 15504023779) (lf 15504023779)) (lf 918820090991050763)) (node (node (lf 12013838499) (lf 1080989267377651812) (lf 12013838499) (lf 12013838499)) (node (lf 954875284611965122) (lf 666609716570521612) (lf 954875284611965122) (lf 954875284611965122)) (lf 132507192090799) (lf 119860995612756)))) (node (node (node (node (lf 106663500726406) (lf 15301640203) (lf 106663500726406) (lf 106663500726406)) (node (lf 15369412773) (lf 136352327729216) (lf 15369412773) (lf 15369412773)) (node (lf 48933703852103) (lf 792710506137124876) (lf 48933703852103) (lf 48933703852103)) (lf 16175186128)) (node (node (lf 5435957257) (lf 9150611964845915668504) (lf 5435957257) (lf 5435957257)) (node (lf 3288719403) (lf 8855464099248444571744) (lf 3288719403) (lf 3288719403)) (node (lf 13893198023) (lf 7231916392896497319958) (lf 13893198023) (lf 13893198023)) (lf 3473693)) (node (node (lf 13745439023113) (lf 9150395803058917769260) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107957911) (lf 114362363281476) (lf 101717107957911) (lf 101717107957911)) (node (lf 135254024700054) (lf 87967910264864) (lf 135254024700054) (lf 135254024700054)) (lf 3457381)) (node (node (lf 10805829787) (lf 1008926175378800692) (lf 10805829787) (lf 10805829787)) (node (lf 1581121) (lf 828755799051681800) (lf 1581121) (lf 1581121)) (node (lf 125909249589412) (lf 8781541999571487998020) (lf 125909249589412) (lf 125909249589412)) (lf 11543830572))) (node (node (node (lf 1237127) (lf 8486204919017992585240) (lf 1237127) (lf 1237127)) (node (lf 12416508069) (lf 8855473093253559795784) (lf 12416508069) (lf 12416508069)) (node (lf 114912455598217) (lf 828750302298767380) (lf 114912455598217) (lf 114912455598217)) (lf 16577781943)) (node (node (lf 1543675923) (lf 8412490002516081475612) (lf 1543675923) (lf 1543675923)) (node (lf 12819226791) (lf 15705342052) (lf 12819226791) (lf 12819226791)) (node (lf 132505178595529) (lf 82470352125974) (lf 132505178595529) (lf 132505178595529)) (lf 3391789)) (node (node (lf 720660063086346376) (lf 109962706092076) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 101717107974297) (lf 5903624711100845686792) (lf 101717107974297) (lf 101717107974297)) (node (lf 122610245001371) (lf 936838888352776228) (lf 122610245001371) (lf 122610245001371)) (lf 3473785)) (node (node (lf 87045020344130017658339344) (lf 9150666023434607001652) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 5033730115) (lf 909828288926007304) (lf 5033730115) (lf 5033730115)) (lf 1108016365720846502) (lf 900819990092513334))) (node (node (node (lf 1155085) (lf 8486313005409049673752) (lf 1155085) (lf 1155085)) (node (lf 10994466657705893576714) (lf 126457528238156) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 981897982156300482) (lf 101165002719252) (lf 981897982156300482) (lf 981897982156300482)) (lf 3293443)) (node (node (lf 46732801155093) (lf 8412580074508629049372) (lf 46732801155093) (lf 46732801155093)) (node (lf 16174686381) (lf 9127657480) (lf 16174686381) (lf 16174686381)) (node (lf 8855446076609772716176) (lf 6272631663363885400096) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3309887)) (node (node (lf 837756402579759250) (lf 126455380754476) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12550824091) (lf 828747002958528520) (lf 12550824091) (lf 12550824091)) (node (lf 53332690018385) (lf 101166478983210) (lf 53332690018385) (lf 53332690018385)) (lf 954846692946640920)) (node (node (lf 7084274890716363292816) (lf 1080973874214862920) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 55530505150469) (lf 8781541966586139164680) (lf 55530505150469) (lf 55530505150469)) (lf 131407411962059) (lf 119860190306376))) (node (node (node (lf 1433745) (lf 109961363914776) (lf 1433745) (lf 1433745)) (node (lf 26941055131661) (lf 1053968770869805140) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713499443340) (lf 720658409657204758) (lf 112713499443340) (lf 112713499443340)) (lf 3244303)) (node (node (lf 84022336846697872777953286) (lf 8855464061865049227292) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1482805) (lf 87970862596116) (lf 1482805) (lf 1482805)) (node (lf 1531272257522401300) (lf 792721501253402656) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3178833)) (node (node (lf 86322065875085) (lf 105565196386356) (lf 86322065875085) (lf 86322065875085)) (node (lf 1417373) (lf 8781370829800298774536) (lf 1417373) (lf 1417373)) (node (lf 15772475619) (lf 107764488273988) (lf 15772475619) (lf 15772475619)) (lf 1035913685262712860)) (node (node (lf 15235080355) (lf 131957100331120) (lf 15235080355) (lf 15235080355)) (node (lf 1026937276964864197) (lf 7305604284502109274124) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 131407411994799) (lf 1080980467862077524))))))
set_option maxRecDepth 524288 in
private def p24270 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x30c08346b5853e1ad2330c0570cc11cce01c8e288d5b0254356400580760012398c18f0e61146e28d851c8d2f0a9c34b46b385461aca396c18f1d511ca60218e9c8e4b063c743471f831e38ba38ec0571d1901262198df4806b00d40244045806a0112025c0350095011e01a804680d3015c034406b80ae01aa0a6c0590299053e02c814e880700ec201406580ae0192202c03b0809041e01b8106820300dc0804103806e040a082c037020903fe01b80fe889f0174227406780ae019a130c05b04c11c6639e871c8df31d2437c46bf8e921afa34dc7490d35196639a86588dd31cd4394467b8e8a19ea373c6e90dcd1b6e37486da8d8b1ba436247178e321c5a383c7190e0d1bf638c86fc8d431c64350470d8e661c9237dc7330df51c2e399871e8dc31b8438547038dc21c0a375c6e10dd51aae396870c8d531cb435446578e8e195a32fc7470d55004632f80108cbb197400846598cb2004232bc6570021389e01c8e269c7f030c01b8e3e829706340a54a4f8c72193a11dc041047510560218414823300fc08c4055807a0152387c6370c991ac60208a4e8263068401f81310d61052e02c80c102d6052a364c585003d1b0e39986c28d7b027472e469780b6065434b814a8d6b1ad413046b78d921ada342c195013a00d41518e730d0a1d14334803500b6394c38786bd1d2e098234bc69704c13aae2ad86bb89d2151a34bc6bb0d2d1b7e38786de9d5302fc08e80fe9d4f006c1fe4ea5818e007a751c1a1011d3a8600e83fc9d3f042406a4e35881e147a340ce3504c108ae01c822a80f31a0403c4e7f807239fa74ec0b90932023a74dc49b011d1986330806885ab0b540474e9985ae023a376c6ed0cd1196e06181930cb53a5e00180449c4f0a9471346ef8dde1bde3a386f69d2b0ac40474e9386560e72748c0410566023a747c31904513a3601080689d170cac12c46ff8dfe12da744c4cb011d3a1e01a8123020119ee33d80789c5338a41154e858cda1b2a741c47900e1013601a804c9c5f048c04d82a104511ace1d082d0845300d4729870f0d6608a400580031c5d394e01a86710d1a394a740c0350246041273fc0c30326016c18c814b1ce61a5672686949cfb06b41984e7b856e1822330c66100f119f633e80789cf30adc30f4e779cda0ea273ac66d0cf139ce06180fe9ce306a4737c2b50731097e02d825e8d771cb435d429781560a5c0374e6d8e761b8a333c6670e0d37de26f85648e771cf439d46838d0601e2382c7490e091ad635a8df7059939ae2e48dc69c8f02a47234e69893a023a733c4a90ab53996053806e9c6b01e471a86b69cc71d1435a4e618d4e19b639a866c9cbb00e472e465b806e196a344c3010cff385c323465b80f219fc32d8689020d397e35b86c9059d397601180448cef1d1c33b46c78d8e0b3a72dc0ad00dd39563a386b68deb00e472a46ad831a05b403c80670cc319ec3a286748cab025c14182ce800b1ab435986550cc219a437a80049cb319fc03c4005800a0122378c7350de1395e2ad85189cab07c41154e53808a000407f4e51859a19dc364c7470d91393e24b808e9c97392c03c4e499c9201e2726c7350d11392e34487350cfd39263408df101fd1b3e33086ce800b00142014e47830601ba722c7450d0938ce01b8e328e6300dc012809b0246011403c87310cd1390e39686969c8310e41fc4e3f832603fa71ec2bf066938ee3a286ac8d271d1c34946ed8e8a1bb271cc14d1c6f01e43498e358e8e19f2351c0790e621a8a719c0c31c6301e433f865b0d120402358c0c502311a2e345872d0d6138be07f80451c5b1a143a286689c5719843594e298d6601e433086829c4f07c41144e25859a1b1e03c86c70e631d1433d466580fa01fc1ce43978cca1cc21cac39701120e52711c627093a1822710c3ef0a05387e0fe81ff0c69199e33387409c3b013c0a24e1b8372159270cc1110669385e39c86d38e921b4a331c73b0cc61b8c1d14e15816e0792709c1f9003d1d2e27080f30a091b763a586dc9c231c143a487109c1f06ec1d24e0d89c2382e07785048dab1b541d286630dc5382602984488d23199c3484e039c0618d2703c69d1c0b1cf436a42d985ce0b640474e038032006c2c44e01857609c26ffc2b904e537f622c847a89bf1cec39e871289ab135404084de9bf7006c1fb4ddb83ea0a44138430d861a032407a4a5d8796376a52dc49f0796119a52bc13114ab031407a4a5394a629542e385d314b9295653185c914b5294e52b8a550b9a294a6fccdf917ca10845ed4df99bea2f9c2128bd89bef1d143634df58862107c5ee4df3808618f420a4139807a02bc09c80549be31cb43454def810e007a0fcc1f703f218d228dc63d0a36010c24f84149bdb12842334deb8c7219326f4c61f0c4e0adc6f3c4a9011d3796314862f0a3907a603d808303c9078e0f4807d03c5378e04481e49bc30edc6efc0b505d1377615b86069bb7127c22f45218a4218ac28d4dd9843e16826ebc51d0a3618f46ea4dd1878a37426eac499008610e41e184149ba700f4059843f00a937462398dcf892e117a10dc21b003d373629a86489b970af413a4dc983f609c26e3c6471b8b16446e1c7390e371d2438d4dc1897a133c0474dbf89ca139c00f4dbd8596186a527c1fb057208ea142c2cb050912be25784b3149d) (q (ReplayFast.packedGroup 6 0x1ee410688189fd71ce47f4c6d306012b6e01e8ada96532ca4595816f16b52ca60b8816b16513f9e10685969c23010c01e8bbd08422f1a201ce1109fd000e007800308053f7e021803f1fbe14827f2c043007a11227f1c043007a2fac2d58bda9d0b3a141674fdd810e020c021803f1fba156a64ac041007e00f45cc8c95024633ba7f0c043007e138428f4fdf810e020c021803f0ab618e47eec4e90a3d3f5e7eb803f007a3f6e5e1812516a13f6608e8b509faf00f45b74c3f987e048c0948c36987f30fc08f8c7a9fab020c03d8fd383ce0de40f04779858a0952389c3031c0a1c4a3b8c7710ef13f4602180411f9f15dc2e1422b8bc2178c2de4005800a08aa746c1ed055a08aa380c50301f112d625a8e8d0e013f3605380549f9737bc20a4fc9894e1052749c2bf1d251ae61e2845e84bf00ac15481ef0502196435c825e8a7b14f40b34fc786e601ba083c193020d3f1627583d10c693f0e1e2801e9f8306047a34fbf8946177c1e8846091d33efc7e0883d01be23a27e0c0db01c222127dfc85d119603744ca47798ea21d7c07087548ee33efc3b880df0ef13efe06e80db0f513ef679987389f7713847dcc6410c691c2631d83470c9d13ee27d8709060b1b6c1824fb78c8214727dac3d90bae163a7d9cfb30e16164270bce1706093ece36b83049f630f6c7994ddb8af23adc6ed85e49f5f116423f4fad8aee166a37ec6fd0e413cf679e859a9f57190428c4fa987ce007a7d3cf3b0e453e9620785c29f470fcc2234fa180a6096a7cfcd63184e09fc6b74f9d841a0c127cdc4c30ae93e661ee858e9f2f0b8c3134f9580a63e4e20784469f2317cc3104c3b987e30ec0b68bf49f1f14bc7c6c0df1f113e2e0708f8986061b6c3a186488e231c442b24e3581b60c0a697c63d1c693076140827d1839301e603827f1a5d3e1e18186db0e113e1627185469f070d5c3294f818aee18d27bfcf0709f13df61fa82209ef700840238e750e393de633384f89b8b37143224f778402080c31a4f759e820dfc0384f738172136a246c05d091a19ea7b8c09701422caa082c12702093dbe05a8f6d8346023a7b5c0b5034a023a146c2b1051a3d760fa82709ae734546c98d751ae6068c7ae4d7387720ebc6b94a3f8bae174c51f4a398b9a17442e48a389ed3174c2cb8dc39b86191a7b3c4eb0a220f3431a4f65880e007a7b0c03f1ec13d8e30b83970e7d3d86021852098230a7c1508c109ebf16e411d414d8326030c0a64f5d856a0e4a032ce7500c93b3604980210dda15ac26b81691d993d6e349814e9eb302740224f5784c2012a718c0371c611a5605f816f03261a527aac1ef0502097a35bc29f059a1adc12f4f53853e07bc13e825e9e87127c7a14e4b831e392c0824f518e22158a34fc06308e21a7c0bb4f4f9c0a1b8a7a6c4a91bb93d2e38d85909e930d543294f47818e057a7a2c4e30a05376e15e8dda9e870f2c20a4f41815a01ca79fc4771e7b0f141fb4f3b8db60c0279cc4e30a093cde22c8ee29e6b0f4c2374f338e36163a798c3dd08dd3cbe27185089e5b19042914f2b8c820cca794c2e30c413c9e27085069e4b0fcc2854de9816a15b40d28de89e47014c0a34f21899a15d278fc62f0b360f1c1fb4f1d89c2141278dc2eb06293c661fa859e9e2f190408883329e2b15e42f24f1388b21502788c64102221472787c4df0c913c361f9859a9e1715f400f4f0980a6112a783c7070e82192215dc2bb07311c46388870509f13c160de85689e070f4c2c74f018afa15ec00f4eff895615a277ec4e30a813bee0ac8ef989d2150a77bc1d5038e023a77ac2cb050d3bce07081769de3099c2f34ec78af2167266ac05900ae05d60dd81749967126c269808e8d3f1bec34f4c7180ba123c33d4c6d8152023a231c46308ce0f14240419798da064c0cb4c6d98e231b40cd8cd498e306640ca819d18e11bb605b8ec6832f065c0ca8cb28807100c37680349d37069405b8e9a9ddf15fc2f24eed8aae13a42a04eeb834e03340af4ebd80ca3af40e042ed81a20bb40af4ee9826a0462773c63503f2007c2bd82209dcb066418c80fe9dc713a42a685409dc3051c08c417b818e067c0bd815e9dbf057c0b180d30a813ad613e81ef1c5d38e604684d88d03124434046c98c0e3ad430245b58b0e1b222d7c5af0b6a18d2713c05b054e38e2345c319017e389c34580fe9dbb1d1c1fb4edb8932105276cc4e10a053b5e01f81ad011d3b562b581e69da70314188813501e93b460d781189d9f15e42cd4ea3807e3a8a766c46900cd3b2e049802100893b2604684d69d8f15ac0f24ec5832a05326f3c1b11bcd3b0e30386050afe17aa760c4e11c413afe2fa808e9d7b19dc3524ebb8e8e0fea75cc4a91d39379e1618de69d6f15e42f54eb58afe170a730ce6103813ace18b83929d630f0c1fb4eaf803a0fe237fc67b0dfd3ab600c82209d53085400f4e9d8586181a34ac1010d2a053274bc1f904413a3633680349d0f129c739c3c3082909863348e6304c1397e06281189cbb13343134e5381fa032c7104e3f898a189a717c29f1cbe097a716c18700dd38a633680449beb0f0c1fc4749808a19a472287248d6b016c13e81ef0d691d1e1e483c70c691d160228e2d1c7d1cf6161839a866f05bc19b4735816e135a34bc64106710cde0608696865f0cbc3168336820f) (ReplayFast.packedGroup 6 0x263798f61007e00f42b58009028a3f5c3b640098de617147b0856b083a105c043808300f6010c020803f007a005c009829109b200ac004842508562d545cb8b75179e1a8c09283f707f22cd40a6861d0b822f7c2d387f30eca03bc3bf806302da1e640c0cb6106e2057a0a6c03d00860c3c2b58b7500822e5c01f8b550106004c3a7800d043a05345b0818102be0d8407a835d174a0d145e4827f06321e320a6c095007a010c01f8b55031e05b40e086a50d260532006c04118d50026004803d0d462cea004c041007a2e6c0158043007a00345ee841700f6021c26c801707ee015c2b5803f007a00cc5ac8b7d024a063c04a82090c3a2fb415684930b560022104c03d0ad62df404a803f16b2049404180130c422edc1048405175609fc3a980ef0a9a05846e88b26880b021400a827104e60d842f08b26841300f42b58b7d012a00fc5ac812501060dc47e08b270a9a3742006c043007a2f7420c8bd4801338c4004800d080900ae021803d17b62b6c01e807b082e021c26c86a31672005c1fc8be9061e15ac01e8b7b012a00fc5ab818f0106004c104827b06e20dfc7e080f516c6046c0b68ebd005608745c64209808200f45cc804317b616a42b58b7b012a015c01f8b57031e1ab43a7861d0b822fac12487990f660ab42498b8d04121cca356c041007a2e640218bdb0b52021400a82c50c421ab413f8ba904e209cc1b083730be62d8c0b6877e8d5b3fe43cc46a380f63dd2148c043007a0a443518adb17b51a8e1488043007a0d6c5e7842b17b90d6e01e8419084a2f52148c6f308d217147b0856b083a020c009801508e611e418786a306b609243a78b03165603ec1fa822105220dc47e086ac9657021400a837f03020dcc13886ac9607004c00a8b031ea203d2356c03d1ee202140418041007e046c1a2839316ba2c9c5ab8b9916f62ce45b18ba9166e2f2a1adc41d0b8a1bcc7b0846908e611e4351830f098e15ac042808300f6004c3bc835b1f821d3c174828f06fe03d40428083008200f4019811b068a0e4c5ae8b2b17322dec5f08b39171a2d8c3568bca96bb010c020803f007a2d545cb8b75166a2d845d28bc9166f05b473f4b2b808200f4019842517362df45f18b3b171e2d945e686ad85561ab23a7c043007a1d3a1adc08500f6004c1b9837101ea0ba408d835a8ef3010401e87788d5b017424586ac964f010401f803d084a2d645cd8b7d17c62d94150818f00ba122c71946a38ad60db459386a30622004c1bc835301e92c9e021803d07661d3e5db8bb1084a2ed2351c39f06ee2d7401e8f71010a010c01f8033002a09c43a78b2716562e445c48b4b171a2d9c5c5818f166e122c3514b91805639440344b37824a063c0e14b2b808200f4150829f17212c9e01e8f710086010401f8033166a2cac59b8b271822063c2458e2496bb021401e801504f609c45dd8b2d04fa2cba33fc67f06050d6e0218041007e00f40198bb117262db45a78bb31662063c02e848b012a392c5d6835d06b62d745ce82a51c652eee13f828317012d165e3841b17752b6e5e9841b17d11bbe377864a8faf10bc6d647138e7e1912379c41d10211bc63788433086a36b2378cda7086e36a2377c7390e0a13fa2e2c5c5007a010c5a28c69086e319a2e2c6ef15b5107601e855d083a1c4c2e28b4680131bcc3788df11cb2002408045c58e26157420e8043007a17145ed47138aba3f7c20e8add010e020c021803f007a14c4292853310061dac70685210ab63ce42e287130fae2ef22e2cadd1fbe00fc01e85c50a621494299871310061dac0da80ef028a1f5e1a987d69ea30dfc7be45c5883a2b7420b8fdf010e01ec020803d17ca2e647f984d7083616a42348bd308e62f842e288231ea23fb41fa87fc9fe710747f947138a621494299876b100603c43dc87130acd3fde2bb859c8d5b00ac3564fed8ba2175c40a4db98c5e18a428f4c6b807a0952581c01301f20df407b47d78f0606ec3eb47d585563a3a20ecadd1fbe1f54635841d160614c42928db59006368631e8fe0883b105c043807b083a109c6d08db709ae11a423985c51b6931ae21b84291607010c6d5863d1fb91f565818cc715ba010c6358ff7086e1f546dc8d148fab026c2178437082e3f7c043807b008600fc65d8d9b1b4e048c26b846908f230b401080450cd619dc033871d02d206ec3ea876b0ba21d923eac0130faa0d3c07d47d584f6010c00a83f501e2088469e8fed0ba20d4c3ea4ff7882e3f7c043808300f6010c0098da91b62135c7fb85310a4a14cc21688030ed6367428080ef027611cc2ad87831a2e151c0dd815f06da1f5a635c41d0852109c6d0842708522c0c6638c6b1a3e36e609d8fd498d7109c20b8cc70852021c03d8add1b6e135c23c8c31012611cc6da848b00ba01046aa8db9007e32fc01981231c96365c7ee86411fdd2c0e58186ef8852109c63545c58782122c2d186ef080917062e286290b812c0e0218b02998f010c601cc03086e109c6c24c039b0610a46c74bff97fe331c0b78c0297ff05c40b58bfe9ff73ef43254ff98c7a3f427fac4590bc92b7656e843508663fd47fb4e4b86320aac7254ff7808636b256ec0431fea00f456e4ff58846108420f8ff3807a2fa27f8cdf70c951bbe377844e82cf020c009816106e6059a7f7c08501060eac1cd4fed8f3a))) (q (ReplayFast.packedGroup 6 0x2d4207fc02900ae02fc0c7814b012a19e433a8e4d0cb219ec11280fe83db002406b8417002e3c741fb419780f611e47ba418d817e0402035c06b0086300c0c6806b0012010c0cb81ed1aea10dc6bb41ed83da0634004806b05320a6c05f811f013a035c20b8087010601ec021804100661bc41558393051e10dc6a88da505421af4334866b1c8a19dc7728d95075e3b341548db0851f047c04e8087010601ec02180410066353c1478da305421af41d786690cd619dc76682a91b550e4e00b84731ba23ce41fb42ab985e10dc61642a98336123214dc043007e32ec21b8cbc83db01ac02181ec852b0b2c1d442918ad63d82147c09d0086010401f8cbb1a9e364c1508290832f010c06b8417002e065c0f683f707f2141431782490b39065e1dc8299058a06d40218085010601ec020803f00261bc414d81e503be1bb4263811b1bc20a3c1b8834502be0e4c14a8197086e354465e8d690d16365214dc37f02d2010c37883b905320b140da8085010601ec020803f002a0ba4263817d1faa0dcc08d834504e20e4c14a84371aa232f46b48cdb1cfe365214ac043008200fc65d8c2d1ae6353c04982948533010c14c86f108f207b214cc07b00e20dfc039429583321f520c6c18d00862c220c6cadd031a01ac004803f008632e405f81290136008c3a441f1810a020c1ae83928383063c04d8666831b02140418043007e07040c7818d0322329c6378caf07560d741cc41c183e2105c043807b0382135c234806b001204a404d8023008600fc02286690cd6391433b814b05322fea0f8c08700f6105c0e084dd09ae01ac00481290136008c0218085007e005423c8475008a19a43358e45052a0a6c7e3827103e232dc14cc0bf0e4907c60118043008200fc019842f1aa232f46d28d69017e07c214ac09b0086021403d8033002a003416f861d1f8e09c414a8299055231c46cc842f1b490aa66cf842f1b650a6615682a51ad50a560218041007e324c6a68d471a4a354c02e82a9091e1cc20e0c06b001204a404d8023038238a435341c18aba01ac00481290136020c0218041007e004c0e0816902e20a546098bff17f6057c1ae836118561a2c60b429582d605a4041807b002601c423c8475052a3b8c0b042958086335c2168cd880d7010c01e8009177a01ac5ed41f1877e07c20a5c171029507c602d81f10cad052e04a806680d700f4021803f16aa105c090872d09e6149427a8bcf00d6052c01e8043007e2d5409080d70106004c09f87330ec22d84290854d02c1052e01e8043007e2d5405f8041172e1a94080868d0dbe052c5b0818117920aac18c8388829700f4021803f16aa005c1fb8041172e01ec02c8695166a3cfc23c806f17ae2f6414a829909062ec435180a51c6501ae20b872d09e6005c021803d09ea2f3c1fb84690a4a00fc5aa8121017e021400a81690efe2cd4014814b02fa2d840c9837306fe04041388687174a19dc033806b012e1bca0a5c03d00862cd45ba809502951dfe20b801707ee010c01e847900922f623a7cf1d0ebd1cb606b872d1e3a1fda399c03d008600fc5aa812101ae2dd409f816b0ea11cb6021803f1e7214842a68fdf0e3f1fe429888028303020c00981808d4b00f4021803f16aa020c009819903262f245b0818182fa0d740af414b807a010c01f8b55031e02fc0208b97010a020c019818103821a9c3528e4d0d261cb4772831717920eac1c9835d02962d820c0c043007a05c459a808300f6010c01e801302d205ac0c0806e8def166c37ac62f0a111bce1408bb104922e22356c043008218f42e146a385420a945ce466f86321c7a333c1231cc20112227c6f7089d171633384f6883b06ec2b44009801210662a48f60880b0274150867b1c6219a4000804484230ed42b7414d808600f4114814c83db07b46cd84371b3907b621687d682db010c01e816d009207b42028bd883db10942138be682db00ac10884048057010c01e8df917d1002620e85c50de600240f684230852109c0158db7084e10a4021841918060214041807b008200fc1d982491a86347c6aa8cbf004a026c091818f008a19a43378e3b0d5207040b682e90c3a36ec2d58e8c82db0dc414c8fc1186205b466e402b801207b421384230b8a1bcc3518d89005615d2351c5c50de600240f68427083210a40218041007e300c68f8d55197e35e404d8123031e1c7c1508e8f062e3fbc6cb465f854a3d5220cc56b00563632114c427042310a42118db683db002402186f10de6002420c80830086010401f856b0452360c65d8d4f1a2a026c091818f1b5a07b46ba82a10e3e3a3c18b8d9307561cf431085c11b5e169c307882083db010c1d982491a7a009402180411a9e021403d80450cd219ac71d865f03da0ba430e8daf0b4e3a320f6c1ed04f60a3c1088d670b960a9437a42298012010c6018009086e1bcc2e284190ad6010c68b82290d463fbc6ca46a3807e010c65e818f0246026c02087d51aa108a601f8043197a063c091809b00823544042807b00260c5c38f8d77068a08a418783b301ea0dfc1744229808600fc65e80411aa218746d982ad045110ae3e982cb0ffd10660218dab086e36c2202c0430de10a460cc8e8e84130c5c1cd4009808600f40048df917ba010c01e814d9bf22fa4021803d1bf2107c5f3402b8276004c187818501e9) (q (ReplayFast.packedGroup 6 0x892601c52507b613da5ffc3dd1e651cc63988a9897f703744324b29977e2ca25f6c4cd0c4513fe27f872097d706ec4a34be785ca189a5f2cf0b0b391cc63988a88977f39e43134b959cf6189a398c373121e2e5451c873096c318fc19a47318e6237ac56a4731937a03841b88b95168a2d840b48bbf07e21314240859b1cca18c4398804317c92d962bb863f16c92f961f8859b0b4218bc3148ee697c702240ef4b6196c23bec4874be1841a2f7e7f5864896c32e541b889bd16c20db450e4b61957e25841068a3901c20c1c07087d307b629145568e3f03762d825eec4c70ae12f6e319836a97b3131c30f4bd785ca3a625eac63d081e14625e9c4e90a311bf61068fa70b2911be23786fd0b292e565448373172a243a5e7c1db0add2f261068300972b2e545c9c8b7172611825dfc7f91efd2e561b88b9497630f745d6c7d3060d2e967fb85c1047a188a5cdc73315452e6631e8f80972f133430f4b95937a038455f8a6107ba1f4c7ce89608d4b09cc15886a49727125c251861e860b0c143914b918a4e3dfa5c4c5c90c892dd624b856c96cb08d42e144ff8e0e13fa1e8c3d10b112d86162876896bf081c1804b5d916e11825aac497094618925a2c4f102ba150a59dc3dd16692cde2e48646966b0384595c3030fa71f4c36c449f8796127c2304b2989461822593c473092e140c27284e308cd10b62168520964b06ec0db88909613385c3244a2f9b7e140c28283c501d2007a379c6f311bd21ee43d8a2f0a6e224243dc5310a6a21ea581c5030a0a0f147524add86820cba0bdc17b0add2b6e00487ec8fd300243f44ab983520e62520c4eb003d28fe73b86489473131c2b64a37838a023a518c2350b8127d631e8518917f13f43838720916f0f441e2859a901f13b400f47f98a4e14ac51847f78c5e18a428c47f39fd6192a36ac6d506051f9639c86468fbb038448247d781c21f560dd81788fa71c1c27e47b387220cca3ccc6390c691e3607080df10891dfe00f82fb045313b431a4049845201223bac4ed022a3cb23b4c3031e9e0ea23b0c3a91cda191a3a4cf0709fd1cf629384fe89bf137c32547338a4e3e2a398c4c507e21112396c19f011d1c9600487a48e3f08742d0471d843a1672389c7390c891bce0dc88708de3381c18344fb81c213ea376c0090ee91af600487e48d6700243ee4173837605ca352c2bd0c411a8e775851c8d2b03847c384fe8d1b0af430244b5813e12d212fc05704bd1a2e0d78ee08d0f3074603467b8b9228fa33cc2b51edd19d605086b283db06ac0f640678356019a333c1ad1d25198e1608f5e8cb706c439e4657815a3dd2301c1a50dd91806049871c81a706ac06942b9857237222e2c24f0c4514f60ac854489eb381c181448f841a0a22246c73b0c8d120e0ac829088eb016c02b820d089f0a243608e05060110be2a6856c885b3eac0984401815238b21e0c6310b85000e04e8002875f18cc19a4005815a01d2001c00300090e4e254835b8362156a156c5d30b9a27d2155c5d50b9e176455c4229845237e2024c22917ce01245f4422984521bc2154c6410a260cd2152c5c70baa174c5204045947628e451b402180420112069c0d30a790a6e05380708267031409980f6853322dc45f83dd11710a462718542851f06ac7a342258c6a1d1c104c583003d07c61ce836d073501960fd8dfe808b024c032804483db128429f855a832f161422b85e48327008c7ac417d818a0c7c774416d8c7a16f20b3c1f304750536300808d0c05052e2e4806b9f7a191a004c03f00d600240a58427085232fa0a5c03f007a2d5c2128b58805700ac3a041038b8a192207fc0d71e3902fe331864a812b17cc2e040678a7e0582019c08500f60d4c174400980d600242138429164900ae38b8568801301ac0a68009005601ac06b803305223c747ef871f0a4a14ac40740338242035c021803f007a04fc29080670a9a0d6c0cb81670065019e3b08fdf0a621daa019c0d7007a2ca40c487508057002405f806b01ae105c01f803d02fa019c5bd813f031e00ac242840109162f943b2810117c2368434383930ebe19dc5e983d7005e1d740a58475167100ae0be803d0012035c01f8067027e2dec0208b9901fe01ac019831706322f2c0158be908362f4c0cb8b3902e21d440c483ab03e100ce3a6818f007a02fc019875702063924051809517ca064c59c4103808200f45cc82a1055a2ed45f5816d0c3a2fa43b483470bb21daa033c06b029a03fc1da8417010e01ec004806b02fa0a4426b846909ba010401e8b99017e03fc04181e502d207b459c802902061a1c34686771c56019c04b8bb50c3a2fac7f182491d1a2e32081c03d00822e6404280831dca040c1048bca83db00f40c9c19715b505f600480ff007a04745bd83b500d600f4004811b023a2dec0f68be5010601ec0ef8169090a010401e8b99017e02140418033002a061c0be837f06e62ce45b1827100ae02640c98ba9054a389c32d8eb3179507b61488fd481ff002401e80ff03da047c0908bc283db01ac01f803d16a2109c65540ff807a331c07f8e1117810606385871281ff01ac01e80ff198e2d1207fc009007a00fc6638b51017e01045ca806b0066065c59981ed08d211cc5df848b078203fc5b7844f0d0e3b941128bb9032606045af4225998e00f4004803f031a) (ReplayFast.packedGroup 6 0x18c47da8a5b803e038c0ab8f6e8fef156c3fb452394b637b42914fd58c663caa7e8c4130bf205b27e0c2d70bf6188a05dc0a7182e0fac00f859d06e63f0427881570a8e3cfc2398451177e02ea7e0c2070a4a3dc27dcc62b0c5a03527dace3315313de643c8e4a9ee33dc45034e33814e15e47198ee787ea166a719c0a706e6305c2bc859b0b3a395c79f847308a6118456d80bb9f8638cc0478a3705ca02ea230c2d70bee188a036c06d08f9055665b801f01c605542768f6e814f0dfc2304073814e01ca637c57b07da166a08ec129023a2d3a230cc1708c231bc35e8dbf1ef216842cd85090c6218a40748ee69ef33de42304fb384860ce27d3c32f047a16747bac6310c520cca6acc35900aa095a637c5790b3616741f682171ee911866ac859b0af60dcc7528c6f15b6118454c4fa58b6e18d27cec6410222147a7c3c577046a3ac47be4f8183620e626acc3731f02166479e8d5914013e162a085471dda06ac0474f818b3a18c43148edc9efb18fc2e14f7987da3dd656d86968177013c05d4f7197be269210cc57d04321672230c461003d3dbe08580d49ebf0bcc70c45638c82158a7acc0ef03a615bc0c480d30a093d562a68ef8987f30fc5b78fd916853d460778f389e9f26ec2e889889e8f0fb427285089e6717cc2f342298c7a08a2787c2b91bed356672b8ec69a673c3c6ac8c1f050234ca787cf0f04fa0a0c60c4f0f981a09fc6954f0b90f23b92703c1571c0d3ba615882749dcb13a47dc4ee185620adc2f34ed18af23fdc2f9828d0bcd3b3679e8f149d4b3a947634ebd856209c26bac07d1ae93ace0fa82769d4b15e479e8e568eb73a4c3ad4e998b3a16842bd83f69d272d5c6208b47024630e263fc8b708bd2d5e7498b57025231fa749c11d023e2dea747c3cf08bd39fe7ee8f609cf70b0c3044e79894a105272bc5791e2a17ac0fa8e489bdf0bac7dc4d698112023420a8e5688c313c40ab84611ad2151a230c5410a8611840ab8dee82a7054c2a14e778c5a3f4465b4a258c4e28943104e6d8c7e21e431a4e6180fe01f41cc4e51884210d45de4e4b8c8208a2724c5eb0bee09c271dc2ef05e2007a43cc2f510f1336603f80810c1129ce2aa8570944b127426b487985ee007a43bc87910ee14d451248798a5e149c43c440580721012514c2c1047521f666c887d145229ca719c15101c607140c44cdb900a20bc293881099af190427682f70c691a5e6df801f01d21412292c52519b6335a1c9c3930ab606bc34b4e198c823862718c111065d14965258a8f0a4a2aca6b6cd7b1ada0e846844e2d822e3cb2715c0c9019618d2714c0cf0c6928de0e78a369c4f068c1cc4e258af21c72708c0cf0a3d381e27885429bff14ac4ce4df98aaa045c2914985931a12b44c2452d911e14b45164017802e00f402183fd088d260e1068fb290b7216c29b8982909737e4295852f109537e649c8537109937de31e85be9bc3147c76885189b9306047da49b78b92174c4db479180121e426ddc1590a8d36de11683349b67015412c4acb8b962b2a6d8c4cd089136be1068dc49b5b0f4c0a54dab8a9a3bea6d4c963041a26fa25cc4c90972023a6d3c1b51bed369631e8635041316041044d4f8b06353a6d1c3e90a11367e2628f96881318fc11a85810812170a6cec40f088135363208d4c9b37014c2234d999ef2192a6cbc2e509a2188a6cac3d30b291b1636287229b270fbc63845918b9616426c6c1591f0935de28e851f094a156a514c533145135d604584d69ae700243f3456389d618d2201c4030ac535ae7d4859a8c2f0b2c30b407985920b1c03c4d69894211826b3c5771a85355637d846c9aa718f47d24d51881e11226a7c22f0b8535361a28e189a8f15dc2cf4d43881e05b269ec63f1f4934961a9814699b3336443e4d178a4e14ac297887899bb0fc42cd4cdb8a4e14ac51a4cd98a5214b45194cd794ea14c45154cc794ea14d44464cbd8262375a43ec89710fa14944454cbb80121d6a4c0c4b10966260265ccf0f0ac532de17c82fb003d0e8e16583a2995f0f142304ca785f215f431a4c93895a14c42b14c7181de142a5c9c63f046a15dc2df4b758afa15dc7e54b2781ae3e22530c3dd14c128760708302941713d40bc49f581c206ec165876891fb018c57346f18de22a62398c1bb0ac91bc639886f109c6150c51c8b748de30db4398837111fa120c5c989bd09c6150c0a48aad0de2243a47ec8fd0e6211443878b2717291bc650e8961157e083460386f102e523f61b689bd06e22b5439884e30906150c0a48c93168a31c4556849f1e72140c06b83d3141627d447e4a0b89ea05cc0bb8a0b00c624d2638c37118e20fcc56a8aad143a329c2988a44994f243c32487390d36298460e896098e322dc230808718e12d7624b8b5c91fb24140a588fc9927324c398836d09c6120c7108451194e2ab427185430292287456a8abf121e29142eb85310c961ce434d8c0702e5329e1fa83711f5a1204037807f015618243114c93964e1cc2638c01f18df15f42cd4b95972a187a635c63f0b0618d2634c0ab00dd319e02a825a8def03bc37b476183761d82618cdf70c9130be1798fba985b138c28183c507f130ae06b8302983b018c0ba4c178afa085c2ce4c138c7a18d2608c22f0b0608125bacb7508c2007400b8b02980f035c79c42258c7e)))) (q (q (ReplayFast.packedGroup 6 0x23362f98c66907f20fc47580df11991e363c68bfb11a540ce63c8c732063027475a502f81a2057a816c0b300a940ae77090298bee1882813c37506f203f23b4c0db0ed1409679e83fea0471384609502183a63c8280fc20717bd407603180e102f1406e1038ff696cb103c5b24db187e63b62622c28104fe3112238c06308e12cc66d881e4965b406c596827d1661406e13f828117054066126859c878318b41e04edb9e863b6c23e501781ce3c6608581428deb0fd437a8f188253006c2778547025215022a7c4510a9e150206cc0d906051b1614586c50b2939d673a8600936f172445249af936e26bc2e689b0a02b102c28f44b5890e12d2809c23b04a140460e5900f8aaa15ba806c10f027d402e44d90098b9a2272536ca6d0a6a221a541c863041a227a477c5270a5e224a468c8ef01be234244ac5270a5e225253dca7b1516171c54150078bce280205dc345017540162e685d314ed2a0653c85c91501242648485c71221400e16b823104b105460a8861e9bd3133472e8de91e41400626886269fff17ec1f04d7d8bf618826a4c63f0671119e6a48cad063235f21e7c3cf0a76119a7fece2b003d3fe62a3828f0a813fce1068dc69fdf081c6e34fed87ea140a7bccf79003d054625481508a7b116429e4feb84a6095402983589fb713a47474b79813a02840528b7891f7174c47d4f3389c23e72366c4e11e21186e25486cc82e315fc799416b82e2186c0b54cc5818e032c2a14cab8be63bba0b8c17102d5328e31e8d4f1ab2007a600c093006909e615e827897fb0d0411a8252976b0f642c74b8d8ada02dc2b7416b980205ac5fe461b82de331220dc41b0c351b3616186048d531aa43664b4f9fb604b40918caa96972d2c096812319452d2e5c68b4e8cdb2d2c096866c971b04945da4b4b971a04945a54fe3803203d27efc5ff04d6179a7eccf7704e13b7e0d483671dbd3f5e25086b89f833ddc7004fb580fa022c26c4caf892e32ba5a0c06310a904a60d5815e823b04a408e8b4097df0cac19283ba8d6b2fcc5f786b517e13dc600d83f89edf007400d82fd0e8d211614f82d0863b0c7450a88750372238a18ec31d11f206dc44c431d837a06ec4224039806e00e418e4f3f88b2151a762c11102893a1604e8e8500693a8675082209c67356443c8e189b4f18c42ce4cdb869e336a6bfc4cd0ad935ee0298d509ad3087c7fb4d598b0210442e14cdb843e305c6ec859d062a0f24072801e83330c6c18e81990201334e319862d0a3903ce0798f38991f323c4278527109925264a489530a522152647c5350a5e251a633c57f0b7d30d66df850298632d542fa85e494e70724537c38d0775296e22e85408ff30b8c7fb86270c4216742d0849d0af2182466c82c104a609541a9843f00a91fde276851e8b5716ac2d38d8480070a84001474f833e02dc72743bf877e00c432e427584ea09c410185e48d1b178434641298252048c61a47318af2179a336c123191d07a602180410b8106fe2bf8ef0800318e4000873103d220440df882f0a6a14c429380870106004c31e8f610ab619b407a874e8cdb00fc01e8013027e03ec7a283d3104a19b43f64731902206fc417853519b638343b641bf837e10643984785836a04fa398c0010fb2204432487410e2e1cc43c2875b86e61f3a397c14b0ec51bae29a83bc800306fc31e882500022b6c04380831ec2156c7a283d30cdb0fcc0a5881c80031eec40881bf0cda3d842a4839f007e00f400986eb0eb6051407c875f0e5e149c0048c5d178632ac07080008eb70d4c3b646eb9ec2152401f803d002606d439781d101f61bac0a1472f8d4e1d7a375c1b50a921a9c1a9875e8d4f149c618466d902206fc7b08549007e00f4009811b0a6a03e43248da71d2506fe31c882e808f0d4c0a240018136063c0df86a70cda3934023800102011a66020803f0c6218a419a448d87e63eb2242c59b182e3ea220dc48d0e5d0f8605b8e68877b036c7c44151856e3daa05dc0530222050a053c7f9144e14c4537403b98ba2f0c08f8caa805f0df41bf8adb014e00bc263862705ca2efc30f803b0aa6128c2b8818708f900ee77b8a73011d00be0538c17005e0fd4637859b0c5e14240748adb003d00be05d8379005e004c01e803f00f6020c07c81e70d661fa40048d170eb500be05d80a706e60de42348c1702d2162c01d8fad0b3615ec0a88db9003e031408a80cd017a0d641ca85251afe363c6c18cd318ba35ec1de841b1d8a00bc1f086eb0d3105467a18edb08f500ee05d80a706f2305c1f5801f007615dc2cc8151090a381c73c86f7822a36e2242c6290c5e121400f415186b2054403f82d718cd12166b481510647045428f8e790a3905461ac823b1ab20b94129403b982e029c1b980bb07d6007c0a884f102ae151c22c8277014e305c1bc83eb003e13c40ab854708a211cc79f8e0702d200ec7e08e070ab20c8a01dc0bd1cf23c2c1ac83950a4a36246698d5f184a360c6bd848500b2065476282a7013200ec71b4523822a0cd2199c333047e0ce2191cbe7011d054629283730b3a081c7b840e3864618d205dc0a701760fd437b40bb95b6305c05d859b0c5e18c42bd8a5b0176166c2bd86310c5e305c71980a7003e038c7b7859b02a203342bd86290c5e3eb4291847b09763b6c3fb40bb814e305c1f580bb0c5e) (q (ReplayFast.packedGroup 6 0x49c0908b428c030de41b6815e81332d3c04c459f89c23fb22c6c3ef0a15157e2f787308a97175c2cb426784ce17aa29ccfaf07d2145e00f858704de144622c85ea89bb01bc03f80ad1bfa09ca25bce5b08fd12d63188629066111de10e8ff6879f000473f43cd85863db21dfc3bf1ab60a0469a43bf850609fc69642a5856e18741744045808a19ec1528a46829b053430384a30bd50cee2298eee866f15e42cf41a78172069a083c23b062e041a14cc6ab0a9507162d88fa483670dc4032836a834f0adc73441938c3a13720c6c245077505be3a3801e82d71b8429c410589420f3a079c473195d027e17286270166096a04ec87d10ee345c29b85311105008601085b90582129c7a18415079a17ac3044023906e20ec2938842804300840d88023072206a404e40698a5e14d45354023894e16e4160866303fe00840d481b10c1217ac01184c51df22972011c0210352198c0ff85b9094e0b0430485eb003206c40d681a300fa189c12182df05c609141ca836f06e6008c07d8fc71df201a404f80c382d630ea04fcc3f107100b64fc89fd0296281a014c9eb10de14a42978ab2804f059c12d4021858216e401383cb1e86129c30485df005237ac0108ec109c2008c52e80f31e8a3ce42ac854307a610ec6ea80f106ea0c3c0cf81a70ada0c7404c802d1a12342c2af8d06813334245b7812718f500b644888970296224a010c2c10b72009c1e58f43094e18242ef802900420dbc0208e3b005a198c0b3801901320df418a80f7021e014c0a281a5033e027677c89ee813316e41608041094e009c30485df07963d0c014802106de00b40b38e3b06ea198c00c8deb048e0d3c1218e5d0c4e38fc1bd8dd514ba3f6c7a085590c6a054c28b80f703c6026401a8e9310ad02660f18d330132012c4374099965a21c2025c127025604b4619402d879638ec08b8def1e163cac725850d1fb60cfc19d837d1472078c0b281b2805301042ce8167047e030a011c5b91e863b042708a5d1e8a3ce42ac843b1baa33142a181530c4e067c0d380f504860512010c5b9004e3d0c1e58041004206bc2ac850d0a22297471f82430126387c3314021804e129c2dc82c11e8637ac20b807d0c1600840148e5d0c4e38fc21e8dd514ba3f6c0a980310cc6059c00c81eb03fa03ec0388023034e150a011c29d04b600c40a9818b004604fc0da819f06d600b450389eb0a4e26b429388f901c20c0c36c86a1203a2942016c94b12aa149c4b34023853a0d641cf8023005a00d6647894880470a7404d88e9004600d40258bbb165d012e095809d032619a43388e450d9e063416882a31931008e14e809b165a1a1c011812b054e3d5a01bc78d111900d66938d5b0b1a355a016c02d189e2fc41418c42805b31145968bf3013a1ad2014c2430052045c6698f2a8053091401384a70b723d0c30e844b048608f416086090bbe062c0208663003207f4475846908ee00a4087814500d228dc07d4029882e03e4014850f0a2e18d2014c02918b62fd45a18c4718a230dc04f8281024e3dea014c02d182a35746b08b9f0052157c25a402d806a2f045dc8b8516a22ccc5e282a7005a00dc1408099090e198201ac0230256012c334866b1c8a19dc0c68bf919120a043004021804e0f2c2dc82c11e86182c0108a5d098a38fc11e8243048a11a420b8041089611dc01a823b0187045c049c8791e5500d600c803501f203ec08781c5028900d66128d5f006a3172034c10f028500d60148bc30126300433586730cee1c0c03482811a7e350424384b68043129c2dc82c10c1201f42748f1302a6008416f803102ce01c414e40218b72009c2748153094e0b043048f131e8601f43058075006a189c21e8dd50062198c0b3801903d634cc07d81050236043c09f819f0186008460c8b39183e40c4606402180423594667816f053100860108b63066e2f2a010c093004238bc0b78cd0820b34cc04d80c398a62d1c6248c5717ee024c75a409b8136030c45c80df1165030e06d80dd1231026e426883301c2211a01ac5b9004e13a425382c10c123c4c7a1861d047a091401a866311d6112a01ac4e90063045c7db4027831616e416084a70c16182475b85eb0c5e18c431483cd03fe105411d8417062e045c795833304860d141a082470c4e375428e81a503560dac06181050062339c5c580270ce900c60188035174e2ecc5a68b76806b00d467990331a32343c6648cfb024e1a1201ac09b006a19a47318e451d0232847a98c9c820b34ec5e887451a25030e1df80c3020a1d14678903119f11d16012809b006a19a47318e451d02327c7a98c9a820b34c46728d291a723234666866d0d09030e01380c3020a19d46708cc1206633a404e81270e8919d604d80350cd219c472286cf1d02321c33a8c8a820b349c6958cdf190a332c050812d0e89030e01380c3020a026c01a86690ce239143678e81192e19d464c410599ee31dc67a858d024e21b2061c1ef020a40cc06190311985041604d8b6b1d6a013443686690b1a39146bc810519490efe438886916e60efc5db8b4d16f92dce5d78b4d16e521a65c18b670cda2e1c1d08868877f07bc2c6886d16d62d6c5a480c380ba00dc06181071be20efa5b5cb4b169b028475a487197562e045d18b6b17422d345ce8ba90b1a0e84092887091d700740ff859d07f9) (ReplayFast.packedGroup 6 0x1540408df3082a16cc1178baf18433c7460fcff707f5306e21d8c1b00aa10ec11683c3046a3f2c2768e791e21306e1e1843b007a020443c8415046e16cc607453b8a7612847474c198c82147c6dc8633181d30566df8508981f158c7bc4c01990232d41d08ca48a0f2cb42834bfb8c6a2fe62788bf8901f34bc275880e97f313bc00f4bf7834607925fac0cb01f52fce2ba81a50ad92fc62bc861311251106266844097cb099c2518ef097c727043998a8c97a3049c6904bc5824e33ba5ddc6b10bcd2ee60ae84f101a90d960d48365205d2ed62c2858716592ece3788efc8d1f1a3c6f24baf807a3ff25d5c4e90a392ea60228d8e908319a442080e110c12e9e6228ae0974b2b3c56b85c715892e8e54785291565038e43c80e29743131c5cfc62708fa02ac5ce44ff87ba13fc7cc4b9d80de11f25c6c4a30d712e2e2e58bb484f3139c07a421985be0874763862106fe087438f8627043209e2468c4e10a063ccc46886cc970f014c7624b3d82220d14795499b87e23b3a468c3c31cf1058e2708f1d1e662cb41e1850281a303440b181a91e2d222e43c801f0b0e3eea431c8f90a4e23c241ac973017620d23c6c4a308bd1d3e10e82df0b42188410c8ec70c4e09e605682788d53155401841f9824a2cf201bc78d006e07e447846a3803603ea0e1c013007a070a347ce791b71184e2ff8eee82d705ac347429d90f20a72166c97911ba03844f541c381f6050a050c0a1059a1aa40e1449f9bf603ea14ec6411c7a024a038c07106e227ba131c8e50bae240a0fcc0db133904a609488d101ba036c4cd41299116210c070886280e30dc40fc837f1eaa3bac2a68ee31bd613a4094851d0ada2e342b78f611bca148424f863d1bae1d3c1318ee100e2166c14e8435840e0b7650389f91cd627f2147c17b1e3907e61b889f306e20dec1bf897911ba07e41b8837f0c7a0dec2748deb051e281c4fe80010dd621bc78e85031ff2039c1e98fc3029608644fc428f86e20dec1bf8deb051d07e66f5837106fe0dec0fc828f92f210d44f941f99bd60dc41bd8a0703f23ce406b897913e63e2429a886e83f30ddc1b8837b051e1aec27485430ab2155c78e80e716ea140c06b8fc31eee07e44ed837f06e223741bd837112f20dc44f981bb09ea05e402f82dc851f0dfc1b88613051e37ac1bd897913e63ce421a461389d20dfc1b886a28c1f18c46fb460d8c1a33f43078d1c8c1b184c3068d028a3713a428d486b94a2239c3998a4c8d23131c313443591ba27ac3998a06825f1b643488717025e10d42b4483590d6236406f883490d7038406d886a8a37146c2a0412982523b8c2a6856d0986146a16ec29d05a70b4c16e808e970b00047f0451b89d23be4775851a97071ac411d82c10e612e066ea8db896ef29f45cd890296eb00047ee417b9eaa15340bd41658a623e22068c0d102c92cb6073801e879b02dc1e6470386a61c0a094c455025118ee0d28ed4875b0eb459641938172064a1a4c3490c7519d631e8674854b02e41524b738b063f7a5b5c63d1ab11a36251868c94e70d0c53940a9830602a2056c0ad1d052d8e2748f84872712a41c94b518c8237e25a6c57b16e92d1e17a8c6a804f009c12c416189c238342a081609687007c07c822107da30d259cc53f1bd90ebe31583ae966712fc2fc840d17492cbe1e18e40965b0d747384acb87ba149c7fd4ac181e23c7226fc53509be386a55bc135149d0b9e173900094db0f942814a6b9ec6191a52ec0dd1b310f3624e83cc9483220c2814a319f0e3eb24cbc2c104b1252624e816c91df2e3426c856c91db0c4c07e4193893a064a475c63d0a3d0cae0d6832b1cbd054e7c2845b011e15640a942fd819e0bf213cc29d06e209e2467c57919ba00ba459c4591ff213c407b48938bd6179415e860682a30544313442d810201fc0e28606844b138c78e854d1eaa3b8c0638f61078a03cc28d857302623bac21682f3044a3d0a441c56d197a15ba43ec51f018a378215fc26f040905f615f823a826b138478e850307f2006c1e483c30a32147c0d78135023205f47dd487789d23c4a438c20d1e9521b6288862f1e7d21a62da85ea90bf08d42db81c51c3e0bf2426c5d50ba6292a364c63d0d91211e31882f705ea35aa26ec4e308b23fe428442938af2144419b8faf03ea0a4c26e483f9f6e3eac08a8f648cdf318c62b8c39168e31043378c4c82bf057c0b281ab0a8120ee00c80f6907301fc5f14837803200745f283fa8f6720fc3d980dd01c2217a3d9c88701b6265a09bc137065d110e52e8dcf08851d1e1168e188e8b032c520418d831a2b72381c1d71c391b861a28231071638c235ac4070c82138421d8879202e3864355ce1f003d02a605480708d0f13c4277821a8d0b0c740f18d088a9738ec31a42ab8c7a08d47194045808a0aac2a585d70ba22ada2a5c2ab1582162c1558aca84ef152c2eb8180832f00741388277057a065a328c5870a2118562588614845732ac0b88a5d0455121678084848c7718ec328410d821a0bcc3d941bf8be606fa33dc5f71d7d0cfe175833f1e2d19de2078a308ceb160420885bc8ce70bac19f8e188ce3103c7e7466b803603d2334c66901ba037c467466991da036c4cc43bf91de29b213ec3bf1842303c13e8c1a8cc7130c24046619faa3cb201dc03b0cc230dc0958b508cc3))) (q (q (ReplayFast.packedGroup 6 0x1f8c388818881db37ac076882e824300fc01e804b1692048459f41898c9a0d4400040ed801a050c0048319031210142e686470e861b9c20c8cbb0fc203b4124821d0f221f6401f803d05962d2c14a44198632207418c8189080a1f642e686470e7e0e5c01e8043089212ac6de8419008600f422383f30fb21734323873f072e11242558dbd010a01ec020842b05d21e4c12a852f040e087c5ef87888857010c01f8764883300343b187531c4a1d9a0c4c319001a010c01e81890e72192420c844713ba1c4440885350ec60fcc3af441983121ce43248319001a32ec297849083130c6400680090da61c1420c818919761f842cd85a11bb218bc10387250a060c1c06f86b288330c640068043007a106465d876308921c441f984ab102220dc3af4419801a1f64041807b0086106424887111022079c29a81bd08563252248c64300121f84359800d0286004c78e830f005e03d2215cd150b52347a20cc3d30012106438887ec883314bc006808300f600fc01e881103ce2d5c39e44058012021c03d8043007a1f9c40b844708920fc426d88090a9a3d8218ccdad00121fb40c4c043007a111a09dc657031103b676386bc801b002400687ec802f010c0208094801b04ec00b800d01da050c1ab8207008600f422383d3105e20ac7b4881c8277050c1a7800d049239741e740ed900a00ce021803d1f4500360a18041007e00f4009800d01da04ec202834f04aa00cc38f83f30631101609d80ed001a050c01f803d00260d3c18c8143069e0d5c01f803d027e035c20284190f72206418186d70e16163c40683d31e89106632387390e361b4c18187b10b1e0f4c7a287ac880b035c0218041007a095422482c5095620ac0218041080a0c0c36b83970c3217bc2e084191032173440a44198ba6171c41144058f72174c3d8431981f604fa09dc0ed028606d409d83191e721414792850b07a6050c1ab8405101a1f64020803d0832095416283a90dc61cec21588210ba62052215c5cd166e205a20cc6470e721d0c38d86e7083210ac0a5881688571f6414a814b0f2e0dc43e444198b1e2052202c62f0c56010c02085c2863306d407680170286010401e87ff06ae200c18c85d30b9a09543fd87fd08ee00ca18cc8030fb2191c3a187c50dce0ea41b8831881db0034076814300260d3c07d874c81db0034021803d08921d342668404801b00348108490801b03b43bc8017010e01ec021803f007a0034397841901de364c09f81d309b6112220cc7a90ffe106432385d30b9a1fec23b87fc88331f6401f803d0e721d0c36986e706060ea406b8784801b050c019800c863310ac3c940ed802e050c1ab88031ea2203200bc0170ef2106200bc6a70c860c6400b902110221cbc29386490e821c5c34c81b50ad212ac7f2401782860d3c1e782070d5a1064162831909e61f6401f803d03a604fc07687b5002e1d5a356c7d90d4e106416284f317be149c408801710560b2c3cf46a786321cbc35381d3079d1a9e3978143007e00f409f80d706ae010c01e844707a61ab2248c143069e0f3a20cc3190fb2010c01e8491036a074c224881109560ea437287170832159a248c143069e1a9c2488f2110221a66021803f007a04fc22380d707a61a64356cb2b0f711a9e3538491105d1a9e18c8043007e00f42908db90d4e15340e9813f01ae03b43dd86470d5a20942e688088f771ce436983030f751a9e2a4803f007a20445ba86a701da1e123b2cdb90e390c660a1834f06311d5e1658788863313cc00980fb007a00fc09f80430631005e0218041007a112412a84c3043a005a3a6c08300f6010c01f803d166204fa397c34f02851c462668fe48d33149c783873c89230d5c0a1440581e22e121d3c21f04ad070e76c8da11b620f4c39787648287278c3b683a7080a20440a18adb010601ec021803f007a14840e185b30a9206d40f280d701da1ea418186d90e2e11242558566880b020c03d803f007a16cc0a280ef03c90e9e01e803f15b605140e98043007e00f418cc5210c0611220a1ca4f105e278c3b68143102213cc4ef819b86de1f3a0a1c14313c6066c18c81b5038600fc0208699075e0e9a18cc19b0d3200fc02083af0286278c18c83a79bde1d520cdcc2103360c662938043007e14842d9854901ae1c420cdcc210a4e15743ec89e3010601ec0218041007e00f43a681e70eae31ec6828ced16de192418c86a70e8612440cd86e7080a0e9a610c14313c606d40e1875506de1d620e1c03f007a05120a1c9e3007e00f40e180d702861db24efc03f007a277a0e1ca4f13c60bfc279803f007a3d845d7876b028a070c0e98b74975f00fc17f84f3007a2e44408876d13bf277c0a249e3975e278a60dc52f10092ebe03d811b15b6010c01e8f610c7611224f1c03f007a02624efc1d303852776021803d0a4e11242668810906f149c20c8cb88d570fcc76743698c6a0da47ec45ed9466175455745b3807a16ca2ddc5e50bd60af47ec44b38966277425889de896712b425989e28b6700fc0a144bb89763a220fecca70efd07ce71585011c2507c617b8b3c836715f40f9859c82c310ec1e18241007a306c2d985bb0d6239e420a8f431d0e0234045823b003207f40ff883702c217b40f881b3140116ee2d9843b048200f41e18c1f0b76138461080e70d5516ce21d83c30482) (ReplayFast.packedGroup 6 0xa2e516808709c630b42a341e9852206c4271854706da09b41b185e303cf3b941cd4087945a13a4522803d145a021c22c8cab148628f44f081c307a6079c6f58a4b0a4a02a20f3ca2d148a3cdc04341c380023cfc0ad84591bfa132c25d867b04da17a20c4c0011e7e057422c836710d1021e51e83ff1456288c1ee89e103ce23941b8893f00c601dc579405f80c60834237403d948a28b44f0803d00be0dcc04383f50525021e00089e1145a29140e1803d09c6017c2bc837311ca29243f787eb1446021c1b8893f00ee018c578818908b6117429f8cb706da2b8c31a836b141206546f9826f04da1a341658af5003e2bf457680bd09260abc174814f012238da0c4c4e31d6e0d842a34087944600f451684e300be291452489e1168a1504241818908b62394137837106da1cc449f80771412018c1658aed1bba085c7fb405f945a00f42718a4513c228f40f484591e263cfc6c6814902ba0dc4472828b00be021c03d83648517000429c41e99492288c1458a3509aa12c41b48a2303d227821b4ca2d007a27846168d8c851728b42a6828a810f29244268a2d007a138c79c850301ae0f4c0bb80870b1d0a2e516803d09c630b42a0403d8002291451689e1007a15e4145834d88b217ac1b9826f05260fac5fc801f02ba3cfa145c28b146a29244f08a2309aa12c40f381e986e2239449f806300ee2bda0f3c37313c100f651684e9149228ac1458a3d007a0d344f08a45145a0dcc1b8893f11ca07a41b2857f1486171c0f3898901c2260a1b2cf3f08b217ac7fa826d06d212a431b860683d328ac4f08a4b0a4a21341b78d9903d226221a6ca4510ee28b2145ca2d0a9a0a2a1a5c0e11b310a2e0008a49148a28b44f0828b0af20d2c22c8f130bd618ac319826f17f50d2e524834b051700045168a4513c228f414584591e26151431784ef02b617ac13684b906330fec6fe428b9456278451183dd06e60db41b8836f11ca282449f89890596018c10686c483f3370c7cc41c38002291451689e103f2070c14584e3069a0c642bc850307da32dc3cc434d86ba0d9c79f4319945a0a2c2718319146a292452289e1144612c46168f390a0636342a380d707a623940a4815d00f61a7c1a6428b838606c418c8a45145a27841b28579075611641ae828b1fe90eae5158319146a07e45248a2309aa12c459085291f0621fa1d3c70509ee0f4c767436583860c645228a2d13c200f422c835d06ce1aea1aec4590a2217a42bf8eb8838728b44f081c306ba0a420e1c31913c228b452281c3069600f21a6c267127d0d2e5228579145a3cf478f854083873c4c29e862f038500f651e8a2b146a292451184d507fe00f218cca2d13c20d747aa41f9800229245228a2d13c2292c0fc8319146a149429a84e31e72140c43f80d701e22ed44c4867f109a173451e8a4307da18f40fe4319863215345164319800207e45228a2d13c20c6429284e309060a4477e8f13168a0d941b3845b185a369474e8730863328b45228f371dc6116c477428b89520d9c755428180be097477a41f9949628b40f3898903f228ac2718b270a0907e64f08f7f03d303841b988e483cf0dbc4f0403d896200f20e1c4590a223b7c2a2419b81c21f4a0c4c00117f2296c00f4183962e0a0457740ed80020fe479f815d0a2d02a65c485c91f7901ee00085b480970d44327404780c62bba021c25d0abd01061a983ba807f03c479c403d87ba2c7a019c3e90a05004e05481830013394c07a400381723a42000c00300020d5452780018eb6066c0198013000203d403d818900060b6c03780090ed61e0c3dc80db15c2018c3fa87e9007a0ee47cd881103722bfa01ec03f007a00ea004c009000232ec0e18009000232ec0c4800305b61d543a88033002603d403d806f0ebe1dc45c88ae1175e204403183b91f361d72004c013000203d478e81890006004c00080f5007e00f43b8803b00120ee402540338026000407a818900060b6c3ce8753001214bc78e8792802b174c7f94009800600fc01e803b07723a4a000c82f0312000c01f803d00020d340a283b70005000600081890006010401e801505b60d4c1108256800306240f380030086010401f803d00260b8c1a980470b6603b41d881d101f6000419780331f9e00246b987bf0fc6173423341e78006010401e834d074d06260c48003008200f41a982588313010401e82590516010c01e818900820954223876b03ce200c1f9801503f207a20f3c043007a111c1e981f903ce1ee2145c18903f2000c14583790ee2004c07c8003008200fc01e836d076a0eac3378c1b0eb10a2e021803d088e010412a801507e607a60f48220831307e40018041007a004c12c87e903123c741bc80f483f3000c020803d069609620f4c3770005079e06f8b2a8313000c00486b306a60d2c65d87a50a5e0ef43ef86ed0f8236ac1e741438a5e037427f412180c60a2a076c003007e00f40ed81448097012c0fc8120810f1c6434e408596da31e40938cfe8107081c763400d8c661422001c003001a010402185c1010e02143644017843e3b1a006c0ed1049000e076800d02860024021803d03121fb4412876d088e112438881e9002e18740798083001a01ec0f3881101da00243ec81bd000614d42948db48007010c01e8c9516f6345468c8cff0916000a0c4c0090e1e)) (q (ReplayFast.packedGroup 6 0x3a2a09bc2e314e60d0c1dd877120060b0409b45f9868610241718a730eda190408886e10ef217e42fa8a008ef30de41bb849d07c2023c059809f027a2fd474b47718c4e0f841dd476d9e5210223b5c5870bcd09d613a85e88ecb135c39a80b907751d8e0ed85748bf3079c31345bd89c63fe2209c5f9082616f204dc8e9041a026a3afc90312b2018c52c475d8be6187a392c38d07160e4236ac4e30c691ad62f8813e8c1f038c26d4391897e1344047438f871e0e44047458185e60cc419a838f1dad156e07185050a060fa42f8450f8b0618bc2c0840d8be214121c9c4d3011d0ca62dc85b111d6045c1948ee51ccd0aae2698626826b18fc204823516d604d41a082e306ea0ddc12983b9066a0e4c74b4135846a102420682ab026a18fc46689bc85570aac39242a98a5e14ac42c4263898e28e40a886b4826b1024155840d046a18fc13182a91bee170431784130d5216cc311869109a636cc09a855b0ebd0aa620486d504c7098c20682ab0eca14d43af4263881a1d7420682630ec608d42e084130c1e1024155863f0ebe143c2aa82a90b661a4409a855a8ec7102413186d58556103411a8b6b0bf21d7c36a85550b661a4433b855a8dab156c51c867787f23b622adcf8f0ec5098e11a82630b82104c30782ab081a18fc3b2875f1f1a06f43b1850f0a260ce41c181b10daa301c2ad450f846a37dc317863f0a3a045410443938c5e143c7be4263881217ec20682ab046a1d7c7c6876309c21dac33b85af0726098c6a481150915098e3b2875f037a0e0c1cc86d501b60dcc131476b881a0aac3af8f8d0ec619dc27082350b5e1daa33bc23516d60ee2206c409046a103c33b840d078217ec3b68393011e014420484d108910e4e2aa855907251db611a840f0ed71dd42454725846a18fc392476785be3972206c5f9081a1702392c2eb067a1c923b2caa30bae28d23b1ca2b0bae29f23afc8a10bae21fa3aeca090bae28623adc4e31d2d1c961b78331066a39840d68e6f1b651026204875b0e490d8e1a280531e66383436690171d8a102c203801f0d0e0d8c11682588eb7174c3acc5c915991d5e1f2801e881310243ab42ab868a0aaa3abc7250eab175c01e41dd82b20774047472b85463a12204c40f0c8210243958d4f0dee007a3a9c0eb003d1d461a082e107751d361f285f08e8b3e3c53c4237846e3df2392cac30b9a2aec2ec803d0e4a2afa097c0db025e0c0a39ec11507611cbe2ec803c8e5b0ee432b472b846a34f2392c2350afe34f238fc52918251c6627585168e270b1420d47118a5e2972376c57f20451b966158f1c8dc717cc79446c989c2290478e404183b6010235ec54d175508ae31e822a8d6b131c2ba42259e6e0892359c0e10cfd07062fe85ff011d009601281c08d5b32c45e581231a211a9e0318ae48d3f138428b469981c6141234bc07f1c711a1e03f8de28cdb020404581de88f319b423c8ce9024e31ca23cc66d16cd0b567b783f881df03bc4c340b184ae094c058805482770adc4cb40ef841a24f2069cf591c1603bc0e9850b0aea15bc23c80d3027507ce17082d483bb07742ba4075815601d2000c00103e51a060008c148cf7000439646798002306225dc001097519be0008bfa8cb700045fc46578002303a283c0010a0d193e000880e83fb00040fe41638002058a326c001111518660008e1285a7000416945f180022cb22f1c0011bd10a76000829c82a700040a943cd80020f320a8c00102a116d60008b428b6700045eb455f800221a22a5c0010d6914f600088468a730004343452980021d12104c0010411145e0008da48a23000441f42ab80020aaa27fc0010a9513ce000867a89df0004727416f800205ba0d3c001034d024e000809289b7000473644b980023c02249c0010efd0b5600082d48923000461a448b8002328a242c0011ffd0f8600083e08907000466d446f800212120aac00102a9119e0008a36888f00045b1442b80023f0a20cc0011e1510160008696879f000471d43b9800221e21d8c0011d510eae0008cb6873700045814369800228ba1b3c0011f510d960008e9486c700047b542d9800219e2153c00118d90a2e0008ef684df0004659421b80023a6a0f4c0011bcd079e00082d8832b000410d408f8002023a0acc0011b81007e000801e81c700046df40878a5e011e5ff8712807b00044f087eb0fde28b4522803d010e15e41a68a230516138c023815902ba056c47280e308b6117429f8cb7003e18d40f5826f1be61cc433d8091032a0dc449f807700c62be45758af115ea06741538680832b0004522803d010e2784516804702ba0d34145857901c6117400f826f0e6217dc65b815b06da079a071c00102ba3adc1378c6f003d011e00089e1010e2914516834d05160db42bc84e314460a442a3837108ba24fc65b819506d61cc432d837301c6239403b8046832b00045168a4513c200f4043834d0516138c2a3845b08ba15e465b86351be60dc449f8a230c1609bc2f081e906e6007c4728077017a018c5718afd15e22bd424982af0be206547ad872a869b00042bc834c851728b42748087148a15e41458f3d13c2021c52283611d6d0a2e0438a450af228b479e8546810f00f45228a2d13c2021c271828b0387070c149c3e901d90a2e5168087185a000414589e1145a0574522836110d1) (ReplayFast.packedGroup 6 0x18f42708ed907da07f233cc5550d91183e7288bc108523602053c60f014e31bc2bb8a011cee408a336cf1d0cee104443e42979e722a4a11cc4d303d1029e11c8a270472029c2ec8a86847300f411c866d043e19b42958296847300f405385d90472176405386788d0f381c196467986e627fa11cc9bd0a5608e214bcd4707a6040a11ccf8901c22432053c66d1fee087c11c866d1f5a190c01780c1014e098c1fb8dfb1e3e19d45b5868710bd08e63368ff7043e19b47fb82390cda35a433c82968d0f3fdc5b5823f0d0d0a5e14b866c8d0f305c7fb8fad0aee18f4249801b09d61a8c1e1867516d6146428f823d0482155434584850c4d0a5e7fb8207052d08e610382388cf314ac01e466d807a183e2eb8abe8b7f08242df458187da101229ec08105d1141e6ec89bc88c7096c19082548733166466b436389da0c8a097c3ed025d043606f852f16110306086839906c60304209c5cd15910306060810d07322b4a1e3c89514e214d444443998c8215e476781370e3a305c196842b02de0f1c17985ba86c715dc11a8b6b19ae0cb660b801e863f038c20642e7819603e214bcbdf137904be2bb860e81830434060812f1cba1334237853d177e0a5c26684ed026e04547db855317290a5e172846f0c7e3fdc599823504920d8c047412f821a04bc6378643005e305c07182970aee136a14bcc6f09c23c7446883230d0e03d20c4c4e10d5104be321810d005e1d3c173810d01820a5c31382490c8600bc097823d05ca187c0c48641063e17d42c08ea4863f04340608297177e187c321802f025e062478f8609094e12a47d542978c86043401780c1025e062426084d30c820a5c088832d022a015404784b92006166c18f8edc86c7044c19a432d822e0a5a173c10d0182190c017812f1d32062660b8bd90d222e840c482e305ca128c3a68ec709e6087c124838102260e3c7d3412f9f5a28c41f5812e852f1904263832c825f3fdc0978627052e1d74320857708261db420c8463174104be2bb812f0c82104c26384d31e3e1db4047841116a104260748508818303040868db1021a03042378109026e07961b98a00826f15e466b4109821a086408680c1026e0d8c237801b182e14f432081150212376419e821f1e560cd414e859d06de38047c083991702187c010877482130304086846f022a042400d8c170a7a03f4396857914022ee454c41098182043460b853d021215e432b410985ce0304086846f026e0d8c29e8109068a19046a68b8709da147411e81e50c06188a173c10d018204dc1a2805308de042412d86c7170d04de237853d06820b8c79487f905ce189c392813707760de447681e10342067c7ea80d486c703045b2810c865317d435c432787e6141a11ccbdf133904be31f85fb047216fa060c10d0c16190c01783290cf20d8c193868f0dfe0c743368f4f025e21fc3f588e5146a1fbc060412f8ba2229c485812f15511bfe0868c170c86027463780e30646007a347cc17067a0bac10f8dd90b3a0c542bd875307ed0cb678f868f0a3e166c1e1876c86471904191432786820b8c79483770ff2189c512849d0e6a02cc3a88cd906da09642bc8ecf1bb63a94193832d0daa1ae21b1c10d06521bfc3c18c6f07720d8a3c1c10d065219e478f81111e223e743478e790786166a3b6c3f70b351a1e0ca876c83cb1a1c66c81e50c111dc66ba8e148a0f31bc2cd862f0afa141a3b6c4b90b3919e6194810d182e19e408a874d803e12e4349c3eb0b3519e660b868f0cf2166c1e186928d8f1b1c7d346ff85c63ca43138771026d1b1e1728bf68d1f15ec34746939baa3f2430f467d895239ea336ca1b0ba228220f2c08b03c90ca60868fad0aee0ca47d68ff707d60ee42bb82170cad0ca61948c6f0813138426d43298c7e0fdc78f8b6b0cea10441948518826b13347908bf30cda16cc72e410d881204342f1813488cf14bc45341358eda04d42e88a3c826b04d43b68aba83132f642638b29174104360c4810d15450e4e79c874d1e89043623385d103120e4c204860b1432207c40d810d11420304481817986e627e2060c5350c921d0c37387410e2e1ce434d81bd1c3615a451f83a5090e02940ce82a30d8e1bfc33e8063183a1a4c0bc80c1029d04363c184670ba206241c981350812043451e47859122149c4424783831227e21b1c3630d9a3ccc342cf671cf1119e0c48135157506261c981350b9206244538aa90a6a119c4dd833d06fa1a12233c1350b92062423388a7155214d41b983bd12151dfe1f2840488cf172409a89fc83131db41c981350812119c086c2f3068a014c801864102220d8c05d8f5f1e2e043411683911c123c242058407071e0ff42948d9719b206246bb446788120d143b6805320060e4c02983450c8204441b180bb1d8a389c19f81f11faa147c205846701f51db609a85f98b92175c521439386da10242fc876d07160e3417186271e5212741c9476d8bf210241a082e30c42189c1dd8041093a02dc26681cd011e0b046d945f986ea10242fc876d05c6189c1a0837705c60e341c5849d011e1de6059809f04b208b411045f98bf21db4204834105c60ddc1dd862706f202dc0f081a503422b747ea82b9004238b22fcc76d0bf21de408886cd0e0607a22fcc3750bf11de63b6813708111dc61c58a730686127404787030166))))) (q (q (q (ReplayFast.packedGroup 6 0x27ac1ed8276915b0a9412c48ab8ba2175c55d48a381ae225601e86ef93f2281c4f5888d0bae0f6c377451b8a9a146a448ca8115152236503852b13d50ace12d82b304ad21362bf845d10991ffe2f582bd0bc912be25787fe91170cdc21585ba907320e46ef825a91130dd40f1831d160d18163028ba4910f06e40db8a12910b171c45647bb8ba61eea43cca0713d614bc46e8a0710ee29744f547a981c61ea243bc9f90eea281a42fc897037621ca3fdc85f0ff521a60f28ad490bf17642eb889c90b30794503484d8bd6184c13845bd985a16f2423c9fd0b9627e220ac4151f923d0c0468274908305c42bf85f31e1d20fe72485e4907b022403e82e8906f0ba4809482f8b8e257240bca8d0a4e2ac2302c8170c0920ae0e085c0904b04b4686482384e20532410c07b0cad115e22b85ea903b14bc44c4819974622c21dfc0691cd60efa22dc45b1dd9205e2e685d31575205624e8f7290230f641ed8940901f3d544f7480d8936136238cc57f04521c6400f48099e863f2478a48058d72224a401c01b07f51ffe5238a21096228ca3fecf5d0bd51fee45685d5113d07860f083ba829b05342f342bd857a09c23fac07b0bcd1fbe68f8be9024632fa307c01b01ed078603f808903c1108e30784228fdb0fd426a4423978e362c2118d848fd712b453145a99b0e352c2d48d908c6f18dc02546bd8c82044435e47e98b66189a3f3c4b90a1b0ee47dd44418a0635fc28684408fc714ac7c547e1840e0a22200c66308023e6a3efc0d71e49079608681e48ea3301c33f46e5821a1f7a0f2c1e50dca008c32387390da61d42372c0230c8e1ce436986e513791f7e0f280230c8e1ce436989bd0606035c3a880230c8e1ce438d8f391e4e0f4c2c78a92844b3b041128ed88c4b16cc31244838906087c6d340d386e6034a3e2c1b912611bce1e98ed88cd321043348888880f18b40cd8407079d19b631e84e10cd90ace159823a8d270e4431346798f8a2c943798a108313062433c42e78a020b9a31dc0b70c7515ee2bd86928fbb13946d147d98c722ada0a9c4e902a506361a0818c8f9f13a47fc47c9845e095a3e2c8df107a06f447a47c18c7a103c2708de08f7f15dc81147b58c66139c27283b106291ea620685028f3f14ac29b888c8dff0ea437f886e8f233ba4129471181d61a7a37fc1b711b91236544890f0e2222aa209c5310a6e2262208c01b08221232206c3e50dfd0ac6117825304ae0814158805105d1029e4fd85c913ed008e3c88023014e1034209879e8eb30f8c3d485271501129e10f84a7069e0c54072846e8c0b1d64561440d881a359c30287b48f7726dc44e47b987a63c223dac5770c7a103c6ce8d4f06ce13b470886348f4b1e942e688fa8f6313a42a68bd48f5b406c5ef47a9953e172455247a5920e172447f4605858218123cfc02315a51e760ed8d248f3306e42b443e38c7a103c6cd8d4f07c6007c085864e8f2f051c06281448f2718ac6a780e28c0b1274302479180462b4c2e98abe8f130fcc2d0478585423a12340c0e30f0603d400f83e50d011e0e2828a6d0be11dd62e489fc8edb0064245c40f09151d5e2e489b48047008c1b88a008ea32a244de8a1d121d19c60ad85468a0f0b8c72e402383ca008a084cf0d07e618bc08484b8894f18c417782f106ce166a193c3bf0b9201a2011c0a700460c9c2668627172e2e54253850719b212a404582e303be15ca283c4cd1c1113de53e852f1141119e2338a84864f030405384f70a0e0fcc19386711bb2078c18e864306b22c1a382caa30a6a2282283c0230ea113de27b8a890a4e2ab227cca850a4e2aa227bc0230c921ce43828751151213dc27c890f07a6038428347519592172455f42fb85f62ee2034c0690f091d3e029835302cf0b8c12d825902ce0b0431047279c1a1b42392c3e5079d1b4631e840f09c221f478e45dd8aa216ca246c4eb1bc1066e31982f11bc106664e885271399008e0f28023021b0dbc5004023937a029c20b85a30c16008c2c585dd0e4e391423780bd1fee081c24680c10336235c18086d10dba2a240868199044610320cdc0a700463fdc1038fad07a61234180819b151119c61b68a008047008c4de44fd80a618f420790171b36353c3ab402380462afc4b0820d17922a6436b870b1b2a3d12011ca89004626f204dc3531f41008e4878a1d01c2008c3e98a61157d008e0538ec1151226f4053864309fa131404d810d17be098c6bd80228137029c6cf84c51af603043218359013603f458044fd937a287407086d90e0e19c41e984fc8ce3029c26286711cca112a338c4c50901103631e8670814f00f4053840d0e4a31bc60b86ff8ea63c72053c5d1081a029c392821f1bb216741e9863109061bfc2958537110d1bfe32487390e0a13dc53f440d881a00f2363c54d0d9110364de85d10bb2029c563874f0d8e029c39286ff18de174429b8c1701c6103445146ff814e1b1c3928c6f0ba2305c071840d120a0ef445146c7807a029c2e886c70a5629fa363c9bd0dfe0dcc3a885d10d8d1d462e880a70fba3e2237fc03d014e174437f852b13d11d3e321802f0e4b17442eb80a715691bfe05386ff12ee17445ef8649040e1ce42d0870507a613dc36346ff8ba2175c55a46c7814e29fa354c14902ed1a8e2de8f388d1f3c743358676814f029c01e468b8aee) (q (ReplayFast.packedGroup 6 0x17920fdcee313dd071611782548303107c01e408186fa0034040830f1e39057e1e981808277217c4214081801a0d3c1a8836f05e100b6006835110d100a63768868801b003404080530052087c7fb815e8053020401485e3001a02045278053158200a41b78a0703ca04ec30982dd01ae081c016413b86f60dbc09d82150f9102060068483010105be279862481030dbc1bd80290102194c054c03d13d6281c44689f907b60794054884113f9057e60b82b2829b3d0c20a801d0a790206560800c80df0534503400d80520dec1be8081001a01bc2628e3f05ca2e74262861f09462e5422c813586de27ba037c65306de02040af806f026a07120afc06f0f6a141209ac21f0b3a18c418a400d805200341ba837d026a057a016c31505de0aca006c0290102003407881fb1d5e3dc4159830902de18e401641fb843e07ea016c00d07a602041b78a07005a077e00b81e4801b3764329836f010200341be82e8838b00f407bc84713d627e41ed8180801b0034037c08106fa0c4c0e2806f03be1e242ce8c1701ee0acc062843b1b71077e1b78081038a0f4c329802c80df0df40e2802901020c4c0fd81df00de0bb40148081062607140fd806f04c63abc15941fb982e027c02a82b283bf183c1fd406f862600a40ef81c506de00f4189808100520dec1be809f0566096c058806f003a3abc35881ff1db601240c990068303281c43789f90b1e14dc0c041c580520dd41be815f026a0c4c01481c503bf027c02a41c586260df476c883b01020aca0afc37d1111053632287390e3627f44fc8b8b13c904ee2f981711d7a1882078cdd317ce0152040c63706de0dec014884110b100a6078802900a607ec0af836f06f628040408313042a3c6409d408186ea0dbc1bd81fb01e200a40298ac1094e28040af86ef01ca053403d801d0102224c25983fc8053194c43481c50ca60dbc00b8435005104ee215807b107d00a60788017027607141ba837d02be00a40ef837b0dde183c1fe88391f3504ee3298869085a057c07883ef038a0dd41be802903be0dec1b786ef01d601ec09d814c838b0dd41be80f102be00a40ef837b038a0ac410a821f061218f46a8816f09863a9a158c25704b608cc41e81591aa1077e0288dd303bd0716078815f06f60f94392840d0b0608540e240298ca60dbc50082b100520dbc1be801705d10ac61b7815f005203c41e983f3005900a60af82b107a60df41b788dd13d6281c437802901ba1d22158c6d101e107161ba831505621d4a0afc65310d20dbc6ec81c5086a071437781c502be0dd4078836f06f60df415b8e6500a60144331830b107604cc0ef843d11da36e41e7430b8a063d1431784e503be12f46e7889283bf2fcc0ef8574856f07140af80f106f60df41b783751db205ec15b80e50802053400e85870102110c44942b790760aca0e2c36f14020adc078815f0616014c0e2840706290c2e7c980f0838b15fc1bd837d06de0dd4185831305621ea4222805300a203dc13b83cf0196071412944458afe095c12d8233057220f40ac85e70b7211120afc86903f603c46ec836f06fa18cc006815f00a60ba20afc36f1bb207ec319843502bd1bbe377831482bf0dec1b7837502bd00360068509042a038a319ced903f637641b780d70c2727ac50386130a4e27ca0a6c07b0299184e4f588771b32281a1e7c2770bce0ae412942e990f221ba0fdc36f14020adc0fd836f06f60c5417783cf109a27ba0fdc36f03f6280213bcee105d107ee1bd831306ea03c4185857f05621c7a0afc3150c620bbc0a6c8231dc20532078c03d02be03c410f836f0ca6081c13b415f885a03c632980f080cf019c0af414d906e2eec12840f18c2621a476380f106f60dbc1ff845707f504ee040828f100903c60fd814d06f60dd4377831501e20bb405882b302761ac43b5461390d218cc0fd836f11ae1bbc30983148ddf0dec1b783750c620bbc411807f1dc223b45dd82528c6721a400680f101d607ec1bd837501621ac446f87f483f70dbc0fd8a0085db03c409c88e4801b003418a41fb856e0dbc3198315002e07ec0a6863706fa0bc41be836f20220bb440742f1807a23744f582f10ddd18ce00b81fb06de18dc451461381ae1bba0fdc1fb1e3916462bf86130ff90536086814d043e0dbc15b8633040e27844fc89fd13d616443908707180627ca319c14d085b08541898698856f0c2410a8718829b04341bd82b7029a0c541b7862d0c6618c425985ba829b37ac1b78a01029a3b1c21644b388b227ba216c0d706de22520a6c42d01e2293c07580b10d6221a403d87f505820532216c36f0c6e3fdc01e80d703f61bba15bcdeb056d0bc606e886e856f0dbc500836f06f60adc18a86310c5a18cc17882ef111600f426a89f90a0a0ffc4f583db13e612cc58f42b786de0adc50041fb86161c42040c08d0102053417481fb04a10ade18580d706f60df41b7837513c224ac50388fb13fa174476386ef01e2138407580b100ee1ac43fa827d085a0ada47dcff70dda1bba477cd8f1a1a04946564277911a09da476c2b71452094a41bc815056e20dc160825091cb40b42ba48df902a015409d48d7843e0cda22bc585032f065c22b483f91260234411481580fe020430344498892205412d453d8b0a20fa15bc2b705d104ee09d86070a7a009a13bc9f9140e) (ReplayFast.packedGroup 6 0x99c5f2845e86f70f744ce435d93522b2c4cc43519fe6250a1a7c3dd12e50d0e4aa89431596252a19fc8571286021c4a540dd94fa2284481875f09ee191406e8738867b3fcc4ce433587b200f2198c8d300c6263a03ac0b31449001603a80050c4d0ca6266842e854b15dc1528d46825f138c7a28b47025d0c8e320811509da35da15fc8d1055908b611682be863b15e42f583290e610c561a28d8e861f0bcc59e41d1868607445c3430b89c20fb4191830987da1f9a175c34103b615d42b7849b09b202cc3818bef04a10aee5e7876301722032159c4e10c8204446bb42ad9e3a1384335832301e905060ed811102810a961f6850c853300344bc421f8a4e294210ac79701f5081632387390da60b34181402b837200aa0d7c1af007907ee73a8eca83bf06ac04741d98c7a124a0e5c1cb03b213ca0d7c531152106b6293881c82ef1e7c515852f10fd037606e869b02ee05247aa8a9483531b4433641979d8e008a0bdc5f3172d04d63988f1504e2023435c4133897219ba08fc4bb0c4d04766758c9102462e3a089c0b909ad0436301815080973b3c011400d801a18e4025400d86de0032078c0f104a900360068a0681ab172c553400d86f60032053c01f0a52031428e409d823a30f45b6811f18f100360ef800c81033b1c0f24017974e310a006c09d014e005c086800d00cf18fc11a88cc802f0dbc500836f00ce02040538017013a0c4c099823d04620bac10a86570c5e0354313814d1f5612ec0d78db881ab131410a82eb0c4e187c172823d032e13cc08983af065e0eb406a40678102005c04e80670267085417586410cae0cd42c2873c80cf0dbc040823d002e085405382eb0cae0df431086270bea177c099814d03f618bc7d58d750dee019c7554133814e020411e86270626005c17582150cae16143178231013a0bac1d88391022a03540d48f2a81d713cc2f34081814e005c175809d1e360df410f80810c8204cc07582b30c9904ce32082eb06fa0dbc78d8375107605ec0998205026a20ec32081ad0bbe195a102c2310bce17a430f84cb098a13bc0a681171b7106b623e847b18d238fc75d4135898a40b41024081802e027478d82eb06de190409a80eb010227ba09ac0170c82087c175809d06fa0dbc78d80a706ea05ec4f7883b026601dc06b8ee50f9e116c2ef813482f70bac1be83351cfa05ea09ac4e90182190c118861f035a3cac77581170a863d542d983910c7604d46998d6d05d224ca10fc017013a3c6c072821e832f01ec0cb801e843f0bac339822d10410816152825a82670ae47008ebd02660cba0d6cab91f02150a068c01f08ba157a053c01705d6029c15d8017013a029c27085050626138428280eb05d60dd41b78fbb0a0601ec1e48589045a034412940a7802e0bac04e8375035a029a0bdc2eb06620dd478d836f1cde0ab2053c36f014e2802068c83d1dd239bc25a8204814f0dbc4f7837d002e029c06882eb02f6085432b85850c5e081c1df854d0a22146a0bdc9ef002e027478d80d706fa030405380d1043e05ec174806881a30a6400b837d013a034214cc299002d0ba64f282b713d50ab619a813382660942053c01705d60ab405382bb821a15fc7dd40a786de029a03cc1bd00f10ace1f48fc5056611fa156c01705d602741ba82ad035b18fc11a8b61021a0cc40d6857f06de398415d81c10bcd087e17588b308b20c5410a87ff0c5e18a479f8f131dd6087c7ba42ad86de0ab216ec4a911250ace72d847a81a30bac33980d1045a195c03d862f01ca3a7a156c01701820dd450082dd0c950a661ba833f0ce613a41188f811e21087e7e0835c814f027458d82ad014d02a61e9806a813b0cf400b4079836e22f200bc00d06a2005c10f806f9d8e21a200bc37b06de005c037800d06a2281c0f2837d11ba27e41a7886f108221dc4fe809d036e191c0a5874307a61b9c1d482c51cba02a403c89ee81ef0f4c26e409d86de0dd44ed4079861e3cba037c00d06a221a41bd800d06a20dd41b7834f00de24ac4f9886f140e14d44ed81bd138e1f443e683870c9228fc3a087170aca15a4243829900f101be006835106de281c037800d06a20dd41b78395002e0d3c07b874b013a057c1938b1c81ef00341ba836f069e276c4f986490e861b9c1d281bd10dd01b622c806d02a501be006835106ea0dbc00b834f01ee078c0378877056501be037815f8be6066a037c841140e00f44f789f90bae01bc09ac09d185a1a8a07bc36f001a0d441a7830901ee3b0417440f786de00341a880f7140d00b6443802d037a23da07bc13506120dbc0068351007a0d3c4fc85d701ee057c26e40f786de00341a8803d069e03da184c01706de2102178c41300790bbe455803c85db3d0c3428efc810301ec36a402d90e6221c4704017805a005c006835106de281c1bd836f140a0dd4006834f01020dbc4fe85cd0c8e1d0c373892b13b60b2c1be86fe85bb1ce439f871b072e27bc49589fd140a27ac4ed89f9029636f47cc83d3095637f44f242b787ba22fc7cc42b3863a2c32040c08100590ac6158812d024a2d4a158cb71024e31f20cdc57f1a8502061bd82b10bfa17fc1b7857f01020acc006834f0c7a103c0cd82291bc2353c7ed82711d850ace1b7857f010200340cb834f0c7a103c0cd82291a9e007a158c57f1a8602020ffcf431d0e))) (q (q (ReplayFast.packedGroup 6 0xbae33f80d705d50cc61028330864f0c9c102c00d040a0ade2e98257056e0dc450242158ba627045468b3b1225081603583d31db201ac00683af07a60f741028214875f01ac006837a8687035c2854331864e19fc52680e111cd0c9e006898e85d702a428542bb87ba2a12102c3710409085610a867f01ae142c20a4215885e2672002c1e5000a17242eb821514be05ec51142158bae079410a817b007908562e48215053f1dd41b88077064d085600689ba800b08541b88005001a09461a8898e800b0794002857f0be637dc7c88243163500161b8800d04a21334002806b15f611ac591425187921f9210ac9e5042a1d9c01e83d900d5085600181af801a0e020c5c5311b91060e17583c682db27b479789e6813717242e989af17c2256a043c087008f3d144ba4003801a000c0408643008e085404d8aa3136a240c37588a106a6062c3028ac30bb213f401e409b8006020410a80471546240c0d785350a62228401e83530136014c80b816d06ee256403b818282db014c2078209089205b20c1c08114b22a8c04d8ac309621c4c029835304a2060c53983cf053d060e3588183161d06be040800d136a0ef40d788a0842b0aec01185d30b92085453286e314bd085615d80230b92174c10a837700ee0cc437182b686631724193c90b064e257a175c4e11a5e1f0406786ec8577003415d898f06ee0d4215dc3770576011c1758077064e1d444a74327841a23f2175c8c5041a2c4215bc913056e259215dc00d06ee248403b833115f50ade106806300ee2b9a14fcf450565026e171809a842b00344e086e3137506be1a98b1a808f000c040804716ee01a600689b4808f000c0d7806906a6085402385d30bae00f4029825b05b6205c10fc5d317c22592023c003008e0a7c10a8863056e087c52642b78552038415b429f882a0852023c21500060a7c435804705530dc44f5429f9b8a08341a14215835e003410a82578ba6270210ac00d000607e64d681dd933a2b2c4c741af800601a40c5c35305c63e8414f8a24810f0ebc4b9406980060034040818b010e06bc0ee85d300d208520eec3c70cd23e220d7c1af010f062c0068081010e27042e989b4831700340018081031607740118f290be60ddc03b832703f208564748f8883f303f42e487b315c221ac1df8063121507760c581af801a00dc33f418b85c600340018081010e008c3138f29095617cc19386490e821c5c0a189a710ba1e6446541438b9226ea043c00d0102021c4da4141841a018c60440938552216a001c003012605040ed840105760baa0a0c14100060d041ba814302ef190476c81891e3a0f9407a8019018a029c14e855303b9050e0a0837501021a3a0a0c00306820dd4050c0fd006e2c02049c00306ea0b8c0a180931cba0afc1718e5d068205041b180fa8127000c1ba82e30682020404980a082870b8c5fe40938c823c74270868f1e42295c335851d17da40040f480928143000c1a080c106ea020407e80a111d2317a050c00306ee0d0406083750142141c04083ff01fa00dc0bb8c4718b2366410688111271028600180c106ea26744c788d302862192001c00d0142062c0fc83530ec62f3c24d81af04ae096c0c4800283f3028404081f90316190c0d486048317028404081f90316101c1a981db1586176410a803c880f062c050808103f2008c07e88e9080e110c2bf863d08ba1764222803c88bb1d1444e4443a016110c2e68f8f14ed110e3a2900a880f26bc4d8863d0bb200f44d0840f0a9a2f4a0c5c1f90bae00f420383530315085602982151e45101e050808103f2175c01e85d3004603f43348407088615fc31e84458336103c2ff85c31602091c6a88159039a403a221c5d30c86294c3d287bb11220f742978694880f174c33480fd080e2c120fcc1f91e3a035c363867f086b00344d241af80a606ba217c6471f7a10b61e9841f9e8a26920fcc08106ee07e420a8a7d0d66240a20acff3067f19fc4a580e1118907e600689b5133a07e44c742e981020ba4474867f132a21742978d9885d31054006833f006e0dc41744415801a021e432899d010e263a19fcff3067d101e4cc852f10c1062e00681db00a6062a14fc04f05c2096a0d7c0b309b1062e10a879c81bb3fcc4d240a181020b8c05080231cba101c79440a186ee06bc171855d073e3ca42f985fb01ba046c1a981db06da01046b78d0d00ee372c1ce8f9f1ac6062c14f80a081bb06bc1718e5d0102003433680dc835f0ddc0d744078be60bba06ec08101fa00dc06e83ff1896319419f820d066a263a200c345170d0d8e00d83628067139401943cf8a963cca1d8c00d1fd508e60068e96811b02345f841af81020f3c11c83b10e9e06bc1d8874f080d0ec60068077077e0ec438243bf918a24844aa86eb10ad0ec61d887e484733ca417183bf0082076c2ba82390add0efe1e782e3001a020472e83be879f020420a83530e9e100432287390e360f3a20ac081080201dc32287390da6003420a83b187622bea20ac857118a38d449043c98e36103443883c8881b263c4dd8b8b0079101e32185251e720db42de43cf879e0f22200c36d13f10f3e3228739001a0ec403b8c268793257c49f8b8b12850efe3478176876321c419843af92e22b2c4c583dd1f790d761ae898c869714ac1a543ad923a245c565891884cf) (ReplayFast.packedGroup 6 0x116406e80d9801a0362049c03d1096024c2eb8ff281bb066c2e986430b161eec297889081b3043432340d380720044069803901ba130c00680d90135037601c801103a615d206cc03d0bae037204dc01106fe00e406c81c1013615ac364409b80220dcc05481e50c8600e407b809b007a175c0d4857f0382132413b800d06b20e546b6892b1fe625ba0e0c0d9006602a40f28643002200e407b809b035210145b981fb038e075414581c1067507ee2ba803881b3003404d803d0bae079401c8f3701b106a600683590b162ea204dc03903ca004404d81a9038e07540cdc1c1033506a67cd8038813702a4321800d01ee0d6404d8d8e82eb0b742f2403980220dfc00680390bae00f42e981fb035200340ba803883f7162c008800d0072175c01e85d31b261d6407bc00d01ee00e6008837f00220dcc01c40d98c961ce47d880d91fe626420e1cbc703f6309a086c10d0e7106b60d68cc68137162c04d41a99d820f1a0bac5d3043e270207bc58b0136175c1f1803c81bb14ac4ce8ff3129502a61bc8011801a004405480dd0ba62a6a06ec0110bae02a401e85d303ca001476089131e6e082a054c1e50152057c3aa8010815300442e48005015226ec131890b15521ccc7608a84815317e400840618fba138c0768f2e802302a400881e5000a03dc06e8ff306e2018419f40dd938225fc06e837112410376323873f072e1ce438d80dd1b7a11642558f0308f503de0f2800512f219fc07b82cc807300e44bc414f840e1a22054c0710151036632587391f622512054c1e5000a02a406c80611241036632387390e36162c06e81a909c63b040e140a983ca001406c84c502ea02a46fe40d981b2191c39c814f12aa252c46287331241053e19e8fb100790366002814f01b2004400281e5029e0e04263858b040a03744a7420589c60a4c6fe414f83ca00140a781758c8e1ce436980dd1296231450e8920829f11645d04011801a05d42eb8005040a0044760803c802305d401185c90bae174c0028011029e082e5f18ab0840b05d401185d3000a162c1028a9b0046131c3ae8d9f05dd081679b800482eb00340ba40f780d603dc4f7417586ee05d20c1c37112f105d60ba8061030626f20d4cf0309b9060e002806b07a605b44d24175882a26f41b6800500d60f4c4ba816d9bfa396c7d7414f9b3e00f2086cf4b12ea083449240d987de1102002c58b001a043400180050ba629942e4802301b2297a086c10d029e05d400182071b8e175c2e981e517be06a401e818306021b5c385816d0b2906a61038bdf03ca057c65586430a4a30b411541758006081c7358bdf06021b5c385859507a613e47a28a96829f000c103810d1b8e175c0a782071b8e174c10a83010dae1c2c2ca83d31e8a2a6a0a7c1e5000600f472e8b970bea13343b3824b0b66112c0c48ea0821b001418d825681b33e442f9857f047a37da023cead01e9004648586e3122500167f78003800602040028a58800700340028081008e000c01180110cfe035c14b4011937a000e023800301b200441b88005010227e2008c011000a0204481895900c62a8c0dd8a0b01ae3ce454a4003808e3c7406b80d90006030433f40039e3a035c00280810c8619fc00189f90c0a2a5437681a91dc630b417c839280073b6400180810d8e1b247eb810d19563c8417740d9810200144da4047808e020400280d9136a2e6c53e40d98102001448140478102001402380d9120626d40a78a7d1f16038450e852b0fa600f40b6c3d30c863e54302414f94fa3e2c295803d06522a5206cc903136a1acc53e4047800a0204001864311d203f417480c106b22c02008c00301022864002c00d00220014060804706e20942023c9e500230034002804701820044217800501820dc4030c06b07a619fc06b8f2f1fe6253a008c00501820044060867f00d6035c0304047808e0014060806b07ba0f6406c80c105d5036601e8005018219fc06b8834810f15fc26d4061866a00de05d8036808f00140608061018201ac1e9804680c30d3c03540399fe624aa008c37b00d50016102800506620a7c002c205001a0adc0018005040a00340358dc707a60f7c1ee83d50686191c39b86dd0072021c7f9867f0416035c193816d00220d4479788bb06e2236a008c6470e861b9c3a087170e7e0e5c39c86d30d3603643b081bb19aa383c008865d0cb20e1c1c286cf1c86053c0ba80610caa11ac72c8615092a159a1a8c8b906e223620b6cff302da0d44797837112990d461b88946864f0c9c79789d906e224ba043c0030c8e1d0c3738351010e0ebc1d881bb06e20d747a289a3052a246a1aec35d052a0eb21d8c8c91e8a231a1d7c9931e8a267a1a8c97d1e8a25ea1a1c06b07ba0f4c1a8867f068627321a8c00d12d23d144b54205840a07941a885c90bae297c0af8a2286a3081414fc00d06a2263a102c2050bae079418d803d02be172414f431b8bae079401e85c9001a057c4dd4205800a0814001806b0cfe0f4c06b8f2700d60f641ee83df1fe6182c0068643066a27343238b1b0e6e1d0c1ac86dd0dce014c56f8327075e088c121831b0e562c621d7c00d16360d640298adf0c162c541d8878505be0ea45f588b8864f275c1b8892c840b003403583d3083e07e2002c005040a0c9c198c5d314c90c9e19382eb06610d464f2837106a1)) (q (ReplayFast.packedGroup 6 0x15042cd8f3d08e6153c7898b948627003443242ef8af230ba002c003064e0012170c04f13790b6e1f6832c85071b7c1c4417f818e05fc07a42759f1e29f2121c01d044104764d7811c84471734344418f978a2da20b5cb130b5616a2080cd8f1b1632b46868561031e05ac080421f886200f2109cb8d026907ce313824b0b3906f60de9009113d06f62e48884837303f407a80cb0a0506de0608ff2834f008c344418d843a02020c1c213182105de1038196823f16cc08f40d182ba0342084c109005d054e06d81b91415048e70b8646804b37ac01281f2823b07444d94025847e00344dd811d0c8e1ce438d8123136a00941a280390022263c0a58f9907a631c44ce4025801a26ec111864302ee048c4da823f023a191c39f870d0b5a17bc3a186e70e721c6c4bf8243048e0d644328321064a00940a9818313821a445f6840c830700340c1897e82a717bc08e86470e861b9c3a0871712fe054c4e08183852a060c490415390ca26b429a8eff0c45048e006823f02a504760cb8756804b06d409181bd036e04746008025179905de11f8341034e02a40bb818c802f087c00b41f3801a270a0d3c00d06aa270a0c6c355001a26cc0068341030b02a44da4177801a054e76389bc828b15e438e857906da190409b832d09d616ec45b832c8143007c1dc8db6811302241b682e102a627ba044c04f030a0b6c171836d01421384760808903e6102c7d58f4d094209d2044c4e106820db40448559006102861a0804f030a0282027c34102ee076c1bb8145071a0e2c1a0836d034e06342ba8275093a023c02784d3102a164412d418d828a0e340f981a703b60ddc1c5836d031a09d20d3c111028a0e340ed838b0aea1c0c277418d834e12a42b84145828a0d040bbc37902ee028600680a0828b0d0408881db031a05120f6cd371ae20a0c61441af85de16720b2c1b70ed103367eb8dd10ad9026e06688b70136119418c845e8137033431382e302ca026c0f688b70d0e0b7c0d78165013607b445b8b45065909be31486311f663dd20b2c8b702ca09ba0d6c1ad10310bf6478894b00c62932137c54309e20cb20b2c55902c907de1d5836a82cb12842d9409b819a189c30f8bbf09463efc2cd859d0d72059429f809b0ae105962ee8543042e196a066cb5d1d9e0f1424b86b90af2106424b8b5d0af23b1c76786b9078a033413781651d8e15e40fb426f8a7213fa0fbc26f075607da137c2170cdd07de0fb82fc82cb2d7476780cd02ca125c5d586b8819b09bc5ae8ecf1d8e059410b84390c56125c35c842b0a860334290426f96ba3b1c10b8b5d0af23b3c24b86b9204a138c0b2839b052105962bc832f02ca40ac1374165892e3b3c35c85790662409479c83351d8e37ac1e9854901ae0c4c19d898f14ce0594528433b81ae081c255844d06260cec183846d0df61c544e18c9313590cee6aa86d6866b00f4198c32f092e3b3c35c853f07a615e429d8549095610e478684cd09a20e44075826b04da37ac21583310a2a38a2198c7f71f72035c4f589f3080627ac4f98527140d0cbe24b8ecf0ab21ae2191c32303c90c9e103831a864732ac0b883690032080434f431b8182371a18cc5f50c3d0bbe1b9827085d704940938b7c84e307d4138828d20523aca174c1f5001a088216ec3f1005d023675b808d1eb90b36106859481ab3c7406b80d50e461b6c00683031355035601984e1059a007c00689ab0a060f4c2cf8aa11d8201c44a98fe70bda035431e822f155617cc2df42cd801a26ac270850307a63c742cf8aa11d82006407380e90192225c47b8e350dae1c2c16e820d059a254a16ecaab0e3203542c942cd86e227c215bc43300790ac615886ac824730041d08123176d0ace03f8ec8853f023c75181a31fa903be0778a3a852f0bdc70142939d661e42145ca8310a909e63068d1b1a461844680426385861882102c6410409072e18f80e307da140a0e0c57903963b320c2c401038207240c282b284af305c2bc825704c509de60b874c84c7305c76381371cae10ac767412f9e8a04bc185425785e6195a11ec903047a26d2128c3eb077108f60708a7c845b13cc30f422b89c22d1c0b1421f95c22e9c1418c4e822f0e3408b832e842b230c06d8854841720bc4b1420585ee148a0fdc117034a1982045c66b0fb902261c6808b0112003430381fb05b629bc0d08fd51eea1794402845f0cd614220fdc08b0112181c13a845f003a161441141d5811e13cc5aa827482ef00340bb8f1d030e03d20bbc37902ee0ab20c3c2f7018a061a0e8c9bf0b8e26e20e3c4570631070600681d1017610040e48185064603ea0d4c4af155e1fac52340d581aa28ca0c3c23516c1061632081110dc22eac38185570ab2023a0b7c2f50e8d055e179822c821b13ac00f40f79d82234206cc08901161822069c77f092101ee71082790b1901b60718782807300441bf803900da13143aa807b06e6004203dc1e5007201b4265801101b2116403d85f7088d01ee22c8ff50c5e151c0ab807a813702d433d4093838e0754049406d8022079401c846106e601b44f74093830e11f4229816e807300441bf809b007200440698093098600f429b837310dd024e0498039002215d406ec1851e39024e069800d013600e404984c301360034069809300720794008837317e615d40c381d508fa) (ReplayFast.packedGroup 6 0x3c414586c510a901be67180990515009666b8641022a13b46978019082e0bdc19c8f2b04de1c24118800303c62b140018acf11620ac423c8017010a0a8c01285c716f2083410782cf1d0a1b2c5ad8b491c9a041a016c02d027500c6018806f022a0bdc320833280df0034320801b0032029c08a87f7094a00c400980fd00de01ec097809306b501ee00c804480df006c276864106c6021c00c80a70c3601bc00d836317260fe2037c01907ea011603882208063004c276811505ee0064320800d01fa1fdc15686ed030e0d1c1a082a51ee216bc0188dd3049e07dc02a80af0b8a01c403f80fd04e615d4037804504fa01e413c885280df00f40378d3300f22c2a037c5330a6e0352018c2f7001a03f415681150c821fdc276801b030e0d0400c80a7094a08d419c81b10b5e0a941c183470dda168c12a82c505b20ad439482d30b6609cc63485750062030406a804508f200b40dd818f1d1a1abc72a806f0a6603ba037cc050cbe33d2022c7fb007900c600b803d115221d420980be802f1fbc175812c8027006400d85f1002e37ec40180131fee0d8a009c0190025005e17b8d4d002e0e6408a80190c9e005c32087f7069210ec21c84ed202a1474018801b0be2039408d80d707a608841fe823f03e21004118827b08d206c415381c30182054408e8bad14f5005e1a2801680630d14103801785ee0454795820500360a7400c86410fee029c252816103621e5c04780b504b5004e12885990cad001e129800704b5003e20587f7021a147a005c2450c4e002c00383b50c420b0424e800f015e0a7a007c21b00620f82005c0070c4e188405982c1093a0d04537808e801318f420840078012091c0068f49073e0de41b683770572025c00b823b0d320b0403f8245048201540378e65002604a4003800f00162b846288c6104be311a00bc09706ee0db415c83791cca00241228247001a09047a4839f003207ac0d9801300aa01f4057809f0c020464022827d11de030c41940139cca01ec570801718aa004c628407b9cca04a4285807b1ba6000c31380df04fa085448f4097845e002434c837706da0ae41228247001a09047fb837706f239947a4839f02522b8400b8c4718aa31440f78013812e1ada004c245048e00241dd832b001a0de481381c11fc60b9c0b088eb02f9002600680090196138407c4009848a091c0068139002604c41208f4906f20db41bb90270a063f8c00487891ba605843138d2f0572000c11d82c11252000c567827d03da08b452985a500c6308a096cb59025a3202114c06302a5033e06782288407172c01e40df837a003408e80df01fe080a116c9091201080e448900514f506f60de88a51136174c567420189c221f20c7c18f18e906ee5bf8bd1190501e603c8833109206ec427407980f21f1445a41fb8d5607920fbc29b01fa01ec7e641e9801a0d62046c08d01010736060864682ef381439d830102ee191a0e0c1b90a1506ae18282cc8347068c0fd41578b0e055a0cfc583046d05be1a2816e83130fcc185417f840e02020aec34b14e9010e2e686470e721cfc35f8397050a010c30b415b87b2175c03541298252004447441358bb21744452413387e6012a08fc2bd0269043e7d784e31e5e05fc79f410587e606e479240eb87ae13ea049cdeb10d203ac263862705be041405a80eb076e15e4263800d0b36187c04983eb045a2e7c1c081a3033e043a082c57901d6131c5ee8105001a0b7c2cd861f05c60b941f58deb045a07a446781ab173e0e04087c5e103ed041634880ea81e322045a0884281d703ac0788f150bea18745f985b281e303ac07881051eaa056c22d85b2820b31fc260831881d703c42bc8c31020a0aac63f85791eaa056c1b080ea820b3e4472e810501e20dcc0068deb0af217ac78a826d055613cc0c486270b363c7c24f810f004e047c0e681c106b1047e1b6811e821f15546e9810f1bad047e013900d06b10416078857905e6158c772826704ad03c62bc859b0af2167408280f10af2047c2a6828f09d20c9208fc579063a1c7413841058af23b1c72e859b06520a3418e40f19da23e42068c373015702ac1b880f101a20d3417440f18266047c08280ab06e20dbc0788243167211440ae8203047105760fa86a4823f0dc407880ab06de090c5cf811f0eb618e4434413381560dc41b780f104861bc45d98b9f023f13141fd84b681e303c45a2827681e30dc405582170d4a13a42bd83ab04ee05742a3836b08a206c42d98263023d02ae1b880ab069a16742d0862f0c6218a42be86a5026605745a2854706d6114407981b10fd102ae05580f101a321b432880d081e308041b8837301e20b9416b8b9d0976056c35d40f186e202ac1b982011c7e18843138269058612ec160825304aa399423f80f106ae21a2161c15b17b619c2134c4cb03d20b0c2a2815b09750806055836f08a21154378853f0406080417c8c1103ee19f40d885b30c41080e378862d06d606c42d982030cfa1882100c36f0de2114410085590407047c2d98d7c84030f441b786f1020a11541d5863481570dc419a845908aa0cec352820300ca11441348627172a354c10182010ab20d940559023183e1202134c371066a116419d86a504d2156425d433b86de1bc219ac3610d750cc650f8ab303762452197c5571df50c9e1b68664864b)))) (q (q (ReplayFast.packedGroup 6 0x3b643ec87090402220c1f48e7880cb00344d280651f060172032c06506922a72032c52b14d205bc0b1405d953a175c0088ff300b70dfc4a74059966a23ca02bc3cb087211cc07980571bea2d340008ec680af11cc1fb40518936077a027c3110372005e18880fd0b32005c07a830d1c560fcc12683f50c7a0d8c0f483b3043a0db4027809b1e52289472b8cd8809f0fcc2cc83f509aa00f402481ff05da2a6200bc31101fa024c082804f00a20fd42cc801680a30c440dc404f862203f418687be802f0c4407e81b9049a03d40638ed3057e3d540f48211019a05d407e805100460ab40f4804f06da005c4374051959e00f456885cf1152005c156804f876a07a201dc02f11a500766ff8988802700ec00e805100261ce432385d3103d007602880130e7200744138b37103e00ee3e8837100761e8402880130e72191c0cb82070109007641688290afe014403587d1037e05c43d0803b08ea207c04981af02ee204c3c3869d19a9004e00687bd0d7e014402b805b00b2004c3c7848f0f9601f40404013803a016402788291fd2081c00987cb07ea0cda009c04f003a20a402880130071007602c804f0f8601943c786f91052017402b801d1e6a140a032c6bf00a2015c02d848f00e605fc3e540598da62d7c02c805106e6000a02cc6d316be013c36988290606035c37a806501c6055c02c805080cb013c369830301ae141202cc039103d013e03f804f00b20dc43e3405980fe013c1bf800d06e201ec3de404f809e01bc043806500b2015c03586bf00b63bd4006869b01121e9c779807d06e61dda044c21700b220a42bc869b00ae022440587b708b2196c77987ff1b761e02044c059105215e434d806b00a2190c02b80930b360b740448cd51de626b2044c77d01a201f2043c829009e15e435f869b00d60144321805700b61fc43ca8ef51002024c53a859b19aa0b743bd404f8d7e015c02d881f009e207c35f882900d6014402b805b00ca00842478ef5050e0b1400687a70f5e270406884c71cba071a032c06500b21a6c02b8ef30f1e0dcc3b7407f80a201fc04380890102207a044c6d30d7e081c039800d06021e2a043c4690112081c043408980a2020400183730f95021e369800d06020dc43d1404f8f2a123c027407f8df201fc403408580ae016c227406b80d61f6a03fc05d00ae3cc203dc69b00b2015c03d407d8f1e1afc02b805b0fc101ee779877280e7015c02d828880df0204028406b86da1f42032c00d0f1501466f58830809f00343d5403b801a1ef201ac071006a008401b803b02b624ea01dc03b0069007627384e309ca007400f403b8076175c0c5403b807a00de0f28035006e013c01d815f00420144154894a80a30f7403585d3102e040a027c01102960f741b989ea807700dc01a82bb150a13e40814037802200840388ed90e4e0f4c0a5895e806b00e4008837313c9008601a803700720304010837d1fe610b401c80c100d5008601b8039018200847f9800d11a500de002803b006e0dcc4fe4037806a0c8c01b86470182175c393803c806f003439c86d3006e174c5e489c0806f00347f98036807700d4379814a806b00d406080211fe60034469803786e625e201ac035006e00343aa86430a4a36bc4d6803903b900d601a80390ba63fcc00681f8806f07940af8039007639ac006803709f22f7a01dc039041a003401bc9ad0286077201ac00d1382083440b8bde804305a400880c11fe600344d681690022030403583d3083e267429383db1b3200f406b803680170c6c008400786da046c0058007009e141c37182e30c4e059c2698054800f0de400586e305c6046c003814500760ddc31386210042053401a877903a900861bb82e300761a4c08b80350572008201dc38b03c100d60d18a6e800f046c00583790ca61b8c17183770c4e059c6e98e651d9e001c0e0827101fa04a462a8c5115c2317413f803480170144171803b06ee046c3138dd301663eb400582531b661db4110400b8076046c005403b80a20ddc171811b04b609641178f290c4e16dc2d88065077612140d0803b1c5616d2032c667079a0262028c2e30c4201440b382e32006388a028c2e3023601ec171865306ee019403e8d9f00e601bc08d824105c6189c03f8051087a13340b580d91fa501fe17183bb0c4e188425f8e7a80fb0b8c08d80550166189a03dc00b04a501be56780231f3e249a032c065052501161fc80ed08b23fe2018c427007900961b889f8803b00742c382650035006600780f48027003400982f505ee0064270801f004a0f0c7ce837f01e9009600982f502c6003400982f70032138438040199e720064009401b8bce1e342f5401985e627ba009cf1d1f76161c2c2801f09c203a4281800f818e003c7aa80310026003407e83ef1b6237ac00c80710442000c54e400f80620064009800f001a03f41f98044801f003400d8031022a19043fb843b0872006400784ed1a5e147420b801301fa0fbc1f98003004a1c24016402580060d047a481b5022a0bdc05e8f2b169e04040d8846303ce06f200dc031022a19043fb843b087213b4697851d0026031c00d83d3001a03f41f783f3004a0a5c1a0829d0112096a012c1150c82006400784ed1a5e078c01281b100061c242318acf058a0b4c2d98eb900de0c8403d8017031e169c0dd407b913e) (q (ReplayFast.packedGroup 6 0x1ac013403f96ee26d2013c469036a009c037803f00fa00f40e687410e2e030408d83450176014c06b8e47010a29f403f867f135902160608021038501fe293856480fb030404b8ff1135a057405f8021117901d603781110c82009c00183451d5a090c050403f80de0444320802700e21b3427081a51aee00fc115875b01ee000a037c06f03b6009c00880d880df009c0378073807201c47608003040e004432180c305fe02144ea80250d121d3c302406f804e004400689b5004e00445bb4037802200944e44027804e00e40e9803702f1009e0e98e0d039e01d4039852713d6383404b803d004e1904037805c80eb01d403e832f00b901f60e7802700eb074c4f94073818206d47f8806b8a9204443208bab00b5004e1418012809f36ac02e4049841a06aa01dc1e900fd00ae0128866804f0e3c187401b807600ac00680390092013c0f2806b00e6009c10e836d1e3a03d40638ed91eaa15e400d40738cd63d1a013cf1d01ae012432181e9001a00ac0398207004e00f458489c10bb2363a039c0490056003401e853710ca053c01e853700720124013813518de0cb43df80c91e3901ae02482f1009e009c26a802b040e003401e8bdf138201f42ec8b22809f00e40f283f51d9d012601c806b005500ee01c803b1d9e305c2c0403b801a26f405e802b80723b1c01c800d032e027c4de402783ca00e42bc871d0072009c321802f001a00ac7cb80a500b900ae7678ec708e6395c055805c804f00e40158081043a3a941b680390af20204015804f007a40946558f15043a3ac40139019009200f401c80930056025c32487410e2e1ce437c84ab0056190c01c80930102081c017803d012e00340398bdf007610744d640278bee15e4049803d00ea108c0c98026809f3b3c01c403b805600e432180930102081c01e8097001a2f7c01d402b8072063401c802b03ca190c0278ec71d9e037c2bc81ff182e3b9c637803d063e07a403a8422809f3b1c06f85791dce31bc1968c17005e024c3b882b301363c540c98075004e07a408586b4805700e42cf80391e523e5c24e82e30126289407180390126190c01780e505e23e5c3fc8207095600340278bdf10ca00ec0158dcc809f1fe47cb8e5b0126190c4d688f9113229444aa80db00c6013c57040e586a6024c7948f9705c6127451280e3864e1d9206fc217043a15e46558841116e0762039ca0d141e24dc4718a1507ae12b42384039801a01cc01e801106fe004401c815b0bae191c39c837312e221c44a1407380e627540bc802481b300944ea40d181be01a2039c0d100e6036405480df84ea228206cc0a9152a034405480730d8e21ec1bc80de80e702a4072807309c603640718f1d1db20fa40228abe80e7039401e80e900e6025a074c0d106ea02a4071823d1f1103960548a9481c702a40bc40d986f20dd41bb80030486081c06880a9007a19dc06c40df92060ef445040d9920629f452c852b01d503461ba8184819b173c01e401b8036047c1358f5c811b15e40408cdd011a3b3c10b8212819705bc2ad405980b60042012c3170022009450c404d85960482012c0cb062e00443218903004a2964001820700e2256403b8063001a26d434483010ba21b5c361812105122bbc16382c903d208fc126811b15d22b6411382610099009618b8011004a016418b801103ca032c2d18959019a03444fc40cd8c862b0c30282cb0c8e106c5358739095617bc35f805908b217a4140847c81970c5c00881e50196033448180d901be25640718ac30bb20b2c006803d136a05941f188a081c732ac22c8a9481bf0c5c008802481b30c5c00880250006081c18b8011120629640f280cd12b203643608e05060201a206cc06302420a24165825d02e22b0a06acaef04922bb2066c31700222aea065c0cb062e07943448207000619fc06b82ff002208f42c689f900c22a52065c3170187003400889b480fb01f44d640bf935a057447a4087810e26f204bc52b012d02f610381a6816b0d4c19680530f2d0296068838080270294243801280eb1674049824b00ea07ca051c0c1013f053c04040978a6229d2047c1910912028c1c486df0025022678e80191db1021e0608688810b18f42078d4f0441004e0098682810730fc09e88b080f301e4010867880ff078c04c407d93022612039c54d179d01be274840b0aae1462032c0630fad017602c807280b701643848a9c80b310d4038894f00ca016454a81b70021016603288f300b628b40bf805900ba29a43ef817f02460166032805b145a012c09983d300b229a2032c05b145a019454a817f0d12008c0cb804b026615e41f883e714d23e3c00d888f03ea05544f7406580e2253c0108ff300b628b401185d30b922a6c0bd8a9680bb0384091405b80b601bc00689a500ca01742e885d7152e1eb454a405d80b6017403dc3451635017600689a50c86079402e868901062a5202dc00d134a37ac54e888f00ca192439c86d300b638d4479405b9bd62a74006806500f6269402d8a950212020454d82070bb21fca02dcdeb153a01942eb86490e7200344d2887100b501ee6f58a9d001a223c4d28f8f14d10196032888f0a6e01ce6f58a9c80cb0194037cf83153901960328a950a5629a4040806b842e072a032c4170b160194447852d0a6e14cc5348a9d15221c3c31c8f1d09c2) (ReplayFast.packedGroup 6 0x1c247c18f1d0c720802009c3d3002613341f98deb009b000c006804d0dfa01c402740139bd6014c02b807d019a024c1b6801280fb015c03e8055031207a203ecc170395015e0298203000501566e980310ca6016c02b8bc30102360c24c83c31ce637cc78e84e100aa026428980c5014e186470f80b080af374c018865300b601f403f8bbd09320f0c7398df31e3a138402a80990a26015a02ac4e11e3a15ac3648b47014d00c6329805b00aa374c5e38d8f0062209409581271b0a15ac62f8cad09320f0c6f9850100af031402b800a80ab362c02a8bc7056e363a02acd8b0ca6016c02a80af1b1e15cc47781810a26361201ec42100790206214803c80ff109401e407d886e00f203dc5d5007901762a1805c80f3151c02e407588b20172039c55100b901be2a6805c80d713a402e4007801a001a034cdeb0211000e0018ac480c3000c041405b800622c2016c00300590166001833080a7000c567404f8006082a026c00303a1012e0018da8808f000c0d440458006176a01fc00314c500e60018910806f000c4b1402b8006259a013c003143d00960018ad68047000c53340218006281a00dc003156500560018a8e8027000c501401180062452002c9c30007004400a8013000a000c06580208023005400280030026009c0104005800a00dc049804b006e004c2f1801a800b01c400a8023002600340028011004a00e401088d51246273c4e5896d00c6054c039802a8073012c008c207007200fc7678010807f004c2cc803918de085c3964037806e00e4023801305de00dc009859f006e00e400a803e8073004c0fd801a806f013401b80470046001402e8045009e285c0238037009a011400280391579013e0238037009a001402e804500e2255a022c01300420054006804502ae058a01cc013006e0084002881b0071013600980370096008201bc015000600dc025c1cd0e721b4c103800d000a0c044da4037802a000c038807700460014012803711aa274c49189cb0596018c06a4047802a008c0098005008e006c0f286ab004a2712023c00513f20034023403f8006081c008401d89c6017200ac373003a004c01f8015003604dc021c3091d9d00fe3728013010200341038015010e006a00ac3730029008e1b68023000a28040a289f8804f004c00680888047004c00d8015803a36c4009c015031a004c00280d0802700540c68027002a0ddc01180250026001448189d50fc6016c01e402786fe0052011c015031a001453e40158c86009c00a8081040e004c5ef81ad004e00fc00980150102081c344821717be025c01e804b06ce0f9c011899b02ee1a7453a8043141e042c53489eb05f6055406b82fd0faa23c2021c0270086005418b8081040e004c5ef8097007a014c344821700960f9c0118353016a075c0e4819b17060edc12c403f802600540408207034e0134013803f0a4e0dcc4f9404d807e005476783d30a4e009c0358012807f005401f80808087010c01380c1009a1b6c3a181990c9101360098b5f01020052021c04d0029009e00a8081004e010a026c09f0025009e0098015004e407c040403f840e2f7c0094027802a009c295803d1d9e0f4c0498081040e305c1f3852f0af200fc00981d9009a088c4578155166a244a026c8a702aa2cd4485403f804e005404980130102081c01f8bdf0d1214ac01185cd007a27f43d8808c8087081c0d38012807f00540498a04804f27ac009801501262a34013808103ca081c344899b0e5d00e618b80c1039a1cfc3a183970dce185c6de829507460abc0474027802a02041038a4d0026252c0498a8d02ee1b041b9836d11e201345074015800a005453e401d800a27e200ac00502f20034002803f002a00747bf40158026038400e801501ae009c0608314804f001446a8039004a014c3ce401d802a004c002852b0a4e00f4029801d01ae038401380bb0f3a009446a401d802a14ac01e80530a4e004c002800d003a000c1038ead060e03ec36d80270e861e740e680d8803b0014006801d007d009e0298005004e02ec0a389cf06a6009200ec52b007a005400984c30f722caa00ac00509ee001400688e91efd004e00689bd002600344ce86490e7200141d38068802700140348579001a267400e85270a5e0204767846f031a26b4189820707ce13b400a89210126004c4dd89c1008625fa023c0a312f10086760801a802b033c697401383b602d2008c00d010d001603880048017150402e4005800a0db44958005001a02a40e680c10e7221c41708020800b0044002801300160054502403585220172008c01312550016002801306fa004401a8047125500d62c58739039a00e40f28035204205ec0278649166e119a027c0dd1e41011e3698bc88023004c4bc400b80260a62002c013000a002c106892a800b00440e687390e3603042c78005002600341e9897702da0172009c013008e00d40e680c11f7a371c1e9820706e601740b680028027011c01a81cd0e861b9c3a0871701820c5c2c5802100de0dcc03c88c110a224d43cd8951074a0ea429a84df1e0a0a8c0ce8012808f013c02c8011018201bc02380051e6e1232023c22509c6162c001800d008e1412022c08b1d82138c087804500c101be1b98011018201ea035cb3511f1016e2008027804e01bc35e805a804f01c4006806f00ea))) (q (q (ReplayFast.packedGroup 5 0x37ac022805b007600a4270830d008e0fb400b803100020124020821f007a360c5cc880910d10126062819514a9011e6f58ecf10d100c600b803109aa011c6c5404581ce0b6c76c404383d2078c0168d0680773b1c01d4041995236240938125178204e4683403b9bd621a2014cdeb00521aac43440299bd601c4006802b000a37ac27080ff0006012400cc3d30a05003e3848019001e04dc4344019801e010c434400f801a1c2401083731e3a00a476c800f003205bc3404029800a01c41798f1d01ae00ac00189830052015a01ac00d0009007e1b68f490041007601180630055004e00280e10021000600e80130aee0fb4204801d07ea000400983f30d2e3ed41f68035017202cc022831f003e1a2c1ce401f803e0fcc0208013017202dc01d4045842e0712020c01f03d2015201dc37900820eec7fb80171e3900d6000801d07ea0fcc009857709b212644a4401d803e0004009803b078a11cc07983f9165e0114267801d009e0f042e0882b00e600d41cd868d0305013e00e8233045e05641cd80730069011601d8473089a000c1e98045001a0014011801100be00aa022c03b078a11cc02283f8807701c4001803b00f610e40098045009e01b4287822f1aa5013e3c98505001a03d40638078808b10e41f2843f00261014706819f045e17041bc81e9115900ee0008024803f000400f8053000601ec012401f80260f9421c84e10c7a23ac78e80c50412007c70f8d528003013c01d800d0026014431e8059000215dc16a40018076013c0288059002618f400682d500263f4401d804f00a2016431e860b0b46162c04983ed1fee11dc0228d7505661cd426b8113065a037c75986e9073a024405986cb0002033c030823f027e018402d81e9013a0e7c168884505420a8c6a24059802618f4270805907da15dc0fe405989c2004c7b88eaf0856145c1af807880a3004c2398cab10d1013e026803b001a004c11a804f07d20ee46a680191e39013e11a8b6b07f23fdc1cc832c809b0dcc010403b802610fc21c87930076034c705822f033e170430e825906f207a201dc01308721e4c26883e5099a10fc282804d01e61b8c0338095045e007c03680c50076016a026c0790016031c02882330915004e027801307a60164029804c80b3003402780130036001402c8377005601a402b83f5005e3ca4159802300221274304814501ca08a402d4069801a00141bb802b07a60fcc37e800280b30034027800507a60164034800300e200ac07f804880b3013c0068013000a0f4c02c80030dfa00ac03ec371004101660088059015a0fcc1fa82190ee2008c353802a80a70fcc3f6404f9baa) (ReplayFast.packedGroup 3 0x2c03a805d003a1aa2003c011004e27d400a400580260052000c4e1003201c400380291bd6001402b800300f621a4376800100660eac420802480030034270800700e200a46f5800500ae18f474b800300f6002403b800f138200fc02580370072050403180011816087c606400f800e00a46f5800500ae17cc33a80168013001c0148deb000a015c0078e0d0012005a002c4e100320034038802f1bd6001c00185970e463cec002402f9bd6001c0018005005b08340154017800e00a433b40079e3a00a46f5800f09c200ec022805b006200bc0498503002e001c0f1802d1a1a3424000821f008500c62cf8deb009a)) (q (ReplayFast.packedGroup 2 0xbfc00a800516560f4c00488688007001c0058093000600d40008023002a00b417f80051761002e1b6803505fe0004002803500020c0c36c86a1005600540088027003601940b9806b10d2008c0a4807500f1001e0038024801301d423d4007805600d417f801f00020044003801b000a13d4434806b00de) (ReplayFast.packedGroup 0 0xdeb00fa00841b98001006a001c0058003098e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24270 : (runProg 6 (evenMask 217) (s24270,get4 s24270 0) p24270).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 46] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h66 h69 h84 h94 h107 h108 h116 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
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
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s24270 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4579,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z854 65),(R (R (R (R Z5583 u29 29) u53 53) u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1771,(R Z6936 u28 28),Z1771,Z1771⟩,(R Z2872 u127 127)⟩,⟨⟨(R u71 Z322 71),Z4857,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1082,Z5780,Z1082,Z1082⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z7200 u116 116),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z3386⟩,⟨⟨(R Z515 u43 43),Z5045,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R u61 (R Z6131 u28 28) 61),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2171,(R Z7442 u116 116),Z2171,Z2171⟩,Z3691⟩,⟨⟨(R u94 Z684 94),Z5352,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R u94 Z1547 94),Z6794,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u121 Z2547 121),(R Z7749 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4111⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4698,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z915 u66 66),Z5661,(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z1824,(R Z6990 u116 116),Z1824,Z1824⟩,(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,⟨⟨(R u7 Z342 7),(R (R Z4893 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1135 7),Z5841,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2018 71),Z7242,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3456⟩,⟨⟨Z550,(R (R Z5207 u63 63) u127 127),Z550,Z550⟩,⟨Z1372,(R (R u61 Z6675 61) u108 108),Z1372,Z1372⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z7485 u108 108),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,Z3782⟩,⟨⟨(R u71 Z736 71),(R Z5391 u45 45),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1614,Z6820,Z1614,Z1614⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R Z7813 u108 108) u116 116),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,(R (R Z4251 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4748,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z999 84),Z5700,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z7078 u108 108),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R u1 Z392 1),(R Z4933 u53 53),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1174 71),Z5860,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2064,Z7293,Z2064,Z2064⟩,Z3530⟩,⟨⟨(R Z595 u108 108),Z5258,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u84 Z1425 84),Z6737,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7561 u108 108),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3863⟩,⟨⟨Z780,(R (R Z5416 u63 63) u127 127),Z780,Z780⟩,⟨(R u1 Z1672 1),(R Z6843 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2662 u116 116),(R Z4374 u29 29)⟩⟩,⟨⟨⟨Z262,Z4796,Z262,Z262⟩,⟨(R (R Z1049 u29 29) u53 53),(R (R (R Z5749 u53 53) u63 63) u127 127),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨(R Z1920 u69 69),(R Z7136 u28 28),(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z3326⟩,⟨⟨Z459,Z4989,Z459,Z459⟩,⟨(R u84 Z1225 84),(R u61 Z6031 61),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7400,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3613⟩,⟨⟨(R Z647 u69 69),(R (R (R Z5309 u53 53) u63 63) u127 127),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u94 Z1481 94),Z6772,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2472,(R Z7649 u28 28),Z2472,Z2472⟩,Z4022⟩,⟨⟨Z806,(R (R (R Z5531 u29 29) u63 63) u127 127),Z806,Z806⟩,⟨Z1735,(R Z6870 u108 108),Z1735,Z1735⟩,Z2761,Z4490⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4638 u45 45),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z869,(R (R Z5597 u63 63) u127 127),Z869,Z869⟩,⟨Z1794,Z6951,Z1794,Z1794⟩,(R Z2877 u127 127)⟩,⟨⟨(R u71 Z330 71),Z4865,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5785 u53 53) u63 63) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1987 7),(R Z7205 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3425⟩,⟨⟨Z522,Z5049,Z522,Z522⟩,⟨(R u94 Z1319 94),(R u61 Z6323 61),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R Z7449 u28 28) u108 108),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3715⟩,⟨⟨(R Z700 u110 110),(R (R Z5362 u63 63) u127 127),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R Z1579 u29 29) u63 63),Z6799,(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨Z2556,(R (R Z7759 u28 28) u108 108),Z2556,Z2556⟩,Z4190⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4719 u53 53) u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z938 u20 20),Z5670,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1828,(R Z7000 u28 28),Z1828,Z1828⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z362 71),(R Z4899 u53 53),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1145 7),(R (R Z5846 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2023 71),(R Z7252 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3472⟩,⟨⟨Z557,(R Z5233 u29 29),Z557,Z557⟩,⟨Z1381,Z6715,Z1381,Z1381⟩,⟨Z2255,Z7504,Z2255,Z2255⟩,Z3795⟩,⟨⟨(R u71 Z745 71),Z5400,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6825 u108 108),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2623,(R Z7825 u116 116),Z2623,Z2623⟩,Z4274⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4771,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1007 84),(R (R Z5706 u63 63) u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z7091 u108 108),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z421 65),(R Z4944 u45 45),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1196,(R (R (R Z5865 u53 53) u63 63) u127 127),Z1196,Z1196⟩,⟨Z2071,Z7301,Z2071,Z2071⟩,Z3546⟩,⟨⟨Z599,Z5275,Z599,Z599⟩,⟨Z1430,Z6749,Z1430,Z1430⟩,⟨Z2401,(R (R Z7595 u28 28) u116 116),Z2401,Z2401⟩,Z3875⟩,⟨⟨Z790,Z5437,Z790,Z790⟩,⟨(R u65 Z1695 65),Z6849,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2668,(R Z4398 u29 29)⟩⟩,⟨⟨⟨Z270,(R Z4813 u29 29),Z270,Z270⟩,⟨Z1060,(R (R (R Z5767 u45 45) u63 63) u127 127),Z1060,Z1060⟩,⟨Z1924,(R Z7156 u116 116),Z1924,Z1924⟩,Z3351⟩,⟨⟨Z473,Z5015,Z473,Z473⟩,⟨Z1232,(R u61 Z6051 61),Z1232,Z1232⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7407 u108 108),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3620⟩,⟨⟨Z652,Z5317,Z652,Z652⟩,⟨Z1490,Z6780,Z1490,Z1490⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7671 u116 116),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z4038⟩,⟨⟨Z810,(R Z5546 u29 29),Z810,Z810⟩,⟨Z1743,(R (R Z6879 u108 108) u116 116),Z1743,Z1743⟩,(R (R Z2769 u118 118) u125 125),Z4506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4670 u63 63) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z887 u20 20),Z5632,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u107 Z1805 107),Z6959,(R u107 Z1805 107),(R u107 Z1805 107)⟩,Z2888⟩,⟨⟨Z334,Z4883,Z334,Z334⟩,⟨(R u94 Z1107 94),(R (R (R Z5822 u45 45) u63 63) u127 127),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u7 Z1995 7),(R Z7213 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3437⟩,⟨⟨(R u107 Z529 107),Z5054,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1328,(R (R u61 Z6395 61) u116 116),Z1328,Z1328⟩,⟨(R u107 Z2232 107),(R Z7457 u108 108),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3759⟩,⟨⟨(R u7 Z713 7),(R Z5374 u45 45),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1591,Z6806,Z1591,Z1591⟩,⟨(R (R (R Z2582 u49 49) u54 54) u58 58),(R (R Z7768 u28 28) u116 116),(R (R (R Z2582 u49 49) u54 54) u58 58),(R (R (R Z2582 u49 49) u54 54) u58 58)⟩,Z4206⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4731 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z948 84),(R Z5689 u53 53),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1835,(R (R Z7032 u108 108) u116 116),Z1835,Z1835⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z366 71),(R (R Z4903 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1158 71),(R (R Z5851 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2044,(R Z7261 u108 108),Z2044,Z2044⟩,Z3503⟩,⟨⟨Z573,Z5240,Z573,Z573⟩,⟨Z1389,Z6720,Z1389,Z1389⟩,⟨Z2259,Z7514,Z2259,Z2259⟩,Z3829⟩,⟨⟨(R u71 Z751 71),Z5405,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1640,Z6832,Z1640,Z1640⟩,⟨Z2652,(R Z7830 u116 116),Z2652,Z2652⟩,Z4290⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4780 u53 53),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1017 84),(R (R Z5737 u63 63) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1899,(R Z7108 u28 28),Z1899,Z1899⟩,(R (R (R Z3121 u108 108) u116 116) u122 122)⟩,⟨⟨(R u65 Z430 65),Z4950,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1207 u20 20),(R Z5869 u53 53),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2075,(R Z7349 u108 108),Z2075,Z2075⟩,Z3563⟩,⟨⟨Z626,(R Z5294 u53 53),Z626,Z626⟩,⟨(R u84 Z1435 84),(R Z6754 u28 28),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2431,(R Z7616 u116 116),Z2431,Z2431⟩,Z3974⟩,⟨⟨Z796,(R (R Z5493 u63 63) u127 127),Z796,Z796⟩,⟨(R u65 Z1704 65),Z6857,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2674,(R (R (R Z4419 u29 29) u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4832,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R Z1070 u69 69),Z5771,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R (R Z1950 u46 46) u54 54),Z7185,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3357⟩,⟨⟨Z482,(R (R Z5020 u63 63) u127 127),Z482,Z482⟩,⟨(R u121 Z1271 121),(R u61 Z6067 61),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2128 121),Z7426,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3645⟩,⟨⟨Z663,(R Z5329 u29 29),Z663,Z663⟩,⟨(R u126 (R u94 Z1535 94) 126),Z6784,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z7696 u28 28),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z4058⟩,⟨⟨(R u1 Z823 1),(R Z5570 u29 29),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1750,Z6889,Z1750,Z1750⟩,(R (R Z2849 u53 53) u63 63),Z4515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4686,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z897,(R (R Z5642 u63 63) u127 127),Z897,Z897⟩,⟨Z1820,(R Z6978 u108 108),Z1820,Z1820⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u7 Z338 7),(R (R Z4888 u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u94 Z1116 94),(R (R (R (R Z5834 u45 45) u53 53) u63 63) u127 127),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u71 Z2010 71),Z7229,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3449⟩,⟨⟨Z540,Z5198,Z540,Z540⟩,⟨Z1358,(R (R u61 Z6527 61) u116 116),Z1358,Z1358⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z7475 u108 108),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,Z3763⟩,⟨⟨(R u7 Z722 7),Z5379,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1603 u127 127),(R Z6814 u108 108),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2596,Z7797,Z2596,Z2596⟩,Z4234⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4743 u45 45),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z961,Z5695,Z961,Z961⟩,⟨Z1845,(R Z7049 u108 108),Z1845,Z1845⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R u71 Z370 71),Z4927,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1167 71),Z5855,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2058,Z7273,Z2058,Z2058⟩,Z3521⟩,⟨⟨Z583,Z5248,Z583,Z583⟩,⟨Z1393,(R Z6727 u108 108),Z1393,Z1393⟩,⟨(R Z2267 u43 43),Z7531,(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3859⟩,⟨⟨Z771,Z5410,Z771,Z771⟩,⟨Z1649,(R Z6839 u28 28),Z1649,Z1649⟩,⟨Z2658,(R (R Z7849 u108 108) u116 116),Z2658,Z2658⟩,Z4306⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4787,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5742 u63 63) u127 127),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1905,(R Z7129 u28 28),Z1905,Z1905⟩,Z3321⟩,⟨⟨Z446,(R Z4969 u29 29),Z446,Z446⟩,⟨Z1217,(R u61 Z5955 61),Z1217,Z1217⟩,⟨Z2079,(R Z7379 u108 108),Z2079,Z2079⟩,Z3569⟩,⟨⟨Z635,(R (R Z5302 u63 63) u127 127),Z635,Z635⟩,⟨Z1443,(R Z6762 u116 116),Z1443,Z1443⟩,⟨(R u107 Z2440 107),(R Z7639 u108 108),(R u107 Z2440 107),(R u107 Z2440 107)⟩,(R Z3994 u29 29)⟩,⟨⟨Z802,(R (R Z5513 u29 29) u45 45),Z802,Z802⟩,⟨Z1724,Z6864,Z1724,Z1724⟩,Z2683,(R (R Z4466 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4842,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1075 u69 69),Z5776,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1963,Z7191,Z1963,Z1963⟩,Z3375⟩,⟨⟨(R Z490 u66 66),(R (R Z5041 u63 63) u127 127),(R Z490 u66 66),(R Z490 u66 66)⟩,⟨(R u121 Z1279 121),(R u61 Z6091 61),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2159 u41 41) u46 46) u58 58),Z7436,(R (R (R Z2159 u41 41) u46 46) u58 58),(R (R (R Z2159 u41 41) u46 46) u58 58)⟩,Z3672⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z5339 u29 29) u63 63) u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u126 (R u94 Z1542 94) 126),Z6788,(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨(R u121 Z2538 121),(R (R Z7728 u108 108) u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z4082⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5576 u29 29) u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1761 u66 66),(R Z6907 u28 28),(R Z1761 u66 66),(R Z1761 u66 66)⟩,Z2857,Z4562⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4582,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z856 65),(R Z5584 u29 29),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1788,Z6939,Z1788,Z1788⟩,(R Z2873 u127 127)⟩,⟨⟨(R u71 Z327 71),Z4861,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1088,Z5781,Z1088,Z1088⟩,⟨(R u7 Z1981 7),Z7201,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3388⟩,⟨⟨(R Z517 u43 43),(R (R Z5046 u63 63) u127 127),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R u61 Z6143 61),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z7443,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,Z3696⟩,⟨⟨Z689,Z5353,Z689,Z689⟩,⟨Z1553,Z6795,Z1553,Z1553⟩,⟨(R u121 Z2548 121),(R (R Z7750 u28 28) u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4114⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4702,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z917,(R (R Z5662 u63 63) u127 127),Z917,Z917⟩,⟨Z1825,(R Z6994 u28 28),Z1825,Z1825⟩,(R (R Z2927 u116 116) u118 118)⟩,⟨⟨(R u7 Z343 7),(R Z4894 u53 53),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1137 7),(R (R Z5842 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2019 71),(R Z7244 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3469⟩,⟨⟨Z551,Z5216,Z551,Z551⟩,⟨Z1374,(R (R u61 Z6683 61) u116 116),Z1374,Z1374⟩,⟨(R u107 Z2241 107),(R Z7488 u116 116),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3783⟩,⟨⟨(R u71 Z739 71),(R Z5394 u45 45),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6821,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2613,(R Z7819 u108 108),Z2613,Z2613⟩,(R Z4259 u29 29)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4749,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1001 84),(R (R Z5701 u63 63) u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1866 u108 108),Z7083,(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z3071⟩,⟨⟨(R u1 Z398 1),Z4935,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1175 71),(R (R Z5861 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2067,Z7296,Z2067,Z2067⟩,Z3531⟩,⟨⟨(R Z596 u108 108),(R (R Z5267 u63 63) u127 127),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1426,(R Z6738 u28 28),Z1426,Z1426⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z7562 u108 108) u116 116),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3864⟩,⟨⟨Z783,(R (R Z5417 u63 63) u127 127),Z783,Z783⟩,⟨(R u65 Z1689 65),(R (R Z6844 u28 28) u108 108),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2663 u116 116),(R Z4379 u29 29)⟩⟩,⟨⟨⟨Z267,Z4797,Z267,Z267⟩,⟨Z1053,Z5750,Z1053,Z1053⟩,⟨(R Z1921 u69 69),(R Z7141 u108 108),(R Z1921 u69 69),(R Z1921 u69 69)⟩,Z3333⟩,⟨⟨Z467,(R (R Z4990 u63 63) u127 127),Z467,Z467⟩,⟨(R u84 Z1226 84),(R u61 Z6039 61),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u121 Z2115 121),(R Z7401 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3616⟩,⟨⟨(R Z649 u69 69),Z5310,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1484,(R Z6775 u108 108),Z1484,Z1484⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z7650 u28 28) u116 116),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z4026⟩,⟨⟨Z807,(R Z5539 u29 29),Z807,Z807⟩,⟨Z1739,(R Z6872 u116 116),Z1739,Z1739⟩,Z2764,Z4494⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4639 u45 45),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z873,(R Z5604 u53 53),Z873,Z873⟩,⟨(R u107 Z1796 107),Z6954,(R u107 Z1796 107),(R u107 Z1796 107)⟩,Z2878⟩,⟨⟨(R u71 Z331 71),Z4866,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5786,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),Z7206,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3427⟩,⟨⟨(R u107 Z523 107),(R (R Z5050 u63 63) u127 127),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u94 Z1320 94),(R (R u61 Z6335 61) u108 108),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),(R Z7450 u28 28),(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,Z3732⟩,⟨⟨Z705,Z5366,Z705,Z705⟩,⟨Z1584,Z6800,Z1584,Z1584⟩,⟨Z2560,(R (R Z7761 u28 28) u116 116),Z2560,Z2560⟩,Z4191⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4726 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z940 u20 20),(R (R Z5671 u63 63) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1832,Z7002,Z1832,Z1832⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4900 u53 53) u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1146 7),(R Z5848 u53 53),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2030,(R (R Z7253 u28 28) u108 108),Z2030,Z2030⟩,Z3489⟩,⟨⟨Z561,(R (R (R Z5234 u29 29) u63 63) u127 127),Z561,Z561⟩,⟨Z1384,Z6716,Z1384,Z1384⟩,⟨Z2256,(R Z7508 u108 108),Z2256,Z2256⟩,Z3820⟩,⟨⟨(R u71 Z746 71),Z5401,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u94 Z1633 94),(R Z6827 u116 116),(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨Z2632,(R Z7827 u108 108),Z2632,Z2632⟩,Z4275⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4772,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1008 84),(R (R Z5707 u63 63) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z7093 u116 116),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨(R u65 Z422 65),Z4946,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1197,Z5866,Z1197,Z1197⟩,⟨Z2072,Z7308,Z2072,Z2072⟩,Z3547⟩,⟨⟨(R Z620 u29 29),(R (R Z5276 u63 63) u127 127),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u84 Z1431 84),Z6750,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2427 u43 43) u45 45) u63 63),(R Z7596 u28 28),(R (R (R Z2427 u43 43) u45 45) u63 63),(R (R (R Z2427 u43 43) u45 45) u63 63)⟩,Z3881⟩,⟨⟨Z791,Z5458,Z791,Z791⟩,⟨(R u65 Z1698 65),(R Z6852 u108 108),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2669,(R Z4399 u29 29)⟩⟩,⟨⟨⟨Z272,(R Z4816 u29 29),Z272,Z272⟩,⟨Z1062,Z5768,Z1062,Z1062⟩,⟨Z1937,(R (R Z7168 u108 108) u116 116),Z1937,Z1937⟩,Z3352⟩,⟨⟨Z476,Z5016,Z476,Z476⟩,⟨(R u121 Z1265 121),(R u61 Z6055 61),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7409 u116 116),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3641⟩,⟨⟨Z653,(R Z5319 u45 45),Z653,Z653⟩,⟨(R Z1499 u125 125),Z6781,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2489,Z7672,Z2489,Z2489⟩,Z4042⟩,⟨⟨Z811,(R (R (R Z5550 u29 29) u63 63) u127 127),Z811,Z811⟩,⟨Z1744,(R Z6880 u108 108),Z1744,Z1744⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4509 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4671 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z891 84),Z5636,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u107 Z1808 107),Z6964,(R u107 Z1808 107),(R u107 Z1808 107)⟩,Z2897⟩,⟨⟨(R u7 Z335 7),Z4884,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1108,(R (R Z5824 u45 45) u53 53),Z1108,Z1108⟩,⟨(R u7 Z1996 7),Z7220,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3443⟩,⟨⟨Z531,(R (R Z5055 u63 63) u127 127),Z531,Z531⟩,⟨(R u94 Z1331 94),(R u61 (R Z6411 u28 28) 61),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u107 Z2233 107),Z7462,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3760⟩,⟨⟨(R u7 Z716 7),Z5375,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1600,Z6807,Z1600,Z1600⟩,⟨(R (R Z2584 u49 49) u58 58),(R Z7778 u108 108),(R (R Z2584 u49 49) u58 58),(R (R Z2584 u49 49) u58 58)⟩,Z4214⟩⟩,⟨⟨⟨Z88,Z4734,Z88,Z88⟩,⟨(R u84 Z950 84),Z5691,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1836,Z7038,Z1836,Z1836⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z367 71),Z4921,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1161 71),(R (R Z5852 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2047,Z7262,Z2047,Z2047⟩,Z3505⟩,⟨⟨Z574,Z5241,Z574,Z574⟩,⟨Z1390,(R Z6721 u28 28),Z1390,Z1390⟩,⟨Z2260,(R Z7518 u108 108),Z2260,Z2260⟩,Z3830⟩,⟨⟨Z754,Z5406,Z754,Z754⟩,⟨(R u94 Z1643 94),Z6833,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2655,(R Z7832 u116 116),Z2655,Z2655⟩,Z4294⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4781,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5738,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1900,(R Z7114 u108 108),Z1900,Z1900⟩,(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128)⟩,⟨⟨(R u65 Z431 65),(R (R Z4951 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1209 84),(R (R (R Z5870 u53 53) u63 63) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2076,(R (R Z7358 u28 28) u108 108),Z2076,Z2076⟩,Z3564⟩,⟨⟨Z629,Z5296,Z629,Z629⟩,⟨(R u84 Z1437 84),Z6755,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u107 Z2432 107),Z7617,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3982⟩,⟨⟨Z797,Z5496,Z797,Z797⟩,⟨Z1712,(R Z6859 u108 108),Z1712,Z1712⟩,Z2677,Z4430⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4836,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R Z1072 u69 69),Z5772,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1951,Z7188,Z1951,Z1951⟩,Z3359⟩,⟨⟨Z485,(R (R (R Z5035 u45 45) u63 63) u127 127),Z485,Z485⟩,⟨(R u121 Z1274 121),(R u61 Z6071 61),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2136,Z7428,Z2136,Z2136⟩,Z3647⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5330 u29 29),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z6785,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R (R Z2505 u108 108) u128 128),Z7698,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,(R Z4067 u29 29)⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5571 u29 29) u63 63) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1752,Z6890,Z1752,Z1752⟩,Z2852,Z4534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4689 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z899,(R (R Z5646 u63 63) u127 127),Z899,Z899⟩,⟨Z1821,(R Z6980 u116 116),Z1821,Z1821⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R u7 Z339 7),Z4889,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u94 Z1119 94),(R (R (R Z5836 u45 45) u63 63) u127 127),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u71 Z2012 71),Z7230,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3452⟩,⟨⟨Z546,(R Z5200 u45 45),Z546,Z546⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R u61 (R Z6563 u28 28) 61) u116 116),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨(R (R u107 Z2237 107) u108 108),(R Z7481 u116 116),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,Z3776⟩,⟨⟨(R u7 Z723 7),Z5380,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1604 u127 127),(R Z6816 u116 116),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z7799 u108 108),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,(R Z4237 u53 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4744,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z969,Z5696,Z969,Z969⟩,⟨Z1848,(R Z7058 u28 28),Z1848,Z1848⟩,(R u121 Z3048 121)⟩,⟨⟨Z386,(R Z4929 u45 45),Z386,Z386⟩,⟨(R u71 Z1169 71),(R (R Z5856 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2059,(R Z7274 u108 108),Z2059,Z2059⟩,Z3522⟩,⟨⟨Z584,Z5251,Z584,Z584⟩,⟨Z1421,(R Z6729 u116 116),Z1421,Z1421⟩,⟨Z2332,Z7540,Z2332,Z2332⟩,Z3860⟩,⟨⟨Z774,(R (R Z5411 u63 63) u127 127),Z774,Z774⟩,⟨(R Z1657 u128 128),(R Z6840 u28 28),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2659,(R (R Z7851 u108 108) u116 116),Z2659,Z2659⟩,(R (R Z4310 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4789,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5744,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1911,(R Z7132 u28 28),Z1911,Z1911⟩,Z3322⟩,⟨⟨Z452,(R (R Z4971 u29 29) u45 45),Z452,Z452⟩,⟨(R u84 Z1219 84),(R u61 Z5959 61),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2080,(R Z7381 u116 116),Z2080,Z2080⟩,Z3570⟩,⟨⟨Z641,Z5304,Z641,Z641⟩,⟨(R u94 Z1475 94),Z6764,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R Z2451 u127 127),(R Z7641 u116 116),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z4002⟩,⟨⟨Z803,(R (R (R Z5520 u29 29) u63 63) u127 127),Z803,Z803⟩,⟨Z1726,(R Z6865 u108 108),Z1726,Z1726⟩,(R Z2688 u20 20),(R (R Z4467 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4843,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1076,Z5777,Z1076,Z1076⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z7192 u28 28),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z3382⟩,⟨⟨(R Z491 u66 66),Z5042,(R Z491 u66 66),(R Z491 u66 66)⟩,⟨(R u121 Z1280 121),(R (R u61 Z6095 61) u116 116),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2160 u41 41) u58 58),Z7438,(R (R Z2160 u41 41) u58 58),(R (R Z2160 u41 41) u58 58)⟩,Z3675⟩,⟨⟨Z679,Z5342,Z679,Z679⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z6789 u108 108),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R u121 Z2541 121),(R (R Z7737 u28 28) u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4083⟩,⟨⟨(R u65 Z849 65),(R Z5578 u29 29),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1762 u66 66),Z6910,(R Z1762 u66 66),(R Z1762 u66 66)⟩,Z2858,Z4566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4586 u63 63) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z859,(R (R (R Z5585 u29 29) u63 63) u127 127),Z859,Z859⟩,⟨(R Z1791 u43 43),(R Z6942 u108 108),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R Z2875 u127 127)⟩,⟨⟨(R u71 Z328 71),Z4862,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5782 u63 63) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1984 7),Z7203,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3422⟩,⟨⟨(R Z518 u43 43),(R Z5047 u53 53),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R u61 Z6155 61) u108 108),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R Z7446 u28 28),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,Z3708⟩,⟨⟨(R u94 Z690 94),Z5360,(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z1558,(R Z6796 u28 28),Z1558,Z1558⟩,⟨(R u121 Z2550 121),(R (R Z7752 u28 28) u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,(R (R Z4118 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4706 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z928,Z5665,Z928,Z928⟩,⟨Z1826,(R (R Z6997 u28 28) u108 108),Z1826,Z1826⟩,(R (R Z2928 u118 118) u128 128)⟩,⟨⟨(R u7 Z344 7),Z4895,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1141 7),Z5844,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2021 71),(R Z7246 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3470⟩,⟨⟨Z553,(R (R Z5227 u29 29) u45 45),Z553,Z553⟩,⟨Z1375,(R (R (R u61 Z6695 61) u108 108) u116 116),Z1375,Z1375⟩,⟨Z2253,Z7494,Z2253,Z2253⟩,Z3789⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5396 u45 45) u63 63) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6822,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2619,(R Z7821 u116 116),Z2619,Z2619⟩,Z4266⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4750 u63 63) u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1002 84),(R (R (R Z5704 u53 53) u63 63) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1867 u116 116),Z7084,(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R (R (R Z3092 u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z415 65),(R (R Z4936 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1182,(R (R Z5862 u63 63) u127 127),Z1182,Z1182⟩,⟨Z2068,(R Z7297 u28 28),Z2068,Z2068⟩,Z3534⟩,⟨⟨(R Z597 u108 108),(R Z5269 u45 45),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u84 Z1428 84),Z6741,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7569,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3866⟩,⟨⟨Z785,(R Z5425 u29 29),Z785,Z785⟩,⟨(R u65 Z1692 65),(R Z6845 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2664 u116 116),(R Z4382 u29 29)⟩⟩,⟨⟨⟨Z268,(R (R Z4798 u63 63) u127 127),Z268,Z268⟩,⟨Z1056,(R (R Z5751 u63 63) u127 127),Z1056,Z1056⟩,⟨(R Z1922 u69 69),(R Z7150 u116 116),(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z3335⟩,⟨⟨Z469,(R (R Z5001 u63 63) u127 127),Z469,Z469⟩,⟨(R u84 Z1227 84),(R u61 Z6043 61),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u121 Z2117 121),Z7403,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3618⟩,⟨⟨(R Z650 u69 69),(R (R Z5311 u63 63) u127 127),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1485,(R Z6777 u116 116),Z1485,Z1485⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7663 u108 108),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z4030⟩,⟨⟨Z808,(R (R (R Z5541 u29 29) u63 63) u127 127),Z808,Z808⟩,⟨Z1740,(R Z6874 u108 108),Z1740,Z1740⟩,(R (R Z2766 u118 118) u125 125),(R Z4498 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4642 u45 45),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z882,(R (R Z5607 u63 63) u127 127),Z882,Z882⟩,⟨Z1797,(R Z6955 u108 108),Z1797,Z1797⟩,Z2884⟩,⟨⟨(R u71 Z332 71),(R (R Z4867 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1103,(R (R Z5787 u63 63) u127 127),Z1103,Z1103⟩,⟨(R u7 Z1992 7),Z7207,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3428⟩,⟨⟨Z525,(R Z5051 u53 53),Z525,Z525⟩,⟨Z1322,(R (R u61 Z6343 61) u116 116),Z1322,Z1322⟩,⟨(R u107 Z2226 107),(R (R Z7451 u28 28) u116 116),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3754⟩,⟨⟨(R u7 Z707 7),Z5370,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1585,(R Z6802 u108 108),Z1585,Z1585⟩,⟨Z2576,(R (R Z7763 u28 28) u108 108),Z2576,Z2576⟩,Z4194⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4727 u63 63) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z945 84),(R (R (R Z5686 u45 45) u63 63) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1833,(R Z7018 u108 108),Z1833,Z1833⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z364 71),Z4901,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5849 u53 53) u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2041,(R (R Z7255 u28 28) u116 116),Z2041,Z2041⟩,Z3498⟩,⟨⟨Z564,Z5237,Z564,Z564⟩,⟨Z1385,Z6717,Z1385,Z1385⟩,⟨Z2257,(R Z7510 u116 116),Z2257,Z2257⟩,Z3823⟩,⟨⟨(R u71 Z748 71),(R (R Z5402 u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u94 Z1634 94),Z6830,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R (R Z2635 u49 49) u59 59),(R (R Z7828 u108 108) u116 116),(R (R Z2635 u49 49) u59 59),(R (R Z2635 u49 49) u59 59)⟩,(R Z4282 u45 45)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4774,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1010 84),(R (R Z5716 u63 63) u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1871,(R Z7103 u108 108),Z1871,Z1871⟩,(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128)⟩,⟨⟨(R u65 Z424 65),Z4947,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1203 u20 20),(R (R Z5867 u63 63) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2073,Z7312,Z2073,Z2073⟩,Z3548⟩,⟨⟨(R Z621 u45 45),(R Z5285 u45 45),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1432,Z6752,Z1432,Z1432⟩,⟨(R u107 Z2428 107),Z7612,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3895⟩,⟨⟨Z794,(R (R Z5472 u63 63) u127 127),Z794,Z794⟩,⟨(R u65 Z1701 65),(R Z6854 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2671,(R (R (R Z4417 u29 29) u63 63) u127 127)⟩⟩,⟨⟨⟨Z288,(R Z4820 u29 29),Z288,Z288⟩,⟨Z1064,Z5769,Z1064,Z1064⟩,⟨(R (R Z1945 u46 46) u54 54),Z7179,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3353⟩,⟨⟨Z478,Z5018,Z478,Z478⟩,⟨(R u121 Z1268 121),(R u61 Z6059 61),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7413 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3642⟩,⟨⟨Z654,Z5321,Z654,Z654⟩,⟨(R u126 (R u94 Z1530 94) 126),Z6782,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R Z7693 u28 28) u108 108),(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,(R (R Z4046 u63 63) u127 127)⟩,⟨⟨(R u1 Z814 1),(R (R Z5559 u29 29) u45 45),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1746,(R Z6883 u116 116),Z1746,Z1746⟩,(R Z2771 u125 125),(R (R Z4510 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4674,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z892 84),(R (R Z5637 u63 63) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1814,(R Z6972 u28 28),Z1814,Z1814⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨(R u7 Z336 7),Z4886,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u94 Z1110 94),(R (R (R Z5827 u45 45) u63 63) u127 127),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u7 Z1997 7),(R Z7223 u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3445⟩,⟨⟨(R u107 Z535 107),(R (R Z5056 u63 63) u127 127),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1338 u122 122),(R (R u61 Z6443 61) u116 116),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u107 Z2234 107),(R Z7470 u108 108),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3761⟩,⟨⟨(R u7 Z719 7),Z5376,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1601 u127 127),(R Z6808 u28 28),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),(R Z7780 u116 116),(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩,Z4215⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4737 u29 29),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z952 84),(R (R Z5692 u63 63) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1837,Z7042,Z1837,Z1837⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z368 71),Z4924,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1163 71),(R Z5853 u53 53),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2052,(R Z7263 u116 116),Z2052,Z2052⟩,Z3517⟩,⟨⟨Z575,(R Z5243 u53 53),Z575,Z575⟩,⟨Z1391,Z6724,Z1391,Z1391⟩,⟨Z2261,(R Z7520 u116 116),Z2261,Z2261⟩,Z3854⟩,⟨⟨Z758,(R (R Z5407 u63 63) u127 127),Z758,Z758⟩,⟨(R u94 Z1644 94),(R Z6835 u108 108),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2656,(R (R Z7838 u108 108) u116 116),Z2656,Z2656⟩,Z4302⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4782,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5740,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1902,(R Z7118 u28 28),Z1902,Z1902⟩,Z3318⟩,⟨⟨Z436,Z4960,Z436,Z436⟩,⟨(R u84 Z1213 84),(R (R (R Z5871 u53 53) u63 63) u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2077,Z7367,Z2077,Z2077⟩,Z3566⟩,⟨⟨Z631,(R (R Z5297 u63 63) u127 127),Z631,Z631⟩,⟨(R u84 Z1438 84),Z6757,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u107 Z2434 107),(R (R Z7628 u108 108) u116 116),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3986⟩,⟨⟨Z799,(R (R Z5498 u63 63) u127 127),Z799,Z799⟩,⟨Z1718,(R Z6861 u116 116),Z1718,Z1718⟩,Z2678,Z4450⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z4837 u63 63) u127 127),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1073 u69 69),(R (R Z5773 u63 63) u127 127),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1954,Z7189,Z1954,Z1954⟩,Z3372⟩,⟨⟨(R Z487 u66 66),Z5036,(R Z487 u66 66),(R Z487 u66 66)⟩,⟨(R u121 Z1276 121),(R u61 Z6075 61),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2151,(R Z7430 u108 108),Z2151,Z2151⟩,Z3649⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5332 u29 29) u45 45),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u126 (R u94 Z1539 94) 126),Z6786,(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),(R Z7714 u108 108),(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,Z4074⟩,⟨⟨(R u65 Z843 65),(R Z5572 u29 29),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1755,(R Z6891 u28 28),Z1755,Z1755⟩,Z2854,Z4546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4690 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z903 84),(R (R (R Z5649 u53 53) u63 63) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1822,Z6983,Z1822,Z1822⟩,Z2914⟩,⟨⟨(R u7 Z340 7),Z4891,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1125 u118 118),(R (R (R Z5837 u45 45) u63 63) u127 127),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2013 71),Z7232,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3454⟩,⟨⟨Z547,Z5201,Z547,Z547⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R u61 Z6595 61) u116 116),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨(R (R u107 Z2238 107) u108 108),Z7482,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,Z3778⟩,⟨⟨(R u7 Z725 7),(R (R Z5381 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1605 u127 127),Z6818,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z7801 u116 116),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z4246⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4745,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z997 84),(R (R Z5697 u63 63) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1851,Z7071,Z1851,Z1851⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨Z387,Z4930,Z387,Z387⟩,⟨(R u71 Z1171 71),(R Z5857 u53 53),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2061,(R Z7276 u116 116),Z2061,Z2061⟩,Z3524⟩,⟨⟨Z593,Z5256,Z593,Z593⟩,⟨(R u84 Z1422 84),Z6731,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2334,(R Z7548 u108 108),Z2334,Z2334⟩,Z3861⟩,⟨⟨Z777,(R (R (R Z5414 u53 53) u63 63) u127 127),Z777,Z777⟩,⟨(R u1 Z1663 1),(R Z6841 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2660 u116 116),(R (R Z4311 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4793,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1023,Z5745,Z1023,Z1023⟩,⟨Z1914,(R (R Z7133 u28 28) u108 108),Z1914,Z1914⟩,Z3323⟩,⟨⟨Z453,(R (R (R Z4978 u29 29) u63 63) u127 127),Z453,Z453⟩,⟨(R u84 Z1220 84),(R u61 Z6003 61),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2081,(R (R Z7393 u108 108) u116 116),Z2081,Z2081⟩,Z3572⟩,⟨⟨Z644,Z5305,Z644,Z644⟩,⟨(R u94 Z1476 94),Z6768,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2454,(R Z7647 u28 28),Z2454,Z2454⟩,Z4006⟩,⟨⟨Z804,(R Z5521 u29 29),Z804,Z804⟩,⟨Z1729,(R Z6867 u116 116),Z1729,Z1729⟩,(R Z2689 u20 20),Z4474⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4847,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1077,(R (R Z5778 u63 63) u127 127),Z1077,Z1077⟩,⟨(R (R Z1974 u110 110) u118 118),Z7193,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z3384⟩,⟨⟨(R Z492 u66 66),(R Z5043 u53 53),(R Z492 u66 66),(R Z492 u66 66)⟩,⟨Z1282,(R u61 Z6099 61),Z1282,Z1282⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),Z7439,(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,Z3677⟩,⟨⟨(R u94 Z681 94),(R Z5344 u45 45),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u126 (R u94 Z1545 94) 126),(R Z6791 u116 116),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R u121 Z2542 121),(R (R Z7739 u28 28) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4091 u45 45)⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5580 u29 29) u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1763 u66 66),(R Z6922 u28 28),(R Z1763 u66 66),(R Z1763 u66 66)⟩,Z2863,Z4570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4587 u63 63) u127 127),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z864,(R (R (R Z5586 u29 29) u63 63) u127 127),Z864,Z864⟩,⟨(R u107 Z1793 107),Z6950,(R u107 Z1793 107),(R u107 Z1793 107)⟩,(R Z2876 u127 127)⟩,⟨⟨(R u71 Z329 71),Z4863,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5783 u53 53),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),Z7204,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3424⟩,⟨⟨(R Z519 u43 43),Z5048,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R u61 (R Z6311 u28 28) 61),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z7448 u28 28),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3713⟩,⟨⟨(R u94 Z692 94),Z5361,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1559,Z6797,Z1559,Z1559⟩,⟨(R u121 Z2551 121),(R Z7753 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4707 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z932,(R Z5668 u53 53),Z932,Z932⟩,⟨Z1827,(R (R Z6999 u28 28) u116 116),Z1827,Z1827⟩,(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,⟨⟨(R u71 Z361 71),(R (R Z4897 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1143 7),Z5845,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2022 71),(R Z7250 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3471⟩,⟨⟨Z555,(R Z5230 u29 29),Z555,Z555⟩,⟨Z1378,Z6714,Z1378,Z1378⟩,⟨Z2254,Z7501,Z2254,Z2254⟩,Z3793⟩,⟨⟨(R u71 Z742 71),Z5397,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1631 u28 28) u64 64),Z6823,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2620,(R Z7823 u108 108),Z2620,Z2620⟩,Z4271⟩⟩,⟨⟨⟨Z163,Z4768,Z163,Z163⟩,⟨(R u84 Z1004 84),Z5705,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z7085 u28 28),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z418 65),Z4942,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1184,(R Z5863 u53 53),Z1184,Z1184⟩,⟨Z2070,Z7300,Z2070,Z2070⟩,Z3545⟩,⟨⟨(R Z598 u108 108),Z5270,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u84 Z1429 84),(R Z6744 u108 108),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7571,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3868⟩,⟨⟨Z788,(R (R (R Z5430 u29 29) u63 63) u127 127),Z788,Z788⟩,⟨(R u65 Z1694 65),(R (R Z6846 u28 28) u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2667,(R Z4383 u29 29)⟩⟩,⟨⟨⟨Z269,Z4807,Z269,Z269⟩,⟨Z1058,(R (R Z5752 u63 63) u127 127),Z1058,Z1058⟩,⟨(R Z1923 u69 69),(R Z7154 u108 108),(R Z1923 u69 69),(R Z1923 u69 69)⟩,Z3337⟩,⟨⟨Z470,(R (R Z5011 u63 63) u127 127),Z470,Z470⟩,⟨Z1228,(R u61 Z6047 61),Z1228,Z1228⟩,⟨(R u121 Z2119 121),Z7405,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3619⟩,⟨⟨(R Z651 u69 69),(R (R Z5312 u63 63) u127 127),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1487,Z6779,Z1487,Z1487⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7669 u108 108),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,(R Z4034 u53 53)⟩,⟨⟨Z809,(R Z5544 u29 29),Z809,Z809⟩,⟨Z1741,(R Z6876 u116 116),Z1741,Z1741⟩,(R (R Z2767 u118 118) u125 125),Z4502⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4666,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z884,(R (R Z5616 u63 63) u127 127),Z884,Z884⟩,⟨(R u107 Z1799 107),(R Z6957 u116 116),(R u107 Z1799 107),(R u107 Z1799 107)⟩,Z2885⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R (R Z4882 u45 45) u63 63) u127 127),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u94 Z1104 94),(R (R Z5788 u63 63) u127 127),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u7 Z1993 7),(R Z7211 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3430⟩,⟨⟨(R u107 Z526 107),(R (R (R Z5053 u53 53) u63 63) u127 127),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u94 Z1326 94),(R u61 (R Z6363 u28 28) 61),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R u107 Z2230 107),Z7455,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3756⟩,⟨⟨(R u7 Z710 7),(R (R Z5372 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1590,(R Z6804 u116 116),Z1590,Z1590⟩,⟨(R (R (R Z2581 u49 49) u54 54) u58 58),(R (R (R Z7764 u28 28) u108 108) u116 116),(R (R (R Z2581 u49 49) u54 54) u58 58),(R (R (R Z2581 u49 49) u54 54) u58 58)⟩,(R Z4199 u29 29)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4730 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z947 84),Z5687,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1834,(R Z7020 u116 116),Z1834,Z1834⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z365 71),(R (R Z4902 u63 63) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1149 7),Z5850,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2042,Z7258,Z2042,Z2042⟩,Z3500⟩,⟨⟨(R Z572 u28 28),(R Z5239 u45 45),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1388,Z6719,Z1388,Z1388⟩,⟨Z2258,Z7513,Z2258,Z2258⟩,Z3828⟩,⟨⟨(R u71 Z749 71),Z5403,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1638,Z6831,Z1638,Z1638⟩,⟨Z2651,(R Z7829 u108 108),Z2651,Z2651⟩,(R Z4283 u45 45)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4777,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1013 84),Z5736,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1893 u45 45),Z7107,(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R (R (R Z3120 u108 108) u122 122) u128 128)⟩,⟨⟨(R u65 Z427 65),Z4949,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1205 u20 20),(R (R Z5868 u63 63) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2074,(R Z7339 u108 108),Z2074,Z2074⟩,Z3550⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R (R (R Z5291 u45 45) u63 63) u127 127),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨(R u84 Z1434 84),Z6753,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2429,(R Z7614 u108 108),Z2429,Z2429⟩,Z3907⟩,⟨⟨Z795,Z5488,Z795,Z795⟩,⟨(R u65 Z1703 65),Z6856,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2672,(R (R (R Z4418 u29 29) u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R (R Z4825 u29 29) u63 63) u127 127),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1067,(R Z5770 u53 53),Z1067,Z1067⟩,⟨(R (R Z1949 u46 46) u54 54),Z7181,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3355⟩,⟨⟨Z479,Z5019,Z479,Z479⟩,⟨(R u121 Z1270 121),(R u61 (R Z6063 u28 28) 61),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2126 121),(R Z7419 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3644⟩,⟨⟨Z657,(R Z5327 u29 29),Z657,Z657⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z6783 u28 28),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R Z7695 u28 28) u116 116),(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,Z4055⟩,⟨⟨(R u1 Z817 1),(R (R (R (R Z5565 u29 29) u45 45) u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1749,Z6887,Z1749,Z1749⟩,Z2825,(R (R Z4511 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4682,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z894 84),(R Z5639 u53 53),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1818,Z6975,Z1818,Z1818⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨(R u7 Z337 7),Z4887,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1114,(R (R (R Z5831 u45 45) u63 63) u127 127),Z1114,Z1114⟩,⟨(R u71 Z2007 71),Z7227,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3446⟩,⟨⟨(R u107 Z538 107),Z5197,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1341,(R u61 (R Z6455 u28 28) 61),Z1341,Z1341⟩,⟨(R u107 Z2235 107),(R Z7472 u116 116),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3762⟩,⟨⟨(R u7 Z720 7),Z5377,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1602 u127 127),Z6811,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z7792 u108 108) u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z4230⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4741,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z958,Z5693,Z958,Z958⟩,⟨Z1838,(R Z7043 u28 28),Z1838,Z1838⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z369 71),Z4926,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1165 71),Z5854,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2053,Z7265,Z2053,Z2053⟩,Z3519⟩,⟨⟨Z577,(R (R Z5246 u63 63) u127 127),Z577,Z577⟩,⟨Z1392,Z6725,Z1392,Z1392⟩,⟨Z2262,(R Z7530 u28 28),Z2262,Z2262⟩,Z3858⟩,⟨⟨Z770,Z5409,Z770,Z770⟩,⟨(R u94 Z1646 94),(R Z6837 u116 116),(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2657,(R (R Z7844 u108 108) u116 116),Z2657,Z2657⟩,Z4303⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4783 u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5741,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1903,(R Z7124 u108 108),Z1903,Z1903⟩,Z3319⟩,⟨⟨Z440,(R Z4962 u53 53),Z440,Z440⟩,⟨(R u84 Z1215 84),(R (R Z5872 u63 63) u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2078,Z7370,Z2078,Z2078⟩,Z3568⟩,⟨⟨Z632,(R Z5299 u53 53),Z632,Z632⟩,⟨(R u84 Z1440 84),(R Z6760 u108 108),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u107 Z2438 107),Z7635,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3990⟩,⟨⟨Z801,(R Z5511 u29 29),Z801,Z801⟩,⟨Z1723,Z6863,Z1723,Z1723⟩,Z2680,Z4462⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4839,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R Z1074 u69 69),Z5774,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1957,Z7190,Z1957,Z1957⟩,Z3373⟩,⟨⟨(R Z488 u66 66),Z5040,(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R u121 Z1277 121),(R u61 Z6083 61),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2157 u41 41) u46 46) u58 58),(R Z7432 u116 116),(R (R (R Z2157 u41 41) u46 46) u58 58),(R (R (R Z2157 u41 41) u46 46) u58 58)⟩,Z3663⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5336 u29 29) u53 53),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 (R u94 Z1541 94) 126),Z6787,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨(R u121 Z2535 121),(R Z7716 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4079⟩,⟨⟨(R u65 Z845 65),(R Z5574 u29 29),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1760 u66 66),(R Z6897 u108 108),(R Z1760 u66 66),(R Z1760 u66 66)⟩,Z2855,(R Z4558 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R (R Z4691 u63 63) u127 127),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u84 Z905 84),(R (R Z5652 u63 63) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1823,(R Z6988 u108 108),Z1823,Z1823⟩,(R (R (R Z2925 u116 116) u118 118) u128 128)⟩,⟨⟨(R u7 Z341 7),Z4892,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1132 7),Z5840,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2016 71),Z7240,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3455⟩,⟨⟨Z548,Z5206,Z548,Z548⟩,⟨Z1370,(R u61 Z6611 61),Z1370,Z1370⟩,⟨(R (R u107 Z2239 107) u108 108),(R (R Z7484 u108 108) u116 116),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,Z3780⟩,⟨⟨(R u71 Z733 71),(R Z5390 u45 45),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1606,(R Z6819 u28 28),Z1606,Z1606⟩,⟨(R (R Z2611 u118 118) u122 122),Z7802,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,(R (R Z4250 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4746,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z998 84),Z5699,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1857,(R Z7072 u28 28),Z1857,Z1857⟩,(R u121 Z3059 121)⟩,⟨⟨(R u1 Z389 1),Z4931,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1172 71),(R (R (R Z5859 u53 53) u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2062,(R (R Z7288 u108 108) u116 116),Z2062,Z2062⟩,Z3528⟩,⟨⟨(R Z594 u108 108),(R (R Z5257 u63 63) u127 127),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1423,Z6733,Z1423,Z1423⟩,⟨Z2336,(R Z7557 u108 108),Z2336,Z2336⟩,Z3862⟩,⟨⟨Z779,Z5415,Z779,Z779⟩,⟨(R u1 Z1666 1),(R Z6842 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2661 u116 116),Z4322⟩⟩,⟨⟨⟨Z247,Z4794,Z247,Z247⟩,⟨(R Z1044 u29 29),(R (R Z5746 u63 63) u127 127),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z1919 u69 69),(R (R Z7135 u28 28) u116 116),(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z3325⟩,⟨⟨Z456,Z4985,Z456,Z456⟩,⟨(R u84 Z1221 84),(R (R u61 Z6023 61) u116 116),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2082,Z7399,Z2082,Z2082⟩,Z3611⟩,⟨⟨(R Z646 u69 69),(R (R Z5306 u63 63) u127 127),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u94 Z1479 94),(R Z6769 u28 28),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2459,(R (R Z7648 u28 28) u108 108),Z2459,Z2459⟩,Z4010⟩,⟨⟨Z805,(R Z5529 u29 29),Z805,Z805⟩,⟨Z1731,Z6868,Z1731,Z1731⟩,Z2757,(R Z4482 u45 45)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z4848 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1079,(R Z5779 u53 53),Z1079,Z1079⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z7198 u108 108),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z3385⟩,⟨⟨Z514,Z5044,Z514,Z514⟩,⟨Z1288,(R u61 Z6111 61),Z1288,Z1288⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7440 u108 108),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3689⟩,⟨⟨Z683,(R (R Z5351 u63 63) u127 127),Z683,Z683⟩,⟨(R u126 (R u94 Z1546 94) 126),Z6792,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R u121 Z2544 121),(R (R Z7744 u28 28) u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z4102⟩,⟨⟨(R u65 Z853 65),(R (R Z5581 u29 29) u53 53),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1764 u66 66),Z6925,(R Z1764 u66 66),(R Z1764 u66 66)⟩,Z2864,Z4578⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24270 ok24270)
