import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s29051 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490139) (lf 57349) (lf 57349)) (node (lf 106113677893777) (lf 109963645616186) (lf 106113677893777) (lf 106113677893777)) (node (lf 9445602264933595480224) (lf 936849888703545382) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 1108016365720846502)) (node (node (lf 79791760605869319544422404) (lf 900805692213133336) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 32438747488291) (lf 792710508485935116) (lf 32438747488291) (lf 32438747488291)) (lf 48933166964745) (lf 16040943791)) (node (node (lf 5435957257) (lf 1035922479140667432) (lf 5435957257) (lf 5435957257)) (node (lf 1450033) (lf 891813890416492552) (lf 1450033) (lf 1450033)) (lf 130306155323589) (lf 2105593)) (node (node (lf 48930482233365) (lf 112161729380396) (lf 48930482233365) (lf 48930482233365)) (node (lf 11585104751532957909018) (lf 828747003898052630) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1549287205854838808) (lf 3260711))) (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (node (lf 12013854883) (lf 112163608428616) (lf 12013854883) (lf 12013854883)) (node (lf 15235375299) (lf 972888582535184458) (lf 15235375299) (lf 15235375299)) (lf 6778593321)) (node (node (lf 42334217805837) (lf 1035930175722176536) (lf 42334217805837) (lf 42334217805837)) (node (lf 8633913991695749628042) (lf 936838890701586468) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 114912455614601) (lf 2023603)) (node (node (lf 1543675923) (lf 1026922976333217832) (lf 1543675923) (lf 1543675923)) (node (lf 3959857203) (lf 6493920523659648335884) (lf 3959857203) (lf 3959857203)) (lf 14027448523) (lf 3383707)) (node (node (lf 102815008776339) (lf 900825483422728244) (lf 102815008776339) (lf 102815008776339)) (node (lf 12684992669) (lf 7305703369191469744150) (lf 12684992669) (lf 12684992669)) (lf 6241869901) (lf 3473717))) (node (node (node (lf 4630585349) (lf 85771235328007) (lf 4630585349) (lf 4630585349)) (node (lf 1026915284114751620) (lf 13690912844) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 112713432342661) (lf 129207851638955)) (node (node (lf 7527046286980976582794) (lf 1035953265466703896) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 130303739125901) (lf 7674512142180183867400) (lf 130303739125901) (lf 130303739125901)) (lf 99740291179273090748661770) (lf 16712130743)) (node (node (lf 1220629) (lf 704552) (lf 1220629) (lf 1220629)) (node (lf 65425170161703) (lf 7305631306099873546252) (lf 65425170161703) (lf 65425170161703)) (lf 941365585509941392) (lf 3293455)) (node (node (lf 86322065875085) (lf 15301640244) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953575607) (lf 7231862355198526914592) (lf 12953575607) (lf 12953575607)) (lf 15504007331) (lf 3375425))) (node (node (node (lf 13221798021) (lf 13422878792) (lf 13221798021) (lf 13221798021)) (node (lf 1035927981061849222) (lf 125358956118106) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 127007083520195) (lf 7315497005)) (node (node (lf 1433739) (lf 9150404801462079504412) (lf 1433739) (lf 1433739)) (node (lf 3154468903) (lf 6272631650169745866760) (lf 3154468903) (lf 3154468903)) (lf 44535388921925) (lf 893021)) (node (node (lf 84023517546404981246148614) (lf 11543150636) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 7010591510958326464662) (lf 6493974571253223391252) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14161584277) (lf 3195163)) (node (node (lf 10805829783) (lf 9150503894947532996662) (lf 10805829783) (lf 10805829783)) (node (lf 106115691421881) (lf 828753601907441700) (lf 106115691421881) (lf 106115691421881)) (lf 1892455) (lf 3162443)))) (node (node (node (node (lf 548869) (lf 3457381) (lf 548869) (lf 548869)) (node (lf 105563922088080) (lf 9150639005135377612858) (lf 105563922088080) (lf 105563922088080)) (node (lf 4765294659) (lf 7674737338654227218470) (lf 4765294659) (lf 4765294659)) (lf 9076870067985174806694)) (node (node (lf 900799099506311300) (lf 112155286634520) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90068884532267569981440010) (lf 738672810515529750) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 44535120437257) (lf 909393)) (node (node (lf 9731940489) (lf 426024) (lf 9731940489) (lf 9731940489)) (node (lf 4362477609) (lf 7674701293364533772296) (lf 4362477609) (lf 4362477609)) (lf 1062963875027697860) (lf 3187075)) (node (node (lf 10330573011789929414664) (lf 125355869110316) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105015911211163) (lf 7305631311597431685142) (lf 105015911211163) (lf 105015911211163)) (lf 1794139) (lf 3195179))) (node (node (node (lf 1597575) (lf 3449251) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 1117002666804428872) (lf 1351717) (lf 1351717)) (node (lf 11953832472922519257092) (lf 7969930297422576746566) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 1925227)) (node (node (lf 81000834017453136196747268) (lf 1026930672914726936) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 24741897609229) (lf 101166881873968) (lf 24741897609229) (lf 24741897609229)) (lf 119310502109321) (lf 135255098540210)) (node (node (lf 1812127763) (lf 1026926274868150312) (lf 1812127763) (lf 1812127763)) (node (lf 12282388627) (lf 7305577262904345001996) (lf 12282388627) (lf 12282388627)) (lf 13893198023) (lf 3260681)) (node (node (lf 8043618172539944263818) (lf 109956934729780) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738356244527) (lf 1071957876451164182) (lf 35738356244527) (lf 35738356244527)) (lf 1794207) (lf 3408183))) (node (node (node (lf 2483200005) (lf 1105944) (lf 2483200005) (lf 2483200005)) (node (lf 1368103) (lf 125358016593996) (lf 1368103) (lf 1368103)) (lf 15369609413) (lf 1062978719843958954)) (node (node (lf 647185) (lf 900805692213231644) (lf 647185) (lf 647185)) (node (lf 130303739076749) (lf 6493929528659879837704) (lf 130303739076749) (lf 130303739076749)) (lf 129206509478091) (lf 2039929)) (node (node (lf 83417800140907063963435012) (lf 15301640232) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105015777091763) (lf 828753600296828940) (lf 105015777091763) (lf 105015777091763)) (lf 114912656949392) (lf 3227925)) (node (node (lf 846764701413228692) (lf 1035953265466703924) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 105015911309471) (lf 7305658338692754096160) (lf 105015911309471) (lf 105015911309471)) (lf 1876069) (lf 3547567))) (node (node (node (lf 581639) (lf 15301640199) (lf 581639) (lf 581639)) (node (lf 22542605918217) (lf 126459138850916) (lf 22542605918217) (lf 22542605918217)) (lf 1035937878814244998) (lf 15906676941)) (node (node (lf 1695879) (lf 8486403079600620503068) (lf 1695879) (lf 1695879)) (node (lf 7449468967) (lf 7305649318299359805448) (lf 7449468967) (lf 7449468967)) (lf 42336231399437) (lf 1941693)) (node (node (lf 819742003734659206) (lf 8412535047308448284716) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653869361651826838) (lf 7969714097152671875092) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 118761350267028) (lf 3440925)) (node (node (lf 12819095707) (lf 1116992771199778870) (lf 12819095707) (lf 12819095707)) (node (lf 141300197744825) (lf 7674638258362913259556) (lf 141300197744825) (lf 141300197744825)) (lf 61029808365639) (lf 3457357)))) (node (node (node (node (lf 548875) (lf 3285391) (lf 548875) (lf 548875)) (node (lf 2885984291) (lf 112163071557696) (lf 2885984291) (lf 2885984291)) (node (lf 13356277955) (lf 891813893100847152) (lf 13356277955) (lf 13356277955)) (lf 843849)) (node (node (lf 221195) (lf 900814488306286616) (lf 221195) (lf 221195)) (node (lf 129204227498147) (lf 101165808132128) (lf 129204227498147) (lf 129204227498147)) (lf 5973352521) (lf 1007735)) (node (node (lf 10805715081) (lf 136347495333928) (lf 10805715081) (lf 10805715081)) (node (lf 864788446912544912) (lf 7969885227341442498568) (lf 864788446912544912) (lf 864788446912544912)) (lf 1062963875027648652) (lf 3260675)) (node (node (lf 85232590831888008332066826) (lf 9150611975841031946284) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 855787295844155546) (lf 828752501456273430) (lf 855787295844155546) (lf 855787295844155546)) (lf 12765696388745191374874) (lf 3440941))) (node (node (node (lf 1335443) (lf 3375485) (lf 1335443) (lf 1335443)) (node (lf 55528894308389) (lf 128656283091016) (lf 55528894308389) (lf 55528894308389)) (lf 112713432342723) (lf 109412288176133265261609002)) (node (node (lf 112711552868493) (lf 1026932871938015256) (lf 112711552868493) (lf 112711552868493)) (node (lf 11068532859376786292772) (lf 6124949611188743929864) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 936859236700815496) (lf 8121147495)) (node (node (lf 12013707411) (lf 13422362664) (lf 12013707411) (lf 12013707411)) (node (lf 1387137825643986964) (lf 8781316788803793485836) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 16040714439) (lf 3195149)) (node (node (lf 18143888236557) (lf 1053952271081603124) (lf 18143888236557) (lf 18143888236557)) (node (lf 11732417495893667069982) (lf 828750302701420570) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 7181492323) (lf 3391803))) (node (node (node (lf 10000343173) (lf 1105960) (lf 10000343173) (lf 10000343173)) (node (lf 88858040197222780681601030) (lf 9150639015030982262860) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 8412634141899923931268) (lf 7315742821)) (node (node (lf 647215) (lf 774704901304713244) (lf 647215) (lf 647215)) (node (lf 8707709976289488486540) (lf 6051252706886319079432) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 129207314800843) (lf 140754200477880)) (node (node (lf 85771907383428) (lf 1035953265466703912) (lf 85771907383428) (lf 85771907383428)) (node (lf 105015777091735) (lf 7674737324360576057356) (lf 105015777091735) (lf 105015777091735)) (lf 5839151123) (lf 3211543)) (node (node (lf 1302559) (lf 8412553067204515938358) (lf 1302559) (lf 1302559)) (node (lf 12819292335) (lf 882806692772347936) (lf 12819292335) (lf 12819292335)) (lf 130307497681061) (lf 3260741))) (node (node (node (lf 1630343) (lf 15436144742) (lf 1630343) (lf 1630343)) (node (lf 2751782921) (lf 136355146301546) (lf 2751782921) (lf 2751782921)) (lf 44535120453701) (lf 1957999)) (node (node (lf 7600842271574581133446) (lf 136349911810076) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819243183) (lf 6494001586253917896712) (lf 12819243183) (lf 12819243183)) (lf 100344827939109294114947140) (lf 2105583)) (node (node (lf 819742003734659206) (lf 105564659515436) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136352328261814) (lf 828753600833699860) (lf 136352328261814) (lf 136352328261814)) (lf 47834326425623) (lf 3211553)) (node (node (lf 1564831) (lf 136351656640566) (lf 1564831) (lf 1564831)) (node (lf 106115557171361) (lf 7674737337554715590692) (lf 106115557171361) (lf 106115557171361)) (lf 131407143526599) (lf 3244369)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391859) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 126456722931776) (lf 11476967587) (lf 11476967587)) (node (lf 13624729795) (lf 7674737344151785357360) (lf 13624729795) (lf 13624729795)) (lf 827465)) (node (node (lf 1269899) (lf 109955995041816) (lf 1269899) (lf 1269899)) (node (lf 6862972516324592599178) (lf 792723702222815268) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 114912455614661) (lf 811091)) (node (node (lf 14027071633) (lf 1035927976698888232) (lf 14027071633) (lf 14027071633)) (node (lf 105564995960976) (lf 5903624713299868942348) (lf 105564995960976) (lf 105564995960976)) (lf 7449747535) (lf 3350935)) (node (node (lf 120407194837147) (lf 1026920777309929524) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685107373) (lf 7305658333195195957270) (lf 12685107373) (lf 12685107373)) (lf 14698569883) (lf 3309873))) (node (node (node (lf 1089541) (lf 3473789) (lf 1089541) (lf 1089541)) (node (lf 125905692565667) (lf 9150611991234194735176) (lf 125905692565667) (lf 125905692565667)) (lf 125907840311491) (lf 130307900137643)) (node (node (lf 112711552966797) (lf 15301640216) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915728511147) (lf 6124985639985762959368) (lf 103915728511147) (lf 103915728511147)) (lf 1663051) (lf 7986798647)) (node (node (lf 14161207443) (lf 1117002666804314152) (lf 14161207443) (lf 14161207443)) (node (lf 1387172460461588500) (lf 828747003226963980) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 12396576851988690042896) (lf 3162383)) (node (node (lf 10478164982626875818004) (lf 704564) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 106115691405471) (lf 828753601236353050) (lf 106115691405471) (lf 106115691405471)) (lf 15369789635) (lf 3244351))) (node (node (node (lf 11074117765) (lf 12214919222) (lf 11074117765) (lf 11074117765)) (node (lf 127005875298467) (lf 15704342614) (lf 127005875298467) (lf 127005875298467)) (lf 98531217785703672605851654) (lf 893005)) (node (node (lf 1302673) (lf 900805692213329948) (lf 1302673) (lf 1302673)) (node (lf 3288719403) (lf 7231844327605877866504) (lf 3288719403) (lf 3288719403)) (lf 8634058124478226456714) (lf 1007707)) (node (node (lf 47832447000599) (lf 1117019159478976552) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015642841239) (lf 7674521155976508391444) (lf 105015642841239) (lf 105015642841239)) (lf 14698569923) (lf 3326231)) (node (node (lf 2080595991) (lf 109963377180726) (lf 2080595991) (lf 2080595991)) (node (lf 35738356162593) (lf 7305793446681575456800) (lf 35738356162593) (lf 35738356162593)) (lf 129757741858980) (lf 3227975))) (node (node (node (lf 40134926082057) (lf 16643981319) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288670217) (lf 720652914045222924) (lf 3288670217) (lf 3288670217)) (lf 48933703852103) (lf 13503516619794991923246)) (node (node (lf 3288473613) (lf 837764092583575592) (lf 3288473613) (lf 3288473613)) (node (lf 16040452267) (lf 6494019600652427411464) (lf 16040452267) (lf 16040452267)) (lf 114912724082829) (lf 16577847487)) (node (node (lf 18143619768329) (lf 109962706092076) (lf 18143619768329) (lf 18143619768329)) (node (lf 16644571321) (lf 7674737328758622568468) (lf 16644571321) (lf 16644571321)) (lf 66526426882121) (lf 3195173)) (node (node (lf 10625473221738958618640) (lf 9150639002936354357302) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 141300197630113) (lf 855785095410728998) (lf 141300197630113) (lf 141300197630113)) (lf 135805726941351) (lf 3490135))))) (node (node (node (node (node (lf 90117) (lf 3318163) (lf 90117) (lf 90117)) (node (lf 88521290514576) (lf 1116994970223034426) (lf 88521290514576) (lf 88521290514576)) (node (lf 9445602264933327044768) (lf 972878685722574886) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 1071983720075411622)) (node (node (lf 79791760605869320014209030) (lf 10469212184) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 90067113590792198824411146) (lf 675621316220600340) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 4899528713) (lf 16040911055)) (node (node (lf 3288604689) (lf 1116987273641295912) (lf 3288604689) (lf 3288604689)) (node (lf 35737416605737) (lf 936849886690279432) (lf 35737416605737) (lf 35737416605737)) (lf 114912724033677) (lf 2105537)) (node (node (lf 48929945329673) (lf 8633995055385167888428) (lf 48929945329673) (lf 48929945329673)) (node (lf 11585104749883086422042) (lf 6051252714582900473878) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 12691900403601495359512) (lf 3309863))) (node (node (node (lf 1597573) (lf 3375481) (lf 1597573) (lf 1597573)) (node (lf 15235080355) (lf 13422477384) (lf 15235080355) (lf 15235080355)) (node (lf 8338874188302428700867) (lf 972891881070067792) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 991305)) (node (node (lf 80999653353768227677749252) (lf 900825483422728216) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 101166210785318) (lf 1417261) (lf 1417261)) (lf 119310502125705) (lf 1859795)) (node (node (lf 1812111379) (lf 1035930175722176552) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 828743704692031500) (lf 3959873587) (lf 3959873587)) (lf 14027448519) (lf 3178761)) (node (node (lf 120409073868947) (lf 12885426228) (lf 120409073868947) (lf 120409073868947)) (node (lf 864795044787617948) (lf 909828289865531414) (lf 864795044787617948) (lf 864795044787617948)) (lf 6241869853) (lf 3506485))) (node (node (node (lf 1409392645) (lf 9060024331) (lf 1409392645) (lf 1409392645)) (node (lf 125355399856260) (lf 1026932871938097228) (lf 125355399856260) (lf 125355399856260)) (lf 15369576645) (lf 1071986469458690250)) (node (node (lf 7527046286980775231620) (lf 1117018059967332376) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318390243469) (lf 7969660047360073564168) (lf 97318390243469) (lf 97318390243469)) (lf 99740291233317385788735498) (lf 2023655)) (node (node (lf 29138736029715) (lf 125351037157416) (lf 29138736029715) (lf 29138736029715)) (node (lf 11437512784544503578662) (lf 7969714092754625363980) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 941365585509941392) (lf 3326223)) (node (node (lf 88521223348365) (lf 15435874356) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953575599) (lf 7305649331493499338784) (lf 12953575599) (lf 12953575599)) (lf 15772442819) (lf 3408193))) (node (node (node (lf 73735) (lf 13422911560) (lf 73735) (lf 73735)) (node (lf 1035927981531652230) (lf 128657491050586) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 127007486189767) (lf 15906726117)) (node (node (lf 1695883) (lf 7379535384781250838556) (lf 1695883) (lf 1695883)) (node (lf 4228243499) (lf 6493992579054663139336) (lf 4228243499) (lf 4228243499)) (lf 51132727140427) (lf 1711434936395595868)) (node (node (lf 84023517546408279848181766) (lf 1116987273641361452) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9076653869361651925158) (lf 828750302298767380) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14564237461) (lf 3244315)) (node (node (lf 12819112095) (lf 12214517814) (lf 12819112095) (lf 12819112095)) (node (lf 106115691421857) (lf 7305676355290286866468) (lf 106115691421857) (lf 106115691421857)) (lf 7449927751) (lf 3195211)))) (node (node (node (node (lf 155655) (lf 3359083) (lf 155655) (lf 155655)) (node (lf 105563922071696) (lf 900825484362317888) (lf 105563922071696) (lf 105563922071696)) (node (lf 5033730115) (lf 8781587019075087368230) (lf 5033730115) (lf 5033730115)) (lf 843877)) (node (node (lf 109960357789828) (lf 327704) (lf 109960357789828) (lf 109960357789828)) (node (lf 102816082665643) (lf 747680009770287126) (lf 102816082665643) (lf 102816082665643)) (lf 5973286981) (lf 909361)) (node (node (lf 10805715085) (lf 125351036878888) (lf 10805715085) (lf 10805715085)) (node (lf 91880723694654925561987088) (lf 7305793433487435923464) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 936861435992506508) (lf 3195139)) (node (node (lf 1269787) (lf 126455380754476) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 7674566193072293806102) (lf 102816351084699) (lf 102816351084699)) (lf 51133398212635) (lf 3244331))) (node (node (node (lf 1204363) (lf 3539321) (lf 1204363) (lf 1204363)) (node (lf 29140078338083) (lf 119860189937736) (lf 29140078338083) (lf 29140078338083)) (node (lf 97926681079912863791333380) (lf 8781587036667273412678) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 61030211084363)) (node (node (lf 112709673787525) (lf 1035937872303685656) (lf 112709673787525) (lf 112709673787525)) (node (lf 26941055082509) (lf 101166881923120) (lf 26941055082509) (lf 26941055082509)) (lf 119311039013001) (lf 991349)) (node (node (lf 5570256915) (lf 1116998268757737512) (lf 5570256915) (lf 5570256915)) (node (lf 12550824099) (lf 7453151215494289850380) (lf 12550824099) (lf 12550824099)) (lf 1695947) (lf 3293449)) (node (node (lf 8043618172539877081226) (lf 13422362676) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 34638576148527) (lf 7674728322658879438870) (lf 34638576148527) (lf 34638576148527)) (lf 14631420062) (lf 3424567))) (node (node (node (lf 4630683653) (lf 125353386082328) (lf 4630683653) (lf 4630683653)) (node (lf 30239321546787) (lf 128656551526476) (lf 30239321546787) (lf 30239321546787)) (lf 13758931077) (lf 1071985919098699946)) (node (node (lf 253963) (lf 10469310492) (lf 253963) (lf 253963)) (node (lf 6936768500368374268044) (lf 828744803935240200) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 120410282221763) (lf 1693419988264583256)) (node (node (lf 10182728842672787832836) (lf 15435874344) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 101717107957927) (lf 7305676342096147333132) (lf 101717107957927) (lf 101717107957927)) (lf 1728595) (lf 3277077)) (node (node (lf 846764701413228684) (lf 1117018059967332404) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12819325111) (lf 7674593220167616217120) (lf 12819325111) (lf 12819325111)) (lf 6778560549) (lf 3178821))) (node (node (node (lf 1122439) (lf 15301927012) (lf 1122439) (lf 1122439)) (node (lf 2751782949) (lf 128658162139236) (lf 2751782949) (lf 2751782949)) (lf 1035941177416278150) (lf 15906676909)) (node (node (lf 1433759) (lf 8412634117704157593628) (lf 1433759) (lf 1433759)) (node (lf 7449600047) (lf 7674584199774221926408) (lf 7449600047) (lf 7449600047)) (lf 51132727140421) (lf 17181802684)) (node (node (lf 86871553228934) (lf 9150404810258172526636) (lf 86871553228934) (lf 86871553228934)) (node (lf 9076653868811560468630) (lf 6125057704176870785044) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 14094467220) (lf 3490077)) (node (node (lf 1302683) (lf 119858981978166) (lf 1302683) (lf 1302683)) (node (lf 106115691323553) (lf 8781442902787499622436) (lf 106115691323553) (lf 106115691323553)) (lf 56631493189671) (lf 3490125)))) (node (node (node (node (lf 286739) (lf 3309935) (lf 286739) (lf 286739)) (node (lf 3422855203) (lf 119859653066816) (lf 3422855203) (lf 3422855203)) (node (lf 13624713411) (lf 972878686393663536) (lf 13624713411) (lf 13624713411)) (lf 843817)) (node (node (lf 352267) (lf 11543085080) (lf 352267) (lf 352267)) (node (lf 129205167038635) (lf 101165808181280) (lf 129205167038635) (lf 129205167038635)) (lf 48933703852041) (lf 974899)) (node (node (lf 11879456905) (lf 837769590141796392) (lf 11879456905) (lf 11879456905)) (node (lf 105564995961004) (lf 7969930263337716285448) (lf 105564995961004) (lf 105564995961004)) (lf 1695823) (lf 3293443)) (node (node (lf 85232590957989897410068490) (lf 9150638997438796218412) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 846779546229620890) (lf 7231862349700968775702) (lf 846779546229620890) (lf 846779546229620890)) (lf 12765696388745191309338) (lf 3457325))) (node (node (node (lf 1597587) (lf 3391869) (lf 1597587) (lf 1597587)) (node (lf 29140078338053) (lf 136352864600136) (lf 29140078338053) (lf 29140078338053)) (lf 13490495683) (lf 109412288176133265261412394)) (node (node (lf 95118293049477) (lf 1117004865827602456) (lf 95118293049477) (lf 95118293049477)) (node (lf 11068532859376786292748) (lf 6272523563778688778248) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 972888033719779464) (lf 8121147479)) (node (node (lf 14161191059) (lf 1026930672914726952) (lf 14161191059) (lf 14161191059)) (node (lf 1387172460461703204) (lf 6051207673089068548108) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 1958095) (lf 3244301)) (node (node (lf 15944730714125) (lf 13690830900) (lf 15944730714125) (lf 15944730714125)) (node (lf 11732412989545260630046) (lf 7305631313796454940698) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 7181459523) (lf 3473723))) (node (node (node (lf 11074084997) (lf 126452897726504) (lf 11074084997) (lf 11074084997)) (node (lf 88859811084653856798556166) (lf 14630469718) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1630279) (lf 7315742797)) (node (node (lf 81605370723245044590002182) (lf 7379472334386467536924) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8707709974640019669132) (lf 6125039683181291503624) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 129207314768067) (lf 1153058410315055288)) (node (node (lf 1237015) (lf 1053967664244621352) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 6051207677487115059220) (lf 101717107859607) (lf 101717107859607)) (lf 1794259) (lf 3227927)) (node (node (lf 2214846491) (lf 7379562420672666271798) (lf 2214846491) (lf 2214846491)) (node (lf 12819292319) (lf 891813892027105312) (lf 12819292319) (lf 12819292319)) (lf 125909316706469) (lf 3342661))) (node (node (node (lf 1122313) (lf 15435874315) (lf 1122313) (lf 1122313)) (node (lf 26940786647049) (lf 9150621013826612281444) (lf 26940786647049) (lf 26940786647049)) (lf 48933166964805) (lf 7449960551)) (node (node (lf 1187857) (lf 8486529180390187106332) (lf 1187857) (lf 1187857)) (node (lf 16040468655) (lf 828753600028393480) (lf 16040468655) (lf 16040468655)) (lf 100344827939109294114897932) (lf 17248936127)) (node (node (lf 18143619768341) (lf 8412580083304722071596) (lf 18143619768341) (lf 18143619768341)) (node (lf 136352328261814) (lf 6494019607249497178132) (lf 136352328261814) (lf 136352328261814)) (lf 12618104419557713788950) (lf 3244321)) (node (node (lf 1318945) (lf 8486529194683838267446) (lf 1318945) (lf 1318945)) (node (lf 106115557105825) (lf 828755801064947750) (lf 106115557105825) (lf 106115557105825)) (lf 131407143526567) (lf 3342673)))) (node (node (node (node (lf 1106053) (lf 3424627) (lf 1106053) (lf 1106053)) (node (lf 12013838499) (lf 128655746220096) (lf 12013838499) (lf 12013838499)) (node (lf 14161600707) (lf 7674755358550294872112) (lf 14161600707) (lf 14161600707)) (lf 827433)) (node (node (lf 1400971) (lf 426008) (lf 1400971) (lf 1400971)) (node (lf 8633859947400709554314) (lf 792723702625468452) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 119310502125765) (lf 111830139851395718072385586)) (node (node (lf 14027202705) (lf 1116992771199516712) (lf 14027202705) (lf 14027202705)) (node (lf 105564995944592) (lf 6051198665889813790732) (lf 105564995944592) (lf 105564995944592)) (lf 5302214727) (lf 3449251)) (node (node (lf 102814874558611) (lf 1116992771199516724) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685107357) (lf 6494019608349008805910) (lf 12685107357) (lf 12685107357)) (lf 14698504347) (lf 3375413))) (node (node (node (lf 872488965) (lf 3506557) (lf 872488965) (lf 872488965)) (node (lf 125905692565637) (lf 8634112164368642523208) (lf 125905692565637) (lf 125905692565637)) (lf 15369543875) (lf 131407411962059)) (node (node (lf 6346382602072256233604) (lf 15435874328) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318390292621) (lf 6493920521460625080328) (lf 97318390292621) (lf 97318390292621)) (lf 50032947060803) (lf 7986667575)) (node (node (lf 12013756563) (lf 13690830888) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 7305604284502109274124) (lf 1499191) (lf 1499191)) (lf 114912858317001) (lf 3211535)) (node (node (lf 10478164982626875768844) (lf 136347495612468) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 12953575611) (lf 7674737332057157451802) (lf 12953575611) (lf 12953575611)) (lf 15369789603) (lf 3277119))) (node (node (node (lf 13221601413) (lf 918836587893719098) (lf 13221601413) (lf 13221601413)) (node (lf 127005875364007) (lf 16643981398) (lf 127005875364007) (lf 127005875364007)) (lf 98531217821732469624815622) (lf 892973)) (node (node (lf 1433745) (lf 10469408796) (lf 1433745) (lf 1433745)) (node (lf 3288719399) (lf 7305631303900850290696) (lf 3288719399) (lf 3288719399)) (lf 8634058123378647646346) (lf 1007675)) (node (node (lf 47832446984211) (lf 1117021358502264872) (lf 47832446984211) (lf 47832446984211)) (node (lf 105015642742935) (lf 828747003763834900) (lf 105015642742935) (lf 105015642742935)) (lf 14698569875) (lf 3408153)) (node (node (lf 4228112411) (lf 8633977046484216512566) (lf 4228112411) (lf 4228112411)) (node (lf 175926223028272) (lf 7674728328156437577760) (lf 175926223028272) (lf 175926223028272)) (lf 125909249589412) (lf 3260743))) (node (node (node (lf 79790579942186610048679940) (lf 16644104312) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1400875) (lf 720652914447876108) (lf 1400875) (lf 1400875)) (lf 5436416071) (lf 16040943847)) (node (node (lf 5435957261) (lf 900814488306286632) (lf 5435957261) (lf 5435957261)) (node (lf 12819226791) (lf 828759097586614280) (lf 12819226791) (lf 12819226791)) (lf 130305886871749) (lf 2023615)) (node (node (lf 48930482233367) (lf 8412616112101741101100) (lf 48930482233367) (lf 48930482233367)) (node (lf 1531963) (lf 7674755343157132083220) (lf 1531963) (lf 1531963)) (lf 48934106505241) (lf 3162407)) (node (node (lf 10625612834976808796176) (lf 9150449853951027707962) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 7121298999747529801888) (lf 882806693175001126) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 131407143297191) (lf 3342681))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 155653) (lf 155653)) (node (lf 105563922088092) (lf 136351925076026) (lf 105563922088092) (lf 105563922088092)) (node (lf 9445602263833815416992) (lf 1071957877524906022) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1108012517094375590)) (node (node (lf 79174032212100) (lf 3489988632) (lf 79174032212100) (lf 79174032212100)) (node (lf 90068884478223274941366282) (lf 738671711003901972) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 48933703852101) (lf 16040911023)) (node (node (lf 5436088337) (lf 100059182432296) (lf 5436088337) (lf 5436088337)) (node (lf 3288703017) (lf 972878683709308936) (lf 3288703017) (lf 3288703017)) (lf 130306155323533) (lf 17249018049)) (node (node (lf 48930482233353) (lf 11543429164) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015911276715) (lf 6493974572352735019030) (lf 105015911276715) (lf 105015911276715)) (lf 16711885001) (lf 3326247))) (node (node (node (lf 1204359) (lf 3408249) (lf 1204359) (lf 1204359)) (node (lf 12013887651) (lf 1035937872303800392) (lf 12013887651) (lf 12013887651)) (node (lf 1613893) (lf 7674737351848366751806) (lf 1613893) (lf 1613893)) (lf 991273)) (node (node (lf 81000833945388945089052676) (lf 918844280247222296) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055131685) (lf 101166210834470) (lf 26941055131685) (lf 26941055131685)) (lf 119311039013061) (lf 1859763)) (node (node (lf 3422724115) (lf 1116994970222805032) (lf 3422724115) (lf 3422724115)) (node (lf 12550856883) (lf 7010429357724455305228) (lf 12550856883) (lf 12550856883)) (lf 1712335) (lf 3211529)) (node (node (lf 6862900449933387776138) (lf 1116998268757737524) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1564735) (lf 936849887629803542) (lf 1564735) (lf 1564735)) (lf 6241755165) (lf 3522869))) (node (node (node (lf 2483134469) (lf 9060024344) (lf 2483134469) (lf 2483134469)) (node (lf 1026915284114751620) (lf 1117004865827684428) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 13490495621) (lf 1071986469458690218)) (node (node (lf 253969) (lf 774704900767809564) (lf 253969) (lf 253969)) (node (lf 130304007577765) (lf 6051207670890045292552) (lf 130304007577765) (lf 130304007577765)) (lf 113813212455107) (lf 2023607)) (node (node (lf 29139004497941) (lf 136347495612456) (lf 29139004497941) (lf 29139004497941)) (node (lf 11437512784544503578646) (lf 6125057699778824273932) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 114912791199888) (lf 3178773)) (node (node (lf 103914654638221) (lf 15704342580) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953575583) (lf 7969732118148251156512) (lf 12953575583) (lf 12953575583)) (lf 15772442787) (lf 3440961))) (node (node (node (lf 188423) (lf 1117004867103031372) (lf 188423) (lf 188423)) (node (lf 8486322024707295297670) (lf 136354072559706) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 927851487757353094) (lf 15906726093)) (node (node (lf 1302663) (lf 900805693153017884) (lf 1302663) (lf 1302663)) (node (lf 7449468971) (lf 828752500516749320) (lf 7449468971) (lf 7449468971)) (lf 44535388921869) (lf 2105581)) (node (node (lf 84023517546408279781031942) (lf 7379517379178834346028) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651925142) (lf 7305631310497920057364) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 14497235140) (lf 3277083)) (node (node (lf 1319071) (lf 1026920777310191670) (lf 1319071) (lf 1319071)) (node (lf 106115691389105) (lf 828759099465662500) (lf 106115691389105) (lf 106115691389105)) (lf 7449927719) (lf 3244363)))) (node (node (node (node (lf 155659) (lf 3441003) (lf 155659) (lf 155659)) (node (lf 1335331) (lf 109964048269376) (lf 1335331) (lf 1335331)) (node (lf 5570601027) (lf 7305703380186586021930) (lf 5570601027) (lf 5570601027)) (lf 6913040425)) (node (node (lf 109960827576454) (lf 125351036780568) (lf 109960827576454) (lf 109960827576454)) (node (lf 129204361732267) (lf 972859991139221526) (lf 129204361732267) (lf 129204361732267)) (lf 48933166948361) (lf 7449747505)) (node (node (lf 11879456909) (lf 126450682724392) (lf 11879456909) (lf 11879456909)) (node (lf 106114751783085) (lf 7674728314962298044424) (lf 106114751783085) (lf 106114751783085)) (lf 1062963875027697804) (lf 3227907)) (node (node (lf 50031738724379) (lf 128654404042796) (lf 50031738724379) (lf 50031738724379)) (node (lf 855787295844221098) (lf 6272631657866327261206) (lf 855787295844221098) (lf 855787295844221098)) (lf 50033349713947) (lf 3260715))) (node (node (node (lf 1335435) (lf 3187075) (lf 1335435) (lf 1335435)) (node (lf 29140078370853) (lf 125357748158536) (lf 29140078370853) (lf 29140078370853)) (lf 11953940559313576148996) (lf 61030076604459)) (node (node (lf 95118293082253) (lf 1053952271081603096) (lf 95118293082253) (lf 95118293082253)) (node (lf 59926672416781) (lf 5460866824533992112136) (lf 59926672416781) (lf 59926672416781)) (lf 972891882211819716) (lf 958565)) (node (node (lf 10134659219) (lf 918844280247222312) (lf 10134659219) (lf 10134659219)) (node (lf 12550824083) (lf 7674512144379207122956) (lf 12550824083) (lf 12550824083)) (lf 16040714443) (lf 3326217)) (node (node (lf 1286173) (lf 1026930672914726964) (lf 1286173) (lf 1286173)) (node (lf 96111964126363120197550110) (lf 7674737329858134196246) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1859683) (lf 3522871))) (node (node (node (lf 4630814725) (lf 126452897726488) (lf 4630814725) (lf 4630814725)) (node (lf 56628540153895) (lf 136353133035596) (lf 56628540153895) (lf 56628540153895)) (lf 125907840311429) (lf 1941613)) (node (node (lf 385055) (lf 1026906483658653724) (lf 385055) (lf 385055)) (node (lf 8707709976289488486564) (lf 7305586267904576503816) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 129206375243971) (lf 136905775325369)) (node (node (lf 10537312403) (lf 15704342568) (lf 10537312403) (lf 10537312403)) (node (lf 101717107957911) (lf 828759097855049740) (lf 101717107957911) (lf 101717107957911)) (lf 6107619411) (lf 3326229)) (node (node (lf 846763051944411276) (lf 1117021358502264884) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819325103) (lf 7305676353091263610912) (lf 12819325103) (lf 12819325103)) (lf 107598678076771388835266596) (lf 3195205))) (node (node (node (lf 1237127) (lf 15301640203) (lf 1237127) (lf 1237127)) (node (lf 26940786663433) (lf 136354743648356) (lf 26940786663433) (lf 26940786663433)) (lf 1035941177349128326) (lf 15906480301)) (node (node (lf 1695903) (lf 1116978477548617756) (lf 1695903) (lf 1695903)) (node (lf 11879702699) (lf 7969732104954111623176) (lf 11879702699) (lf 11879702699)) (lf 59928820162629) (lf 2105591)) (node (node (lf 100065692762246) (lf 7379535393577343860780) (lf 100065692762246) (lf 100065692762246)) (node (lf 136902151184567) (lf 6272631656766815633428) (lf 136902151184567) (lf 136902151184567)) (lf 14497120404) (lf 3522845)) (node (node (lf 12819095703) (lf 125356540198966) (lf 12819095703) (lf 12819095703)) (node (lf 141300197744801) (lf 891813892295540772) (lf 141300197744801) (lf 141300197744801)) (lf 65428391780423) (lf 3178833)))) (node (node (node (node (lf 548883) (lf 3482023) (lf 548883) (lf 548883)) (node (lf 2886000675) (lf 8634058116775067467840) (lf 2886000675) (lf 2886000675)) (node (lf 14161584323) (lf 7305766433879904206896) (lf 14161584323) (lf 14161584323)) (lf 6912811049)) (node (node (lf 614411) (lf 1026915279751708696) (lf 614411) (lf 614411)) (node (lf 129205167055019) (lf 972865488697360416) (lf 129205167055019) (lf 129205167055019)) (lf 5436416009) (lf 1007699)) (node (node (lf 14026940553) (lf 12214255656) (lf 14026940553) (lf 14026940553)) (node (lf 97318457409680) (lf 5534689831825006821388) (lf 97318457409680) (lf 97318457409680)) (lf 5436465227) (lf 3318163)) (node (node (lf 87421711769747) (lf 900819985864507444) (lf 87421711769747) (lf 87421711769747)) (node (lf 855786745484361882) (lf 7969732112650693017622) (lf 855786745484361882) (lf 855786745484361882)) (lf 104576584816600607743361050) (lf 3178801))) (node (node (node (lf 1597603) (lf 3416479) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 8486529204579442917448) (lf 55528894341157) (lf 55528894341157)) (lf 125907571876035) (lf 109412288167125515646877738)) (node (node (lf 112710479093893) (lf 704536) (lf 112710479093893) (lf 112710479093893)) (node (lf 11068532859376786243596) (lf 6493884492663606050824) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 972891882211819656) (lf 8121147447)) (node (node (lf 10403111059) (lf 1035937872303685672) (lf 10403111059) (lf 10403111059)) (node (lf 1387172460461703188) (lf 6272568601973985820684) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 1712209) (lf 3260685)) (node (node (lf 18143888187405) (lf 1026932871938015284) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691405495) (lf 7969714100451206758426) (lf 106115691405495) (lf 106115691405495)) (lf 15504023779) (lf 3522875))) (node (node (node (lf 13221568645) (lf 1105972) (lf 13221568645) (lf 13221568645)) (node (lf 88859811120685952419553286) (lf 15301640278) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 56630687899719) (lf 7315742765)) (node (node (lf 1187979) (lf 8412490002516081475612) (lf 1187979) (lf 1187979)) (node (lf 8707709976289488437388) (lf 6493974564656153624584) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 8043708269824413548682) (lf 136905708208312)) (node (node (lf 30238650343447) (lf 1117018059967332392) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802102669479) (lf 6493929535256949604372) (lf 135802102669479) (lf 135802102669479)) (lf 1728707) (lf 3277079)) (node (node (lf 2214846487) (lf 105565330604086) (lf 2214846487) (lf 2214846487)) (node (lf 7084410014100092207262) (lf 972878685319921696) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 130307497435301) (lf 3162439))) (node (node (node (lf 40133852209157) (lf 15704580202) (lf 40133852209157) (lf 40133852209157)) (node (lf 3288670245) (lf 9150639028225121796196) (lf 3288670245) (lf 3288670245)) (lf 4899528773) (lf 7449927727)) (node (node (lf 1140957193) (lf 94561490010152) (lf 1140957193) (lf 1140957193)) (node (lf 11745452199) (lf 7305658325498614562824) (lf 11745452199) (lf 11745452199)) (lf 114912724082885) (lf 2105535)) (node (node (lf 13745439023113) (lf 9150449846254446313516) (lf 13745439023113) (lf 13745439023113)) (node (lf 16644513974) (lf 7674638249566820237332) (lf 16644513974) (lf 16644513974)) (lf 103367511405016791359471638) (lf 3277089)) (node (node (lf 35736342732825) (lf 9150611981338590085174) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115288670369) (lf 828759099599880230) (lf 106115288670369) (lf 106115288670369)) (lf 127008828350631) (lf 3359063)))) (node (node (node (node (lf 1138821) (lf 3506547) (lf 1138821) (lf 1138821)) (node (lf 15235063971) (lf 136352327729216) (lf 15235063971) (lf 15235063971)) (node (lf 15235342531) (lf 936857586492899398) (lf 15235342531) (lf 15235342531)) (lf 8121000009)) (node (node (lf 1663115) (lf 136347495333912) (lf 1663115) (lf 1663115)) (node (lf 8633913991695816810634) (lf 891802894427799588) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 110514274869385) (lf 2023651)) (node (node (lf 7674638256168252833928) (lf 102260353220648) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1466419) (lf 6124985642184786214924) (lf 1466419) (lf 1466419)) (lf 7449731147) (lf 3514795)) (node (node (lf 120407060603027) (lf 900822184887795764) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953559213) (lf 828755799991205910) (lf 12953559213) (lf 12953559213)) (lf 120410684874907) (lf 3391797))) (node (node (node (lf 1409359877) (lf 3539325) (lf 1409359877) (lf 1409359877)) (node (lf 94569074278532) (lf 9150620998433449492552) (lf 94569074278532) (lf 94569074278532)) (lf 13758963909) (lf 131407411962027)) (node (node (lf 7526974222789667537028) (lf 15704342552) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130304007577771) (lf 828743704423596040) (lf 130304007577771) (lf 130304007577771)) (lf 58829979623499) (lf 2040055)) (node (node (lf 14161240211) (lf 1053954470104891432) (lf 14161240211) (lf 14161240211)) (node (lf 34638307680295) (lf 7969687071156861091852) (lf 34638307680295) (lf 34638307680295)) (lf 114912724066449) (lf 3244303)) (node (node (lf 88521223397525) (lf 14630469684) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691372719) (lf 6125057710773940551712) (lf 106115691372719) (lf 106115691372719)) (lf 15772475619) (lf 3309887))) (node (node (node (lf 11074183301) (lf 900825483422728203) (lf 11074183301) (lf 11074183301)) (node (lf 819750800901554310) (lf 1117019159478976598) (lf 819750800901554310) (lf 819750800901554310)) (lf 98531217821735768226848774) (lf 7315693645)) (node (node (lf 1695889) (lf 1026906483658752028) (lf 1695889) (lf 1695889)) (node (lf 4228259887) (lf 7674566185375712411656) (lf 4228259887) (lf 4228259887)) (lf 8634058124478159274122) (lf 1007725)) (node (node (lf 84022336846697872777953286) (lf 819749693805723692) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135802505322647) (lf 7969687075554907602964) (lf 135802505322647) (lf 135802505322647)) (lf 14564352197) (lf 3490073)) (node (node (lf 4228112407) (lf 112162400469046) (lf 4228112407) (lf 4228112407)) (node (lf 175926223028256) (lf 7674737335355692335136) (lf 175926223028256) (lf 175926223028256)) (lf 1062975421309026468) (lf 3293511))) (node (node (node (lf 79791760533807327459983364) (lf 16643981323) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 58826892337187) (lf 738667312957390860) (lf 58826892337187) (lf 58826892337187)) (lf 44535120453641) (lf 131407411994831)) (node (node (lf 2214731785) (lf 11543085096) (lf 2214731785) (lf 2214731785)) (node (lf 16040452263) (lf 7674638242969750470664) (lf 16040452263) (lf 16040452263)) (lf 112713566560397) (lf 1958079)) (node (node (lf 48929945346057) (lf 8486403088396713525292) (lf 48929945346057) (lf 48929945346057)) (node (lf 34638576050203) (lf 7969930269934786052116) (lf 34638576050203) (lf 34638576050203)) (lf 66526426882073) (lf 3211559)) (node (node (lf 10625612834976808763408) (lf 7527172404258653405242) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 9445602264933595545776) (lf 891813892429758502) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 135805189808295) (lf 3359067))))) (node (node (node (node (node (lf 286725) (lf 3424613) (lf 286725) (lf 286725)) (node (lf 864779649745649808) (lf 9150611983537613340730) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1597507) (lf 7674728331454972461094) (lf 1597507) (lf 1597507)) (lf 1108016365720617126)) (node (node (lf 900799099506311300) (lf 102258474024984) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90068884532267570048622602) (lf 720658412006014998) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 5436416069) (lf 1076488969238724782)) (node (node (lf 5436219409) (lf 5771788328) (lf 5436219409) (lf 5436219409)) (node (lf 4362477613) (lf 7305766411889671651336) (lf 4362477613) (lf 4362477613)) (lf 130305886822541) (lf 3162371)) (node (node (lf 10330573015638421454868) (lf 119858310889516) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 105015911276699) (lf 828750302432985110) (lf 105015911276699) (lf 105015911276699)) (lf 16644776136) (lf 3162411))) (node (node (node (lf 1335431) (lf 3424633) (lf 1335431) (lf 1335431)) (node (lf 15235113123) (lf 1053952271081717832) (lf 15235113123) (lf 15235113123)) (node (lf 11953940561512800755778) (lf 7674737355146901635140) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 598057)) (node (node (lf 81000834017446539126980612) (lf 13422362648) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055131661) (lf 101166479220778) (lf 26941055131661) (lf 26941055131661)) (lf 114912455598217) (lf 1728691)) (node (node (lf 5570207763) (lf 12885426216) (lf 5570207763) (lf 5570207763)) (node (lf 12282388643) (lf 7231790286609372577804) (lf 12282388643) (lf 12282388643)) (lf 16040730831) (lf 3227913)) (node (node (lf 8043492070650799079562) (lf 918844280247222324) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738356244535) (lf 972878684648833046) (lf 35738356244535) (lf 35738356244535)) (lf 1794255) (lf 3359031))) (node (node (node (lf 4630618117) (lf 109960223064088) (lf 4630618117) (lf 4630618117)) (node (lf 125355869642884) (lf 119860458373196) (lf 125355869642884) (lf 125355869642884)) (lf 125907571875973) (lf 1071986469458493610)) (node (node (lf 385041) (lf 85765396955164) (lf 385041) (lf 385041)) (node (lf 130304007577741) (lf 6124994647185017716744) (lf 130304007577741) (lf 130304007577741)) (lf 120410416455883) (lf 16577781943)) (node (node (lf 29138736029701) (lf 14630469672) (lf 29138736029701) (lf 29138736029701)) (node (lf 11437512780695877238806) (lf 7305649320498383061004) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 114912791167120) (lf 3195157)) (node (node (lf 720662262378037388) (lf 16643981364) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 105015911309487) (lf 828753601639006240) (lf 105015911309487) (lf 105015911309487)) (lf 8634112179769926238370) (lf 3522881))) (node (node (node (lf 319495) (lf 1106006) (lf 319495) (lf 319495)) (node (lf 26940786663461) (lf 9150639022727563657306) (lf 26940786663461) (lf 26940786663461)) (lf 8486430125394151096454) (lf 15906726061)) (node (node (lf 1433735) (lf 109961632350236) (lf 1433735) (lf 1433735)) (node (lf 4228243495) (lf 7231862342004387381256) (lf 4228243495) (lf 4228243495)) (lf 51132458688581) (lf 2105533)) (node (node (lf 100615985488019) (lf 100067101294636) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076626847213796245654) (lf 7674566191972782178324) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14497235092) (lf 3293467)) (node (node (lf 10671579287) (lf 1035927976699150390) (lf 10671579287) (lf 10671579287)) (node (lf 106115691389089) (lf 7305703376888051138596) (lf 106115691389089) (lf 106115691389089)) (lf 6912794663) (lf 3342667)))) (node (node (node (node (lf 286731) (lf 3457387) (lf 286731) (lf 286731)) (node (lf 2617548835) (lf 8486403099391829803072) (lf 2617548835) (lf 2617548835)) (node (lf 5033746499) (lf 7674737340853250474026) (lf 5033746499) (lf 5033746499)) (lf 991335)) (node (node (lf 106507) (lf 136347495235608) (lf 106507) (lf 106507)) (node (lf 102815948431523) (lf 738678308073668640) (lf 102815948431523) (lf 102815948431523)) (lf 4899512329) (lf 663601)) (node (node (lf 14026940557) (lf 128649974415400) (lf 14026940557) (lf 14026940557)) (node (lf 106114751766673) (lf 7674737322161552801800) (lf 106114751766673) (lf 106114751766673)) (lf 1062962225558880396) (lf 3252619)) (node (node (lf 85231410240267290920763402) (lf 136350985551916) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 855787295844221082) (lf 6493992586751244533782) (lf 855787295844221082) (lf 855787295844221082)) (lf 12765696388745191374922) (lf 3309867))) (node (node (node (lf 1597579) (lf 3219847) (lf 1597579) (lf 1597579)) (node (lf 55528357437477) (lf 126457259802696) (lf 55528357437477) (lf 55528357437477)) (lf 11953940561512800755716) (lf 109412288176133265261609034)) (node (node (lf 112710479126669) (lf 13690830872) (lf 112710479126669) (lf 112710479126669)) (node (lf 59926403915789) (lf 6051162634893771505672) (lf 59926403915789) (lf 59926403915789)) (lf 7969930299079227113608) (lf 958517)) (node (node (lf 10403094675) (lf 109956934729768) (lf 10403094675) (lf 10403094675)) (node (lf 837769598262853778) (lf 7969660049559096819724) (lf 837769598262853778) (lf 837769598262853778)) (lf 1695943) (lf 3178765)) (node (node (lf 18143888236565) (lf 1035937872303685684) (lf 18143888236565) (lf 18143888236565)) (node (lf 11732417495893935505438) (lf 7674755344256643710998) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 7181475939) (lf 3359035))) (node (node (node (lf 9463472261) (lf 100059182333963) (lf 9463472261) (lf 9463472261)) (node (lf 30239724199971) (lf 9150611993433217990732) (lf 30239724199971) (lf 30239724199971)) (lf 15369543813) (lf 893035)) (node (node (lf 647199) (lf 1116978477548240924) (lf 647199) (lf 647199)) (node (lf 8707655931444491223180) (lf 7674521149379438624776) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 129207314784459) (lf 140754200477912)) (node (node (lf 10537312389) (lf 16643981352) (lf 10537312389) (lf 10537312389)) (node (lf 105015777091751) (lf 7305703363693911605260) (lf 105015777091751) (lf 105015777091751)) (lf 5839151171) (lf 3162391)) (node (node (lf 846764701413179532) (lf 7379535399074901999670) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12819325087) (lf 7305703374689027883040) (lf 12819325087) (lf 12819325087)) (lf 130307497681093) (lf 3227973))) (node (node (node (lf 1368199) (lf 15301959780) (lf 1368199) (lf 1368199)) (node (lf 3288670247) (lf 136354877866086) (lf 3288670247) (lf 3288670247)) (lf 1646665) (lf 1067481769849749676)) (node (node (lf 1695919) (lf 125354795368476) (lf 1695919) (lf 1695919)) (node (lf 11879702695) (lf 8781388844198808289288) (lf 11879702695) (lf 11879702695)) (lf 44535388872717) (lf 17249001663)) (node (node (lf 100066162565254) (lf 7379562415175108132908) (lf 100066162565254) (lf 100066162565254)) (node (lf 12886417590) (lf 6493992585651732906004) (lf 12886417590) (lf 12886417590)) (lf 48934106488855) (lf 3178785)) (node (node (lf 1302679) (lf 128655075131446) (lf 1302679) (lf 1302679)) (node (lf 106115557171377) (lf 7674728330355460833316) (lf 106115557171377) (lf 106115557171377)) (lf 61029808136231) (lf 3211601)))) (node (node (node (node (lf 548899) (lf 3359091) (lf 548899) (lf 548899)) (node (lf 11208532131) (lf 125357211287616) (lf 11208532131) (lf 11208532131)) (node (lf 15235326147) (lf 7674728336952530599984) (lf 15235326147) (lf 15235326147)) (lf 991333)) (node (node (lf 1155211) (lf 1116987273641295896) (lf 1155211) (lf 1155211)) (node (lf 129205167022243) (lf 747687706351681572) (lf 129205167022243) (lf 129205167022243)) (lf 5973286921) (lf 1007667)) (node (node (lf 11879587985) (lf 1026920777309929512) (lf 11879587985) (lf 11879587985)) (node (lf 864788446912544912) (lf 5682263784414951669772) (lf 864788446912544912) (lf 864788446912544912)) (lf 5436465223) (lf 3326211)) (node (node (lf 102815008792731) (lf 12214255668) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953559227) (lf 828753600967917590) (lf 12953559227) (lf 12953559227)) (lf 14698569931) (lf 3244337))) (node (node (node (lf 7158066364012550996100) (lf 3441021) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274378863047984037892) (lf 8634103157169387765832) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 13758931139) (lf 130307900334283)) (node (node (lf 112711552835717) (lf 14630469656) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390292645) (lf 6051198663690790535176) (lf 97318390292645) (lf 97318390292645)) (lf 972891882211803272) (lf 7986798679)) (node (node (lf 12013723795) (lf 1053952271081603112) (lf 12013723795) (lf 12013723795)) (node (lf 11363716796102272647188) (lf 6493929530858903093260) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 5436448841) (lf 3326221)) (node (node (lf 51129505521677) (lf 1117004865827602484) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115691405487) (lf 828752501724708890) (lf 106115691405487) (lf 106115691405487)) (lf 15772459235) (lf 3162431))) (node (node (node (lf 10000375941) (lf 1138740) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 15435874390) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 98530627489893313900199942) (lf 893029)) (node (node (lf 1187975) (lf 9150359765465805717532) (lf 1187975) (lf 1187975)) (node (lf 1433647) (lf 828750301493461000) (lf 1433647) (lf 1433647)) (lf 8634004080183119200394) (lf 1007723)) (node (node (lf 47830836387863) (lf 1053968763756265512) (lf 47830836387863) (lf 47830836387863)) (node (lf 135802102669463) (lf 828744804740546580) (lf 135802102669463) (lf 135802102669463)) (lf 1728659) (lf 3293463)) (node (node (lf 4228128799) (lf 900819986804178998) (lf 4228128799) (lf 4228128799)) (node (lf 1581121) (lf 7305766425083811184672) (lf 1581121) (lf 1581121)) (lf 129757741859012) (lf 3211591))) (node (node (node (lf 22541666230281) (lf 15704612970) (lf 22541666230281) (lf 22541666230281)) (node (lf 2751766537) (lf 666609718516678668) (lf 2751766537) (lf 2751766537)) (lf 40136939708425) (lf 61030076833839)) (node (node (lf 2214731789) (lf 819749693805658152) (lf 2214731789) (lf 2214731789)) (node (lf 12819226795) (lf 7674593206973476683784) (lf 12819226795) (lf 12819226795)) (lf 130306155323595) (lf 2023663)) (node (node (lf 48929945346069) (lf 900814489246040108) (lf 48929945346069) (lf 48929945346069)) (node (lf 136352328261814) (lf 7674728321559367811092) (lf 136352328261814) (lf 136352328261814)) (lf 1777753) (lf 3326241)) (node (node (lf 87045020344130017658339344) (lf 9150620988537844842550) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 141300197695665) (lf 7674638259462424887334) (lf 141300197695665) (lf 141300197695665)) (lf 135805726941383) (lf 3408215)))) (node (node (node (node (lf 1204357) (lf 3539315) (lf 1204357) (lf 1204357)) (node (lf 11476983971) (lf 9150639008433912496192) (lf 11476983971) (lf 11476983971)) (node (lf 14161633475) (lf 1071965575314260038) (lf 14161633475) (lf 14161633475)) (lf 8120999977)) (node (node (lf 1155085) (lf 1026920777309929496) (lf 1155085) (lf 1155085)) (node (lf 8633913990596238000266) (lf 909817292937314340) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 119311039013063) (lf 2023635)) (node (node (lf 1204243) (lf 12482723880) (lf 1204243) (lf 1204243)) (node (lf 3691421747) (lf 6272559594774731063308) (lf 3691421747) (lf 3691421747)) (lf 7449731143) (lf 3547567)) (node (node (lf 120409073885339) (lf 1116994970222805044) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953559197) (lf 828759098526138390) (lf 12953559197) (lf 12953559197)) (lf 120410617757850) (lf 3424565))) (node (node (node (lf 2483101701) (lf 3383707) (lf 2483101701) (lf 2483101701)) (node (lf 125355869642914) (lf 9150639012831959007304) (lf 125355869642914) (lf 125355869642914)) (lf 125907840344261) (lf 131407411765419)) (node (node (lf 7527046280383705464964) (lf 16643981336) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 95119232770189) (lf 7305577260705321746440) (lf 95119232770189) (lf 95119232770189)) (lf 99739700883462732043010058) (lf 16712130791)) (node (node (lf 7748434236364146507923) (lf 1117004865827602472) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 828750301761896460) (lf 34638307581975) (lf 34638307581975)) (lf 114912791199944) (lf 3260687)) (node (node (lf 88521223397517) (lf 1053962166686400564) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691372703) (lf 828752502127362080) (lf 106115691372703) (lf 106115691372703)) (lf 15504007363) (lf 3350935))) (node (node (node (lf 13221666949) (lf 109960491614280) (lf 13221666949) (lf 13221666949)) (node (lf 1035923583015338118) (lf 1117021358502264918) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 98531217821735768159698950) (lf 7315693613)) (node (node (lf 1302667) (lf 1116978477548339228) (lf 1302667) (lf 1302667)) (node (lf 7449485359) (lf 6125057697579801018376) (lf 7449485359) (lf 7449485359)) (lf 1679437) (lf 1007709)) (node (node (lf 84023517438318590189256710) (lf 900814488306352172) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 135801968320663) (lf 6051252713483388846100) (lf 135801968320663) (lf 135801968320663)) (lf 14564352149) (lf 3162395)) (node (node (lf 10805829787) (lf 8412634131997808754742) (lf 10805829787) (lf 10805829787)) (node (lf 175926222913568) (lf 6494001601647080685604) (lf 175926222913568) (lf 175926222913568)) (lf 129757741613220) (lf 3342663))) (node (node (node (lf 79791760605864921497911300) (lf 16644137080) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 58827831877675) (lf 792710508083281932) (lf 58827831877675) (lf 58827831877675)) (lf 5973286983) (lf 16040943823)) (node (node (lf 3288473609) (lf 1026915279751708712) (lf 3288473609) (lf 3288473609)) (node (lf 16040583343) (lf 8781442887394336833544) (lf 16040583343) (lf 16040583343)) (lf 130305886871693) (lf 140753999085758)) (node (node (lf 18143619751945) (lf 8633977040986658373676) (lf 18143619751945) (lf 18143619751945)) (node (lf 11585104751532957909034) (lf 8781587009179482718228) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 66526426767385) (lf 3227943)) (node (node (lf 106113677910173) (lf 900822185827434554) (lf 106113677910173) (lf 106113677910173)) (node (lf 9445602264933595545760) (lf 909828290939273254) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1108016365720846534) (lf 3473755))))))
set_option maxRecDepth 524288 in
private def p29051 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x364e1708cd88fc720bc3f14d9181360bb407844d9813a136239cc06301a61ce4416872300fe001c6b54d8f822e080a67fc0d319fe057a26ec09d09b9363603782ef01e1362e24485389b0b076c0488d849b13037407783149b0f0cfc6724d8582520cfc68d4d838076029a6c0c0dd063135fe393878a9adf03fc28d8d6e9af71454031840f1af535f60318d7b88fa11626bcc0d30e7a1c9c03f47438e86034a6bbc0d91aeb03ac18a4d738c5a130a6b8c33b04b935be13c84830e1f018c3874d3f82f234fa6b6c73901a535ae1238252903320d440c869a9ad3127c2a34d6780ba05426b2c06304d200fc03d4d638e4e1e5a6b0c17901fa09b416d8ce49abf018c020848f00f935760e880d901d60ec41eb831899cb018c68288030f060944009800719c93416031872b0eae341267eccfd04a91eee40887ba9ab70a8c188478f90061e3a6acc12d1aa905b6036816c9aaf03bc2a34d5580da07bc0b54d5180da04b46a847cf90421f3a6a9c21905a135460f0816a8fbf1efc3ef4d4f87ca0c626a6c8210f9e10ba6a5c8030ecd0afe02c82bf1a93086411e473b8e76034a676c37d01a633b40c74cf3842e33ca68cc05d1a31351e393873285070df41414ccf80de333a6a2c0930505350e18183de9a83110c2eb47b1906a1ec269fc06301fa07540fb815d1a7b34043b94d3b821a34ca69cc117063134de3f987bf0e6d119603885230822119269ac2ef0631344604b810d05863442389c8270f8912ee14284bb0f1e006440187129a670b0c18a4d3185de0972697c6e3104a20d44194d2d88921772042c0d901ca0212695c06d025a05b2667c2ef199d34a618483da904f20a441347418e82034a3d7c6af06420cd2390c3db0e421eba693c3210665334e0858cd29a4b149c078477b82121dea68cc217047933ae35783211a311e260698ceb0f111e1e41687869a4708542f782569a4320843bf4d1f8ee61c9e41087269a27019c1368d129a3b05e40fb4d1b80ca034c67f81649a330ccc65a83809a2f20fc3d74d1582320822689c03d00f51cc6417873098971a6c3718c4b102d344602c80ba9a1f20bc3c44cfd99fa1dfa683c0671a0d33e60e981b101a6029439c882d0e5d1dee04b804f01751c66027805103991c563ef80d30e321d0a384c77b0f061c2438a87230fba33e23ecc73d01a51c3e06987390e7a1c2438787230fb233e667c807e9a1b034c22c873d1a1720843ec4d098f06200c3ee4d07842a094a682c07b000a0572042c0510109340e29080f099f733ec0694d0190421d4a67fc75319fb208439e4cfb8e7e1d540ae47998e2a1e6267cc00908b1334e04b81c319a51d3e416874e99ef019401f80fd02f233d603d8cd581a633543914cf385f601bc1a7825c8ecb20443b24ce199c21dea678c1d902b933be416877a8ec320bc3b047d5905a1f52676c76119d720bc39d4ce98ede07e20d4c0990351339e096816899cb057403d8ce38e9e3386416872299bf1dc466ec82f0e8d31ee04e8c7a99b71c543c142478f06034c38a8740847f08fc0108246835702640d54cd9842a09420d5c1350355335e18580d30f2a3356416873899a7015c05d4cd180de0bec667c21704b9022e035808a88d301c42088468999b008c665c0350479317602a8c5c906320c437147ad813206aa38fc71f0f5932d665a87ae9993088411186a899530e7c6544cc78b0a1b3a198c14104520cc2662c0af0a21330e0c681b8998320943cec8350f3932fe2a98cbd887a159265dc5530acd32e6360870506da1b4a65bc21d006d1c8639087c08f4f20fc3d34cb5907e1e6a63fc3350f3f1b8c63f879e8d971aac3654cb382b20d1240dc81b0d351ff635e86fe8ebb0464202471d8e3a1d723d5c83f0ff91c6e38d87ab06891fd641f87f499630e3c1c8832b053532be414879e995b00c401985c69957089c17c829a9953080405781ca994f0bdc14c4ca585ea0a6a651c669089214222a4c665099e142229fc53f01ba1522650c7010da1327e10d8219072532761c783930136086417b829a99370eec1c74c9980d6044c0424c9782620542631c41918c5325604e852908321372589c12d02a112462488b1308f62c42248c49108fe2c3a649c1510062090a648c3990725323e06c8c8d81ba16aa3dbc82d0f6d322e381839d0dd5322606e80ed0405321e0388464990b002400280010a2e11e42b7845702be320e3ed875590221d52640c0e301d200da63fc829106d087610d821d0d5131f6038852908c931ee29584dc810f01ac08c84ab010d31e629980f098ef149463ac1e50b5531ce0888c7180d60212637c111041701ac2548086840b082c06c820498db1af43694c6b8a4a151a634c06b02260222633c11718cb0fd418c4c63813a14a426a4c5b813a104c62d4c618a4601c424c841108cd317e03585230942119a62ec06b022a129c0434c5b89ea148426a4c598a4612842324c578dc60f6c41988350f8531563368c5387421baa628c39f0dd5313e2d086d9097a194c626c58f0dc61ff4625c83f1061312617c829c988f087c14c4c458562310e3718793102a20e2620c66d0dd530fe36c85a1097a165261ec5fb186130ee35586b30afa1b2a61cc13d034d30de35586b50d9530d62aa8557006d30ce36d8323074e0dfa618c21f05ea0992617c3070cb60ac2616c5371499) (q (ReplayFast.packedGroup 6 0x393e08d83149b6b17146da4e4d8b1216aa725c033026204cc2368e498be217dc3544e478aa6167a722c5c70d51390e1a683571c83107420d86a89c7b334c0e182c71c7933b604982e319d91e2604982e306fa1e2271fcce104a538f671c82049c770bc41f28e2c9c6f38dc71cc3f907e61baa71bc319063603bc05c854499fb33f41444e3583c205aa719c20f1aca38c667082509c5f128c0444e2d82360c62715c1b103ed38a6138807a90232044713c03102a138961f786ea9c4700ec24484ef1c4301f470fcd4701491a6e34d871f0689387633286489c37044c6914e19803e31c270bc5b70bad385617983109c270df41d74da380da368a708c11b0a85383e1f582f11a71383617287d89c1716240c94e0983e20f52703c37d03b6063a702c3b901e1380e17881f11b3938060f88df89bff05ac0198c869bfb1cc43b84dfb8a5e11b26fcc2ff18f137de297846a9beb16dc3244df3882237c62978c869bdf168462b4ded86420dfa6f5c4ef014937a6254808a9bcf0cec1ea4de588a200d41214de38a46321a6f0c3330f3a1f0c1ed471182be1d5438843e987d21baa6efc411190d377601a84509bb71f843a187230fbe01fc00484569027204c0a44dd984a61df43e6842c99d31f846744dd783e216aa6eac14b0e961c426e9c41108d93746013823c9b9f17842364dcd843a09126e5c7170f3533f667e878a9b93179c6e3c40908b13716291846c9b870f9c1b742cf8a6203c2165c2cf0dd20b2a40bc6650dd51fe63fc88169b831d1c03e4d9f83da05ba6cac74f19e1362e0878503017d361633382d09b071ccc6bec749029535ce37187c707b935be20b84150d510b2602c82c90a0e02fa6b6c07b19c633c2636c70118d935ae3d3879a9ac30444691c05118e11fae27887eb106d3426096816a99fb34846c9436982f233c21b0c3610d420da267ccd0908b11cf6037873c99ef019c6b54ceb80ce33f2649c0f719f120fe04a8d6e8e2b146c38a470980d21c2241ec1d519ed100e03384028507024c141483b8202362a41cc0951ae520d604a8d9490670b9c6c2482f80d2348a416c05d192520a60388d9e904307546b0481b8a2e35f240ac08f1b05204e36d8cea9023017411e407f80c601fa03dc06300f50206031808080fb018c03e408380c6020a319c6d70c6518d636b86348c631b5c318462f8dae18ba2c9c6d90b25163e36c858e8b9b1ab42e6418f8122063a128c06704a1029e04780a68153023c054428581260a120c8c0910321064e048819288b701a422d445980d21162051c08f0145130604a84c088af01a422b445f80d2117a22ec06908b9095e033825684a7019c129425580ce09520b2c06502c9057e032815e82c301940b0416380ca058a0aec06502b912fe04a84be814b023c05243378d5e0cda19ac6af06690ce6357833886671abc199428981260a22261c09509850dfe36d837e8b2b1b642ca45918db216421c1c6db07050e0636d8380850f024c143480f9052206a403c829100d201641a88328e1b2084386474990421d223f0c82d1ad91c1e41687068f9320b43f047c78f921f1a3dac7c90f691e963e487a48edb1f243b64801900a20023fcc8050ff11fae40287ea8ed720143b5480b902a203a3f4c8150fd1202640a88088e2f20fc38b47fb907e202a3dfc7bf0ff51fce3df87f28fa71efc3e948039006204a3bac8110ee91c2e417870a8f9b20bc3e64779905e1de2371c83d0dc520de41d86e2906720cc371481f90721b8a40ec8370dc51a6e40f869a902f207434d4717902e1a6a00cc71700311c4638880188e1b1c3400c470b8e160062383c707003136fe1be81db05c60eb26c9c0671b2533c6094806519e136de0e98db69a6301bc6984d278d5e349a663c6bf198d32ae04d8caa994b026c6524ca78136329a64bc05d192d31660388c589b7b046463544d5813a1352061c097018502fe04b80be987b01bc61e425d80de097226bc09d09ad136e04e84da84cb01bc132426180de098212fc06f04bd098e03782628543026c150429981360a6214dc09b05350a7604d829c988f026c623429f81360a7a233c07108cd05c60368170811b01ac04640bd812e02f205dc0970175030604b80c082d701b40b5408980d6022261cc0991871069e04c81a6834b02640d2446b80e211aa63ec41918f931a60298c6898df01546374c3180de30c23a3c725105e1d1c0a54dbb8cd21baa6dcc18503f1339e0368ce69b6f024409181af031d36d62e180369b67140c2a14db18f421e4e40a87929a2703fc6894daf83c205be036816e82d301b40f081689b5b0b7408183d90615352e33685089a0b013c0848c7099b30794101446d80e211b23dec39907211ee6682878390061ef23bfcd4b0f05100e17381db06fa33641d9877f10421ee21fdc4030dce0fea3f3c7bf0fcd32660298c988ebf20b43af4dab811e03e41558045014536a6169810d0631369e04c81eb1b39369603781e106a605a26d1c1e101e11e263c482889893026c624473f80d6014c044458d8b1a162c62540d38e7e034a6d0c05318e5367e08d852301e1367608d8d9b8a4a03c26b8c0f1005605aa3a9c2f306311d2e408874a8e7b018c06980630e7a20843a98d7102b936661ec81f69b2f1f54391471580c6025438a8d7a9a7b34f40fe4d95881e35ca67eccfd01a5) (ReplayFast.packedGroup 6 0x35c2a0856300e201ac5888495092e30a2561cac300e201ac55f8fdd092a2de27eec46f1f412b0e241806b08de211c7da858715853f6e23a8b0c9fb316d42ec4c938122324a7ebc46f1fab211c2c34fd38fc61df2303c2e71b0d180e303869d0c053f4607280d704112ece0da885896772cec5d981b316812cee0da81af16753f3e3a7815c96cb01c40368b8902ea2d927e6c4cf0c853f2e33680b90a213f2620784be9b2f20943ce833290b3360c0524849802e001c6cb4847908e2c142c28860908f2124423807100de01b435e849510ce3f2c0ac88591f92181430386a50dfa0daa7e5c07100da01ac23d8acc9f93214430a88709f8f010403e8fc588563f0e3e687249ceb39d40524fc18d820db47a84fbf86de31b2582c6bd1609378618f8de09f7b0c241ef4e65881239927ddc5530b553ee620484289f6f10247d94fb59092219c2bd88609f671c943e684289f631afc36748478d7a211c582c7010d9d2b2e582817b15952d8e0b98aca96af2d8c0bc817f16ad2d8e5b18175170d3e96567817315813b0e104839f04052d661d08ec2909705e40bf8b58908f161435e80e901ae21447d88547108e212c426c07100de120c1388c08909701c4037806b161e2bdc2f38621109a3e944254fb180e201bc035886100f23e845878af70bce18844388fa510d53ebe07380d706313eb615b83109f570eec7d4c3970801328635e8ca09f4f09b41348be49f4b01c40378fa38b6a18127d0c0e901ae151a7cfcbad09062b3a7cecc71004209727cdc63f0c8217fa737c1d71cdd3e6616d8cf68e131c241294f9785420a6c1928f9587320e3a7c9c1e702d53db617482529bd3013c7b6456980aa37a2017c023005200bc01a8c350ad13e463e787e49f1f14c42334f8d8b7a192a7c5c0ed01ba08227c4c4fd1f0f104c26a4f85824606cc0c84f838d8a1bfa7c0c2df01f21f627bfc5990f593df6664825c9ef702ec7bcc39b0dd53dde21086a89eeb00840a84f738b36318a7b8c2e104ad3dbe09c817082cb07740b24f6d821202227b5c44f00ba17723ffc80b0ffd3da63fd879a9d8b0e5c7624d7180da35c27b3c06f04be00b407844f18cc213c26e2c4b31b8a12da7b2c05101153d8e2c28cbc9ec3078c7734f5f899e143a7aec5b50bad13ce40f87e909e53d6e33985b10c5d3d661d0866d01720b42223c435088e00da7abc05b01851e7e357879e88ef2bcc5fd847717f93d565f98bff0c5a30126a0c5b51a813d4e35f8f518e0a1b4271fce3f00fd3d3e1d286fe9e9b1c0c6dd4b5b96c62d6c0d88b229e970cd43d2882b0d953d2633886fe9e8f0c7c0a283349e8b0c7c19a4f43812e02640e64f41995e349a3cfc79f1a4d3cfe33287030dd53cf625e862e9e773ce407180df0b5532ce35d8cb29e73027404c8e469e6f025c04c81ca9e6b19ac6454f33807601ea3d9c80b0f6539ce28d8e729e63007401682429e5f1b6c402471f8d6a1c7a796c7b10f511c7e1a286cb0e3e20aa795c5470a193ca61908c7e9a8f00ec03e8d47102935ae19a8d6b06893c9e07080d506292d0e0d98b429e4b0bd410f825e9e47357c790cce302b93c7e1778f149e3b016c05f42af8d5e1e7440282af0671089e11282270d513c6e373832b1e331aa411383929e2f024c16c87409e2b085c12f4f1381b21512788c11b0a893c3e02b8f0d821a0aec05f4f0b83d20e240d24f09822e3c1e0f180f09e0b045c781c1e501e13c06298846a9dff0bb415b8efd84320a6277dc5af0b993be677380f101320e4a697cd2f186d3bde1838c569deb2cbc0be8b149de7192c33284d48da70dbc3694ef18232042c5964eef807613940524eed8eca1cd40524eeb83b204a40c74ee98096052a773c09b05ee03c2772cc9518c63b8e33286449dc3316c5954dc1891a370276fc12102522c5a76ec5050a893b6e385872499ff019467f4d7f9afe351276cc2151a893b5e03080369dab16fc769c6c70d513b4616c8211054a0a12767c51f0bc61162766c1e7026a05c2765c1e907120bdc1ea4ca78712329a764c2c70637043405f43138636036c1894ec7995e1f12762c3b5064a0e32761c0b9039d3b06312861712153afe38286ea9d7b04bc0d24ebb887a15b275cc6a30bad3ade2a985649d6b19ac3754e8d8ca23a32759c5530ad53ac60cf81cc9d5f154c224856a9d5b207c755c80b0c693aa61498c909d4f16dc3214ea58ed620da751c5bb006d3a860a7856a9d3f16ec2dc80368e271c4c1ee4e9d8cda3a6e1cc86ea9d33202c40f4e978526191274ac8310642345c1c14e9385260e32748c32107053a3e10c829a9d1b02540498e869d1734bc3654e898df60e3a743c5af0c693a1603387dd1a16336c3ec800f04a53a0e04b810b01e13a0600f823c9cff1ba42844e7d8822126c6434e7b80b602f273cc37d076539de02e82429ceb1cc43eb4e73881e120c6cbc4591b2e01fa6cdc1e50232366a738c1b5014539be16e83d9075939b602080ff04f2123c03f4e6b8b7a190a734c2dd07b21d043c183ac9ccf03e42748047014d3996020847708b2365c03e4e63809e02f20b4c13502d13986336850e9cbf166461c4e5d85e20c526fec0a31bfa07e272dc1dd067e057272cc0fb008e13bc0534df58cc637d272bc49500fd33f6170821506fa0cfc67e4e5583c20fac1044e5389560232728c1ed02d5))) (q (q (ReplayFast.packedGroup 6 0x135a00dc01b10c1414618f8d96a09f13d42908565209b15542a984dca09714842a3504981ba1372823c7af066a0c7c4e8504583ea22e2821c09d186a15942b384132083053401b503f89ba14842884ea188963a8281ec39d1d7d40ee35586ad139540e60e68141066903a629e80f0805300a40744e878ca23a1a074c0e909b940de21084dca06b1b0c2da86089e531b6c3578f28a0671b0c30450318826175a817c43f1eb940b60f38135034d40ae08c8546a05316d481250279d4a06ea812c6bf0bfd408e76383dea043008c1214e9183be100265ace91196a349a80fc2190bb940760738036a03710fc2ee50198a7a110622085109fbf3f7c61b4cc1998230da389c713186d405e226901584761772809ccaf066940460ef80f0a01f0bb418c4ead8d5a3ab2806c21f05ea0a82805c49f0c0540260ef82069d5b1b5c3288eac9d2b1b6c74a4ead8b5e3ab2803c65714e937f607b8dfc99db076c676478983b61e22426c10310994016088808c9f03023c7c04db981fa36e273cc2e31cf1392e2988e4a8e2b040438a4f178d4a3c5a779c1171de5305604b8c149793199c5e44e55822e39527f7c0451fdd3b760878edc9bd703ec6f54f0985e23c22738c0431ce1388e07d8e2285070b8c14150038a3a20e241ac51b106920be172882e91ab145446a500183d62d027f8c0431fe13ffe1798c669df7194477d4f93826a3e4a7adc64f1eb5205607a881499370e5c64d4f7f8e063dfa753c6631d4d3ff60f58c289fef07ac72f4cab8c7a32aa3fec7010ff9311e17a8c469fe73fcc7fb80be9ff71b643714ff989b2135c2a984130ad53fde0108023053603bc26b4ff58bde1c227f9c0db01ba0a6c01a84d69fdb14cc17c80f09fc314bc73e4fdd828215aa7ebc6d10d9e18042ff82fb069e14bc73e85db1f77085c12e4e998d5e3a627d7c32506c53e862b2869f0d9d3e0e1dd86fe9eff0f047c14f7185de098a7b6c031003e090a78bc38f072a0e646554ef387ea081a76cc21704c13af626a8df49cc71a943024e298b6e198c2ec4df99de619126e8c1790c0d36b635383669aff102422d4bb5854a36b2424c52d05f218fc343470990921c225a1c2151ee12c465888b431769329630c8ca49acb1864308862314e5356e36385b50bfd344e30786251269330e08983189473329451c862512653296313862312a928f630586190c2e28f2625ca390c1e28d2614c13d1efd305603581091bf1303e0848e6297e308641204bd783d63af25e7c5a319852f363548d6f11bb170401b48d58816138425f48d1843e3292466c04d090e172c21548c78cca170c2668642918b231446388d104622352463c22d045e2372462c8c5119a08d4463435f8c0617fc1af817097930a4c1664bc385de097a5ddc08d011603745d0c023190d2e6618f8c4a971317bc7b6484d836a21325b2c1bf0179006e7eb801a96a3083c7dd4b418b36069a59ecd450f1e3c5a59dc33b1d952c460da81af16792b0e65d85aa90cf05042b644918d3e1a9c1b5401b8922006a127c043011e04840ea8ff101ee1ccc3978d010e1a1f84127815c8a8713d42a1401b962201c400d846f01d2035c24a854718390c4665d8c5a803711bc4338b1100363e84188484d8556028a188c311158605d442683e71fa12136561807100de12544268c091832309416d80ff1fc12b0e038806d1741211618383de8f17123c7f6431187ea3eba0e2c1c50dd5006e588886700e2006c5e98845179e0c4456182c71fd50c46038806d171204840378bc902822d9401e8b4101ea0c443c5873301460a8c6e88bc30e8e35923c5c31100e201b45c4812102822d9401e8d7c862301c45a080f500da2e24090806f179205045b2803d01ce039406b8025035a2cec0d2837b16a22f5c0ee82e7067e396c6c3875704d21e0c5e183ad07ae0c4415182b70f162f325a8c02501ca06941bd80e701ae01c41f28f0b179a356c3c5c06f00e22f2410a82e101ea35143c587271c5121164338b11003601c40a0806f179209b45b2884480372c44038806d1fba006c5a88b9903aa2e8624a8bac97332c44433817f01fa00f4038806f00da07e43b987270e922e846898bbb17312e86038806d17422eee090814a96a32c4424a801b1fba2c44433807100de01b460e8c09175a04847d783d707ca30a469f401b9fba2c44433817f01fa039406b807100de01b4012801b035a06d40d78ff318122eb45a88bbb03aa02ec0d282a306f6305468882bb17e2303c6b2820f05c235fa60ac02501ca06941bd806d00e22eb40378c0918323054689826d1b0e1c8c61287871e163b646074ff3892a2c4260ac071004a0b6c17382e1182a3c2c6064dd1803637427f8c1b501ee02925d9c04301ee2eca7eac5d71f6b1a8c2b54b1180d601c42378fb51faa2c427edcfdb1616121c5874fdb88f63f6a410c33f10413fbe15580a69fdb12546134feb9f5e38961fb8e249fd309fc6194fe78736069a7f2c7a506713306660833499ff03fc13682db0fc233fc391800500f53f8e10a8cf69a0f0b846834e3384d238ca7f0c1dd1b0d3eee1338f989587039c06b831490cf3f5c4338491890611bc07480d700e201ac2a3849090cf3f5c43380e901ca3eec2b24867908e21ec5618867089218744354fdf904a1e747a24c29867e3092433cc290af2219a614c46f01d2) (ReplayFast.packedGroup 6 0x299e7d08a6485670c1c1594a6387363d0c0e781c91e3a066c06b803694af0cac19680369497332c5384a41873632c41c880db1fe608240e54a1987220e3c04d86a116a128563578c7e93d70eec1ff47a38d5e0cd47a58caf211e1e8c40e498b8392073408582088f471b6436b8a668e3f1b6436b8a148e3b19a42eb44e7a07e143a0c4c39b064a0f2c362909b071a065c7bd829b1982089a014c39b0052139c2a98f39033e169c2d485650ad6167c84d8ce7028205340a784b90686218426b8035084241ec18e86a116a2426c19a87a10f461e74405871d0f8606243808a57074a1bf47eb871f1eb6286438d898a8e3f263450d871b860e0f6a0c4c577131e27c445f8373143a296c2c3830702b22e7c0c48f1100e612c2273c0290736139c2b58141029a053c6aa88bb0e361c7a4eec2ed05351a665328a7113e2293425e831f066a1e843cd880b0f563d6c2c78a6f0d321b0c7a4862e8e3f207c357839b14821c7c18f83350f4a27743fe853318ea16ac79b89e383d642a24eeca65211e3fea38fc9ef13d62774627854d13c5139e1cd871f07760e9464e881f0aaa136c66086a70d461a7c01484e69483207c35783a50776292c36b8a63063e0cd43d2879d0dc61f0c7ee83db060e261c2d089808e3700a433490a50e0221fc43d90410bad139e61d8a410abe00a440f8c3b0d5e292c36b8a63063e139c38d4a418e021b4a38dc31f0dae1abc37187a520c1139e2738fdd0b4226044578a41060e056435d871b0565298e85189671dee2752525c81f149626345318a1b060e1b646f74c3b8d5e29944c78a1d211e1b6477b4029873600a42a98f39033e15942b585a70b3e426c2bb8141029a053c1a184d7006a41ec18e86971e952d4638183bb14af32c41c88a4785f21bfa34bc6b30d6a278a1a1c19f0736429426586ed0dea3c6c80e8cb080530e6c1a185650ad615dc0a68d55117600a440f869680530d0c2b5839b029e19a401448bb864a0f2c362908106d50d0e1cd86af0a96330464e881f0e3e0e940f886fd077616ac29783430aee15b40a090b70dae291c18f86b5066a1e6c3d2879d0e2e20ac83285b114ae30ec45d4343903e0d0c697471f8d4e1a7c1c6838f03d616ac0778533203e1c4e37286fe86871b5c35783a503e21bf41dd85ab148e144c29786930e3e1ad438981d51d161b2c7ee8825104620ac3ce88190f4e1f1c19985b106860f6c1248103206a21cc5a84c9d8d4e1a8c1cd8669214a34b437a8c9d071a07ac80f8f7b81de16aa660c5570d4e1a7c1cd83cb21360e340f58f7a8d2f34bc36b856b028215942bb86970d26330485150b9871a32ac35450b7917a29642be8d2ea0c30ccc11485da987f20c43d58c3e9a5f1abc5258a6313de1b642d08d2e8e271ad43898fdd1d15291e4f590a313ba259c52389d48d271abc349831f21463a2a665ca4b14c628c452c85a10db2294a262c39b0cd242dc2b58ea1005300a428781c120c100a63348029098a34b466584dca16f19a475c50b5889242ce20984d6a0cf0cac2dd86a89f431abc8478a4d131e13c45194c578b0a3e824c1c64f20cd207e32789828fd3080420044f1903e12f43f4853709e1294e359857920a9291e36b86af0caa20c43d583070d2e315c2a586a7074a30fc0c5838e916f1a7c2ae86ce89cf27ac5298a470ada15ac2c285570a7e28ac45b816d0a6e05645d784e71755410635185bb0b7241042b550b1845a0cca830c5d720c2177a857c259215b181430090ab8a62321a854c0eb03e232c2853c23d0bb540be334902ea14b19a47bc50a393d616844ee50a1843a08f284fc18b0b29404e36083250736404a159c39b0f221f141ed83df074a07cc1c681cf04f6027c159509d8cd211247ae509b864a0f2c1c75099864a0f2c1c65097845a417a84ac6b520a9424e3e183dea0fb424c0dd50678cb6264a809c38f071a065c0cd8f7b91a2419a5e6c03706562f3219cc2ab06711fde3ce87f69307196432d89828d2f15ac2b281410aee1a5a262c56b013a03bc06e84c50a42144402b8f7b01761b9c0a681c119023c6c3778cb08edb1acc82a4029889215ac33480290d4a16ec210907b09ba04bc076852120fa069a34bd0130d221a5c7a547698ed21db465786e30d2e0cda849c6af0ed21db465786e30d2e0cd2848c235046223f2847ca650b422932846c4fd0ad9422e36390898b821aa2843c2350462240a842ca650b4623c2841c9b30b4226f2840c8d1071941fe05a844b0a2141f604e8ea1006e104c28881c10ad541ee1c9838f05ee0a6a809c6ab202541e63558e8a9fbb28442d08a12900f1a941c645cd995e201c19b8fdd0b9941de2a985651976104c02f8450a027415440e8693202541d611689489fbb10947ee507391e2169452650718aee3d140a08cbaa0df29242d288ee91b726cc2d288daa0db154c835c06100ba15aa834c3250d821aa280fd01f0535419e0b5836aa0cb1ea41a182490c05093e033824ea03f16ec80f505d903a32bc82e4ea3863e1ae438b444d8bbe17642268ea2a0c31a9464e459d8b3a1aa2828c9f120c2263a61bd051186d365e18f8d970d95418e02c80c2a0c308d482fc31f06653dde20f8f769fcb3f94371505d846a0ce282dc397064a0ed41c7505980b202f231acf690c69415e1148332a0ab1abc7455053864a3b52430c4190a52)) (q (ReplayFast.packedGroup 6 0x6c3e28a55046629b435989c114d6262432a831f1e961b2c3078141104e29a4361827d0566285a2c9c12b0036164c11985cd14d915fe2bf89ec8b9b29542be88b88b2704ac00d8a6b0dae262432a823314da27043b68a54825708cc30f86a706560cb4192812b138a29c44c689ef046a21dc43a8c370aee18742b385650b2628c2095c6170466187c4e385af0dae0c940958a650da6296a095c2330c3e271c4c7832513e20e6c0cf8a1914b61aec0954593829e10cc01b427d8e0609f2206c62f0ffe164a13ec39b0776286462b86fe8257187c3538651063a16bc11a85cd101a0c94196832b0466006c1cd837b033e167c3d184b902e23a1c317827d0ca216bc2e6880d1d1a1b5c35681ad06661e843cd88090e2e3bec20684250ad615940a7858706e609142378bb7172204ac0328eeb0ec6342c3868ecf00822fb42518ae48c3f187c40c898d046a08cc538857f14b21acc4f78d970afa22f24b3c6d70b4230fa40cc61710311b4e2a686d291bb16fc46e481984661f14532861f0b5e1b5c52d854d0afe1b4a30fc61f1031211e21b856a903308cc4e347f7884a15b23e2c19f07360e3c2a986fb1ded1f063d585928cbf197c32889928f530b6459e461f8c3e2422369c6ad13e21b4c82844ff8fd203c21c2c5250b5508ce119839b14c50d161cd819f143108ce5258385003608cc5248a6b068a29844e08a550a9a26021a2c385003627b4119886f033e154c52a859f0b4e16a44e086bb14823fe445c831f074a05040ac8d6a8467006c1c28233149627b2119c01b070a285c4c48a6b07360c1c27f8a6113820c7c35786d710de21b443481ad14aa153435d87a9074a0f6c6f087c30f8208ac11987a70f3a20641a283350b6605640ad8dd48f53278c38d44ff80360e1450b84ff1381136e19a87f70ae50e161c2861b12990e16423839b09b60e1442381970e360e9452589b90b5e1b5c3568961130e25c44b38985063e153435d880f0e2e20643e2879b0f520f7419a834502e6224a4dccce7137216bc32886d7060e18641ed89d9144626ac3e282351e5526e630c8a0c913724ec2d089468e373b4c2d546d38d760c7c6e5469b816a073a1c2c70100360e6c375866f0736211c36986a718fe262c0a086ad0dae16bc525831d070a0e441d2869b066a1e743e1879b1ec6226c4ea871b12cd226e2d786d70d5a226c4c389850a9a1aec38b489b8c321c6c506469b937a265c4dc889b0a9a1aec0ac869a8da7292c1cd86bd1dee1c042e7855f0da53cde1b78ca09e570c7c356880f0a961732407c31f0d76203a78dc18b0391262e1cd81c9131603ac0f18cb09e3316bc3184ef79e3241ea763c4cb14ad3a2e750843714ad13fe3808f790d7a0e6c0cf8e8b0d4e0c741c2859f072213fc1d281cb039a07cc0a08ec707b9332e30c861b11f5327608881ce870b0cac1c28c9c908f332c35e819f0aa63ce42cf8ea10996211c52b8e8a9d8f3b1c19a475b8f3a1d6a769c5330ff93a2e1cd907b0726154c1134e478a5616aa6f7c52d1eee1372074c53b01d10b3e03882ce9a5f067c72347eb897a1faa673c5851f7d332e00d839b0e0219bc3754cc19c8211b264ec7fd05f20a6a646c2fd1ef932062da8fd698af065c627c5330b5530ee09c816c8b231eac2c84c2191762ebe02d81cc975b111c2eb4b51863a415a533c34f0719298e50c819f09b5292e1e5901294330eec50c4a1b8a56135a509c2fd04b9284618f8a1493bb08644ee49bf8b6a176a4c0c6af189d22ee0e481cd021602fa42ac5b51da5207e18282b08f47037c8544697812e027406a80e31e55131652b838c86870464662418982d60d8200dc343031210ec227801b0e021af445b906710ae215445d43438312110c00d8029138d06260c48701214a0e6c62b857f0d7a006c1a185531e72067c2d4856b0b3e2d44673886114821bf4814853f137226cc4cb889b1356270c0ac853708aa2eb21a1c1890afe1c0462b90a5003613141a144db87761ff429985ab01be278a1a1c53f137a26e44d989c5132e226c4d584bd02b214dc5d7834302da05342b544c58a5613621a1c5550aae136c0b68bae831306242a98f39033e169c2b5859f029a053c1a184d7006a16e48534189898a062400d89810f46207c34b49818d26271a34bd083138e1a5c83c47a38db21b5c4df471f8b0e1592349c89b0afa26e22e7c39b13160e3c0f181c88053188c4d5401b8052006c2a9819f0b4e42d42cf401b8052113c21d84490736006c38086bd0dd6173c58288b70d52158c833832d14c6320463a44e3871e0e4404d8a568037006c01484490886109434984e28d33026404d83908d27161c2bf871f02821a642bc86928d330eec381881f211e1a62349c697103e42dc36b86930f451c7e1dd87030ace1a7c37f8c3b09e314cc63a44e3903e1abc7ee871f1436284c508897109e2283200dc029089e10ec224839b07ae006c38086bd160a22dc2b190671e86298c7e888ba80370e6c1eb8c7f005210ec22484db089e110c212801b14ae0f5c29f881f0b0e292c2bf86d714ce0dcc2bc86971842308c34986cb20aa3d2c271882702820acc4c04c7f81aa037c1048f3691770e6c52b8037033641ea2bfc39b2136066c45d45798af215f42bf8a228af3229c2bc88b491770e6c84d88bb032e05aa61dc39b039e072478e81971919) (ReplayFast.packedGroup 6 0x1a9409d90010c9129ce87e8a73167143fe33485dea1fb06d459c50fb85ce095287cc4cb08453fd628f8ff4a03b15bc80e475387ea1d4a7e2c041081613a47e290f781ea01fa87ac1d7020a1d0a879c5330d0d33e617c82a08e4330cc1d3872096d3008c0444b5d965e2d740d88b6897632c9c58e8b290a3e083c204847319f12ce659f81af167129ce0d98bb092b3257453989550c1625624ccc955122208d44814969845a08bc4e5495d8c4a185c3078950846308c44cc822d12d108c6118822f12b929ce30d861314e5435e01f90d6a1e309e40414b95807e01f2565cacb030a05e45d34aed95da06145ca4aed95da05ec56250ef84c6097c1aa8cc8a1db00ec05150eb8252057a874c87702a139de10e8e76a1cf181464685fea1cb04a40c850e3873e072a870c22705313e1e295859b1f0d437e2958f86a1bb07540bc8d1ea1b716240d350d9854e0b641854d639ac60c2a86bc27300f5384637585011c214356207851b08b1434e01d807ca167148485950d1803e43425aac1eb03492b260f7816e95772d545648abaa1a300cc2284cfd964a2c5458b8b1d19fa2c7a4b8c035006625c269ec1d51a7a0572867c09305b20a9466b4e53822a394a866c053048608f433585d6a197186447450c9820a07e2863c21f05ea0972862cfbb00a6036c6384d35822634d2861c1110411430600f8088a17f14a420c846ca17b3a1422c80118022005c67b50bb88f214e285bd0a50b3e176c85ac413143541063319040a153133c2cf50a785fa098a122c06104894296351859f0842286a851c52b09a9424e61a8564a107018462b493d8c9e196449e4cb187360e4404d8f790cca19b46584d0383be026408c8d02a103077c0d24d7980c635e2833ccc904c13bee01e8123035e03f40c88efb00f9233627088cc9dcb106464a8ee50b7a11b2832c51b081e115a830c4991be5415e09181d30321388624684e91c41415609a90009b8300f46e0505187da0f8c3754b5582fe05e45aa50418b6e19123d8c7b10f852e560bc8b94a07f03fc03f4e898b7a3a5a2b9c6a1033e0e6c7444551824215442b94edb8c7e135a3d8c7b11d270c841c04d1f81fa07dc68f807c90d73b6c03f485190d6214243dc07100de01b443ac6c71d8e1a941b5486b90d6189443d487187323a4a435c87110d616d4038806f10e921ae30d886aa077161458248718c2621c281ace970526201a74bc6671d2d40c62fd89b8909b010c4264e7983b639e280ec173203927ae38189eaa04702e473042b38ca20aca78cc6511e31405e33690169a5b19a46964c1583e230525e4c39917913fbe07c8fee9ebf19947af4e7181ee39c2750c66b1d41407e357903a97331abc5cc4d7d8db216320bbc1771af935761758d5c99f7019467d4e6983ae39a271bc10f1c6d320635f8c8099f317bc67c8b88a03b075461f50138912010403e433980a632da156c2ad06710abe81187ae855b1b7415682af21250ce6402881d0f8632bc19c83de861f0c3c18680f09ff7168440e4ff38b7e321a694c3a51a513f7602880889faf1b0c34286fe9a4b04646924f4b828a3d2a7e8c2f31e090f161e283c301e127ae1cb89ea94a3193c32c8a509f7f01540454fa7812e02742874fa1813202742cf4f698d3e1a8409f4f5b821202fa7a4c5b90876175a564c17f02e62b22795c6a50d3a0d9277dc7610e493bde2fc86a89d8f1b1c30245cf94ae173c01b4ea18b7608e42ec4e9582660732746c1df0f592d8e19487ac96af00dc0cd84e2856309fc1584abd96ae2b5c5b18abc9d173da43184e8188921442728c43b0aaa15aa702c09901360e4a6f5c6e7039d315e04e8c569bab07c41c74dcb85da0bcc3224d9784fe0dfa6c5c0610bad35ae0238dea99ff086414f4ce780623a0262bc413006d30fe090815e97db0bdc15049d593aa258a142c62d05092ede20f84d4967b0d9c7288362868b1a9c352834495f70bec12f4a63832a07240f0813e94b3132c2844a4b86fa221a524ca1b0b3d173e0a6819b0b9d291e36389c50d51099e1338ae51f4e2f82520c22d1a4d27be1b389e382721aa24eac99f04fe27324e2c3271389260602d8d8a84cf099c4c049c5865200da4dec5250a8126e617e825e9327019c67f426784e6099c579498d986a00dc0a68566931702e428649878d5e3a524c0cbf51f4e2bea4b8c32f1add22f6360886e90ef04c409986a88da30dbc36848758d7e1812437c32906c51ffe3ff8bf504e22bea413c2150f1120664a7824d14dd20261d38de08fff09bc13c8af28f8b0e842db8667052619143e2819f0dfa0e423e2c5b70cce0a4c32286490a5a1f1481884d48f8b1db42db86670526192404e8645074202e480b8f59099a0b4c17982390632035c08b80370336072a3d1c6f90d511db63338c8a876f0edc70246d385e61bfa317c4f70dd5187e50589d302b2228a2bfc6a71d42067c2bf461d833e167a2c9c69f0ac916462aa84370ac915fe3538f391d8e167a1a2c42314ad0ace2d7862e84fb1644418423387360f3c0cb838e82570f34523838c8037006c119812b14da1734095801b0b2621bc435827d0d4e08cc536832513da1ad418e89c11e9605042b58345149216841598a60868b1a9c74542b384fa006c095823314da0c944f686b5063a27047a5814110de067c1a2898a84fb006c095857f0256)))) (q (q (q (ReplayFast.packedGroup 6 0x2cac3c391bf0ef22c841528ed1046e18a48a5868f08262cb427a84d6a37f046c59691bf0a2e146459485fb166146fe08b8b1901e6024c8e282e3237d278e09b89e2a38b018c41e87e1162a074c0eb8b17164a0d6c76651c18bf646025cac11b165a47140798113155a046c59681171632470458e80db172a2ca48e3825e972b045c58c8113155a05e40ea809300c6046c59680f308fa2e5439187270fc246b48dfc2e5237d471e01a80dd08d9471628a851723872cac85f8b28a383024c0bc81d505c209a441e86070a3246fe8cf8b24a37b05e48af51bb88de03cc5968ef1022a127c58c8aad165e06148784cf3964633cc58d51b9822a2cb40899188a36f01ac08980f0a36b2c7c8d9c2b7062546c61bd81ad034946be0eb82dd0fc146b604982e30fb146ae06480cf0a2e145428c8b2916562cc404e90bf1fa233845904c599c8231628d4c41918b13b5e6b78ed6a34f2c8c1a98b14a34b116476785e10bce2cc458e89b92347008463851a18d1a467e37e8b30a33b3e4c58b519b9c9a23528c1c68d164134d613b803f1ce505a610f821705962cb428b80690546460c58c81051a6a0e7416986e5039e05a48ccc3e51645457e0b88b1482d3087c58f8093044208340188b25071a0ffc0b482e3034a1cec8af8b16a32f14645984d35843e085c69a82caa327085c58d919300420224111849d0bb6452c4a45195963e2c6c59082cb054a46528c9c223043e2c7c11480dd02262c8416582a5232612742ed914b232b09d447f5193806a321a8c8cc8701ba02228c7c3f5164546363468b30a317460c8c4c68f1641461e13b8275155a460c5905185820201fa8c1cb2323020bcc0888c64a3031a24598517f8222114c29a857722fe12b4046517f80aa31ca8bec47d08f211c45568b2f18de2c9a0b4c1d703ba076c58c8b15162e0d4c0b4517b86a62c8a8bcc52b209945de1a78b22a2eb103c2058b29164e45ce24e91549f5b037417b8fac9fc7024c7f15171963e3b2c58b516f820e0ba4136847d1fe945b659390b389ea42ca8b4c59b192945762f28e3f22b943ee59685e105b638fc79d807306021ce428b851916522cc40388ce1163204747008b2510422c540f7916918f938fe001800f1c7d33862f081e50a5e01c42fd8b1d05b609bc79d86851b3603c45968111155a125467e8b2b19c231f267ec0950a2a1ce2670cb2d02222ab424a85fb163a09bc2f081e50dfa2c948b48b1519fa0cfc59390fb19c239b28b4c4611e7609bc2f885e100e245a419d90fb19de1c8c03f803902d604e45234cfd882217ec58e80711e763f44590826f22da286c7b986290c7e1bf467e516d80e23cec7e88b2109ea45ae3478b2ca2d305c47b781371c91361e58a8ef51b0d459e7928b1ea2cb07440b74d1d84d6326458d4bd59e761a243458b2d16420bc44144b5b874202b40e74a7394e62d6a5decbd515ae05f45c34b8f81fa347259bc39917792cce59982a9054a2cda599cb33054e2e3a5bdd16516f613a4596516589de1384595516386fa0a228b0c531206217ec01a846c82c707542b78162a2bf343c1414d4781ea351a8aec2e904e21ce28adc53108d945668ac827104d62b928accbe104ee2bca5decc9103d20e32569ce5315bd232e465888a924f249c5de827115a1249e13b826b15a5232e49381f51195455e08c83f115e307941044ae38276069256fcaf117be2b7c5788bdf15c53f7608a8fdc95e309d413b826b15e12b7e1378adea2ab01540445153822602324b3c65312cd2d7604e809b01320e54353859e96232c445ae5151812e0264871514f86f20d925b7c2a9054e2dba702c3971c093e3604e809b1f19453635086a50bfd1e2e241878a96bf07d40a28b5e97bf09c413c827717bd1a5e3348697087e3e9a55ac3251c092ace559914d155e0a9455a514d854e0aa45714e638d42398a8a5cb1b0b962c9a8a4c1b103f12be604d809915c11ef604d80990f792b861cb839095672acc57082ab15f1447636185bd22391136334844ca28f161475d5145806a00cc19746098b6a18227dac4491f6a34b2844c6c32111450e019855916aa167a27fc3a109fd45062db803305260cb474b8df5192214b40d184d4a27f026c04e8df4a02b19ac227901497930a4c1cc8bc905a6043405e513d8b7608e4696513b8992142289ccc990809272630b860f139142462cd8c7482c304840b04961921227041178960a0eb424483a898889ff0c3c27f513785263b1289ac72300f544ce2818e7aa263077461f512f822e0b52896c1012025227644e8235118512d60878109096944ae363836a881b194c25e85a1081944a62de864484830a4c14b8240a1730e2c7fb90b8a24f16f4892c67b0c8918268638608a2470bec7be487790ee00da4f7c36306ce07b44f7816aa2430eec1fe4bd797ae167a7a7c6711e9d447e1478c90a23b19ec2ff4ddd8042377288dc8b90c2e22fa88cc6690892175a88bc66b199944561bc91138cf63dfa888c66b0bb1443e088820299031c0464087fca21b11242b24fd18a663f42885c5330a5639aa6eac1eb1ba94426361867b0c01441e0e285070cd63c72882c6e90395009e01a802d004e00841cd84c49ac7435c1398d62a207185c47951019c061ff27c8c40b09823e442154f5b809e3d6a87ec05f0ac916762ce83929673199c1498391071a) (ReplayFast.packedGroup 6 0x9540f781f1162a319619f8b2494970a8426e837b1c151d4e6e88b18844342fc59540e5820603fc06fcb1912862ab2063c0c701d63b8459140c7818e3e740728b290ea6088406f40e59f3a03945988c652326479206fcf9d0676250c58c80e516622c543a98c831642040c06f88f9a2ee2c923a9c0d92345031e58a91e9018e3c8a072cb1518ca03ac072825d206208848f58aac84432c544a18c8316322c840bd8b2f1ca645aa072c0d9004231c40728aad162a05e452540e5842e087c58f822118ca036458c81df03c62c5c1ca8b2516460df43a98b1f16362c8416582a511f1031e556817901ca2cc437e80c681cb2ab40bc80fd03a23574072917f0006001401f8cfb16360b7c17280c71642478458f517f82f2319407280fd03a245fc03d800d1e4145fe232806318ca074407e80e51ada33d458b82eb03d22c92791caad1e4645fa8f3c0ed01b2128c5d0cba10111479664191ce9f3b03640758f9c98cb319458a80d901d647945568c71004245ec12e51e598ca2c540758b23209a0d4c7dd4c65a3ce47945568c6523d705e48f4c1e51631479e06c80eb04ba008410b8c71209a2ab28f2d1e504b2054c6418b2104ea2c6c02982430b6a433462e916aa3cb036407591a304bd458e18a8b2098cb2ab406c80eb04ee09e458d8b2316423eec1a9834f162a031c6328b18a06303ac12f80d92062458c8bfc1ef03e2079458a80c71631458e638856900a626fc8a5888ca06340c459480eb04be2cbc23f825d0676178406c81f103de079458a8b19018e15bc0b18c710eb201543ef8d7f164d292e525915d83e22c92525caad042e413410f8b1f04420e948ae8b1903be2c5c1ca8a4aa2bb0e940f780c71629413613b8b1a9e472cbc77a818503c22c622adc41b0ad511962ad8b1903c23bd42328b228ab706145918b2f08cb35740758465163a156c58a8ee186a645fa6aec51f0a3214745948b2d16561c3e24f8c7c88cb179413882e903a21c3c58a81e1163203f48ae846f0906123c24a8b29164e1194596470f85d207440bc8b1903be078c58b8b2501220cfc12a8ceb0f0203fc3dd8d5d1641156e0bc8b1916460364075868b18ca2c82072c1f1067603ac12e802101b231c406340df83a20bac28f81eb162e3b7c0488cfa818f2ab407e81d101d6039406f80c716624794826827716362c8c10b8fbb1e3e1c3c1aa834b067617842f98b290d52120c0f58b171dbe0da479187590eaa2c9c3ef87291dae01f42ad800910361164596851b1dc141368f280c716622ab407e8b2501da03ac8f3833b199e2c6c01f90a704ba431c03d85e10bf217ec1068b1f0e46332459482e30f0e39cc595904d03d618a48b18b16a3cf2ab407e91e7163600fc6b691daa3cf031c5988aad01fa1c3c594848301061c8c0f5874f06d22c5a8f2c0c716622ab459281d101d62c8416e8d6306760ec26b1caad04f22c941ec82dd01fa3eec58d803f1ac60a8c1528b1f043e30f4618829b1652178431f8e731655031e55680fd018e476e0f58b16907b20f43dcd0c701262c7a1d8c0fd07b209e43dc83b08e1f03ac2fd8f1484470adc18a40c7818e0744556809104462ca42f1851f09061c3c8f38277042e2c6a111c091018e03b43388aad23ca00d41118217043e2c6c23682770bfa20f4664851d23b62caa8f2c129018e03ac55691e70a3214745968b2b23ca10640e880ed01d62ab47dd833b1e462c9c24c8c86a3cf04a404881d101d61cf2063c0ed01b203ac0728aad018e0b9417582df163e2c94590821f1ec207b40f48b19162a2c5c0bc91e123cb2c6c01f82771ada478e19d825ca3c3333c1e48efea3bf01c479d80f105e2473a8eec1011af1476e2cb8df9209947666388aaca3a317ec8ad4b9585ca2cc416c8b21046e2e5269acd350bc2429a8e0c1ed02e134d606391c11642333c69a8b1aa3830b648c351a5843e431c8bd8c82a3170b741758b211662046c2938d8ca30f431c58f4c8382260bbc12f8c710d8e2c544a18b1906b6008c01c805300aa452c591834f164a320c5938b2d090e250c58c810500ca044c046918709462ca428b8409234a1f5c68587cd235a10ac58f84df16f63e6c50d5187965a47042564c8380aa2c9c2f089431632044c19d8e53165e122c0bd808d09422ca42b78163190635fa8bfc25d006205b26d2c1171b4531ce28a840b0981250e8c391d1165237648c58b2f22fe2cb462e8b231b4231cc8a58021003e369458a856f1286097c4dc82ef23af473c5984943937e250a8c3cdd91e7601ac6d08b1b04ea461c5908b2d05de366a8e8cdd900d604440f28f3b0a5e03c417e91d116612da62508b6918bd475629191d38d122cb28e8cd8d239f1a2c59051cd867e364c3c287df0ade35fa6eccb1d02223764598868b164232640468c7116360154135918b165e1a245d8918f89422cb26eccb1d0222463c5908dd916520234250916a9bb309bc8c58b2f22fe2cb462e8b27081211fc2f382db022231c46d080391636452c1078dd8a317394c8c58b2ca31f0bcc088918f0631472e237848f08ce104459351c9881623328e3c2ef16420bf48e2c68b166146fe1778b2105fa46323bcc37d03250d6e0ea81d7162a0d6c592423781ba036406d80d5046e2ab408a91b723122cb211bc211045217ec59485e101e6037401f848304ee01fc73987230e4a)) (q (ReplayFast.packedGroup 6 0x336c685853316620cf4294852116522cb42f78089002e2e241378b2123320c62044c51301ba116440d8088867b04d458b8091046e144c6798b1d00ce14cc59887d91a16037400f8b2b0a5e14945948b2d0bde103c6bd845901132ab42378088848309042998f970eca09047ca8135162e0e946798b1d027204dc0158031067a17847248b290c7a1de41a08b1e8ef3076c11b811f006608541be8fe31a0e064c28d877d0b122cac68784dd0c520a2231ec0c704de09c459091b715590d06770863d1f390cf67cb876504823e5409a8b1703b60e946798b1d027204dc08f8033006240c419e8b2b217a3b8463d8b1f0b121de219ec03304823e5409a8b17012208dc0ed8cf3163a019c09b813920621d043c78f970f761d941d2811f006229dc4138ee1163e1bdc10a837d1cf20a0c354878903260d0419e85ad0caa35f2413c0670c521bdc354863d104d42f603386290c7e209e4138b1ea07f456c5945031a2b62ca4818851b16553e5e1208f95026a2c5c0ed8cf3163a019c0488139026e08dc0698f970a2e14545948b2b1c9242fa7cbc033026e04e41208729026a2c5c0ed8091046e33cc58e80671f2a034c0158025018e144c0788781074a00c45968d9d022a2c84556826d1f2e2ca428d8b2b206217846838b1f0c7e3b82818c6871fff18ec7cec6f70d513e5e72491bb1f1d3e56012802b018e03cc06f80f10a4e2cb2120c0250056031c120878d81e6037c07883578a4a2cb2120cb310f1a3c8c0198dfb16522c8c5648cf3163a17bc0338135162e024411b81db0e82336c1d28139026e007c018833b06ae2d0c12b8ceb0d522c7c107826f1f2e2c6c59085b704823bfa791c51f0a3a470a3c6c6c3166204d458b81db074a33cc58e8067012204e409b8237023e00cc01886a90b7a3b8458f821506fa1e34144862d16563bdc06987650326162463d4ef78066009401580c70a26146428f84d7165a2ca40748de28f1b024411b811f0f1a343c3b2873b0326147c28e8589165232545954ee185423e5414d4cf3a2f633ca2fec5f50bfa1aa26bfc0c702dd31965968ef10236045458c8b21155a05e424190f0846f35fc59882370cf6319416b8edf8062097a6bfcc6505ae00c412e82eb1afe2c926ecc03323a135fe8bb8c6499e700c412e423798ca0b5c018825d18ca08dc59882eb11f108de2998c6505ae00940158031018e03c46bf82a1163e0b8c592825f046e33ca6bfc02b05ae00946328033003e00c452b8d7f1ba3097c6e4c5f31ded35fe019802b004a007c52b8c65027a1bf469ecf9511a20e52632cb1d05ce2c94174919e98bf14cc5984ba182d62c525bdc5190a3e14745968b291656027441443b19632075419d80d51642031c0398179023a2c8c1a78b2523160ec20a9c1dd0e4e019406f91ad163e1c8c3ea8153001a00543f082e705ba2c745908b7b155a3c942f085fb10362ca25bdc21f1906431a3f7c1dd00ca037c0bc883316f61c8c39387d50e9e057400680150fde2cc48b08b290a2e206c8d685e122cd2dee06f88cd892a01f2419c1dd00ca037c0018009000a00fc0ae8b1b0eb2340478f87df0bc2206c59485fb16621fbe28c82eb0fb11fb6592875383ba2c540ed919c8b03031c0b5446584da40fa22dc531018e0bcc79d91b6850b03f40c2807c84430b941424163818e0b5c16f91b71641031e7918aad018e11bc0b18b2901da03645d040c788b62cb406f80c7163a08843a98aac8443116c59682210a2a2cac0b18b2908ca2cbc2518c7c88cb031c58e845b165a07c459281ef162a0cfc0f28b1903d63b7c06f817b0fda34f2110d15d08b62cb406f82211e462ab42328b190b0240c23f6c0d901d60f5c1ec8319164116060638b1d00ce116c59680df0b02074417387d91a42058c594833f04ae004c8f38cfb0f0b05ec59745818122476a232c45b165a037c11080c7163a07446ec81e103be078c5568b15162e3b7c592809105ce0cfc39c8cfb04da2c8c2328b211ffe2cc206fc101020a037a110c5e102c62ca47708aad0b021274593822102c62ca485f845b165a031c58e806703a203ac5958b7b081614e43f887ef0fda1f3c3f187e1119a130417082db163618a458f8b2104320adc14d458182c62ca4076846a844302541104163a062116c5968517018e2c7403381d102c62cbc0f28b19020a07c40f58b25162e3b7c173833f01221f6467d8d0b02f22ab47ce846f09523724593416388b62cb428b80c7163a15bc0b18b191bb2077c0f18aad162e2c94080883282c715bc22d8b2d08f205ec0b187590f7e160222dc0c7163a3c8c556845b164234747918aad12862c646e88b2f1afe1d643c28b1502c62ca4250917e82c705ec0638b1d02c607c4632478588b62c847918aad0f0a031c58e80d903da32645928b1b18e20b9c107802318be094a6e8c45b16423c8c55684ab22a51e163c28d7f8fbe45fc7918aad018e2c7423784ab0942129c5978b29164e179c6bf856f2061116e7918aad12862c640638b1d03a209bc16d810322fe11bc25584a1094e2cbc5948b270bce102485e8dd10f0a1f7c0f7845b0ade2c5262fc5e10bce317c594517f9e463e74556503183de2c527cec0d901193c8e77080fd23d13b860638b1d0ea709c43a94e0b844e0a823a9c0c7163a07440f781f103ca2c543a98b249ba303440638b1d0bce) (ReplayFast.packedGroup 6 0x1f7c3a08cdb01122c742f7811f19f633ac12b826f002e083c5908459163611bc03c8c6915590bd60628b290a3e022458e85ef00ce2c540ec809100ca08dc012802b018e0cec14187410e8633ac66d87df04de095c59080171b3a116423d8b2c8507009401580c70f1902260188283011203945e18b2081130a0c1d680310e720bd417d82ef163e2c94590808905111ce61418ede875b03145948067162a00940158031018e144c28f851716622cb417e8d251b3a0994078811507622ab2141c03105060bec1a0d17704b9063e0338b150122076408f823700ca1d043c1873b0ec239a41d6818f16320f5c0d682048513019c58a809103b2047c11b80650e821e0c39d87611c0e0df46df81ad1cd20f5c1028b1885072c940c580c51652019c58a80250056031c14482fd1f2a0a0c289851701e22cb47788c650236045458c872316422ab43a7836902f20cec6b1428380ce03140c5828905fa3e542f08b1503b202445948065046e009401580c70e821d0c3f087830fbe1c8c141853301e2319423d8459081e2cac73c83b3163e0dec31f900c85133da48a685ff0d4604fa0aac523165904e609d813d0bf903164508aad0f0a178409c833b00ce2c5411b8033004a00ac53b8b1d067e2c945918289018a07540ec815516322c5c29783e71d963c2458f8b21042a09b41298cef0e460d02144ca77163a22845568271006600ac0338b1502720cfc59282370f0a178414488a1155a2b0c19d80c716462e2459083e510522cb406f8fe3163e3b2c58b809119ee1ce4107846f16363eb46434b8991422ab414487850bc208dc01980e504da47142988c8708de38fc39c4ac385e20bdc5908b1f01ca09b47f14a778f0a04e419d80310bf634c48eb48a182720cec0338b15006229dc592833f163a228412e84a1237e2cb253bc8a10f0a009401580c708c646e407882ff05e2475a450c033003e4642144c13900ce2c544508b2d0a322cc41448b1d14970cfc41348a18066144c64380c7093e2b0a3bcc067162a009401580c70ef11e160198dfa8ef3380c08d8b251b1a0cfc58e41398272148c59687658a62460209cc033190e019c23787650eaa1ca43c28aad0ef22c7409c8b2111423bd424d88cd9cda2c9a450c0e521e11e3e24f84991dea357c59342898a32376459841398062031c09c82ef05111de63c28aad0eca1d54394875719b611bc11b877f0ef22c8406481388f0b1284596868f164204e422d91968ef311bc11b82710ef201fa3bfc26d08ca1de600382508ecb019c58a8033018e1de45928765019e07540ec8b19162e04ec09e846d0efe392477891df16611dfe09c8b21006611b4724918c8ecb1de45928067162a047c012802b02ba1d945568ef502f2127c58c8b2d1e1246223bcc067162a047c01281dd02ba1d945568ef502f2127c58c8b2d235604e48c4476784e238fc67547659286128c3c28b188273019c58a8065046e047c019876505e60bbc17882ed16622c745928b1f03ba024c09c87d901be2cb4643849f0bca2d0c66d84a10eae2ab477a8e5a8ecb019c58a8237023e009401580c701e220a48db80f3022e2cb45568b1902f207540ae8cfb0eaa000c39488cc85132dec59885fb04bd0a0e01891e2827334846e78b4281130cec13040778ece1e0c3c787631a42085419f828304a20c0c6df4067806601dc5988139207e022403b8b3105fa2c7403382f9163e007c06d82f31642034c6c9833b1afd034e13691d880cf022403b8b3105fa2c740338135162e0bfc59282f9163e0df410a82f31642039406980ef012208dc08f80330efa348468787610fb20a240c9851b0c521d9209cc08900ee2cc417e8b1d05f22c7c10a82f31642039417f8b2501de04d458b8139026e08dc2f08e49165209bc3bc877f04a501de044868b16420bb41778b1f163a292c3be80770bc2341c68e8271155901de525877d01121a2c59082ef163a019c09a8b1705e22c941768b1f06fa085409b839501a6024411b8f230e7629dc59485ef171234745568077114129de04480ef006611b2525c135162e02243458b2105e22c941768b1f06fa0bbc58e821501a603bc11b811f0066343c3b08289032618a431687658b1213745954341810611bc64340d3811203bc06d8135162e08dc012802b018a074c0ed8b19164a38044a18f0905f62cc45568b21163a09b40698b291fea45bc23785471659034e06391de811300ac01280c7011203c40698b191de229dc5988da52305034e6cf8b2b14ee2cc467980d31e463bdc120c5bd2211034e09a8b1703a609046cf8b2b14ee2cc41a0802b004a031c04480f101e633cc58e8067012208dc08f80330062034c3a0876510063f8c33c8b1f0c52292a120c2411652367c6becb2b0bc242fa120ca7716620d040158025018e022407880f304822c946798b1d026a2c5c11b85ef0a3e35f26cfca7716620d040158025018e022407880f304822c946798b1d026a2c5c11b851d1b3e2ca42f78d7d9c762c640e98d7c9c7703cc4a18ef122fa3fd45564d9f94ee2cc4063824117ab2f545924d7d812233ac19d8d9e94ef0904413c6fd16490d06015808919e618f458e4089868202223c4c52b16550d0606f8356867b38ec591408984822c940448b2306a24592044c51301ba09045928cf3163a019c09a8b17012208dc00f87410fb2))) (q (q (ReplayFast.packedGroup 6 0x342c03486711e76250c58c806b002e031c30183b100a6085c01b85bf0bfe0d7c3638b15199e431c66881d516422c7c59280e523590ec633881630c061a245968c5d137e0bd48d291ce875b0b7c3ec42f58d122cb462e914b1636058c594851f164e11d420484590fae343c08a8f3b018e2c7c8ca82111b1a0bbc2908b2b062a0a8c1104163a3aa3cec035801702c60bd4590826f04ea2c7458d8053042e00dc208841d21990bd60b18f3b018e044c6c68d1d1639058e79d80c702c62c743458b21022636320b1c9431632031c0b181d717a9058e8e78f3b02c601ac06381131b2246dc58f82f1164a0eb419f82f4875b341c3c087bb0efa1f8c0898017018e100c1d98b1706f61eb42c4859b165614748ba883884af095c0d243418a2e11c46e343198d1a317a17ac13d1629092e3b2824b018e3d9a162c0c70a5e0b14177824b1ecd0b162978b2108da00d44dc918c8507031c1258d8c84af0dec737425582f2469a125cf71022e2c6408d8b2d048f2c8c19d8353069e2c543f78b2482e309b416d80e5002e031c3938d2101061dfc77a833b02e108de29a826d05b603942f08cfd21f62caa0c7cb1503ba361a0b2c5b70bb9055e0698aac827b005c2c040d381fa2c640728b2101be2cb40638b2301930fd468a40c585de0d0203cc66705a9019e79d80c71052473a012cb19155a05e401280671642063c06480d100de2c7459180e701ae0cfc7198b1b062a0b147f540259e76031c012807785e63672033c06f00ce2c72012cb19155a2c840128513018e03c40338b1d0dfa0ec4556802502f2358a033c821104d009617e82ff163a20845924017806603145948077162e04ec09e80170a26147c28d8b311656166c7ff84dc802f055c58e80c51652031c00b80df01ca0a0c5968b2101de1de417982ed0b562cc458f85ef16863f4c0b24017818a2ca40338b1502ae2c7403b8b17004a00ac00b81d503ba2c6459289430dfa2ab459880791b362cb48b78b211e0a0fac7c5407981b603bc63a83c3033a402200bc157163a031459480d3164a005c17882f705fe2c8458f8b31012608542f7826f1f31005e00b8079048e2cc200bc067162a055c58e801716460cec0698b25018a2ca403b8b1700ca08dc063873b1a1e095412b824b04de2c841f28ecb07aa2c7c1bd8d4505460c4a12bc157163a01dc58b8067162a019411b80311fc633dc58f820f0712329c7658b1b1dfe0a8c1eb8cd7164109562f7919e802f034c5928017233d034e0628b2900ce2c540ab8b1d067e034c00b8b3100f214cc2f3823702ae2c74015863d19d5005e0698157163a01dc58b80c51652019c58a8065046e00942f782470fb233ac6858d2104de095c5908017041e369c22c8b1b165a11f464c8aac848f03145948157163a17bc3388077162e00cc049809510e62c7c595852b0b361374320903281a7055c58e8077162e0314594803301de034c0498095163e2cac17c859b09ba2cc432085ef206621ca069c2471642036c0ab8b1d00ce2c540328237003e1f64690825516620be458f80d31b2509560628b29046e17bc1378254848f055c58e80c51652019c58a8065046e0bcc1768b31163e17bc04982471685055e8e3815682cb01dc58b80c5165216242cd88351655055e03b8b17027a04ec0338b15046e047c018828302ae05945988dc900f2099419d8d1b05130774413416582ae0bd40628b2900ce2c5408f8031075a2ab423e8edf0bc211743ed875504ba0cec0b288f882af0bd403b8b17018a2ca40338b15046e00c418c815709862cc41d68aad02f22c6419e8b2b05121c52261c077162e04f409d80311ba10c6617a828300ee2c5c09e813b00ce2c5411b811f00620c645568943163207541d68b311b9201e4132833b19f50eb6033803104ba320c8c1431980ce2c541418237023e00c418c873d03ba2c940188340867b14ac848431980ee2c5c0638095165614ac2cd85aa85eb0a0c03b8b1700ce2c5411b811f004a00ac01880c7165a366c2928b1901e2075408a8aad02f216ac2cd8b2b012a1cf2144c5e104bd064e8e3825c831f0cf4592407980ee2c5c01980310126025458f80791655022631f8cf8802317bc137801080f314b431f82a103461372008ce850022117a03bc07700f22cc40448b1d00ce2c540ec8091018a2ca411b811f004a00ac06382f31f2a063c07891b7022e046c5568b19165a05e428b8a4b19f5063e03c8c5e80ef019c58a8089163a01dc19f818e80ef2c8403b818f964a01e48cf407780ee039403c8b3101122c740338b1503b202440628b2900ca08dc01880c703261cec144818f0fc62c7c1bd8533054218a431f8b2b081e39342614193818a2ca40338b15004a00ac06385130a2e03c459681151de22ab44108b1880ef039403c8b3101122c740338b1503b203145948237023e00cc07782ff05f22c9458f833f06fa01dc14481930a361624595868109b901e68e7807901de03145948089163a019c58a81d9023e031c17682f1163e2c941be833f105e1df43b08e4d032501e614191cf00ce2c540448b1d00f22c8c19f8b25018a2ca428f81d9046e024403287430fbe1d04401873b0ec20bd42f7811f0066031c1f283d506f619e40c986290b12330c55683191c5a037459684dd1af62caa03cc0c51652147c0338b1503b208dc04880650e86) (ReplayFast.packedGroup 6 0x124c0c28082802301b40b48b2d00222ca4038807f027a2c540ee81d9164a2c5c04c8e01231901b60b48b2d00da0044594807f02ae2c7416d8163155a09b40728171164e01042448d791c7e02546be4171846e2c7c04d806d00222ca4038807f02ae2c7416d8163155a09b40728063018e10440b887d9012a2cac29480f105f22cc412585e11c7e09562378c7c8497055c58e85e510e505c60088b2902e2321c0b48b2d00222ca403f8531231908de0b48b2d00da0044594807f02ae2c7416d8163155a09b4072806301263f8c3ec85e10e4e063c593841102e23e3c8c6417182c62ab403f8157163a09b40b48b2d0e4e063c5938011165211bc24d8170831f0104244918482d301b40088b2900e201fc0ab8b1d05b6058c556826d01ca018c063852302d23cec07882f9163e024c0c787d91fc61c9c2f08e6d18c22c9a0c7c16900222ca40388523018e3cec07882ff0fd905560ea8b1880db0044594807100fe055c58e82db02c62ab413680e5018e144c09e806d031e3bd45928ee7163e092c5968155046e2cc46308b27008201ec3918cef0bca341a125c07f02ae2c7416d80e502c62ab4136813d00da063c5928011165201c428c851516622cac04e8e00846f031c0088b2900e20554598851d1656144c03f8157163a0b6c0728163155a09b409e806d031e2c947738b1f0bc2341c63e8cef0e461e3a0aac07f02ae2c7416d80e502c62ab4136813d00da063c5928011165201c479d8e0080db3574598813d162a033c0088b2900fe03940b18fe1164e01b4596849f004a3384780406d82c62ab40678011165201fc0ab8b1d0a2a12245958237217d004600b80c700da033c008406d82c62ab403f80e502ae2c7416d826d0bce09ba008c16b00da2cb403f8157163a0b6c0b18aad04da039458a8b23002217840aa8b3104de20fc595802500da2cb419e9157039a33620aac163155a01fc0ab8b1d00da2cb416d826d01ca3fd42378c6a80232c5403f8157163a0b6c0b18aad04da03940318155166217bc28f801110e633dc67587e1000e056489a415580da2cb403f8157163a0b6c0b18aad04da039429385e7090620fc5958849163e341c6778723010639b477a8b27094a150a036c07f02ae2c7416d8163155a09b407280c722de0c6423e85171662055458f809b05f203c40368b150512210c10ac0630fc21f646bc8ddb0e463484003808302b209420aac157163a058c556807f22de2cc44138157163a0854049851702c62ab403f82db04da03940318017018e1d4c3ec8d2102aa09420abc15705fa05a6598868b00fd055e0ab8b2d00de031c2928f3b01e1055e03f8301231101fe03f8b2082ab0cec19f915e81cf091c58c40df88fa4612069d1bd163101fe0b18aad1e7601fc2f080d3163a0a0c06f8b290bc6317a06fc2ef02c62ab4125815481a701fc79d80c70bca179c5988b2901930bcc167407f82c62ab403f806f163a09c44298b2300fe03240738d4e8193058c556806f163a09c40388b2900da034c58a8017018e2c9443d82e703ba09bc3038517237a2c8c59680c9163101fe79d8163155a005c063807f04e209dc58e8b1b164636341778ccf042e0d54289834b01a63b5c593852f1652399412a8c67163101fe0b48b311e76058c55680c700fe037c58e860305d20d7c6c880f1163e055c1788d07164a33bc3918357010604f458a8ef503ba0cfc6ae876686af058c556848f092e2c9c111cfe1165d037e03f816916623cec0638d8d04462ca48a6835702c62ab42418f3b002e037c1d88b1b199e085c3638ed7164e0d0402087df0e5a4612111c2ef1e76031c1ad407f9e76058c55680c700fe2c7414182ef1e3e2c6c11183b1165220a41258b2c8767332412f43b182c62ab401f8e730f1101fe0b48b3102c62ab406382e906be364458f81571a0e33bc391807f1652147c137407f82c62ab48e58163155a020c03f8041027a2c9c77a84110936119a1afc2e91e76058c55680c701de144c111826f16520d6e41491d284df120c384422382c6055a0b4cf3b06b5058e8dc816306be2c820b1d1b902d217841118b2902c62cc479d806b002e031c3478b2d0a4e31740788b2705fa0be417f8475163a2c7c5928e5304de0ec20b4d1b904462ca40b48b1d0bce058c5988f3b00d6005c063835f16421a3c1378b2d0a4e31740788b2705f20bfc23a8b1f164a394c1d8cb2f239a2e821afc16316623cec035835b818e0bcc63c405580aa31c20b4c2231652058c5988f3b00d6031c17e89b9237203c42938b2d02d21a3c8b1422382c62cc422d8b21044604548b542f580a63522111c1631662116c59085311e76250c58c806b018e03c416b82fd05f20bfc58e8b1f164a09bc10a82230bc2094c6908797176a2c6c347918f0e7d088e0b18b3108b62c84111916a82c7058c2f085e31652474c111c11516d1058e0b18689165a31747298b2f05ea2c741118b1b04d62ec2111c689165a058c594851f18ba2c9c23a840908b21f7466d82f5163a04543458b2104462c7c68e8d0684470bb411142f586be21cc0b18b290a3e1a245968c5d164e11d420484590fbe0454034894316323c9458f82e507620d6c3a180e516420bbc78f825f05ea3a8418a43b19e4a2c7c7b88ed916420b2c58d8275054a24021afc1631652147c3448b2d18ba2c9c23a840908b2)) (q (ReplayFast.packedGroup 6 0x199c1498648819b00dc2e282970197133c70e40c781ae0d0c08c90830a190316332866d003501fe28480758a1e01c608780ba80db19b44c540678d4a1a741b1403985fe3c1a012c1030759005e1cf840080230144717400f947a312a006c05b18ad001626486651cd5000e002833b004a2c7409e8b15000600440068ccf16362e548c3400d800a0cec0128b1d027a2c540b18aad001e2c640bc800301a200440798b21023a0b7c16c800d16622c7c5948c311a6a17842fc8b2b1cca3e6c8b64005804a2c7409e8b1502c62ab40078b1902f2000c00880f3002e001459082d905ba003458f8b251652087c24190f100ce1c8c6ca8b16800b009458e8003027a2c54008806d164a001458f8b951636085c062400580da2c940128b1d000a04f458a8163155a003c58c8179002203cc00b821f00ce2c5c6b68039007e2c6c15b823c80db004408d8b2d004a2c74002813d162a058c556800f163205e400180d1019a03cc1758833166201ec39181531f9d019e7858b5b194d0096591813d162a058c556800f163205e400880f3004a2c6c01f800305ce2c9416d8b2107ca0b8458f8005002e0c4c15c836f067635b458b81cf1e15009600182e7164a0b6c59083e505c246d2002c00302c62ab40028b1d05b60b9c170826916422c9458f8b1b16460f948d94005801e2c64001801101aa058c55680c7000a2c9416e918b16422cb41238074801f000c008811716420b7459282df233d003600182dd164a0b6458f82df16620b6c58e91771879000e00880d7000600348d58ef0801b000c0b18025002204740078b29027a2c5406d80670019009600180cf027a2c5400880f301ba036c06a8163155a031c08d811716f62cb458c8b31004a05e458e86fd164a18f43034025801e2ca40b18aad0a322cc42fd82c4801f04f458a801102c6145c28f8b2d1de200360128b308007003c0388b1d000600168bb8163155a3344826400380e22c74007813d162a058c556800302f22c8c58c834f1b85000e09e8b15000a05540078071163a000c0368b21002246847784005801e01c458e8003027a2c5400880f302c62ab40318cf5000a00fc67d8b1b067605c2001c13d162a004407980db02c62ab400b80c7012602440658003001a2c7c58b807b043e0e247858723194e40343a7866702ba2d6c8288de680e3004409e8b1502c62ab4038817916323bc408b918880e3003c09e8b15002203cc03883d700fe1ca40698775163207540fe407f80fe00440798163155a01ec072800301bd034e1f38b2280e301c4590807f001e034c06f8011027a2c540ea8b191de2468400740e5802204f458a81d516323bc40798163155a404c0418b2722fa124c1118b2881bf01c4590807f027a2c5400880f301ba058c55680630fc21f6467a89930e463484003808304a611bc22a85e108d62ca2069c13d162a00440798163155a024c04880cb163e2c5c59d8ce480e301fc007813d162a00440798163155a045c58c81d519ca2c8c19d83e500da024c048917080db04f458a8011022e2c640ea811b165a03cc06e8163155a018c3f08cf50e460104041806d00e22c9a03fc01101ba036c06a863c80e311f45978e7d1651003e09e8b15002203cc0b18aad164a07740078b21022e2c640bc807100fe2c72038c13d162a058c5568011001e2c8408b8b1900e2333c58d883d00eb058c5568ccf2099003e0388163155a003c139826d02ae2c6c10b8b1c801f00440798163155a018c09e8b15164a077400787d91a4234043f0876f0e4601c406e80d3164e039458e833f0c0e33ac3bf81690bc201d406f8dd3165103960388163155a039401f8b1b02e3085c0c940e580e204f458a8b2503ba058c5568063002203cc00787e10e46036c00b80c719ea46f458c8ef11f7608dc58d40d382c62ab402080d2801f01c4592813d162a004406d80d7002e024c04a8003001e2c7c59580e5163608648418b2702ae034c3918cef02e23eec58e4171867e09420abc01101b6058c556826d04ba2c72069c01101e6058c5568017018e063c03d8ef101a50396038813d162a2c940b18aad04e6039458e833f109d03963dc8071827a2c5459281dd002203cc06b8163155a005c19d8071163a055c0498095001a2c7c595821f02e22c9c8418b1b01ca2cb4778811b16322c840bc821481cb0254595801101222c5c0b1853501ca0cf408e423782c62ab4139801101e6395a10ac15d19c6435a0b8c157001a000c19d813d162a077400880f302c62ab40b88b210236045c5968b19091205e4790807c82e3055c0488b17001a0cec09e8b1503ba00440b18aad002e031c3478ef1163205e41ec815d1a7e1d5c0d6878304ad055e19d813d162a077400880f302c62ab403187e10fb21c8c3b78d0102d203940ab88cd164105a609e8b1503ba00440798163155a018c00b80c7165a3bc408d8b1916420da41ec8e69162e46c45c74157827a2c540ee8163155a004407980d701aa005c0728b2116460d2c1aa80e7163600fc13984951af1039e10b8ed681cb00440b18aad022e039a038c13d162a2c940ee801101e6058c556807100ff09c43034071867604f458a8b2503ba004407980dd02c62ab477a817916323bc408b8b2104da01c45938e7d165211f410a8003001e38c423240718082063c2448d790e46003c677825080db) (ReplayFast.packedGroup 6 0x28fc51b8b051f821de42da8f7d0aee276c45684db0c0a42b40a0855a946b2e3c3c286d7172a1af47e09067159228d45138a3b126e276c456824d02b22a2a51ac3970e061bac331826f0c26186c51a4b95971e0e5c38186d7172a28fc5b4800e972b2e3c1cb87030dae003c5b4860f14752e3e36d8a00971b199c375441f8b0e32ea20ac28f01722e3420a841f1cc12e36428839b106600dc1c48e9497133a340e74b7b8db231325b7c117201d278e4f1816a96af110c0b2465d8cba2d5a329c6531e791e3e334878e89b7056418f84da96d3198c3754b658cd6314a5b1c66718a52d5e36c8ffa96870e8405c866d05a92cf614b83929677017c5d74b398d520e2c8704581872e0eec34c8580966b0f1422a4b338d4a1a843538605191a4532124c249068d2cc633d8c80965f19a42248fd484c32cac1304b2d8b72333421d85dc965716ec10b85d892c341d44b0418d831a261a51cc099202124e649c8617147124e66528a390c3624e2045c5f50115058e2cd81628b2f165c2958bb682c7058c10ac2150f5918b631688529653145427285391a6e029a593cc350ad52c865908c12964b01a428f8d0c963b2e9458e8b9e9647012c2164b1d8d1a2ea249ac6a3126917d60298c7101b63c5458e82170bea17cc86645f58bea43140298c7101b63c5410b8d5b048517d60298c7101b63c5458e82170bea4332590cc110ade2e7a58fc903060e24aa58ec053042e110c1214b1b819e14b474b496580b2090a2e2c6670b8a0a44322495f87320a4c6c24215842a0e5243bc52d1db51c6604d8fec8c6f0364076854689a30eec1b4c397071909b66aa836a80d701ac0288876830f25dc448896512be061c46941e38b86134c32540e381c6044466c40e3831609b41b480e30c6e41440f190c289872dbc00140e3831601ac088826d06d2038c04e803909861c6432243698b3e1a8c37e864a81c7038c268859f1c021a8c325426d822201ac04d836909a2167c70086a304da190c38cc6e90cce1c646b088ba94b310c452c407b807a03f40bf807a85b3024c16c87d89633046c2a34b178af228ca58ac7030776005a3b4c6af0ed206ea565c29320812b0e05c866d09cd197e32f89910caa29d2556c1931ff129ee32c883091f31a8c2a9855511f2137253cc55702a129de30d88ce949744343518d2c87bb062c1ee4a3d874223c250cc6ad0cae3cba4e6c1eb035126c66e58e2c8f6319ec73543dd8f620f724c9c5b70d51262e015815092f703d479949438db60e9c6b94935827e2372499c6a506522eb2487c2e705c62fca47dc137238123e633d8df88fdf074c3f747158b7a1c523c6c5c70f1911960e984648997132c8a148cd81f24362464c39916711fa61cf87e88563195415848a18a523b9243dc0eb1ef521ce28d8fc890a71384639474382361d0a1b4c06b06d1213e08d8e149093078468a484381ea434a41fc03b21ed20f60d790568513070c144483989563f720f3c6631c2d06ae0f381aa906b043c899433980d60ce20bbc12102ed20ce1cd8b56905f1afc300424f82e6093a407c6af101d20a61cb8a18904f0c9c84540ab815640622adc4110ab520860858e7a903f042c5b241698b3605a2401c05d196d1fbe07b91488fdb054402f8eb68fbf076487547dd854e43b23ddc05b082613f422847b985f218fc74747b38d3e36b23cbc14f029a23723c7c43f0a110bee17d82628ecf1de43b389cc8ef340ec3bc4323874e0c8a3c6c01b0f1319b47bc47858d4e166464d47818b0a32fa191c32319651dfe0a08f1a8ef326c4313890e8ecf189448747658aa641b46e6475b8cb6207a3a9c8c90c2623a23a1c5270a8d1d06267873d8dca1bc432347398142169462182b48e2b19ec735864b0cce311a384c6c5167919e61cd819f1175100e2018b33166918f608b820887670ecc47d418782b2061a1d9c63d1e6e186c4bd83b30e0a1afc3678563137d18f631e86c10e0232847e086cf11f63d941898adf0696157c354463d8d4a1a8c47d861b12f621541d9c61312f90d9e1b2836705f60eca303cbc7172e05e457945f985f609922f7ccc91371171e3328f788b030eec22a41658cc605922a1c703072e4482261c0cb0d4642a2249c0670c0111ae0e781c7073630a2233c1d503f106060c08ee888cb05fc77d445d8326171c6568f7488b710fc87f44558e060ffc1fe841d9fa21bfa201c09f16662e341558b9a876303ec01d8e751af50eb67208c8686ff0bec70442f5856e0bd21b4c1111ec10d7e13b85cb01023f0c216435b8302432466f8ee886af048c6e0435581da3c4a18cc1cb00ae0722174c05d00b20732170c6310f660dfa16dc66720790b3e2eb8e170b72139a162cea5179d0ae609781a68513042c141c0570179061e0a281870eb63d12139c64905a614b47c4426f84de182c308893284df24d430c8950801f3594007426d8cca3f32134c03505320a7c17c88c684af011c07b81b11dda0642128c3891ff9022e029808a8497199c149839905a5091e1dd8ed2846f112c2b542238742072210acfe70719064e019802302a1063e04e852b1e0505c60ef910e82d307ac7234163864a2d8a0abc9b90c89055636081539f260d92073ca7914f6409a037c06f01cd04f608d8c6a81cb2b2c5de40df863e3d2a06bcdb10665034e33585dc81a3159c252856a819f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30c68568259182716d42278bb097af112429f475d9e221d742a245bb803e113c5eb84479e923cec2eb86a30d3a2e820abcf2502ad097e79d84471326175a033c5bb04be019a608c55d0d512f5e79d85df0bb22f562278992979f112475c910c979b10cc46c4bc58a562f0a22ec45d21d12f0e2a98bd6977b1cf435441678d8e0d8c1b2825b02ce35c25dac46117631cf44ca4baf888a12dc028856c8beb17d425843c987a203c21e3c3c7079203c25d6c41121552ea61928faf02a634f24b2c6030c0214bc7f942d1859a25941684ba5a1fa159a5d0c8030ad52e7e29183ac973707c40784aed8c2e2bb25c7c5331efd1ce629982f301e11986330873889271b1c17882f309252e267c9836a9707096476344ff8a6613fa5afc6850d0603c259ac14d006d2c9e0a68850877f0efc0784b1591a61aa2576c62512912b461cc9034836f06dc15a4aad87422a8605c81ca8c3f050430f4a9f955a286a14fc227053d2a768688850952f09fc78c4a95a1e61bfa547c6c311ba1aa2545c67b15152a3613f8e86827f04fc11b80368b4b239c2d28a209517231c643911c9513016c7644a8787761c0c10081ff150e06f464d8ae10d421c6437f4a878ace1a7c4d642c7962a0eec57c82c721c60c3e0cb830e950b08040ff8c750e32067c57042c787760b1c1608b15037e2b82541c703040207fc1f38ed31fae03c253ecaed14fa2f140be8b8294fb2bb45684a579cba0ffa20ec70307d61072523cadf04dd28e67fe81c8946f0f9c650497192e20cbc7224a3597120732278c4f10dfd288e19283cb21363e4c8a74a0f89b628b24ecc97108a1105e1d0841693a736a416649c5a28a0eb24d7cc29039126b61dd8703189e1bfa428c851164d1c664288718934f214451c49a190a22cd249ac85112691606428858090072144401441d90a21072499c85112651e5e428879688ab214422a418f90a2063a46ec85111b90036428800c80ef214403b403990a200e227fc85109fd26564288a469327214474f498d90a244024bec8512125131642884c4861f214418743c590a20f124b7c8511a4924de4288fd090672144419434590a20d122e7c8510b9d23a64288c56876f21441db48d990a22632469c851138915fe428857e81d3214407448ad90a2295a271c85109c522ae4288bcc889b2144226444790a2111a454c8511ec122964288d9091472144782489990a23b9a448c8511df122064288e82900f21446cd47ed90a238023bcc8511c051da64288da68e8321446ce40f190a203c201bc851006d1cf64288c348dbb07d41ef4695972a3a5a348c66d191519e642880b916b23f2c8118d0303990f6e1ed827b06023d62150c2a119f20bdc37f461f874202e481181cd0972427a30ec6652249136e30d8930882f19b405c82d2876744741208c630e29093e2de867b0c9509161498807019d078e2278f6b0ad5030e0618f57030f015c2b540e781ce0e2485440e78cca133c37e8646819b28dc5c78553019a007c54380e70e021af42d48a3502d6061c19283cb20d20dac79585bd21dd061e51b83b3171e154c2b580cd00b6078c47389ab0ef20ecc5c78a37019a154c2b5844f089641b402d81e3040a32ec2bb8a870496061c122801f0b5205ac0a28a830d22187a122c8a31102226430e88a883c70e6c75840e7946e0ecc20f40cd950e214451b8553076632ec79c8b8f019a16dc7288a570d521af42c340cd971e28dc2a98f39076615ac0f18cbb0aee1de426d80cd006a101c21b84130ab6105c33c8f570b3e3e4c10285870e021af48348a3504ca14fc12280e7049e061c34a823514591a5630589ac830f25bc448818703ea234a127ca8514fa2a7c54e8a9715422a3c544851b09ca093a30ec23516be29f405088a481cf1de41028a370aa60ecc2b58f57141e22ac4be88e9135e051407340cd90a2114485481a30199078e42886c30b7a19ec354832b065a295c62b81e30716167a26dc66705263a6c39e8741082611421d9ca370c3a05043bc8b8f0fda158c456820509b6017402b8a8702ca3d7c12583b3114e2834073c6df0dba1a4446c89a7014207d407346918dbe1b744738a2d144202840fa82350ed1136e3bc8a370c3a22b410287ed0aee2e3c35e81410aa6264c3548151034604b42cf8a870c820e541e588a70d2a1a4449b89d31342136c505493793b226544d488d902b224da4ecc6950d22288c26d89d893270cb40a848ad90a218743f68577146e1af438081411e72154c5c786d70d2a1a441cd819f1a5e05340a7878d2136264c3548a5709a622b4513876709b6276a4c9cf39172a42923f6c851146e154c5c7856500be1fb41cd819f1a5e410c209832b15151fb651b85530aca017c5c7861d0d7a2a1c4c9859f03461fb24c9c8510aa6159479c8413099e295c4c99076950f1b5c518461d90a2187451b8f390aa62e3c2c3856500be104c52b8a870736067c5459042950f214451b8f390aa6161c2b2805f171e18742098a57162e1de436b8205152a239c51884cf20ee16dc35486c51a562a34543861e8c3b28dc2a98b8f0c3a167c0d185870fd92e564288db49517214427183930df6089a543c1f5114d28fe33d8e88946f1b645154a35879a1a0437f493783ea2a1a3bcc6d914562e3c1dd8a350dae1c0c36186ff0cf6289c7eb87850d2a1a4449b86250c36) (ReplayFast.packedGroup 6 0x254235cc6b913d21adc4fb46b98d721aec52e43039d5e0c0a130c66304c1224e449857d130925064a0857d111533960f3820e99c71a2c158437f86fe09024c4c65713110ae614982b88c9f193c80345a39eee143a162c5a3058932de01080ba94eb32dc53a4b278c92190c3408efc90971b146aa83648bf3212c7d2426584ca17e45934b85940a0e9c4f84b6190f60a6256ac4451d652aee55d8b6115aa05d45c24b17962e229a670c4e700ae01c405d850901ba40da5a9c17916a52db62618b6c994b1bdc851864298cf319c1c749e7972a329401b471393ce14221bfc5bd0cf61b0c623864506fe1c4a66fc60f13e5262632d898899af1b0c66b4c9d993a23c215cc39303d20ae266dc0eb053607a22efd00d0bbd335e2de8ee3188e18020f4c38d03d20e4a201c40302ea2aca668c65b0cae264218bcdcb062d32de503827f132132b6825850e994b09a46464c2d985a28ca288c6650a2132760fa8a1c949f196432b8a4e991b133470e4c8385960b543338e0a85df0bbc7be493b852a269a29bc5371275019e2da806698f3148c2a34c3d911e30f448d4c6982b2100a633cf9306c12c5e29b88ae8af7319c5794579962e15e42bd417d980605f45cb4c1f98d217942f38c1e98d32ff42f18c0498cf2ff423e8c0098c30be414c4c5f8c8a191c04e8b94989b036c075820293bb0adc4ee4c4b9aea080a621c03d0076000a2bdc8bf0af6296a61ec159128930d60ac89f0979304642a24bc585e61a1a370cc8920550c0e7da8697089219a472884e700b2214489e80bb01ba043c26e8ca2836f1b846a18303045a06da265c3250996234a5decb43082e0bb47054b2785fa1bfa535d0bf0a11298e7da8449227a08ec4284a4981b63b8236fc54d0dbd279e85f84ae93cb154c524494b80ba2fc249ecb5916862dbc20b49158886161a47dc08d1bd23d9464e48ef829e05344c948e99f9623a403648b9815a03c244dc16d02de04dc531489191de411450b46b581ea1ad20d0c02b0341124e17784928fbb03d43ee4699820a1a62226c86b089909161cc824490db0464578486b8b7231a21acc35911f5211e2aa884690d30e2485c42ad8d5e0ab2139c2730c8905561b68154858b1b6c162479f80c633d2063c0af018d0d7e031886a807f00fc1af46b5808e38820bbc03d02ed0b3e33482ce81bf1ad406f43b189ca0ec21abc18306ad1df608191ae8ebb199c5e447178216441a36fc6af1d451a6628b90ba8d271b6c3cf44c58d32131202fc023016e017c27344d797862f1426b45df99f2180a2ddc6c311ba2ef22d9c3cf079a22422a7cf3b08863d242dd8b27006d0b9e3ae84b11b4244e2129c3bb1529083e312820f01162452107c617041e1b5c2ef8a6a841f185c30786250bbe173445c86b50d96208c35589c110d221b45358a55063e30dc7ef804902861e9c0ac8cb3068e083c17382530efa1c2c2d9854f0e2d11862df84610862156487c45df8c4a183c2ef893d0d261b5c36f89e70ecd1a4e2ef894b088640bc3078625127a30d42bb86931d6e226c4f24c358bbe18944a58443137e08a461b89089297183c312894a927b193c4ab902f12792e863618ba098631b9437382cc86370b0c18d4bcf8c1e440a5d0c6850c01279e2ef84430c4a022c48a894d0dae2792216c669179d006600c87d30859279635586e3212a0c7c3d28577187a0cca499c8ef0b462982359c6b30d6a27922c9c43d0a21138e301900b0c0241842c941a1873200cc00f84c509c60a2c0d080f08f17127c21146b18d621e2a441c861216612ca3d9c4630b551e2e35986b513cd1c261d0819b1066073464881c9015a0fb47c588a88beb112462145df8c4617463128930888f2f0c65d43e98f163f6a174c6c91271022e57686c50116198c0f384431861022e57686c91e762e84221808b0cd63a846a085df0bae24cc11d86a313260ba41e08c3485d31a8c2b58067025a0de412cc7031899022e5768ba108861b2462f808b04b20f041e883d31e2a1b146738ccd06f205ac3d983e884b3317c22186c519ce333412c86e50ba2318435383e884b3317c6738443088d022e3648aed1742317c22186c50b6a35043748ce70bea312c1e083d307961a9c1bc89e318521c2412c808b1a3208f402c82e9040a29cc55e88828beb35048178c5f08861b1479d8ce718ce312c83686a70be9317e22189bf18be176c1e086a3186b0de4033856a97431b145768ba10cd630c66188c3497432bb43628c3518622e842ea85b5199a42b468c856d0d92161a618c5b51e763d2461885d697432e845764c118cd63a8460985d68ba7174c6084ba1974230d2634c4390e3913568208df50cfe1352630c6c518c117d62da86c50dca175437f86830b5603640f78545225645842fa426d8d8a09b2633c6c50cd6339c666823d11a609641364c6580b201740e74c61952a313407589e298bf116c71486c50bb6177c35186a50dca2a5462680eb01de3e4c85b85aa98af16d47d1841121590d9e3128366989b1b1454a86ff05fa0daa609c43b1825312e2da89bf0bae445c1f44c3d845230f2621c669165e43fc0a68446987b176c351856486cf183c48641ed8e3a2cbc033c69d0d4a1a8c1b3812d02d603ac0f68066986b188c68945f58bea176a5d0c5b50d8e3cec4df844f087642bc5d843e99e762e821f0c3e107d1)) (q (ReplayFast.packedGroup 6 0x100e2928b9a8007100c0018b6c804300847134093812638324c9c993090611ec56e499397ba125456d471d93261c724ccc3b5003525a611f8d31072e3cfa472c96913310ed61cb8ec5052e0c948898cdf076a27fc36288e493ff0ed41cb832518cd26460a7873c92d326444b4908712c5275e6bb8e90932325544b489908ebb0e7c7a64273852e0a3c00d40cb8cd616dc3e2829302ca09cc065875c935316d435f90ad1f7603bc17e8c87205125de1b68bd4925f1c045b248e5872e1d6a32ac65504fe3a2c3d748d18e02314a0dbc1b7144a184c497475b864a299c5c441b7941e26a40db86c70b6a310c341867b0eb6239419283cb075a215430288d11a7a344c7fb48e592ee310c33d8a2713fe24bc42fc30517091d6e0db85b510be30420dbcd7312ee24bc6b88a29036e282c4d4822d13ae425c3d087930eb609ec35f87050d9e0c142da8c430d0619ec5138b8513fe134459990ab1cfa33342ed41b792ee24bc182865b13ae310c06689a90d5e08b484b88090f421e943ce89ff0f261b8c3e1867b003606dc4724d73925e19ac2da8c430bae3a843128a290d7e284c62b4d718c4a24ba621cc43125d32060778e7c9887283c640862514512e1611682b11b6229024b9cb85143924a623e8c4286130c24494830512e501be2aa869f0d4640ec85685570d4e1b3c2b686e500de3f6211dc23b047200da621cc4300f935b607e80829acb0bf48778dc906962cca6b1c069012a146c3ec4d5d8682182c2154c398e0a005a59bc01b05392b66030844317e12b2e56c8475091e2b6a187c3bb061e23223d1c6692035039e1cc80e70b6e2b2c1499017191a13144568ea9166e30e43d1422f845e246a4e2c9c5190d356e3578fe490771454270883a9a9f00f47394bcb808201f489680fd17952f667208dfa95b32f642418ad89a8b03bc6c04d43892a11ec5834d418c7a03ac69c4d3f9f1640aa66dccdb034e41ea69bc2f10ff92e2e17d90a70ff92d9e5b38add02ea2e2a473c8e703ea283244ec6c5078221ba44bc89d112d27be34f89ee96df157c2b084ae86130c2418388fe80eb01d429f42d385a62dbc16a4cb98b0a32e257dcafb13721ff266fcf2515f60e322adc55b07fd335e750803704761132656c6a3202a1cf2606c70118a902ee05d801f00b211325eac39f1a0d2e962a9906d21410aa61548c0c96e72f544774157842e055a0a9c32502a60e3a4bec3992135156e6c783fc86531a9c1938329174a159c4be8150898732b429f40038006130c1558b728327064c2ad484b80620c9c4254155864a0ed40aa905a998b064c4234c5f8dca1ba42024bcd971e16aa59dc14f167615aa0c4c8bd0311108e266842295ab053c56a49ef8d461a9c4f74ba9899a408a549c59111b2112c0a7856c94f30c94438412b864a29e41cc812b07962a5215cc399057129e619283cb10e106861e381a094d31ba42734a53864e00c43628cc91a69192636283cb175100e662f86490a5a00e2013c28f004d25f65e6897c948732f453c8eba945b0e6c332907f145a133a218c665099a10c42844a2d8cca10dc2668508888302d422042918522105a4efc563039d26d60cd839292bf133401b48eb8a7a3312463c66519f922c60a7869a89ff1c0c1cf83bb046604ac27f86fe9123191c401430f861e257a3bfc8c71dc60a5c01b4647806a40822d9c7af0efe3a4a267c8911065132611f8d30888f133c223424ba24e431c12041e98cca0e64149824b016e02c46468097115a13140f485b319d613243234891852e13122ffc67b0b7a17fa122c67b19ad039e26780cf048a1a8c07345ad8066069a06fc08b19f6185c1b988eb136a277c52180df11610dce045861719f634dc69f83730b5a1b6453045ad99f6185c359820f20de19645298a2d13da29842a68b990b5a183c534911d0cf6337a1b9cd3f19f634c430b86b320de19643648d4106e608144488a929a831aac40e9079195e41c44f64d3f99f63b0269bccfb0c2e29524cac5bd1329337e2ff8c630dca1ec22bec08b19bd037e2be80de8cf30e8433c461d8b7a1872646c5c3191907b622481ec82cf0ca40b34a858a662a1209fc847027d2a7e2958a9e9a6b0f0413644158136105201fc48f007d095e0e982569a6333ec677c7030d92022c107895919de1b0c33d90c70dfe093c8914d2f9efe1b141e0839d226e3b14192905b05163fdc8798d259b922e22690c31f0642244a434cf7f0d8a0e5c762886920b50c3e149824515c22b44296830e856b0c1415a4d1d85fe100268dd1451eed346679c85531329344e1cd90989a1f323c38c4b89864a2e241c74b2981f62ca2686c5970c8526be4d7856a91df1a8c477856a89af135c759486f90de35541b04d0787821b1422a4709915a236401b85630e11340e364837499fb1c0c62844d78326135a139c399052609ca3aec75d00b6092a533cf2514cd33ee714820e99f3392458fc3e90962283a4fbc9f7163d33de43d829c9127224c4c7424f8b2e093a67ac67b208133ce89f8cea87930f4c1e449419282253a4fbc30913ed33be120895c99d71a0433f80f094bb186c49f431b80b20c6a3d9c6c30cf61bfc2318dd68bff1b0c37f85ff03e21eca150c2270541281e38183c31fad27de1828974926b249430d8a068e2b1a9449a44638cf616f4231852b0e2a40ca4c2c5af0b62) (ReplayFast.packedGroup 6 0x56c09b8d548c0f24b40ad86a50d4203644f1860683f307e40be429982b6036c06a82a305560a9c5f08bf30436018445682988a3f162428f451182b61a9435086a701b60a8c15385108a3f23545ff451196722fca259caf3022a210c6b68b49021a1ffa0fcc17510d5056e43b80d501ba036c0ad851e830b14545ff415b91062bcc01d815b1806045403d8c01050a061439287290e5a1cc43ba87f30fde2ee42598bfb03f2137c272851083f3045403d8c0101e603647f880a50a722dc428a81f88967220c579815b180600ec08a82850e5a1fcc392873100f6300406c84ef1ad620ec7f884b28c7b1f9c5b8415b9106056a2a1c4db0855056e426815b17fa037406d80d507f6147e5e388a30f3114762a18efc87f72d24579807b1802145c08a80f303e61e4412b87730fe20fec5fd85390fde137c2728bb90a233e1c5ff43fb90861c943e6803b09de3ee21b1c3a507b21df41fd885c8217042c5e3810d17ea0424579807b18022ff428b8069022a03cc06e80db0082399403e85e10e461c9c3e4868d180a1bf43438bf90c52075c8d6885317e618fc5ff4257978e1474579415b80f6300431e80dd1fc201ec600851f17ea045c5e38689180a056c37b8cc082b72fec03d8c0109de027c06c8e490bee14442858c8f194219ec37e85890b32083c1b18bb9148a3dbc4f0825702b62e5a288c5970a2245e2496c1170f31233639387369107044c3cc479180e607cc08a80d90e4e1e4243bcb49109b04343ccc51f17e91cde13c883e8e57045403d8c0101e614e4272863d9692043431cc68f17e9147e03d868f1801045603d8c0101ba11bc08a8c03090a11e45fd8ddf17f912ce5b881f98fce2ffa08ac07b1802037408a84871cfa2fea08ac46f00f630042bd8bfd08e23efc5fd40a78c7a1cea03dc11b021e04545fa8b4915e6029c03d827912f501ee053807b180a04545798119178e043c5a480f309661ad424b8c0303f22dc431c90610a3d18e62b184768a3f123c5fd44b380f6301408c8bc70d6a1ca43ba87250e621c8c3af80a7022a2bcc08c8bc7021e2d2408d8bf501e6036c2598b71036a213473881f70fba2f8415183d917e63bf410c8bf906f6329c6db8bb8896718e43928731014e01ec602811515e6043c5a48119178e046c5fa851f0e561e6426f84b30e6d1f9e0d681b1177204bc5a044b38e4a1cc457984b31106316c31f8bf30fba06c42cd8bb88f33351c7f782a3054e2f843dc8bf28e5731f420c872b0f321c94398807b180a04545798119178e043c5a4811b17ea14f43ff887717e61f7446681ad07ae232a28fc7250e620454579810f1692046c5fa8bff0a3e2ff439b84990ffe2fec2748e671f8a3fbc15182a70b922f844a58bf28a3f1c8c03d8c05022a2bcc031810f1692023c08c8bc702362fd428d851e8e6f0454579811b17ea09e4498471da0c22fea31cc0a700f6301408a8119178e043c5a4811b01e6035435a81f916e218e424f873717fe3f845fd90ab1c9613a43ff8023141e1c74496473782322f1c03d8c050d6a1c3c31c41f98e521dd40da81f88d6b075c182463997fa1ca43ba80a700f6301408a8af300c604645e3810f1692046c5fa80f30c72146c5ff86fd02d22fe45dc83d91c5518e6391808f0a3f1df4182c6fd17f1029e08a8af302322f1c06c86b480f70454579810f169200ec08c8bc701e601ec1828477014e01f428ec60702fe35645b840a7860a2ff428f811b17ea0b7c08a8af300c6043c5a4808f02322f1c0798723014e1f840e98bb8860b18e4601807b17f6046c5fa82df022a2bcc031810f169200ec08c8bc701ba036424f8a09190e0e1463e84070b122ffc28e84e9192612fc5dc87e7014e1cdc4bd83051ccd282608a811901ba03646ff86068f23210c35ac60702fe282231cc0f3023604540878b4902322f1c03d8bfb15e600ec24682850f221c94398818517ea036c0538bb903621ad43ee80a306ae2ffc5f982a316e23a3c02e86410c72175c5f840a78e4a1cc4391807b17f6046c5fa82df022a2bcc031810f169200ec0478119178e03cc509877d0fc22fe40ea8b97026a029c2748bff0b3641540d581ad0fba0e245f940a7814e029415381ad1e162fca509c51d17fe166c64747918e4a1cc45fa8be1109a3fbc6d58b7109d206b40d88bff177204bc800407ba0c22ff428f811b17ea0b7c08a8af300c6043c5a4803b011e04645e380f301b21e447c0872704f21e7c03d8607141334245b8486b8ac62dc23c8c119178e18f60e981d5089b2ee47c98b96887f2cac50944398e021e32158c2b11e821e42036c18f100e01b2157c7af0f36345c19083a1082e2d0c13d830107060abc0c581f315410a461488b5907422a840978099089a0a445ac83a1154204bc04c886b04750a4621f863d029a10e42db9017227e08ec1488036887310e45d4463d887e44fc53143a7841e287c4fc83a7141110fe34880b907421a5c7c5843f1b7621ac26e8ea119ae06742d481cd0dea18f4104813114923d6221fc06d023201b4811843f0a8d299e156907c94530de44f743dd8dca0e84056912f16b50f6e1ee81410f5e1e6c3ce8d170f860f6c6f643dd81720e845ac81cd03e60f72474c66d01d21104474480f8a9a203a15ac65b212e08b43d087930569289e3358cfc944b13d429f4a0b81fa33a24ffc59b2145))) (q (q (ReplayFast.packedGroup 6 0x3cec5fe8019169200ac57980f5011e001c600800d178e350470781ff17f201dc0ed8c05183e0bac592402b800e3004729800d178e00ac6b08b70809b054409985648057001c6008c5d10cd00660038c01001a2f1c01581c3003202d40268af31bd2021c75d404d800e30040068bc70056070c5b88175009a2e5a00cc00d178e00ac0e18b7100322bcc0ba8b97000e3004026c113109100660068bc7005606fc5dc809103862dc40918007180200046f4804f18ba11bc2508bfb17fa01a4204801917ea1514293868b180900ae0068bc70002080c00681e5178d001e0158d05001a2f1c0008007040607845cb820500562bcc0ba8b7105121a446694007800e2ff428b8069005614d40068bc70002070c0df8b7117720134579857b02ea00f45cb81e10412042c084816f13de15aa089c89d1591042e0068bc70002078410481db17f20f04564410987ae2bcc08080910212414471c8bf917ea0b743ff91dc8213016c00082c90a0e2f8478e8ec905822fd413390cf17e5015629680538cea3012026cd050055001e0158d05005600345e3800716e2070c0008cd8800f2bcc0068bc702ea2e5c71a8033000e456c03d4007801a2f1c5798175172e07840b7800713de392403d402b809a00ac5cb805317f607e4579404d80a62fec0008054805718e40068bc71aa22dc40268af3030600ac601858703c2044c0b7407b8d123012026c00d178e07840b5801f009900ae237810b17fa00345e38d5116e22d247c98bb9036618e40f0816b005605bc000808b00f62ffc0848c1f0c0629bc089ce55031101ee27283b10c2601ea085c00d178e35445b8805317f637cc24d849d1806060c579410985e614b46d140e19e62224204dcc0302fa060c6a88b7080f700ec8c287250e6203ec05281ad0405014e000805308de12240468af280a72d2427784250a6a00345e3805300f604240708e0f013634e2084c00d178e2bcc0318e0f021235040068bc707e60fe41518e590e5e2fe4039810b121e0af4375410b97f203ec04787e103ba076c2264109801a2f1c7078bf900e62bcc03180fb011e000408481ad1ad61cbc3e483151aee0b5c17682f30fc22fcc60281dd03b618b45cb8bb917fe04d40b18ecc821300345e380011895026e5fc80990136027457c8bb917e6142c1be885a80f7014c5798bf5169201ec27787330fca20547f7868d05460a9c5f08c0517e608643dc82f905362ffc3148c7280f72fd44668af280a72d24026805300a22f845b885cb09de011c6a6800d178e1ccc6b581ad036605c45dc40738a3224dc602400d800200345798073172e05cc6918b70809b0004638401999323c345f08bf3009a172c108801880e7003457980011c323552022cd051691003603981f304ad001e09b8e348003056c08a807b180224b45e380d500022fec4418af30c0e2f2c02087230e4a1d7c39881091772001c6b58d1f008a2d22003c00d169224b45e38109177206bc5b8805702b604c40038150821300045fd811500f624b4441860715e62f2c39187c9000e056c60080d90276069c800851e801b00045fd811500f624b4441860715e62f2c39187c9000e2f1c0ad8c0101b206c41fd8bb917fe04ec0d3858911a9001e0008bfb02b624b45e380d500f6300407981ad000e00345dc81ad00022fec0ad892d178e035408a807b18022bcc3038bcb0082388c3918d1f16921d7c022c10d17ea0f646478bf90b120d64012c19102522e5a006c1ad00022fec0ad892d178e035435286a10d4e045403d8c0101e6036c0068af30c0e018c5e58e230e4e2d24086810b015a02bc5fa8b391ee62fcc5ff851505b100360d6800117f6056c4968bc701aa01ec60080f3000f044c0848bf5169235ac39a87750d1a301437e8bf907b207ea000c15b125a2f1c06a811500f63004079800d15e6044c0848bf51692023c0008c031fc212a45fe80690a2e001c012804516e2071c021851101461cbc1b187e117f20b7c3f3404589523d92012c92d178e0034579810916920004601800709523f840ad86a50d4204543028752800f06d44354001801a2bcc0848b4902262fd40ad892d178e035408a807b180203cc06c8025035a06c41fd8bb917fe1444571851516520dec1c58001000e1ea45f94025804a003457981091692056c4968bc701aa01ec60090c90eee1fcc0bd80450822104c5fe8bff09ca1a620bdc07b180200944968bc702b6035486487710e62003457981091692044c5fa80f31bfa029414c84e508262ffa06ac1d703aa2fe41ac8b96808b04245a4815b0d421a9c06a804500862f845b88131067100964968bc702b61a9435080d902f6278c5cb400d925a2f1c0ad86a101b201cc3038773172e07540128c030daa12cc394872d0eea1fcc6dc81ad044a2ffc1fd8b49021a003427e87ff0436223c1b9888887f706d431e422580f6300428a872a801b056c08a80dd001a3e24098813b0b122dc42328bb8804b24b45e38773172e0754039860700c6056c03d8c0101e63f845fe851707f604345fa87990e4e0b645f98225004a02540488bff177204ec006402580e624b45e38fe117fa0fec0868bf500c61dcc5cb81d500f6300428b86070f321c9c3c88bf9004a1f9e37e8c048f3301cc259479180e624b45e38fe117fa0fec0868bf500f6300428b860700c61df439184b28ee7) (ReplayFast.packedGroup 6 0x40403180010682058c5cb815f03c205bc5dc809100aa076c5fc83d1031d015628b809d00021f6416b805501e1058e28b8007017a2fec0228af3225a1c9c0808063000205a40c78bb905ae02440ec87d8808b0114071c0bd01f600345b8833d177206cc04f8e5301c611bc63e847681c7003407d80bd16e20cf45dc81b3013e394c5798bfb0096001c04d84df02ed02f60068b71017a2d240bd809f036a06cc0718bc682bf04d471a40bd81f600345b88007000213f402d80bd035a057c579803d02c611bc2528c01020201f43928cdd0309058e00084fd02c63004290854082c7000427e8f1d00b602f420987bb001a2dc40af8af3007a06b407d817d17fa0274003847d020201f43928cdd0296047c750803682bf016c000820b01f7003407d8b49211a165c0068566827733ac34a40bf8f5a02fc6758e9681f703ec0b48bb881f703ec5e3800d16e206d404f8c0302be07bc0b187490275060e000917281f7003407d83110ad903ee0068b71013e06cc071c33d1771027e0068b71030630040068b710086001c04f8c03032206c40718af30e8e210a071c189032200345b88043000e03ec26f814b0e8a1d7c209800d16e227fc86f8a1b1772162441e8f85178e076c0718bf881f7300407d800d16e2010c0038858836311e412a8bfc8323300407d800d16e2010c0038bff09ca216204fcc0101f600345b88043000e0644579809f17fe360c777409f83222bcc0c48c0101f600345b88043013e001c0be8bfd0e8e24a20c8c569031330040068b710086001c5fd8d6b0e661d240c2c14b001a2dc40c1c121024611320bec49b18f905ee27a817482ef00345b88bb903662bcc003800117f6388c60085210a8905d629080010a8904ee0068b71035e048c0038ee9027505c67f88b4882c700345b8812303a61d8c0c885890a4216aa0afc1d3001a2dc40918b9702be2bcc07e817706ae1d8c5fd81910b12316a0afc00d172e2dc4091800718ba2fec77487450e9e40748d48bfc82b7040c6cc413b86222fea064cf3b00021a3c3448bf50192301209bc00d16e2001c0f781e503d62e5c5e38bb9035e119a099c4a3011904c6249808b0ffe223a094d0bf048245a2020c0410509045662e8af28227137c27e81850a71042e0ec80070e9e1d7c3f08cf11dd60b5c1d5833b06f60f545fc401583aa119c2b780150edd03fe24e8df281eb31745fd409b908603d470f40838a4a01045fe8f3b00ca001c00080fd03aa43746af8e650e46307c3af87e10dfa0b5c5fc80f1075207ac7758bb880772bcc003808110861ffc8ac8d111691009629980f0802b1f543a78457002a057a008c52f02d207ac8cd8bfe8013114c57980071a161c9c421807d01062d2400487ff22b2206c60f82f31a7500360088bfd001a10440128df0801b026c579800d180200940088bfd17f6001c896872d0fe620ec01d40118022300c0068c0108f2009408581b6804b00440068007004a03fc2218c6d2235042e2b78d59172d03fe600800717f63adc2568c6317fe138445740258022300c0068c01000e32f421e842d175e1a7c5fd84b70daa01347e5802517c2326431c40258b96173444b4011801a300400085630abe2fec01284df0022348c579408f8c16183c46140118022001c020912d0e4a1f347dc8429085e2ff4203840b17fe027485f86890b9630145f08e4b0bee200a01dcc7d17fd0046000847109122ff40088af2804b009400388b4804b158c5fd800d1802001c01d846f004a2ff4204808f01362bcc0208fb32259026e0008d22811f158c5fd802517fa000427584ef09c213b45a4828900ae0a0c5e381ad03822ee40478c7115e5023e0e98007154644b4391875f1ab22e5c2b88b7b21c900962c2846f0ac62fec2af80070002128c5798041225a3cec39187250ebe1f3404784ef09c22d245ff828900ae0a0c631841910c242fc5e381ad038205342c48995177205b40e98024811f001c4598617085d013e89684e108163eca01dc00d1802001c58b400d801a00ae00080198a4a1512006c00d00562ff48308bfb0aca3adc34f86a7173e3164579804108de1a7c35386a31806137c63b8bc7050a006439284f70f9a2ffc2058428805700342c88c0309be001c01d8bfb1d6e11cc204802b0a7616ac0e881eb03de2ee45cb81290ade057c3a887590f9a1efc21386170b0500ee224843d001a300c23f8a0e801b137c00388390ac62bcc5fd8041001a00ec5fe84771f721f4c396884300fa2d2407f8e3d17e900ee24f8523205500365fd883915e600040068bc68057378c5fe8473036e15bc5cb81ef0709006629d846f1806137c02082850e4a1f347dc842917fa102c6608bff09c6413c31f9126801b03f4006801918f211da00cc0fd001a0104003807d0e4a1f347dc842917fa101c6f1400d8082001c237849f00fa3edc5fe4007801a2f1c0158af3013600345e3800119b200345e38007180200645a4802b15e600ec07a8001035a013c69f85470a7e03bc28985230a42149c26f8bfd17fe0294207872f0f9213043148f550d222cda043d06117f9013e0038c01094a2fec24f8bfd081211bc0d6800d178e00645a4802b15e6021c39b8bf51a82013c5dc81bd16e205d40898b96810f00645a4802b15e600ec07a80071802000439187250faa1cc476780a5180a137c2938544809f)) (q (ReplayFast.packedGroup 6 0x1cc43f0876f01062d243ec87cf000e056c8648bf518021d0c253804117f5020e0eb800d16e2001c0da80831ce2056c0fb82a317ea0f5c427407b80262fe40eb8009180601145ff8095001a2dc4175805317f601ec5a4804301ee020c049811500c7018c048409380f62d24041805317f60024601906108fe2ff203dc05317f60024000807b08de004460085251b6501ee0098bf905d6075c0048c03008a2ffc04a800d16e201ec5798063007a03f4048ccd5050901ee0298bfb00262fe4175800101fe2ff4034807b1802149428184a70a8101ee0eb804517fe02540038001020a43d467487f3035a044c73d404b808a2ffc205800d16e2012c00384290f961f443e4874b097e052c2c481ad035e40b45dc4053801200343fb4041808a2ffc205800d16e2012c59184290b96137c18d8be080270024601804517fe00345b8800103e2014c292889917e6004c5fd804b081601ec5798063091a03f402087230e4a1c9c3e487cd085213a45a480970fda3014049900303a607542c48bb9172e06ac09a83c702d901ee0068b7100262fec0228bff000e000403d8c05182a1fb45a4809909d22ecc043c123177101ee0068b7100262fec02581f10002014c292889917e607cc0228bff05ca01ec3bc8099012e2ee40e38a73169221042748c9280f71a2c5fa401380a6045402980091806004c2408086802703f40068b71007a07c400080530a4a22645f9800918060a14392873100262d240da80a30fba0a8c5fa82f11c9d004e3928cdd0e461e1c39380fd001a2dc401e806303e20004292889917e60e940228bff000e025c4c088350fda100c3bc82a3035a30147aa82d717ea088404982871da2004c0e9881280a7300400080831692025c3f6807a8023300c237848508f22fec6f98bfc8013004400480530136020c048857a81370024039c00118d5014e004800d16e2001c000807301362bcc01e80fd00fa1c9439880530a4a150426f850302e1014e003800d16e2026c579803d01fa01f4391875f0e9e01145ff801117fa146c034809501062d240538b97024207540ae87e100a607ac0f88bb917f20eac6db40a780e6020c5a4805b012e00240db801117fa01145ff851b081e001c0068b7101362bcc01e80fd00fa1c8c3ea84590d6e01a42bb809500022a8c55281ef00a6074c06a81d717722fe409a8ecd0fda0d746028d6f0bd200dc1068707024a049c3fc855080a7025c0228bff0a36103c3ea845900d2025400087e105ae03c42998052813701cc004800122a9020e0068b71036a027a039c00100e61494004854680e701145ff801117fa146c207800917f601cc041845900d20254600810509c2029c2f0800d16e2012c0228bff05ae19d460285330d0e18a450785c91f2102466f48b48810700240228bff00222ff420787d700e71f340068b71009601145ff800100e63004292854109be150a039c7cd09c2150a004c07308de01145ff801117fa103c28d8069012a00345b88007000212942548c0115e6041401e807d1e76002439187630faa1d3c22c8c1f0fda2fe40eb877d235a2fcc38c81eb03de2ee45cb8123035e36dc86e872102b901ce237804517fe00445fe851b00d202540068b71000e00045fd80730a4a12ac57980fd1cca357c79d8c1f0e461ad43f082d701e207ac0f78bb9172e06bc041407380222fec600846f17fa01cc5dc81eb1e760004347868917ea1ce460240739e7601145ff8c0109c204140068b710096103c28d8069012a000409181af013e2d24347868900e62fd46028be105e61fb48e485cb17f21f2c7c88ced0e0e18a45f9820d05760a6a039c0010d1e1a245fa8c0505e634ca008c04517fe02540068b71000e00047f08bfb0096102c0398c01020a1454270809108de128c579912d1f8e1c8c2e5875f0f922f8426080110d1e18a45dc861b17ea277409181d31b6e1e7c1af828117e502462978c87083600347f0856a80e714bc6b44045801a2dc407d8045178e01cc5a481b5013e1c3c0398b49008a2f1c0068b71036a027c05e8bfb009603ec003817509be394c5798477013501ce0398bfd008a2f1c07d800d16e231f4094846f094642fc5dc8af308ca16241208c9480e701145e3807309f2300426f800d16e202f45fd8169177202440e980bf01c614ac04e800105ae03c40f88bf905d6243c16e8c0517ea18fc15d8cb70535038e0068b71008a2f1c0b48bb903a60244295807309f2300426f80bd17f602740008fcb03920e6c05f82d701e207c45fc82eb121e301431f8c48817f11c428b840900d2041402587e10fb21f2c6858d5c80e714ac0ba8c01008a2f1c07d800d16e201cc05f8bfd18c631f47b9858909462ee42328af2817f02fc5798f5b181e01140068169044502fe0038175180202f45fd912d0e521dd428b8069008a2f1c082809d001a2dc4000813701e20b5c0718bb90b3627fc26c80330046108405f40e38122074c0d78a0a80e702f45fd846f08e231f45fe40458002038c5a480450a4213e42a24045800201140c740558b121372022c001000e0274600804500aa2ff429490bf02622e5c05e8bfb15e644b439380eb18022bcc08080630002057c5fc81dd02c601cc45291ad17e5058e31c8c0082bf300417f807a826307840b78da302623d4c5784055800e02f45fd804515e644b439187d50e4e) (ReplayFast.packedGroup 6 0x16d43318cf51dfa176201dc0610b0a1142008cd89002100ce1e58b88805f0c8c7968fe880332bb400c402b8c2e252200cc313047e27dc472837917c9002e0058cfc80231c0c18a83c50da5002e2a9875d0cda1994381878d001632a41cf8201015e3e8406d8019047e0044015829d0b520e7c0e7814103161c0c2cd8ecd0a161d0400b83a5005e241c442890518d223d2017cd21066a1e6c3d38d170702244c4438cb3123900ae65480af01b61c0c1e087e90b361da42854019802a3dfc68391611ac9005613186c31ef900460058ca9015e004408d859b0a15004e5c88ae502f22efa008c00b073e08043818405002e0f0456f88fb1ec60dd2005c7031f4216a42d38665073e0f140788fd7002a004c3fe86bd0ce20bf45e280110016348c68281cd160a166c569850a8027169c2d48fa1078a1c0c0788fd7002500562d385a91f4203c438183c51fae004c2d385a91f4203c438183c51fae1994336875d0ffa10e44bb8671002a254c49088ff12a2242c4c286550c2205048a38a0e802b0054305890c802b19b469080150c16240200ac665046a0ccc3d0880b002a2a5c3058956802b182c49140138eba2562008c75d073e1c0c620823e801b1c0c7c1400b95be17bc005827904ea2bba005caff04ee2faa004c6e90dca295c62f40079816179c615400180122f1c0008bfb0016004c24c8c0103ca0322000c01308de00345b8801115e600f40058009178e01145ff8007009e300429180010e4a210c040803b16921ffc76e8e36800300345b8800700222bcc0228bff0816004c01e846f007e2f840048bc700021f3466e842909be13a45a49059035a06fc0438ee88027004c0398c00802701145ff801317f6102c0088af3000e040424484e109b63f1a009cdf3001500460058183002200342b6401180160004099400b80122f1c00581e102de00245e38001113a0822005cbfd00122f1c0008b970022002c2b78c0319b206b46828b491ca6027a005cbfd008a2ffc5cb800b00261d443f188730b121d5c3c187310ec200245e3800103ca005438c8bf3003200ac37e8bf9005e2ee40d389cd003e00cc1cb84c4805f0b8c1eb81d91c2500660d6802f00322ee2017c1ad00122f1c0068b71013206fc49b8b4917ea010c07c80a4803300245e381e500021c645f9800d16e204847038304802b2ff40228bff081e146c5cb800b002a117c00987510fc613042d888730eae1e0c832846f002200345b8812100d202540008aa3154a30147aa86770bda18ac39f8be100921c2c10980190b1a2ee2015c009178e07940008206803301a40228bff012a00345b88121081e0124385820d00122f1c0f2851b0fc6130431488730b1211bc000801917f207740158207001a2dc40248cdd0e6200245e38007035a06fc0a48b49045602a2015c3d7075e0dec8608e8c80330e245f64013808a2ffc5fe8b9700160054832846f081e146c008800d16e204840348009178e02540038001187e05843ef913103a20cec5dc8bf90e7e2f84024801309821f94386820d04222fcc1288ecb11520bdc1c48ca707d60f8c1f685a70df606a464182c10389004e00080990fda00245e380450c52004a00ac00d16e201145ff840f0a3600245e3800700021f5c3ed87e30eaa13040b087df226218a419d8bb917f202643f680139eaa0944765838907da1bec150401180262bcc0058009178e00442378dbd0af500460048bc703ca00345b8803d008a2ffc5fe840f0a36001c00a8c01020201f439187d50f9243544398011098100565fe8009178e01145ff800718ee00ac2c4850310e62d243f287271085004e0068b7115e600f4005804517fe2ff42078009178e001c5fd84770026300463b858910e61f9468587270f9e4354040860d0855004e0048bc703ca01145ff851b000e44b408087231cca1f2442988d5002319cc2c48c4f1809002e5cb800109be002c00c8c008017137c0068b71024201145ff8bfd081e01a40048bc7012a001c00084e509c22d245fd805b10423c7440f81ad177207640058101020e2bcc5fa8c6f05760b0c6018bf317c215bc64282110e21002e0ec8bfd00122f1c0228bff001634046b182d703ca22042998c0505be0b945fa82bb17e5002e0ec8535001a2dc40228bff17fa146c0348009178e02540038c3f0ade300c0f28c6f15e615ec01e807d0212042c3914009808a2ffc004851b0a2a2ff460080530e390026004800b0026004460040138012300c005849715e603d40048c030916002e03d8c0500262fe40eb8009180601145ff8095001a2dc4000800b15e600f407e828500c61ca44878775026e1c62005c07b180a004c5fc8009180601145ff800d16e20004041800b00820b744878bf50e320bd40f58be11772048c0d7801518ba2fec2e5840b03022c8c3e9874c802b00345b8807b180a00040098bf90106002c020890f0e3207ac5dc81af024607bc5cb81d70012300c0038c0106b600545fd80ff17f9002e004804517fe01940058069172e2ff40178c0101fe2fec270804a805f01a45fe800d20c212840178de2810714cc004800d020a03dc0818c0116922fd46f48ebb1e21010603d8c050a66004c5fc81d7008a2ffc04a800d16e2001c000873b0fc21cc43b780831692025c02081af177207ac07882f317ea0f640fe404183ae01145ff80950e76)))) (q (q (q (ReplayFast.packedGroup 6 0x6a653781b9199a06a20dcc1b90876176a0dcca6f035311b460f403f93d200fc4a240eb8d7a1b0c4ac4069873e03ac1dc819700d207240e58cb11e1e2b8200fc1a9034e007c0dc41f18d5e41720f6cce30ca907ae1dd839f061e0a4c56880ad072207ac67541df813e3aea0edc9b711be02844b141d996ca33320ebc6e90a0e277a0eac6c50d51074e1928d131fee0e520e8c5b504b62e820e2ca3f12b1007600e898a837f0ef41df4143828600a207ec0fd005106f605c84c31f9506ee2fc8b66837313142d6839080bf19b402f41b39aa60b520d8c037115a447a0d7d06b048506b645181ca835702744af4193993a22fa013c027003506463278a510522260a0c4c37508a900960f28024830b0c3454a41838ada0144026407d80fa2abc1388b4480fb09dc03e4181957209ac55b417ba18e3dc416641778d7a2f620bac0db1aad05c66828d61010a30a40e541638db21b7a0b0c43d0b2237120afc5d5047d05766bb806882b7140429f415185f63dc41fe414b873a1b9c3748c53040905260c98c86828f1b141cc909b079642640f58d0f0dfd050e3d780a8811f023c460861714dd04ee5f4826b17ed04de1798d36826b014425841338776094c04a86ff01b62a1410140f9833632342e38b950cca03e4262408788920c0c0438a4a809b01342b64131820e3f62092c107024903fe2da80fe825716dc88c41298dca0b4c6f54005800a2a2a02dce0500b5046608c89bc824f17045c141258b6a4442091c61d049d048635886b8800b19f40024113a13a07b2085c69d1949041e4d48ccd0cd63d22082c32b05a103ee40c89f081ef16c4329402981ee27040148f35020e270c36180fb0e021b444848105020e270c01488570cd63f647ae8239182503ee07d820f138d03ee08589b30cb2268c08389c30052199c08988db024202a436d912704f603ec4e386ab0dc61ed4619808b132d03ee09080a90216044c46d89a3020e270c59880fb138228643e14121820e270c51f80288227044c4e0809b1356189c4844115878e29e2089c1130c2e271a089c0290cce2342085c909020e270c313861b135640bc4e040e78522039a084c7010d7a04aa083c613121103fe35f8c570bb500a64848029138e189c07f41058c362702014c367005203dc4e04029841e198c8938cfb19ca2b64014403d8cf61b0c006803c820710d47ae4101873e1c0c3f4840103ca2d7a07fd03b135503ee33d87fd1a52242207bc61b121103d654b8f4f1b2d035648f80e30c4a3cdc50240a98152035481d8a0481c7022c502903b01510386696837900cd0356312891e81532804313891e809f184486588f2802f16145328585013e038400b804f0e060e74620908f138e1c0c07180a9129d029e36283991445013e2c2801701c21b6450e804f100a0352027c585143a271c8479085009e10f47e58d1501d6077c33c8141014e1e7406ac7c31f7a253a053c9c71e8a1ebc4f8897d1409005e07086d90b0a027c4e38017131e287406a88450f861e7440280a7211e013c07b89f1087a03141a18f8b0736006c689893b2135005e2c2809f01c2271c36c8017210a207465788f1028a3d1c16280f4802f1c0c2c289c70db2005c847878d01ed005e2c2898f07ae207465780a713e203fc5c78c75002d03862c280e1138d005e2c2801712ea27ec520892a802f1c0c5e683c11aee005a070c1f30db2161404f804f01c2263c40e8caf01f6029c4f880ff140a29044a740ff8d8a0e6c4cc8a2281f7327447881451e8e1ebc07ac9f110d22812070c585013e07cc02780e101ea32744f58d2f06e903d652d854d0db203d40a080fb12fa03f650889f081f7296c2a686d9031609f207ac39910fe2d640e481cf16b629340c5819b032e02cc09d896714e103862c2809f14b6153443e887903e61b645028321106203d43d580e1149a28540a08143028a23c40a38a3d01f60724108818b130d03ee36c8321142a050440e8caf1062345c3d582a3074216cc111818b130e259c2ca82e30975038636c809f0b0a10f43488c9d0c3e2852027c58510fe423c842843d01f60e843488fcb05222d6455088b1143a05042af814d009e28141ed82af12e61b14070404f8522065c02780e9082e0f34121821b042903ee2c2908f087a421443f898f01ee0e6c00d878d11621c0c50e83070bea29b411a80fb145a133c24f85550b86108a07dc3a5079637844f840f98de6191207bc585211e421407b85f514d903de2c28a05131e182c53780f7048a29c207bc23504fe16bc6938cb50f42162c75540f58d262812071c6d9103a32bc41b876b11e2051416281b91e8e28140c58399213627c206ad085138e299450e88f1131e1b640a28a6681930ab40dd40bf986a296a029c05312d502f61ce8b8c81532d9430d8a6c814f0c7c2c290b1129d02960a288f08147202c546409f813e161445f409f8c4a185c048888c8137110c0f340958e063eaa049cf5f0aa63acc02090a88123110c672408780ba0132041c173159902066c585d880fb09ac558407b8b721772039cccd1a923af2034c3b91f51019660c8c1b16ea353c57e40638462241447b8235122d016e1db836880a708bc4fa404f84e6012e14588e8809334ac61d856a808b34ac61d889a8087350c6128483161100f6503803c8083015c09781c102a100fe1268000807b) (ReplayFast.packedGroup 6 0x3fc49888a7045a239c00d821a82031ba450786690dca3ad433185a51462006c0808a00820f1ba43728a0f1d6a25e207fc1331262055c0958119141e198c4ed897f0c260c7c84b8a3b0f361e9c453810b036e041c0ac86bb049203fa08cc15702321d9a0abc157141e3cd4014893110be25e20abc62902561ba4372810b1262283c75a86690076055c0b18247077602540ae87fd178a1af441483bb0e36397c1778ba501fd058e4e7899d12da27f447180a10569055e37486e51d6a18a400d8a00825704ac099c66b141d04ae374810b06da1b041e081a68233198c50741178b0e4432085c9310c4a28ca080c85f126103ce63e860881d70cac59e40d7805237b405440bd863e035a052c7f50f4e0c7c0b18159068e17ac2ba408b800e0252021c69d0d42010a03cc00713d5010e43886f91d2d001e01d8007001e1c0c021801b19fa2d94326901f00f20eec3818a850dfd010e0f283bb072e1c0c2ad8c4d1912001c01d80430f0a03ac37f8a9506ea01961928d2480870eec1cb870303fa13c201dcb050b0a1af404581550b020fd41dd87fd048e07940038119200a26b4542878519b231340a48a9f01e6005438183970d7a2c14375815515920eec1bd83d7026617843028fa30b7e2c7c507866f0ac600ec02182a315be14dc03282dd06161e543db83af03ba3e7a045cb050b0a401465080a5160a022c0f286bd000e1c0c1f383f506da1ff454a8b8b15920be462681010ac61c5c05e8adf16ca24c444580030c222402080c6bd0e06001c052808b07ce2a54626836d17163b4c1fa8df703ca06a456f80bd8d7a24bc5d2871a814b022c003903b1bee0464507900507d21af45828ddd21a215740fb8970811f14dc498408b8d7a1c0c0458a370dfd022e503808b1f82097401a80151ffa001c0f2868313ca16aa045c08b06da0f041b088bd1aa9022e0f286bd000e1c0c04787fd1da63cec5af841d0202331c35e89c50c0a3e8c045408f87ce3d4a045c5bf191e279426b90d12101001e38180070d8619ec37f83e71ea6003c45f80070d861c0c33d86ff07ce0f8c1dd8f8d083a281c4039113001e022c100802920e6293432c8daf011e30d458e408f94060724476408b8d861c0c33d86ff07763e3400789a108c6009203cc573150e005c2c34073814a00a2012c5870a7e30b42bc8c22800f00940038958804b001c3818b050d7a0794012815507762be45c586ff083a33ac0f58111047e2b7c2c2826e804b3f04047868103ca19fc44086bd160a001c79d90a7083a33ac4b7811119420fc4564802515be222c03c85851bee06a46ee856318c2074a012c68103ca19fc440823f0c8e3db433381b300760cbc0bb8b1e800f001c33187030dd60fc46504007804a14fc2db8663001e29bc6168e290bae055c23480070cfe3cd42db8663010238a43818073047a3144010841e804b009406d811701163dfc820808f06ea3cd428e8b56811f28dc3fe408b9e6a1bdc0128c8f174a38a2012d13f01161a04012408b8e06022c5b485a91d85022e753887b031d003e0078f35001e33ec047800f01161d746738d670605023e045812b001d022e047800f006633ec05e808b041e198c2db8b270b2e346c10e8b6109a902f6047858103f2340a047c00f19f63334007808f19f61a8434f803320d602f408584d5041d042e007808f19f600cc67f8663021502f66a484d0811f003c334869d0bae1124007c20f001e0e7c381881719dd007e29986fe801f083c00f800f00661c0c3d98617006624cc107800f08de07cc36c8703011e02f44c4408f8d921aac40e8caf011e27242be8f47179d069e38183fd1e4e115200fc22b07760e5c019822f105208c400f81a7006221ec14d4231845608bc41483bb072e1c0c4eb422f92d208ae1dd88c9041d018e1798d1c801f018c364800e844335bc2d140638116018c10786670495018e01980630776083c12283b280c71c0c36186ff0cf6083a019c70300c60e746208063045600cc110870301be3db43238b55017a2792031c221045600cc264808b0c2e1acc118802902820ba411786cb104a1e7411c8063118a3d1c0ef42399a4e30dc4e842318d6600a482387a510561b2c117c20f0aee111a115c20f118e088467e86670991089621e850a80670eec5ae8785072e1b2438180eb044a1bfc1ba83250eb63724019422581d61152110ccfb20da3cd4381822119763adc2ea8c51102108863648221122a3aca110c56319c9020e44580831261001e00385e50bc6302210dc0291a4e035210cc39b099d085632d822d0d2500fe1b8803e842700a4538898f056202a203dc43b00f5020e0dd8993092a11ec0418abe83a7000c47e41d18b6a1b1c19286a904260f2c0e88e8f03a5084e33d86630b6a0c9468688548423249430b8920841b19a4740420b957a22fa101c20501c900fe01f8a6e82f73b640bd407780ee26320fbc36d078207da0f9c1f30406081e04885d0840707cc30b8a6083fb1a846ea85aa83d70eec0f588c883e707cc53241fb802e10f42c884e681af035c61741f9933221a20fbc6bd10962bec43741f3a07628aa0e4c1451e5106e615382ab17c506a6498902b07d1054636286bd06e903ae35e86c506ea03ac38186c30d8a05441ff83fd022e1af434e869f1e6a1bac18a8d890cd20bcc0d48d31199a175423682e70e3d)) (q (ReplayFast.packedGroup 6 0x27c0288033205e118410786c3005e018c01080850d4a22b464b806b00ae011c53680ab06ee064c1028013170e26ec0ac899a8157014479c88290b5205a450380e90449021621e8eb3006600bc031802100a211848178f39010a00dc02b80a3008f00cc0178063197e0144005820f087a3acc3368c8b06ee064c102804681470064049c4d1140e0a6a009c377040a421c0094085806600bc03180510016083c65f809f159210f4759812f19360212031c553087a3acc79c8ad5029a15fc547402f80a200cc817800b041e193c65f809f0d86118421e8eb30282154c79c806315aa05342d48797006e200c5478cc9177a0c7430086710d0a2d7c07488eb015e1ba428584b901260cd44b189cb133e27544cd8767137616bc170802f074a06244d24093841e1e843cd880b0f4e024c1598a750c65024e1078a5f13f232cc1d28189074d018e028820f006640bc21e8eb302822f0c25c8093138e281403187ae81270144005820f197e027c564866d191602161bb8193040a02fc5c340478cda40bc21e815d008e2b5c13b882d177d00ce0198051887a024a019c00b06ea256422d8ed90002083c07d400b801600cc81d8379022500ce051800b003216145828018803b1bac2828ffd2209002e05180510a7614f421e8cb90156002c2b28ebb197e1a7c00e8999073e05c41e08032803b159434f8183003a06fc019c23f179a1c0c00784f103de22fc4728a7c801732e4055901f0146002c042800f19a1002e028853d1e7202c421e8eb30282024c2a98f3900a202ac65c80a30a7a294c005823f0d8a00cc7bf8869002204d44dc8ad281633dfc2d48b5e815710f422d80ab20da016416740ab814608f46738327042e34d2051c43d0cda3e9c028853b0a7a1a440558585093e0de408980b10146408c3628959024e038408a8f58814719b47d383790162044c6628959024e038408e80b7014600da08ec1270d8e0de40898e61022a0b2c41688f90ad504567cd85de81c3124c71640b1822a1922055c691087a19b47d380511d7632fc19480ab1486017c15c843d0cda014465f8ebb0d2202ac521805f0aca1a8c4d8805700ba0b54373843d030632fc3d981608157159435185910cda3e9c05c83a115262b0c033c9b10365014621e80510cda164c6828067031e1c4a033c06700a219b42c980b7087a352c7d38fcb198a02ac2de8bb10cf61712055cd05192a12c2033c6c7205e01443368593016202dc21e8fa71a963f2c2a48eb30aa61e0452c84c70996209c01b812d03423db4033837901470f240b34067873a06fc620836506d60fdc8068c3080c71e844c78a71014629b2028c0630f02019c817801908c21b1c091843d1d6605042a485531e72169c50385a90066002c7bf88690782356407880e100a2015c0558cf90dd2069c1a58135023a3bcc56f4135842224444aa895b02d6240a08ec8e5023a0c0410940e18d8e43a446985f306d5019e091843d00c615243c08eb31e7204d4334807b041a1e8c0708057030e019c4778b1307c2096209ac0630f02006421e8eb30a921b140058f7f198a11748ad81348247018c3628ba480c706dc0e481a9024610f40318697205e19a43c7871309ba03bc076816303aa3c540ee856b13de12441f0837883bb339c2af86c5100507563348697087a1e8c7da88ef19c106de03186691659018e0d48063036d07260d480631a0a08340dbcf7f003106a6091843d228e3d8c2aa81b700a2341463890490a15018e091843d00c63d8c2c286c10d4e37bc28482250dca34147d88bd9095d0216007801680c7018c091843d010a12c464a878f00310216682820d0031018e09181a900c602145e64063824606a421e84b70962157c64a85310a12089473f86e5012e015c6698e4b00c61a1c46e8827176906a621e856b108e1a7c35385571bde089468284b122b617ec69a4123887a19942c985091a0a06a40e4856b0962048c85f41c98cca164c68281a9087a14240e488a10961072633285931a0a10f47d38509099a015c0e4863b030e2dbc0ea41c9a17e12dc2af8994836f10f42c284b6835306a40db843d0ad61a7c2b686650a12190431f85931a0a0ed46238601031d06de21e856b228e19947d38593036e214400c80591f6906de10f8a28835310f433285091f4e164c2668d0500ae06a465e8995031f063c25841a98cca164c02b843d0a12190431f8fa71a0a157c39e8713043e20bc88a89ee830f1a9c0c388d2831f10f424f8a6a808f10f45e884df08de164c59f84ab093e011c56b8bd31f723f0c41f4177998a10f427380b7002e01320b5c5af0f5e1e843c9823503d9058e684816b0aae15aa0aec5930a1e12ac827415783c2071a099c523029104c621d844f11a504ae308806e80f30dd403c41198a7644ea085c2bf0576099a083c1f30c4e251a080c62700dd03fe311820681bf0cec107895d0d8619ec88e80ff0dca199433386ff01be0dfc29783cf0eca16aa07fc33b041e092c4ae40e3862627dc1b88b4c819b18443118a6e80df042c083802910c6040451786c101fe03345078f5d1fb216d4224844f087608a45108d1911a6196451585a10d26356c071814120d2174c0374107820e042c50780ff0261041e51781018c2624c207fc02901fe2834357864d019a041c080881d0dc632bc3e388450dd21b945078eb50cc6) (ReplayFast.packedGroup 6 0x54a05dc0bb0181045e70284fe801b19ec361800c819b08b4052402f819a00ba074c13501d22d2c1528b4e81d306e415440cd800201bc84e80cc81cf039c00080e90aa6059c08b812082cf039c000800882c3050c16540f5959601ba06ac02901aa03d447e415d924e05740bf8173158a09ac563415d830209dc5a94159847e222c4c0856303a5051e11f8961156e09c45b54145999209920a1c21d035d03d611a8d270f421e6c4058d17064203d209acbe3168e0a9c5f3412d865a26d2082c3990209048e0ce8106805700ac52e4121805629b2071c02b01c50096015802480e700ac039411d8056076a08dc02b0415046601588be81fb00ac07e4115805629ba089c02b14ed042e0158934821300ac61640ff8056293a07dc02b13ed03e60158a3c81d300ac84240e7805641ca072c02b10c90386015887e81bf00ac52d40c98056287205fc02b13c102de0158a44816b00ac52640b18056233a057c02b11e102ae01588d6814b00ac4a740a38056263a048c02b12e9021e01589f0810b00ac4b5407f805624fa038c02b12c501ae015890280cf00ac46f406580562442031c02b1255017e015891a80b700ac4704057805629c2029c02b032101463818a94809f154c083402b8c4a00aa026c6a91636033c5db8399019e0a4c2ce404b902215aa015c0ff0055011e759810680832d0c3368e9b082e0a3c00b8fcb023606f200bc437002d00fe0cb819b01720e843368f590366012a01cc1310ba500d60308de4806707d40a280c8805f000449c402d80622a72010c6af106100761e5897d07321b1438081090ffa051c2cc8064802f112c38440139c522b7c54a83e50625003e027806e801701bc6fb83e8801318640374001a076000404880128003002c0098001001e0022009c017002619a4000843d0aca3aec02686a31ed5004e00b902f14de002c0908013020e000445f80290aee23c44f88a5b1e8e1534052879a802f002c0008a6d0026421408380290cae005c45f86d900e6007200bc0210cca004c80f8017000222fc005843d0092060c6458377040500860098107000200a480f90850016193c010866d02ed008645f80730c9e1b6400ecd5b1422014a004c61701be27b2000c5f5087a00242b6857703be0004005801d001e185c35986cb10461e9c0548a1714aa0c8c4f6401da03e10f4004856b0aae15b40008013002e00741d08cd0803b28d405c8cd0801300243328cfd004200b40a7814d172a10f400e80b91f960e84033401d801610f4004866519fa0ddc4758021005a053c0a68b95023200d40248317003a00bc00c902f04c211b44fb8b21007d00be00081410016185c2fa85cd005d0076000800b028215dc00e86170bea00be35986cb104a1e740a1401d802617d480f80468013008401a800b087a01240098ac3041e22fc00486690eba139c1b883131a0a27dc4c181c301ca2aa401740098016004c0008021006a10f480f8ac3041e197c0178565003a31ec0e181c1015e33dc0a08049020e00cc01c8375001100e632f86d906ee29b401c8b81174e2e745d1889313aa162c0f84039817e22fa019c013004200d421e8ac319fa006200ec035002610f4273801d18f6089200ec6e90dca00040098c77003900860a7814d087a004c01080331f4e143c54981ab059e407c107864f005d00ce009864d0cd2199480f8f3b005e2a4a010c14f029a0004009809701722a4c4f380210c9a19a480f802f841e005a010c0b90002053c0a68097006e09a454989e70002004c0058cfd041e06441bb80170d5e2754553400180260004010843d018a23ac7d3878d0ad6211c3518557005e214401980b900360864379877e80673e9c1cd81cf09ce086414b8038805f10f42b586a7108e0314475839b088202d434d853b09ce07340cb89a704120a5402d4021887a00040628fa7002605340a780211526264401b802f0172006c2668431172a1e2a017c001087a03140098021029e053428781ab059e407c107864f03f500860a7843d018a3e9c1cd80350042139c14b80f901d500861cd80b9038203ac00d4001887a00040078617041e19947d3802101ce28fc01740218002083c33280210b26002c30b800f087a01241bb8205006601340c180e500823aec02e8cfa8083037c44f4033841e185c007849f03ce4474017402180661b9c21e800b0002083c3328fa7001e1dec010809f009233141bb8205157a157c02b8041115a01fc1c9838f0c821bbc35440338002083c30b800f002610f40f385ff005f037c2be4021887a15942ab86a31d7619947d3805700e21dec3bf867b0e250006010802f001629b4817826106ea03ec000402f8042004c005843d009233145368697205e19a4043830309ce015c02088ad19360ddc0c9820515222e1c00b8983073232440bd8d05021630f2010ccc50d5a1724009843d005e193c00b85651d76013435385570042017c02b8a6919b500be3568013087a00bc2b68657002d00be0178013006607a464b82b88067199421e80510b2600cc255818280a31ab42e4801300ae290c023ccd1002d00ce35685c90026334400b8160805f004c84286ad0b92041c36c843d005e19943d88a3f0972334400b88370aca20042a5858e805f10f435685c90026193c00b85651d760134353802100be028a009c00b087a3ce465f8eb31592))) (q (q (ReplayFast.packedGroup 6 0xe841118b5b039e048c0bf8cf301663a9c2e2817b006d027632c80b4804f009c00b801a813732240a44025832601bc581401d803a029c1518155004a34ba04bc6a50d4218042988e62810b286c083405b81a2016a040cac103262de202fc085045a017a03fc0a1062603ec5408660804f009c3318020809b16dc0268b51019501063628b1480573f6408a4027804e010400b8999010e04840128029046a417c05a80e10242005c00d8caf02a600aa036c09d020d01565e08ae702f22e4a020c0c5004100ae1cd816b009e2cec1cd816b005603ac59a88ba8057059c0bd8106804f005c00c40218042005c00d8cfd0046449c36187b10cf6009c04d80f2804f00a4090827b004a08d406480bd010d009600b80a28047045430980a48043005c1cd801b213600840b487b080430e6c36283cb0269005e1cd80170d8a0c94689828f21362ad41e58021016607044198d6f10a1008600b86c5064a0e6c84d8d13051e066c55a83cb0042008c2dd813480430e6c00b8ab50796344c1478833213605ac19282330d8a045c0a78e4d1f16073a00bc07f0c52005c1dd83cd004219b405c8c550dde00940b58389070e3d641108d451c5a009a012c39b004202e40e68aad0cda005c1e783cd0776009463f8041029a03c464f80c6804f0154286402580422ab400b83bb1f15008600b83cf079a0eec1cd86f518fe314c040802103960c641118377058201b40a68025072614ac29781b108660d12010c027024201fc2d786510dae00a4356818b02d6067401580b7004212f43e04081802e0f3c1dd8f8b1c9a05ac1cd83bb18fe0f3440383cf00fe18a40138e4d01e2013c0888107216a218458f406d812e22e2015c19d0dae153401584bd16f500ae05f86bb1731005e00b87030f1201e200bc7bd005609ec1458017056e0aec036807f0052009c090839b01a605ac0b981ac80db1ef40204017805602045a180ad05161ef400b806d03ca00fe06e8e4c802f2d0c1cd8c55051e1ef45568c65007e105400b871e815b19b4147828b0f7a0e6c0b5838f155a0cb4063806c810300ac145827b0f7a01fc014802702420e6c04080e502d60e3c353831d0d42041c37f817302ee12e437280f11d0e02b440682d5039a32bc19840e5824209ec069c19d0b5e194436b86ad103a3ab425e80d2810300ac13d8027024201fc2d786510dae00a435686710c6220343fd808102d6034c2d08a7a81a702fc40780b681031bc4013812100fe19442d7802b04f619c4318880d195e00a41cd838f063a1bac16090388057009c1cd8391071a065c0b586a10056007c3728104803f007c726402b87360e34350839102d6062c013812100fe16bc04086e50cda1bfc338840d005502061cd838d0d421a9c1c8816b032e04b4013808106e2274c6618d391cee05b408d408181de393203fc027038a015a029c61b0149009e069839b144e31fc0298a270cd61f14629844f08761bd401385ce80a71f1402b807f052219ac0ce802900a63d74040811481a700a43e280570522014c1cd816b12fa3ad40b981770dea1bc437687bd07220e3c13d828b0d4e0c7435280f1020e02b425c8861216a073430480d30282045411483370b6218d2040c6730dae3a6407b407f852201fc0408613022902062da829101ca19ac0808ea10102040c12f88ad03360e6c1c981130d861aa2089c28f0522039465640ff84764442068c085014202fa016c02d17ba064c56e402d80de066456d40058d7e3e8c81485b5166610fc37288b70d5100060d3812b000204fc7e0800501fe3cec09e80d120c2049c01b88d9048605342c2893d0059034609580ff022604fc79d80010d7e04f44ca88d31f82001462e8981047e006c18986a9053e1e5c0688d3f20c203a40e381611f262aec0048308827f0004089812b0d7e418409f80ef0a4e3df4301413f800a03fc089812b1e76056435285c111ba1e5c068802d0a06055c0b7813f1c9a048a0b0c0091129055e46e819502ae1c520acc001022604ac35f90e681d32acc0c980e8827b10cc21b853e8227000438088b6800b00040d08001027a157429280ff02561afc62e8f3b0c6e056c29f8a250a8e2c64726843701b60014380810702c23e4c3758113034a382c1ce8fc100623db40ac825d15a504f65828000822718dc0cf800102561afc31b8e5f0a7e10dc0ad883501fe3cec635813d01b6001438086eb022605860b888aa8227382c0b083a281ff1114225853e8003069c49c81a70242186c25284990a4a00042a284b517920d5407f804f0aae158423590db0226250458840ff834e12642198445094a04ac79d842501fe159c88e90b3020e04bc36188dd006e332430240ff8242000407f85350346447402b41a38002067401586d90d5a1faa095c1a3022a04ac0d1844312b1069e2218bd683470684080853f089209ba0d0c4a51609063e027856683130624305818f122d062648c818913e5067e2928e4c833b168405a406f88f601ba0ccc49500dd064e241806e832311fc037418f8c2a01ba0c4c62100dd061e243806e830711d40374181891e01ba083c59f020d05fe0cc810682f7134c08341778b52041a0b9c5a7020d05c60d1810682d7067c08341678ab2041a01fc099007d010600080408127003404941538d5a1972034c1ff00d102ee04b80ba825b0e6c09641358eb6) (ReplayFast.packedGroup 6 0x1994007402b802e2c14003855d00421b34382836d028a2b242c284691f7e158c16d86911e6a14fc01d803501062b7c1f281848053056c81e4025802e00841b68b0502de161400384691f7e1b342b1855d000a2b7c4458083191222040e98227053638a4137400f802e001c582858500423efc234802d06da1b342ae9067000a030c2b1823f028e01f40da800e8043001c0008017160a001c2c28fbf002e001c58285851ea600942348020800f005c5828585000e3d940468047001b036401f4007802e2c1400386cd1941001e00b8b050b0a00147e08f51000e0e741cb83ef07e201240068133005214fc2a3810f0056446487f8b2f0d460174025402b847e2584005888b15a6431c01540298dd203bc06e85270a42010430180750986016405d8ad304dd003601e8028800f005c7e08005160a16140248043000e00342978148800f00bc0038017160a1614002809b008600dc75f4043802e001458285850dc2005c58285851d7e00bc0218b190129010e00b8b051f82161407785230a4e0104301853f002e2c142c287050cd23a746c4823f148d00be0178525002e2c14002802f19123f040248585007b14bc006402f802e2c147e080490b0a3afc017803d007600a2020c01704c63df43519024807b005c5828585000a052401bc669163d00ce575818117dd00be00b8b050b0a001438286370a7e18bc0cf804f008e041c0978018805703a40b0800b80aa06040c18ae8800b005c58285850e0a0e7c0028fc1008a008c36688fb001603b40ff80690c6e00a64e2800d80360034013c18103062c3a00dc199030e01bc585400d961a2eac5ed8179111609c413b8279180e2fbc6678c168017005c0139151160a008c3668fc1000a0e7c2c287050052002c03b853f1872025462a89af078608fc2af8f7d0dfa2b4c4b2826e8017005c0148cfd160a16141cf802311f61b347e0800500162c7c29789c5058e003400d4029802e33f48a88b0500461b34002839f0cd6198c47785db00363194850855f1471009e00b8b050b0a0e7c01188fb000a080479d8a83007637dc63585f5163d008e6508016800b005c1cf8ebf002e2c142b1855d073e16143828fc1004e1b3401480230cd616d46dd866318ae0014610801b0d52332409c832e8047005c0148b05073e009c2b18f4300462a0c0eb4023802e00a458280270d9a3f042b1855d073e16148688ddd0046199c2de8c210d522ccc1978c7d082242ac1c5864a8047005c58285850aba009c36681430052008c1cf8fc10cde022c6ee89d901660b2c6418c810bbd00a600b8b050b0a056c00b8023073e1c140158401005236ec01d4029802e00ac0148b05004e1b342ae8fc120ce008c2c2814317be09ba011c017004e2c142b1839f07ea008a015c017160a009c366855d1f82419c2c28469073e23ec022856307ca0f9c0eb808315be175401a4029802e2c1401386cd0aba3f042c28469073e23ec0228705005236ec3318ed30dfe00ec5e28c388053419c014818900de2bdc584833f159d00a65668af5160e0cfc0c4402180422c02013c017160a16147a98469073e23ec013815b004300940104027960200040124023839e075c54440218332307200ec09900d9005e017801680332d540834017802e006404e8029003a1a4c1148053024219ac7ec8022803b006407380a50c36048433581011d42153a00cc01900ae005c01480a310be029200cc0170032199c01080c9004e00ac0738b63009e00cc0c7856b122a0072019c0df009e03840148141029e05343d78b9502321e6c3d38323010e01040bd86f10c8500ae00e80290042027400b869304523ca40a0802701c200640158b6307ba2bc401b402b804216dc00b8029013a3ca401386af0192038405a80190cce1b6c039804d1e92013c0f189430055009e00c8021002e1b6c01486af016a067453d8d17013a3ca40a086930452008c0ce801700520c841bd8667013a1b0c33d912904f60a3406b8383031a0e940c580f9015e1bfc11181e52216220409440218eda006600c801d80a6048200cc019007a008a00cc0290192006405183070042028c00b8027033a0072013c1650cc616dc051807b060e0334013402b8082021a013c0e1002e2024043844f009e0102010c6630b6e038405a801706f602741148b270d2620242d08087009e05ec0f18040803b08540524017802e02a405a801d03f201e200ec0270626007404e80e700420dc45558aa9106e1dac015806500d6018c0588033023100ae1898371155602740738aa90dc61e943e380190056038c08e804320be016a021c0e700be08b45088091015606d41ef402b8ef603047ab906301b626fc1318266804300a401080cd004208a400e8019013a024401586d71c52015a015c0ab0d5e039c37187c70dba0462010c01d013a0084051831315362a6407383cb064a0064622866104f602c41c686130dd200aa010c019062600740e89063022a00840388067023a29fc03f40218d5e184c035807f01610076180808b01f5005e01080a900ae010c00e8017013a039c36b80fc8087005c021404d81ce0504027818f0ad6027c212810909e606d4057404380e60462010c0a10152199c0108029147e045435780e700861b6404e860b0dc604843d2804c814302840e2810a814302a489f85b7019e45040bd80fe806f)) (q (ReplayFast.packedGroup 5 0x4012800708920142003c0250ad2158c00380ed03ca07bc6ef8082800f008c012808f0ac615a4001888b0052007c1a881bb007a3932001c023003200940158029000e013c00e8009002a0f4c1e58349069e0f4415086a90016158c6f98d6f0036020c010803d00822204001808502461bf45b9860304dd000e2b18025111600a411b8449002e42840018ccb11fd006e000800b8046013c014801506921aa4004801d004a001c4458047005a006c01380430a7e03d401f814f11de005c8508961001500b602780451bed00560048019009e0094003802b007600d401680151bee052464385f1104e01342ed8050802b00d401d80150036009c43a81750d0d00b6027801d004a00a46f9801510ea0dac098826e8013008c00c804f004a001c015802906a63e4c1a8834d03de041c01a826d0d52058c684817d006242d478b8449216606bc04484fb09fa1bac01680410296002407488fe805b00b40e3803e803f00ac00f40198032009402840198052079c714913f00710056011834f1aca00d2009c01b004d003e0118151005600bc0118013003200547b281510092158c2af8027008a00ac41386a5009642b404b8149009a00cc00789bf00a300244a4404d83b206ba022ced51be1009e013804480970d2c2fe404980460544015802f002a004c6fb8f65004e158c022cb0d0326309a002c00501a9010e002886c808300146a04017981a005a01fc005119500f60028f8a80773b4c00b4037960a005a01ac7fd002d00be367801680571c0400b40298d82005a012c585002d00860028204803300141b74015802e40ec00c801516ea00845bb818122a62b02010c019002a2dd40028d451bbd00665bc80810322060c5be856916ed005600a8b7703022eec5604015975a1a2c5bf4013a076005a008c00506de008a007c26b04ee09d457b8e1b0275001e7df8f65008d001600b8b0500420db42c2800f000a0494003839d0e0a3104868816d00223efc2b18013004a040404140138076005a008c017000a001c58285850051001600b800f000e2c142c280211f7e1b341b685630aba00143828a07159200540098c570482009459986030c0a42243418cab012600ac79d83ef07ea38446bb8e25002200b4041866f021a39340a3815d09be13ec03e8019023e2eca015cfbf15be222c000808303ca22040e94025802e2c147f08006801f001c0008017000e2c142ae80210d9a00ac009870506da0514564858508d23efc2b18005001e2b7c0418c4d03ca0092009c0612141003e00b802b160a001c2ae80210d9a1c141b68145159216142348fbf0ac60f941fa8e25026e020c0af801300a2) (ReplayFast.packedGroup 2 0x2200dc0128101004a000c000800d01190006011800100060064012888b0052001c0098c7d1bee14bc64383ad1c8615548298349003e00140f2808f001e05040dd4005805600a46a58ca3129a00144a440078006009431b819e8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29051 : (runProg 6 (evenMask 217) (s29051,get4 s29051 0) p29051).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 27] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  intro h28 h30 h48 h52 h56 h64 h76 h84 h90 h106 h107 h110 h111 h112 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u42 := (R u106 Z2136 106)
  have u47 := (R u111 Z2401 111)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s29051 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3739,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z798,(R (R Z5525 u48 48) u112 112),Z798,Z798⟩,⟨Z1656,(R Z7592 u28 28),Z1656,Z1656⟩,(R Z2661 u116 116)⟩,⟨⟨Z165,(R Z4739 u76 76),Z165,Z165⟩,⟨Z1034,Z6059,Z1034,Z1034⟩,Z1827,(R u127 Z2866 127)⟩,⟨⟨(R u7 Z341 7),(R Z5068 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1182,(R Z6841 u28 28),Z1182,Z1182⟩,Z1962,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨Z559,(R (R Z5261 u48 48) u112 112),Z559,Z559⟩,⟨(R Z1470 u30 30),(R Z7178 u28 28),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R (R Z2264 u42 42) u48 48),Z3503⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3854,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z851 65),(R (R Z5656 u48 48) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1704 65),(R Z7755 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u52 Z2682 52)⟩,⟨⟨Z267,(R Z4821 u76 76),Z267,Z267⟩,⟨Z1075,Z6383,Z1075,Z1075⟩,Z1851,(R u121 Z2957 121)⟩,⟨⟨(R u1 Z389 1),(R Z5109 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),Z6890,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u71 Z2007 71),Z3341⟩,⟨⟨Z637,(R Z5340 u90 90),Z637,Z637⟩,⟨(R u126 Z1546 126),Z7241,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u62 Z2356 62),Z3568⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3898,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z913 u84 84),(R (R (R Z5718 u48 48) u107 107) u112 112),(R Z913 u84 84),(R Z913 u84 84)⟩,Z1751,Z2764⟩,⟨⟨Z297,(R Z4889 u76 76),Z297,Z297⟩,⟨Z1112,Z6743,Z1112,Z1112⟩,Z1894,(R u121 Z3048 121)⟩,⟨⟨Z440,(R (R (R (R Z5158 u48 48) u84 84) u107 107) u112 112),Z440,Z440⟩,⟨Z1359,Z6939,Z1359,Z1359⟩,(R Z2078 u112 112),Z3388⟩,⟨⟨Z683,(R (R (R Z5397 u48 48) u90 90) u112 112),Z683,Z683⟩,⟨(R u127 Z1586 127),Z7403,(R u127 Z1586 127),(R u127 Z1586 127)⟩,(R u121 Z2548 121),Z3614⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4486 u48 48) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z967 u84 84),(R (R Z5817 u48 48) u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,Z1794,(R u62 Z2792 62)⟩,⟨⟨(R u71 Z325 71),Z4964,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1141 7),Z6794,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z1925,(R u62 Z3191 62)⟩,⟨⟨Z517,(R (R (R Z5201 u48 48) u90 90) u112 112),Z517,Z517⟩,⟨Z1388,Z7071,Z1388,Z1388⟩,(R u106 Z2171 106),Z3443⟩,⟨⟨(R u71 Z736 71),Z5462,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1633,(R Z7491 u28 28),Z1633,Z1633⟩,Z2613,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3780,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z809 u76 76) u112 112),Z5582,(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨(R u1 Z1663 1),Z7613,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2665⟩,⟨⟨(R Z190 u84 84),(R (R Z4757 u76 76) u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1049,Z6179,Z1049,Z1049⟩,Z1831,(R u56 (R u52 Z2884 52) 56)⟩,⟨⟨(R u71 Z361 71),(R (R (R (R Z5081 u48 48) u84 84) u90 90) u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u56 Z1200 56),Z6851,(R u56 Z1200 56),(R u56 Z1200 56)⟩,(R Z1971 u110 110),Z3318⟩,⟨⟨(R Z570 u28 28),(R (R Z5292 u48 48) u112 112),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1487,Z7195,Z1487,Z1487⟩,Z2295,Z3519⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3861,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z864,(R Z5678 u107 107),Z864,Z864⟩,⟨(R Z1734 u42 42),Z7823,(R Z1734 u42 42),(R Z1734 u42 42)⟩,Z2719⟩,⟨⟨Z272,(R Z4843 u76 76),Z272,Z272⟩,⟨Z1082,(R Z6493 u28 28),Z1082,Z1082⟩,Z1859,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u1 Z398 1),(R Z5121 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1277 121),Z6894,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u71 Z2016 71),Z3355⟩,⟨⟨Z649,(R (R Z5354 u90 90) u107 107),Z649,Z649⟩,⟨Z1555,(R Z7256 u28 28),Z1555,Z1555⟩,(R u127 (R u111 Z2443 111) 127),Z3574⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4022 u48 48) u76 76) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z917,(R (R Z5732 u48 48) u112 112),Z917,Z917⟩,(R u106 Z1755 106),(R Z2770 u125 125)⟩,⟨⟨(R u7 Z306 7),(R Z4909 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1121,Z6753,Z1121,Z1121⟩,Z1900,Z3071⟩,⟨⟨Z461,(R (R (R Z5172 u48 48) u84 84) u112 112),Z461,Z461⟩,⟨Z1368,(R Z6961 u28 28),Z1368,Z1368⟩,(R (R Z2082 u112 112) u120 120),Z3415⟩,⟨⟨(R Z701 u110 110),(R Z5403 u90 90),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1591,Z7416,Z1591,Z1591⟩,Z2560,Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4649 u48 48) u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z973,(R (R Z5838 u48 48) u112 112),Z973,Z973⟩,(R Z1815 u107 107),(R u126 Z2815 126)⟩,⟨⟨(R u71 Z329 71),Z4997,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1148 7),Z6799,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z1931,(R u126 Z3208 126)⟩,⟨⟨(R Z540 u76 76),Z5216,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1392,Z7078,Z1392,Z1392⟩,(R (R u106 Z2186 106) u122 122),Z3454⟩,⟨⟨(R u71 Z745 71),(R Z5479 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1639,Z7517,Z1639,Z1639⟩,Z2625,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3823,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z817 1),(R (R Z5601 u48 48) u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1689 65),(R Z7690 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u56 (R u52 Z2672 52) 56)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4772 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1056,(R Z6309 u28 28),Z1056,Z1056⟩,(R u52 Z1835 52),(R u57 Z2938 57)⟩,⟨⟨(R u71 Z365 71),(R (R Z5086 u84 84) u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1229 u84 84),Z6865,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R Z1976 u110 110),Z3323⟩,⟨⟨Z621,Z5301,Z621,Z621⟩,⟨(R Z1497 u125 125),(R Z7205 u28 28),(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R Z2318 u47 47),Z3530⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3873,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z879,(R (R Z5689 u48 48) u112 112),Z879,Z879⟩,Z1739,Z2741⟩,⟨⟨Z289,(R Z4853 u76 76),Z289,Z289⟩,⟨(R Z1098 u30 30),Z6718,(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R Z1867 u116 116),(R u57 Z3020 57)⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5131 u48 48) u84 84) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1309 u28 28) u30 30),Z6900,(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,(R u71 Z2022 71),Z3373⟩,⟨⟨Z654,(R Z5359 u90 90),Z654,Z654⟩,⟨(R Z1578 u63 63),(R Z7297 u28 28),(R Z1578 u63 63),(R Z1578 u63 63)⟩,(R u57 Z2518 57),Z3591⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4162 u48 48) u84 84) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z938,Z5748,Z938,Z938⟩,Z1761,(R u62 Z2777 62)⟩,⟨⟨(R u7 Z316 7),(R Z4921 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1126,Z6779,Z1126,Z1126⟩,Z1911,(R (R Z3119 u116 116) u122 122)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5178 u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1373,Z7017,Z1373,Z1373⟩,(R u57 Z2099 57),Z3424⟩,⟨⟨Z705,Z5425,Z705,Z705⟩,⟨(R u127 Z1597 127),(R Z7445 u28 28),(R u127 Z1597 127),(R u127 Z1597 127)⟩,Z2593,Z3637⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4654 u48 48) u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u52 Z980 52),(R (R Z5848 u48 48) u112 112),(R u52 Z980 52),(R u52 Z980 52)⟩,Z1819,Z2825⟩,⟨⟨(R u71 Z333 71),(R (R Z5040 u48 48) u112 112),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1163 71),Z6807,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z1945,(R u127 (R u111 Z3245 111) 127)⟩,⟨⟨(R Z545 u107 107),(R (R Z5240 u48 48) u112 112),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z7097 u28 28),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,Z2204,Z3470⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R (R Z5492 u48 48) u112 112),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1644,Z7547,Z1644,Z1644⟩,Z2651,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3835,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z843 65),(R (R Z5633 u48 48) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1698 65),Z7713,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u56 (R u52 Z2678 52) 56)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4787 u76 76) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1070,Z6357,Z1070,Z1070⟩,Z1845,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z369 71),(R Z5097 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6886,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R u7 Z1987 7),Z3328⟩,⟨⟨Z629,(R Z5321 u90 90),Z629,Z629⟩,⟨(R u126 Z1535 126),Z7220,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u111 Z2334 111),Z3550⟩⟩,⟨⟨⟨Z35,Z3877,Z35,Z35⟩,⟨Z897,Z5696,Z897,Z897⟩,Z1744,Z2755⟩,⟨⟨Z293,(R (R (R Z4883 u48 48) u76 76) u112 112),Z293,Z293⟩,⟨Z1104,Z6735,Z1104,Z1104⟩,Z1871,(R u57 Z3033 57)⟩,⟨⟨(R u65 Z428 65),(R Z5136 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z6922 u28 28),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R Z2052 u48 48),Z3382⟩,⟨⟨(R Z675 u30 30),(R (R (R (R Z5383 u48 48) u90 90) u107 107) u112 112),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1582,(R Z7322 u28 28),Z1582,Z1582⟩,(R u121 Z2541 121),Z3609⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4342 u48 48) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z958,(R (R (R Z5798 u48 48) u107 107) u112 112),Z958,Z958⟩,Z1788,(R u62 (R u56 Z2786 56) 62)⟩,⟨⟨(R u71 Z320 71),(R Z4940 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1132 7),Z6785,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z1921,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z503,(R Z5185 u84 84),Z503,Z503⟩,⟨Z1379,Z7048,Z1379,Z1379⟩,(R u121 Z2126 121),Z3430⟩,⟨⟨(R u7 Z716 7),(R (R Z5447 u48 48) u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1614,Z7461,Z1614,Z1614⟩,(R (R Z2608 u116 116) u122 122),Z3645⟩⟩,⟨⟨⟨Z161,(R (R Z4665 u48 48) u112 112),Z161,Z161⟩,⟨(R u52 Z989 52),Z6041,(R u52 Z989 52),(R u52 Z989 52)⟩,Z1823,(R Z2851 u63 63)⟩,⟨⟨(R u7 Z337 7),(R Z5059 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1171 71),Z6818,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z1954,(R u127 Z3255 127)⟩,⟨⟨Z551,(R (R Z5251 u48 48) u112 112),Z551,Z551⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z7153,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,Z2250,Z3489⟩,⟨⟨(R Z780 u48 48),Z5504,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1652,(R Z7588 u28 28),Z1652,Z1652⟩,Z2657,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3756,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z806 u76 76) u112 112),(R Z5557 u107 107),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1657,(R Z7593 u28 28),Z1657,Z1657⟩,(R Z2662 u116 116)⟩,⟨⟨Z166,(R (R (R Z4744 u48 48) u76 76) u112 112),Z166,Z166⟩,⟨Z1044,Z6103,Z1044,Z1044⟩,(R u52 Z1828 52),(R u127 Z2868 127)⟩,⟨⟨(R u7 Z342 7),(R Z5071 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1193,(R Z6843 u28 28),Z1193,Z1193⟩,Z1963,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨Z561,Z5264,Z561,Z561⟩,⟨(R Z1472 u30 30),Z7188,(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R Z2266 u42 42),Z3505⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3858,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z853 65),(R (R (R Z5673 u48 48) u107 107) u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1706,(R Z7759 u28 28),Z1706,Z1706⟩,(R u56 (R u52 Z2683 52) 56)⟩,⟨⟨Z268,(R Z4826 u76 76),Z268,Z268⟩,⟨Z1076,(R Z6409 u28 28),Z1076,Z1076⟩,Z1853,(R u121 Z2961 121)⟩,⟨⟨(R u1 Z392 1),(R Z5110 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),(R Z6891 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u71 Z2010 71),Z3351⟩,⟨⟨Z644,(R (R (R Z5345 u48 48) u90 90) u112 112),Z644,Z644⟩,⟨(R Z1547 u90 90),(R Z7251 u28 28),(R Z1547 u90 90),(R Z1547 u90 90)⟩,(R u62 Z2358 62),Z3569⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3903 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5719 u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u106 Z1752 106),(R Z2766 u125 125)⟩,⟨⟨Z298,(R Z4892 u76 76),Z298,Z298⟩,⟨Z1114,Z6744,Z1114,Z1114⟩,Z1897,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨Z443,(R (R Z5159 u84 84) u107 107),Z443,Z443⟩,⟨(R Z1363 u28 28),Z6942,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R Z2079 u120 120),Z3390⟩,⟨⟨Z689,(R (R (R Z5398 u48 48) u90 90) u112 112),Z689,Z689⟩,⟨(R u127 Z1588 127),Z7404,(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R u121 Z2550 121),Z3615⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4488 u48 48) u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z968 u84 84),(R (R Z5819 u48 48) u112 112),(R Z968 u84 84),(R Z968 u84 84)⟩,Z1797,(R u126 Z2803 126)⟩,⟨⟨(R u71 Z326 71),Z4967,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1143 7),Z6795,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z1926,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨Z518,(R Z5206 u90 90),Z518,Z518⟩,⟨Z1389,(R Z7072 u28 28),Z1389,Z1389⟩,(R u106 Z2177 106),Z3445⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5474 u48 48) u107 107) u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1635,Z7505,Z1635,Z1635⟩,(R u52 Z2619 52),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3801,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z810 u76 76) u112 112),(R Z5589 u107 107),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u1 Z1666 1),Z7626,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u56 (R u52 Z2667 52) 56)⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R (R Z4761 u48 48) u76 76) u84 84) u112 112),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1051,Z6183,Z1051,Z1051⟩,(R u52 Z1832 52),(R u56 (R u52 Z2885 52) 56)⟩,⟨⟨(R u71 Z362 71),(R (R Z5082 u84 84) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1203,Z6856,Z1203,Z1203⟩,(R Z1972 u110 110),Z3319⟩,⟨⟨Z599,(R (R Z5293 u48 48) u112 112),Z599,Z599⟩,⟨Z1490,Z7197,Z1490,Z1490⟩,Z2304,Z3521⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3864,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z869,(R (R Z5680 u48 48) u112 112),Z869,Z869⟩,⟨Z1735,Z7826,Z1735,Z1735⟩,Z2722⟩,⟨⟨Z286,(R Z4844 u76 76),Z286,Z286⟩,⟨Z1088,(R Z6495 u28 28),Z1088,Z1088⟩,Z1862,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u1 Z405 1),(R Z5125 u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1279 121),Z6895,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u111 (R u71 Z2018 71) 111),Z3357⟩,⟨⟨Z651,(R (R (R Z5356 u48 48) u90 90) u112 112),Z651,Z651⟩,⟨Z1564,Z7267,Z1564,Z1564⟩,(R (R u111 (R Z2449 u107 107) 111) u112 112),Z3575⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4026 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z919,(R (R Z5734 u48 48) u112 112),Z919,Z919⟩,(R u106 Z1756 106),(R Z2771 u125 125)⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4914 u48 48) u84 84) u112 112),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1123,(R Z6754 u28 28),Z1123,Z1123⟩,Z1902,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R Z462 u42 42),(R (R (R Z5173 u48 48) u84 84) u112 112),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1369,Z6975,Z1369,Z1369⟩,Z2083,Z3417⟩,⟨⟨(R Z702 u110 110),(R Z5406 u90 90),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u127 Z1592 127),Z7418,(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R u52 Z2576 52),Z3632⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4650 u48 48) u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u52 Z974 52),(R (R Z5839 u48 48) u112 112),(R u52 Z974 52),(R u52 Z974 52)⟩,(R Z1816 u107 107),(R u126 Z2816 126)⟩,⟨⟨(R u71 Z330 71),Z5006,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1149 7),Z6801,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z1935,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5220,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1393,Z7082,Z1393,Z1393⟩,(R (R (R u106 Z2187 106) u110 110) u122 122),Z3456⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R Z5481 u48 48) u112 112),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1640,Z7521,Z1640,Z1640⟩,Z2629,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3824,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z819 1),(R (R Z5625 u48 48) u112 112),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1692 65),(R Z7693 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u56 (R u52 Z2673 52) 56)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4777 u48 48) u76 76) u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1058,(R Z6311 u28 28),Z1058,Z1058⟩,Z1836,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z366 71),(R Z5088 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z6874,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,Z1977,Z3325⟩,⟨⟨Z625,Z5308,Z625,Z625⟩,⟨(R Z1498 u125 125),Z7207,(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R Z2319 u47 47),Z3531⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z881,(R (R Z5691 u48 48) u112 112),Z881,Z881⟩,(R u106 Z1740 106),Z2743⟩,⟨⟨Z290,(R Z4857 u76 76),Z290,Z290⟩,⟨(R Z1100 u30 30),Z6719,(R Z1100 u30 30),(R Z1100 u30 30)⟩,(R Z1868 u116 116),(R u57 Z3021 57)⟩,⟨⟨(R u65 Z422 65),(R Z5132 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6903,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,(R u111 (R u71 Z2023 71) 111),Z3375⟩,⟨⟨Z657,(R (R (R Z5366 u48 48) u90 90) u112 112),Z657,Z657⟩,⟨(R Z1579 u63 63),Z7300,(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u57 Z2524 57),Z3594⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4170 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z940,(R (R (R Z5789 u48 48) u107 107) u112 112),Z940,Z940⟩,Z1765,(R u62 Z2780 62)⟩,⟨⟨(R u7 Z317 7),Z4925,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1127,Z6780,Z1127,Z1127⟩,Z1914,(R Z3120 u122 122)⟩,⟨⟨Z493,(R Z5179 u84 84),Z493,Z493⟩,⟨Z1375,Z7039,Z1375,Z1375⟩,(R u121 (R u106 Z2115 106) 121),Z3425⟩,⟨⟨(R u7 Z707 7),Z5431,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u127 Z1598 127),(R Z7446 u28 28),(R u127 Z1598 127),(R u127 Z1598 127)⟩,Z2596,Z3641⟩⟩,⟨⟨⟨Z141,(R (R Z4655 u48 48) u112 112),Z141,Z141⟩,⟨Z982,Z5855,Z982,Z982⟩,Z1820,(R u56 Z2826 56)⟩,⟨⟨Z334,Z5042,Z334,Z334⟩,⟨(R u71 Z1165 71),(R Z6808 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z1950,(R u127 Z3246 127)⟩,⟨⟨Z547,Z5241,Z547,Z547⟩,⟨(R (R Z1443 u76 76) u90 90),Z7107,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,(R Z2212 u47 47),Z3471⟩,⟨⟨Z758,Z5494,Z758,Z758⟩,⟨Z1646,(R Z7568 u28 28),Z1646,Z1646⟩,Z2652,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3837,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z845 65),(R (R Z5634 u48 48) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1700 65),Z7718,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u56 (R u52 Z2679 52) 56)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R (R Z4792 u48 48) u76 76) u90 90) u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1072,Z6359,Z1072,Z1072⟩,Z1846,(R u57 Z2948 57)⟩,⟨⟨(R u71 Z370 71),(R Z5100 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z6887,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,(R u7 Z1990 7),Z3333⟩,⟨⟨Z631,(R Z5325 u90 90),Z631,Z631⟩,⟨(R u126 Z1536 126),Z7227,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u111 Z2336 111),Z3563⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3878,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z909,Z5698,Z909,Z909⟩,(R u106 Z1746 106),Z2757⟩,⟨⟨Z294,(R (R (R Z4884 u48 48) u76 76) u112 112),Z294,Z294⟩,⟨Z1105,Z6737,Z1105,Z1105⟩,Z1876,(R u57 Z3034 57)⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5141 u48 48) u84 84) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1341,Z6925,Z1341,Z1341⟩,Z2057,Z3384⟩,⟨⟨(R Z678 u30 30),(R (R Z5388 u90 90) u107 107),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u127 Z1583 127),Z7378,(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R u121 Z2542 121),Z3610⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4380,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z961,(R (R (R Z5800 u48 48) u107 107) u112 112),Z961,Z961⟩,Z1789,(R u62 (R u56 Z2787 56) 62)⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4945 u48 48) u90 90) u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1135 7),Z6786,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z1922,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z509,(R Z5188 u84 84),Z509,Z509⟩,⟨Z1384,(R Z7058 u28 28),Z1384,Z1384⟩,(R u121 Z2128 121),Z3433⟩,⟨⟨(R u7 Z719 7),Z5450,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7463,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R (R Z2610 u116 116) u122 122),Z3647⟩⟩,⟨⟨⟨Z162,(R (R Z4666 u48 48) u112 112),Z162,Z162⟩,⟨Z1023,Z6043,Z1023,Z1023⟩,(R u52 Z1824 52),(R u127 Z2862 127)⟩,⟨⟨(R u7 Z338 7),(R Z5061 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1172 71),(R Z6829 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z1956,(R u127 (R u111 Z3256 111) 127)⟩,⟨⟨Z553,Z5252,Z553,Z553⟩,⟨Z1447,Z7158,Z1447,Z1447⟩,Z2251,Z3498⟩,⟨⟨(R Z782 u48 48),Z5519,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1653,(R Z7589 u28 28),Z1653,Z1653⟩,Z2658,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z807 u76 76) u112 112),(R (R Z5570 u48 48) u112 112),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1658,(R Z7596 u28 28),Z1658,Z1658⟩,(R Z2663 u116 116)⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4752 u76 76) u84 84) u90 90),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1046,Z6115,Z1046,Z1046⟩,Z1829,(R u127 Z2869 127)⟩,⟨⟨(R u7 Z343 7),(R (R Z5073 u84 84) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u56 Z1195 56),(R Z6844 u28 28),(R u56 Z1195 56),(R u56 Z1195 56)⟩,Z1966,(R u126 Z3303 126)⟩,⟨⟨Z564,(R (R (R Z5278 u48 48) u107 107) u112 112),Z564,Z564⟩,⟨Z1484,Z7191,Z1484,Z1484⟩,(R u106 Z2282 106),Z3506⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3859,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z854 65),(R Z5675 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1712,Z7777,Z1712,Z1712⟩,(R u56 (R u52 Z2684 52) 56)⟩,⟨⟨Z269,(R Z4838 u76 76),Z269,Z269⟩,⟨Z1077,(R Z6411 u28 28),Z1077,Z1077⟩,Z1855,(R u121 Z2962 121)⟩,⟨⟨(R u1 Z395 1),(R Z5113 u84 84),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 Z1274 121),Z6892,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u111 (R u71 Z2012 71) 111),Z3352⟩,⟨⟨Z646,(R Z5350 u90 90),Z646,Z646⟩,⟨Z1553,(R Z7252 u28 28),Z1553,Z1553⟩,(R u62 Z2368 62),Z3570⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3978 u76 76) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z915 u90 90),(R Z5723 u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,(R u106 Z1753 106),(R Z2767 u125 125)⟩,⟨⟨(R u7 Z304 7),(R Z4904 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1115,Z6750,Z1115,Z1115⟩,Z1898,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨Z452,(R (R Z5163 u84 84) u107 107),Z452,Z452⟩,⟨(R Z1364 u28 28),Z6946,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R (R Z2080 u112 112) u120 120),Z3412⟩,⟨⟨Z692,(R (R (R Z5399 u48 48) u90 90) u112 112),Z692,Z692⟩,⟨(R u127 Z1589 127),Z7407,(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R u121 Z2551 121),Z3616⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4548,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z969,(R (R Z5821 u48 48) u112 112),Z969,Z969⟩,(R Z1813 u107 107),(R u126 Z2806 126)⟩,⟨⟨(R u71 Z327 71),(R Z4993 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1145 7),(R Z6796 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z1928,(R u126 Z3201 126)⟩,⟨⟨Z519,Z5210,Z519,Z519⟩,⟨Z1390,Z7075,Z1390,Z1390⟩,(R (R (R u106 Z2183 106) u110 110) u122 122),Z3446⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R Z5475 u107 107),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1637,(R Z7512 u28 28),Z1637,Z1637⟩,(R u52 Z2620 52),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3805,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z811,(R (R Z5591 u48 48) u112 112),Z811,Z811⟩,⟨(R u1 Z1668 1),Z7636,(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u52 Z2670 52)⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4762 u76 76) u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1053,Z6219,Z1053,Z1053⟩,Z1833,(R u56 Z2888 56)⟩,⟨⟨(R u71 Z363 71),(R (R Z5083 u84 84) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1210,Z6858,Z1210,Z1210⟩,(R Z1974 u110 110),Z3321⟩,⟨⟨Z609,(R (R Z5294 u48 48) u112 112),Z609,Z609⟩,⟨(R Z1495 u125 125),Z7203,(R Z1495 u125 125),(R Z1495 u125 125)⟩,Z2313,Z3522⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3866,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z875,(R (R Z5687 u48 48) u112 112),Z875,Z875⟩,(R Z1736 u42 42),Z2735⟩,⟨⟨Z287,(R Z4845 u76 76),Z287,Z287⟩,⟨Z1092,Z6713,Z1092,Z1092⟩,(R Z1865 u116 116),(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u65 Z415 65),(R Z5127 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),Z6896,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u71 Z2019 71),Z3359⟩,⟨⟨Z652,(R Z5357 u90 90),Z652,Z652⟩,⟨Z1574,Z7273,Z1574,Z1574⟩,Z2507,Z3579⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4030 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z926,(R (R Z5736 u48 48) u112 112),Z926,Z926⟩,Z1757,Z2772⟩,⟨⟨(R u7 Z314 7),(R Z4915 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1124,Z6757,Z1124,Z1124⟩,Z1903,Z3107⟩,⟨⟨(R u106 Z473 106),(R (R (R Z5174 u48 48) u84 84) u112 112),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1370,(R Z6982 u28 28),Z1370,Z1370⟩,(R u57 Z2095 57),Z3420⟩,⟨⟨(R Z703 u110 110),(R Z5413 u90 90),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u127 Z1594 127),Z7427,(R u127 Z1594 127),(R u127 Z1594 127)⟩,Z2585,Z3633⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4651 u48 48) u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z976,(R (R Z5841 u48 48) u112 112),Z976,Z976⟩,(R Z1817 u107 107),(R u126 Z2818 126)⟩,⟨⟨(R u71 Z331 71),(R Z5027 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1158 71),Z6802,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z1936,(R u127 (R u111 Z3243 111) 127)⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z5223,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1427,Z7083,Z1427,Z1427⟩,(R (R (R u106 Z2188 106) u110 110) u122 122),Z3458⟩,⟨⟨(R u71 Z748 71),(R (R Z5488 u48 48) u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1642,(R Z7524 u28 28),Z1642,Z1642⟩,Z2630,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3830,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z823 1),Z5628,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1694 65),Z7698,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u52 Z2676 52)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4778 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1064,Z6335,Z1064,Z1064⟩,(R u52 Z1837 52),(R u57 Z2943 57)⟩,⟨⟨(R u71 Z367 71),(R (R (R Z5095 u48 48) u84 84) u112 112),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6884,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R u7 Z1981 7),Z3326⟩,⟨⟨Z626,(R Z5315 u90 90),Z626,Z626⟩,⟨(R Z1499 u125 125),Z7211,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2320,Z3545⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3875,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z882,Z5693,Z882,Z882⟩,Z1741,Z2744⟩,⟨⟨Z291,(R (R (R (R Z4869 u48 48) u76 76) u107 107) u112 112),Z291,Z291⟩,⟨(R Z1102 u30 30),Z6720,(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R Z1869 u116 116),(R u57 Z3022 57)⟩,⟨⟨(R u65 Z424 65),(R Z5133 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6905,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,Z2030,Z3376⟩,⟨⟨Z663,(R Z5367 u90 90),Z663,Z663⟩,⟨Z1580,Z7303,Z1580,Z1580⟩,(R u121 Z2535 121),Z3596⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4286 u48 48) u90 90) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z942,(R (R (R Z5796 u48 48) u107 107) u112 112),Z942,Z942⟩,Z1773,(R u62 Z2781 62)⟩,⟨⟨(R u71 Z318 71),Z4931,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1128,Z6782,Z1128,Z1128⟩,Z1919,(R (R Z3121 u116 116) u122 122)⟩,⟨⟨Z499,(R Z5181 u84 84),Z499,Z499⟩,⟨Z1376,Z7042,Z1376,Z1376⟩,(R u121 (R u106 Z2117 106) 121),Z3427⟩,⟨⟨(R u7 Z710 7),(R (R Z5436 u48 48) u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1600,(R Z7449 u28 28),Z1600,Z1600⟩,Z2605,Z3642⟩⟩,⟨⟨⟨Z156,(R (R Z4658 u48 48) u112 112),Z156,Z156⟩,⟨(R u52 Z983 52),Z5858,(R u52 Z983 52),(R u52 Z983 52)⟩,(R u52 Z1821 52),(R u56 Z2832 56)⟩,⟨⟨(R u7 Z335 7),(R (R Z5057 u84 84) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1167 71),Z6811,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z1951,(R u127 (R u111 Z3247 111) 127)⟩,⟨⟨Z548,Z5245,Z548,Z548⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z7123,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,Z2213,Z3472⟩,⟨⟨Z770,Z5497,Z770,Z770⟩,⟨Z1649,(R Z7578 u28 28),Z1649,Z1649⟩,Z2655,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3840,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z847 65),(R (R Z5636 u48 48) u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1701 65),(R Z7749 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u52 Z2680 52)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4797 u76 76) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1073,Z6375,Z1073,Z1073⟩,Z1848,(R u121 Z2955 121)⟩,⟨⟨Z386,(R (R Z5106 u84 84) u107 107),Z386,Z386⟩,⟨Z1235,Z6888,Z1235,Z1235⟩,(R u7 Z1993 7),Z3337⟩,⟨⟨Z632,(R Z5328 u90 90),Z632,Z632⟩,⟨(R u126 Z1541 126),(R Z7228 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2339,Z3564⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3879,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z5700,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u106 Z1749 106),Z2758⟩,⟨⟨Z295,(R (R (R Z4885 u48 48) u76 76) u112 112),Z295,Z295⟩,⟨Z1106,(R Z6738 u28 28),Z1106,Z1106⟩,Z1879,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨(R u65 Z431 65),(R Z5144 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1352,Z6928,Z1352,Z1352⟩,Z2069,Z3385⟩,⟨⟨Z679,(R (R (R Z5390 u48 48) u90 90) u112 112),Z679,Z679⟩,⟨Z1584,Z7398,Z1584,Z1584⟩,(R u121 Z2544 121),Z3611⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4423,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z964 u84 84),(R Z5809 u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,Z1790,(R u62 Z2789 62)⟩,⟨⟨(R u71 Z322 71),(R Z4946 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1137 7),Z6788,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z1923,(R u62 Z3181 62)⟩,⟨⟨Z514,(R Z5193 u90 90),Z514,Z514⟩,⟨Z1386,Z7064,Z1386,Z1386⟩,(R u106 Z2164 106),Z3437⟩,⟨⟨(R u7 Z722 7),(R (R Z5457 u48 48) u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7469,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R Z2611 u122 122),Z3649⟩⟩,⟨⟨⟨Z163,(R (R Z4667 u48 48) u112 112),Z163,Z163⟩,⟨Z1030,Z6047,Z1030,Z1030⟩,Z1825,Z2863⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5066 u48 48) u84 84) u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1174 71),Z6834,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z1957,(R u127 (R u111 Z3257 111) 127)⟩,⟨⟨Z555,Z5253,Z555,Z555⟩,⟨Z1461,Z7163,Z1461,Z1461⟩,Z2252,Z3500⟩,⟨⟨(R Z783 u48 48),Z5521,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1654,(R Z7590 u28 28),Z1654,Z1654⟩,Z2659,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3778,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z808 u112 112),Z5575,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1659,Z7607,Z1659,Z1659⟩,(R Z2664 u116 116)⟩,⟨⟨(R Z189 u76 76),(R (R Z4754 u76 76) u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1047,Z6175,Z1047,Z1047⟩,(R u52 Z1830 52),(R Z2874 u120 120)⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u56 Z1197 56),Z6849,(R u56 Z1197 56),(R u56 Z1197 56)⟩,Z1969,Z3317⟩,⟨⟨(R Z569 u28 28),(R (R Z5285 u48 48) u112 112),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1485,(R Z7192 u28 28),Z1485,Z1485⟩,(R (R (R Z2293 u76 76) u107 107) u112 112),Z3517⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3860,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z856 65),(R Z5676 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1733 u42 42),Z7798,(R Z1733 u42 42),(R Z1733 u42 42)⟩,(R u56 (R u52 Z2685 52) 56)⟩,⟨⟨Z270,(R (R (R Z4842 u48 48) u76 76) u112 112),Z270,Z270⟩,⟨Z1079,(R Z6453 u28 28),Z1079,Z1079⟩,Z1857,(R u121 Z2963 121)⟩,⟨⟨(R u1 Z396 1),(R (R (R Z5120 u48 48) u84 84) u112 112),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1276 121),Z6893,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u71 Z2013 71),Z3353⟩,⟨⟨Z647,(R Z5352 u90 90),Z647,Z647⟩,⟨Z1554,(R Z7253 u28 28),Z1554,Z1554⟩,(R u127 (R u111 Z2441 111) 127),Z3572⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4002 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5725 u48 48) u112 112),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z1754,(R Z2769 u125 125)⟩,⟨⟨(R u7 Z305 7),(R (R Z4905 u84 84) u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1118,Z6751,Z1118,Z1118⟩,Z1899,(R u121 Z3059 121)⟩,⟨⟨Z454,(R (R (R Z5165 u48 48) u84 84) u112 112),Z454,Z454⟩,⟨(R Z1365 u28 28),Z6952,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R (R Z2081 u112 112) u120 120),Z3413⟩,⟨⟨(R Z700 u110 110),(R (R (R Z5401 u48 48) u90 90) u112 112),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1590,(R Z7413 u28 28),Z1590,Z1590⟩,Z2556,Z3619⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4594 u48 48) u107 107) u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z971,Z5833,Z971,Z971⟩,Z1814,(R u126 Z2807 126)⟩,⟨⟨(R u71 Z328 71),(R (R Z4995 u48 48) u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1146 7),Z6798,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z1929,(R u126 Z3203 126)⟩,⟨⟨Z531,(R (R Z5215 u48 48) u112 112),Z531,Z531⟩,⟨Z1391,Z7077,Z1391,Z1391⟩,(R (R (R u106 Z2185 106) u110 110) u122 122),Z3447⟩,⟨⟨(R u71 Z742 71),(R Z5476 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1638,Z7515,Z1638,Z1638⟩,(R u52 Z2623 52),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3806,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z814 1),Z5593,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1672 1),Z7668,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u56 (R u52 Z2671 52) 56)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4766 u76 76) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1054,Z6295,Z1054,Z1054⟩,(R u52 Z1834 52),(R u56 (R u52 Z2897 52) 56)⟩,⟨⟨(R u71 Z364 71),(R (R Z5084 u84 84) u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1222,Z6864,Z1222,Z1222⟩,(R Z1975 u110 110),Z3322⟩,⟨⟨Z620,(R (R Z5296 u48 48) u112 112),Z620,Z620⟩,⟨(R Z1496 u125 125),Z7204,(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R Z2316 u47 47),Z3524⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3868,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z877,(R (R Z5688 u48 48) u112 112),Z877,Z877⟩,(R Z1738 u42 42),Z2740⟩,⟨⟨Z288,(R (R (R Z4852 u48 48) u76 76) u112 112),Z288,Z288⟩,⟨Z1095,Z6717,Z1095,Z1095⟩,Z1866,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u65 Z418 65),(R (R Z5129 u84 84) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1282 u90 90),Z6897,(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u111 (R u71 Z2021 71) 111),Z3372⟩,⟨⟨Z653,(R Z5358 u90 90),Z653,Z653⟩,⟨(R Z1577 u63 63),Z7278,(R Z1577 u63 63),(R Z1577 u63 63)⟩,(R u57 Z2512 57),Z3589⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4131 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z928,Z5741,Z928,Z928⟩,(R u106 Z1758 106),(R u62 (R u56 Z2774 56) 62)⟩,⟨⟨(R u7 Z315 7),(R Z4919 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1125,Z6759,Z1125,Z1125⟩,Z1905,(R (R Z3118 u116 116) u122 122)⟩,⟨⟨(R u106 Z484 106),(R (R (R Z5176 u48 48) u84 84) u112 112),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1372,Z6985,Z1372,Z1372⟩,(R u57 Z2097 57),Z3422⟩,⟨⟨(R Z704 u110 110),Z5419,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u127 Z1595 127),Z7437,(R u127 Z1595 127),(R u127 Z1595 127)⟩,Z2592,Z3635⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4652 u48 48) u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u52 Z977 52),(R (R Z5845 u48 48) u112 112),(R u52 Z977 52),(R u52 Z977 52)⟩,Z1818,(R Z2821 u120 120)⟩,⟨⟨(R u71 Z332 71),(R (R Z5036 u48 48) u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1161 71),Z6805,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z1937,(R u127 Z3244 127)⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z5235,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z7084,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,Z2198,Z3469⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R (R Z5490 u48 48) u112 112),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1643,Z7541,Z1643,Z1643⟩,Z2632,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3833,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z840 65),(R (R Z5632 u48 48) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1695 65),Z7707,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u56 (R u52 Z2677 52) 56)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4782 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1067,Z6351,Z1067,Z1067⟩,(R u52 Z1838 52),(R u57 Z2944 57)⟩,⟨⟨(R u71 Z368 71),(R Z5096 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1232 u120 120),Z6885,(R Z1232 u120 120),(R Z1232 u120 120)⟩,(R u7 Z1984 7),Z3327⟩,⟨⟨Z628,(R (R (R Z5320 u48 48) u90 90) u112 112),Z628,Z628⟩,⟨(R u126 Z1530 126),(R Z7217 u28 28),(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u111 Z2332 111),Z3547⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3876,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z887,Z5694,Z887,Z887⟩,(R u106 Z1743 106),Z2751⟩,⟨⟨Z292,(R (R (R Z4876 u48 48) u76 76) u112 112),Z292,Z292⟩,⟨Z1103,Z6734,Z1103,Z1103⟩,(R Z1870 u116 116),(R u57 Z3032 57)⟩,⟨⟨(R u65 Z427 65),(R Z5134 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1312 u28 28),Z6906,(R Z1312 u28 28),(R Z1312 u28 28)⟩,(R u56 Z2042 56),Z3380⟩,⟨⟨Z667,(R Z5371 u90 90),Z667,Z667⟩,⟨Z1581,(R Z7310 u28 28),Z1581,Z1581⟩,(R u121 Z2538 121),Z3606⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4288 u48 48) u90 90) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z943,(R (R (R Z5797 u48 48) u107 107) u112 112),Z943,Z943⟩,Z1787,(R u62 (R u56 Z2783 56) 62)⟩,⟨⟨(R u71 Z319 71),Z4935,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1129,(R Z6783 u28 28),Z1129,Z1129⟩,Z1920,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z500,(R Z5183 u84 84),Z500,Z500⟩,⟨Z1377,(R Z7043 u28 28),Z1377,Z1377⟩,(R u121 (R u106 Z2119 106) 121),Z3428⟩,⟨⟨(R u7 Z713 7),(R Z5445 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1606,Z7454,Z1606,Z1606⟩,(R (R Z2607 u116 116) u122 122),Z3644⟩⟩,⟨⟨⟨Z158,(R (R Z4660 u48 48) u112 112),Z158,Z158⟩,⟨(R u52 Z986 52),Z6029,(R u52 Z986 52),(R u52 Z986 52)⟩,Z1822,Z2838⟩,⟨⟨(R u7 Z336 7),(R Z5058 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1169 71),Z6813,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z1953,(R u127 (R u111 Z3254 111) 127)⟩,⟨⟨Z550,(R Z5249 u107 107),Z550,Z550⟩,⟨(R (R Z1445 u76 76) u84 84),Z7147,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,Z2242,Z3475⟩,⟨⟨Z779,Z5501,Z779,Z779⟩,⟨Z1650,Z7583,Z1650,Z1650⟩,Z2656,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3841,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z849 65),Z5648,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1703 65),(R Z7753 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u52 Z2681 52)⟩,⟨⟨Z247,(R Z4807 u76 76),Z247,Z247⟩,⟨Z1074,Z6379,Z1074,Z1074⟩,Z1849,(R u121 Z2956 121)⟩,⟨⟨Z387,(R (R (R Z5108 u48 48) u84 84) u112 112),Z387,Z387⟩,⟨(R u57 Z1239 57),Z6889,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u7 Z1996 7),Z3339⟩,⟨⟨Z635,(R Z5338 u90 90),Z635,Z635⟩,⟨(R u126 Z1542 126),(R Z7238 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R (R Z2346 u110 110) u125 125),Z3566⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3881,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z5703,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,Z1750,Z2761⟩,⟨⟨Z296,(R (R (R Z4887 u48 48) u76 76) u112 112),Z296,Z296⟩,⟨Z1108,Z6741,Z1108,Z1108⟩,Z1893,(R u121 Z3046 121)⟩,⟨⟨Z436,(R Z5146 u84 84),Z436,Z436⟩,⟨Z1358,(R Z6936 u28 28),Z1358,Z1358⟩,(R (R Z2077 u112 112) u120 120),Z3386⟩,⟨⟨Z680,(R Z5393 u90 90),Z680,Z680⟩,⟨Z1585,(R Z7401 u28 28),Z1585,Z1585⟩,(R u121 Z2547 121),Z3613⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4480 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z966 u84 84),(R Z5812 u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,Z1791,(R u62 Z2790 62)⟩,⟨⟨(R u71 Z324 71),(R Z4950 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1139 7),Z6793,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z1924,(R u62 Z3182 62)⟩,⟨⟨Z515,(R Z5196 u90 90),Z515,Z515⟩,⟨Z1387,Z7068,Z1387,Z1387⟩,(R u106 Z2166 106),Z3441⟩,⟨⟨(R u71 Z733 71),Z5458,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7490,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R (R Z2612 u116 116) u122 122),Z3651⟩⟩,⟨⟨⟨Z164,(R (R Z4668 u48 48) u112 112),Z164,Z164⟩,⟨Z1032,Z6057,Z1032,Z1032⟩,(R u52 Z1826 52),(R u127 Z2865 127)⟩,⟨⟨(R u7 Z340 7),(R Z5067 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1175 71),Z6838,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z1960,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨Z557,Z5254,Z557,Z557⟩,⟨(R Z1469 u30 30),Z7166,(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2262,Z3501⟩,⟨⟨Z787,(R Z5523 u107 107),Z787,Z787⟩,⟨Z1655,(R Z7591 u28 28),Z1655,Z1655⟩,(R Z2660 u116 116),Z3738⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29051 ok29051)
