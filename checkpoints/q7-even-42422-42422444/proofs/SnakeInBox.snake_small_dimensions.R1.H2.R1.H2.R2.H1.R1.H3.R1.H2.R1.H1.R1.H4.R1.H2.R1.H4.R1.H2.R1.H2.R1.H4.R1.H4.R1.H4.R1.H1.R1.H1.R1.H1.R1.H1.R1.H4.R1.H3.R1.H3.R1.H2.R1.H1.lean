import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
private def s35464 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 85764591550475) (lf 1044931881713664038) (lf 90117)) (node (lf 2214830105) (lf 94561490010152) (lf 2214830105) (lf 2214830105)) (node (lf 180324806475784) (lf 918844280247222336) (lf 180324806475784) (lf 180324806475784)) (node (lf 16040943847) (lf 6051198665889813790732) (lf 16040943847) (lf 16040943847))) (node (node (lf 112161729937549) (lf 1053944574500093963) (lf 130856380727406) (lf 112161729937549)) (node (lf 8486322024707295297670) (lf 94563771777068) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449731143) (lf 1053954471044661324) (lf 7449731143) (lf 7449731143)) (node (lf 3260675) (lf 1071984264059142156) (lf 3260675) (lf 3260675))) (node (node (lf 46731190542357) (lf 774702702281457688) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466419) (lf 1053936878858616876) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 101166076616740) (lf 1794139) (lf 1794139)) (node (lf 3178801) (lf 7305703369191469744150) (lf 3178801) (lf 3178801))) (node (node (lf 1269787) (lf 1026906483658752028) (lf 1269787) (lf 1269787)) (node (lf 34638576148527) (lf 8633913996089433210934) (lf 34638576148527) (lf 34638576148527)) (node (lf 1603345246266892386) (lf 8191047997842755108872) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 3440987) (lf 6494001599448057430048) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597603) (lf 112159246352424) (lf 7674755353052736733222) (lf 1597603)) (node (lf 2617548835) (lf 918834384642424872) (lf 2617548835) (lf 2617548835)) (node (lf 128107132035209) (lf 14227767360) (lf 128107132035209) (lf 128107132035209)) (node (lf 1712305) (lf 1044917586317459468) (lf 1712305) (lf 1712305))) (node (node (lf 1695879) (lf 981894678989979720) (lf 8781560015069509140550) (lf 1695879)) (node (lf 128654538801314) (lf 7379535393577343860780) (lf 128654538801314) (lf 128654538801314)) (node (lf 5436448841) (lf 1053962166686400598) (lf 5436448841) (lf 5436448841)) (node (lf 3244301) (lf 7305658332095684329492) (lf 3244301) (lf 3244301))) (node (node (lf 30238247673875) (lf 102264782405656) (lf 30238247673875) (lf 30238247673875)) (node (lf 1387172460461588500) (lf 12482723892) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 999919527894007962) (lf 1071953476592713776) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3506491) (lf 972886381230080022) (lf 3506491) (lf 3506491))) (node (node (lf 837756402579759250) (lf 8633913981795782049820) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 5033746499) (lf 8412670160794827784246) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777123) (lf 972867688592605192) (lf 131407277777123) (lf 131407277777123)) (node (lf 3457383) (lf 127555698163744) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1630343) (lf 1053936877918584843) (lf 7453376415266868084784) (lf 1630343)) (node (lf 29140078370853) (lf 109959216431144) (lf 29140078370853) (lf 29140078370853)) (node (lf 129206509461699) (lf 112163608428616) (lf 129206509461699) (lf 129206509461699)) (node (lf 1859795) (lf 972865489837752332) (lf 1859795) (lf 1859795))) (node (node (lf 9731940489) (lf 9060679766) (lf 1071975472529522768) (lf 9731940489)) (node (lf 11611185293) (lf 7527172396562072010796) (lf 11611185293) (lf 11611185293)) (node (lf 5839151171) (lf 126459138850916) (lf 5839151171) (lf 5839151171)) (node (lf 3211543) (lf 1044943975133790228) (lf 3211543) (lf 3211543))) (node (node (lf 819742003801809030) (lf 128653061865496) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 105015642841239) (lf 1026932871938015284) (lf 105015642841239) (lf 105015642841239)) (node (lf 12913148743045081579550) (lf 5903588682303826657288) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3211591) (lf 7010483408616565243930) (lf 3211591) (lf 3211591))) (node (node (lf 86322065875085) (lf 7822338307344378200092) (lf 86322065875085) (lf 86322065875085)) (node (lf 15369609411) (lf 900822184887844922) (lf 15369609411) (lf 15369609411)) (node (lf 8781695141208057757862) (lf 8191147077034557440008) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375481) (lf 1071984265401319456) (lf 3375481) (lf 3375481)))) (node (node (node (lf 106507) (lf 9060679732) (lf 1071961177267748926) (lf 106507)) (node (lf 56628540153895) (lf 704552) (lf 56628540153895) (lf 56628540153895)) (node (lf 12249124504285601153036) (lf 8412670172889455689804) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16577773750) (lf 936849886958714892) (lf 16577773750) (lf 16577773750))) (node (node (lf 1812127763) (lf 983051) (lf 1812127763) (lf 1812127763)) (node (lf 1958063) (lf 8412670155297269645356) (lf 1958063) (lf 1958063)) (node (lf 118761551708308) (lf 118756652048396) (lf 118761551708308) (lf 118761551708308)) (node (lf 3244321) (lf 8191048005539336503318) (lf 3244321) (lf 3244321))) (node (node (lf 88520954912905) (lf 6862963500321660567580) (lf 88520954912905) (lf 88520954912905)) (node (lf 1515672) (lf 704564) (lf 1515672) (lf 1515672)) (node (lf 7181475939) (lf 972858892499451912) (lf 7181475939) (lf 7181475939)) (node (lf 3178833) (lf 936849887898239002) (lf 3178833) (lf 3178833))) (node (node (lf 6375596055) (lf 1026906483659030556) (lf 6375596055) (lf 6375596055)) (node (lf 56630687899719) (lf 8412670162993851039802) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040943819) (lf 1044943974328483848) (lf 16040943819) (lf 16040943819)) (node (lf 3383707) (lf 1071957877390688292) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 155659) (lf 900805696441352220) (lf 936849888703545382) (lf 155659)) (node (lf 4362346521) (lf 94563771711528) (lf 4362346521) (lf 4362346521)) (node (lf 15638012103) (lf 13422362688) (lf 15638012103) (lf 15638012103)) (node (lf 16040911023) (lf 7010429357724455305228) (lf 16040911023) (lf 16040911023))) (node (node (lf 385035) (lf 112155286831115) (lf 7453376422963449479230) (lf 385035)) (node (lf 26940786647049) (lf 1053936877918650412) (lf 26940786647049) (lf 26940786647049)) (node (lf 14966989007) (lf 1053958868151484500) (lf 14966989007) (lf 14966989007)) (node (lf 3449251) (lf 1044917586854330388) (lf 3449251) (lf 3449251))) (node (node (lf 83417800140907063963435012) (lf 8633850929201975492632) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3959873587) (lf 100059853537332) (lf 3959873587) (lf 3959873587)) (node (lf 104576584825608357357961242) (lf 101166210785318) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3375413) (lf 1044931880639922198) (lf 3375413) (lf 3375413))) (node (node (lf 85232590831888008332066826) (lf 10469408796) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911309471) (lf 954863182198341686) (lf 105015911309471) (lf 105015911309471)) (node (lf 15638241507) (lf 828750301493461000) (lf 15638241507) (lf 15638241507)) (node (lf 3342687) (lf 8191102054232423186464) (lf 3342687) (lf 3342687)))) (node (node (node (lf 2483101701) (lf 9060401192) (lf 8191291208715307974694) (lf 2483101701)) (node (lf 1351843) (lf 900822184887795752) (lf 1351843) (lf 1351843)) (node (lf 50033081294923) (lf 1026940568519524416) (lf 50033081294923) (lf 50033081294923)) (node (lf 974931) (lf 7305604284502109274124) (lf 974931) (lf 974931))) (node (node (lf 927837191354318982) (lf 13422362631) (lf 127557845958726) (lf 927837191354318982)) (node (lf 1417261) (lf 8043618180232095678508) (lf 1417261) (lf 1417261)) (node (lf 114912858317001) (lf 15301640278) (lf 114912858317001) (lf 114912858317001)) (node (lf 3162383) (lf 7305703368091958116372) (lf 3162383) (lf 3162383))) (node (node (lf 47832447000599) (lf 1053925882802470936) (lf 47832447000599) (lf 47832447000599)) (node (lf 11437512784544503578662) (lf 5771886644) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6241869853) (lf 114361558327376) (lf 6241869853) (lf 6241869853)) (node (lf 3277119) (lf 972888580253368342) (lf 3277119) (lf 3277119))) (node (node (lf 981886983952621714) (lf 954848888547180572) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1663171) (lf 981884780365398070) (lf 1663171) (lf 1663171)) (node (lf 131407277777095) (lf 7305658325498614562824) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457387) (lf 7674737335355692335136) (lf 3457387) (lf 3457387)))) (node (node (node (lf 40134926016521) (lf 102258474123275) (lf 1044943977012838448) (lf 40134926016521)) (node (lf 29140078338053) (lf 1026932871938015272) (lf 29140078338053) (lf 29140078338053)) (node (lf 1053955576194228418) (lf 116561655005256) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 991349) (lf 7453223273088327909388) (lf 991349) (lf 991349))) (node (node (lf 10805715081) (lf 119855828107354) (lf 1071984269562069086) (lf 10805715081)) (node (lf 3288719399) (lf 8633977040986658373676) (lf 3288719399) (lf 3288719399)) (node (lf 14295916691) (lf 128658296356966) (lf 14295916691) (lf 14295916691)) (node (lf 3326231) (lf 1044949472692011028) (lf 3326231) (lf 3326231))) (node (node (lf 13745439023113) (lf 819740897712603164) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802505322647) (lf 13690830900) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610177917086) (lf 7453115184498247565320) (lf 122610177917086) (lf 122610177917086)) (node (lf 3342663) (lf 8191075029336124031002) (lf 3342663) (lf 3342663))) (node (node (lf 87971467575436) (lf 8486421093999130017820) (lf 87971467575436) (lf 87971467575436)) (node (lf 15369674953) (lf 1026922976333267002) (lf 15369674953) (lf 15369674953)) (node (lf 15638257893) (lf 909828288926007304) (lf 15638257893) (lf 15638257893)) (node (lf 3473785) (lf 972868789983297572) (lf 3473785) (lf 3473785)))) (node (node (node (lf 42333143932933) (lf 837769590141796363) (lf 999907981276201030) (lf 42333143932933)) (node (lf 88858040197222780681601030) (lf 15301640232) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13758980237) (lf 1035940071327055948) (lf 13758980237) (lf 13758980237)) (node (lf 25233924212) (lf 7305766414088694906892) (lf 25233924212) (lf 25233924212))) (node (node (lf 10403094675) (lf 6715317487938654404632) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 1026915279752052780) (lf 1450033) (lf 1450033)) (node (lf 52232641372183) (lf 738672810515529750) (lf 52232641372183) (lf 52232641372183)) (node (lf 3309861) (lf 7674566193072293806102) (lf 3309861) (lf 3309861))) (node (node (lf 119307280490633) (lf 774704903586414620) (lf 119307280490633) (lf 119307280490633)) (node (lf 11585104751532957909018) (lf 119854821228596) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7181459523) (lf 5903633718300100444168) (lf 7181459523) (lf 7181459523)) (node (lf 3342673) (lf 8191210137324945391642) (lf 3342673) (lf 3342673))) (node (node (lf 12819112095) (lf 10469687324) (lf 12819112095) (lf 12819112095)) (node (lf 98531217785703672605851654) (lf 1053944574500323386) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315742797) (lf 1044946173351772168) (lf 7315742797) (lf 7315742797)) (node (lf 102263641554955) (lf 1044943976207532068) (lf 102263641554955) (lf 102263641554955))))) (node (node (node (node (lf 548883) (lf 1035913685262712860) (lf 1071957877524906022) (lf 548883)) (node (lf 88521223381137) (lf 94566053412904) (lf 88521223381137) (lf 88521223381137)) (node (lf 128106595147913) (lf 1035940071326974016) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040927441) (lf 972858892767887372) (lf 16040927441) (lf 16040927441))) (node (node (lf 647215) (lf 125353386082368) (lf 972891881472655422) (lf 647215)) (node (lf 15772016813) (lf 7527091331768779194412) (lf 15772016813) (lf 15772016813)) (node (lf 16040714443) (lf 119860995244116) (lf 16040714443) (lf 16040714443)) (node (lf 3178761) (lf 828750302298767380) (lf 3178761) (lf 3178761))) (node (node (lf 117108257235091) (lf 83570937200664) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282388627) (lf 981884780365135924) (lf 12282388627) (lf 12282388627)) (node (lf 122610245066955) (lf 118758396878886) (lf 122610245066955) (lf 122610245066955)) (node (lf 3506485) (lf 936849887629803542) (lf 3506485) (lf 3506485))) (node (node (lf 120407194837147) (lf 819740899860201500) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015844126878) (lf 109963377180726) (lf 105015844126878) (lf 105015844126878)) (node (lf 1892455) (lf 7674566185375712411656) (lf 1892455) (lf 1892455)) (node (lf 3490145) (lf 7674638256163890004000) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1105927) (lf 94561490010123) (lf 1044957170481479718) (lf 1105927)) (node (lf 12013854883) (lf 1035930175722176552) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385788735498) (lf 15301640256) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1007667) (lf 8781343810401557757964) (lf 1007667) (lf 1007667))) (node (node (lf 3288473613) (lf 1026932871938015243) (lf 8191291228506517274698) (lf 3288473613)) (node (lf 59926403915789) (lf 102266124582956) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724066449) (lf 8634103167064992415834) (lf 114912724066449) (lf 114912724066449)) (node (lf 3293455) (lf 936849887495585812) (lf 3293455) (lf 3293455))) (node (node (lf 84023517546404981246148614) (lf 918817892639277080) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107957911) (lf 524340) (lf 101717107957911) (lf 101717107957911)) (node (lf 6241820749) (lf 936853184352747582) (lf 6241820749) (lf 6241820749)) (node (lf 3375425) (lf 1044949472826228758) (lf 3375425) (lf 3375425))) (node (node (lf 15944730714125) (lf 1053928081825726492) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161600707) (lf 8412697182392592056374) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 8191102041038283653128) (lf 128108608413863) (lf 128108608413863)) (node (lf 3285391) (lf 7674755349754201849888) (lf 3285391) (lf 3285391)))) (node (node (node (lf 79791760605864921497911300) (lf 112155286732811) (lf 1044949474571059248) (lf 79791760605864921497911300)) (node (lf 11544076450) (lf 13690830888) (lf 11544076450) (lf 11544076450)) (node (lf 1679437) (lf 119860189937736) (lf 1679437) (lf 1679437)) (node (lf 2023543) (lf 7305658327697637818380) (lf 2023543) (lf 2023543))) (node (node (lf 14027071633) (lf 15301640203) (lf 14027071633) (lf 14027071633)) (node (lf 7449468967) (lf 8043699245025388494892) (lf 7449468967) (lf 7449468967)) (node (lf 1744981) (lf 118756383612936) (lf 1744981) (lf 1744981)) (node (lf 3244315) (lf 1071984264596013076) (lf 3244315) (lf 3244315))) (node (node (lf 1261025489527668744) (lf 954848888546983964) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 9076653869361651925142) (lf 1035944469373550644) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6376005665) (lf 1044912088490803208) (lf 6376005665) (lf 6376005665)) (node (lf 3490121) (lf 6494001596149522546714) (lf 3490121) (lf 3490121))) (node (node (lf 2214846491) (lf 954848888681562140) (lf 2214846491) (lf 2214846491)) (node (lf 125358554284226) (lf 8633977048683239768122) (lf 125358554284226) (lf 125358554284226)) (node (lf 128108541542600) (lf 127555697967112) (lf 128108541542600) (lf 128108541542600)) (node (lf 3219847) (lf 7453277329477995986980) (lf 3219847) (lf 3219847)))) (node (node (node (lf 81000834017446539126980612) (lf 918834384642424843) (lf 999910180299456586) (lf 81000834017446539126980612)) (node (lf 88859811120685952352403462) (lf 128650914381864) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465227) (lf 8486484170782192386124) (lf 5436465227) (lf 5436465227)) (node (lf 1007725) (lf 1044943974596919308) (lf 1007725) (lf 1007725))) (node (node (lf 12013723795) (lf 8486204919017992585240) (lf 12013723795) (lf 12013723795)) (node (lf 35737416605713) (lf 8486484153190006341676) (lf 35737416605713) (lf 35737416605713)) (node (lf 12618104419007622332438) (lf 936831194120192022) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3309863) (lf 7674584207470803320854) (lf 3309863) (lf 3309863))) (node (node (lf 119309428072601) (lf 94568469331996) (lf 119309428072601) (lf 119309428072601)) (node (lf 12550824091) (lf 125352379449396) (lf 12550824091) (lf 12550824091)) (node (lf 15369789603) (lf 7674521149379438624776) (lf 15369789603) (lf 15369789603)) (node (lf 3473749) (lf 1044943975536443418) (lf 3473749) (lf 3473749))) (node (node (lf 14966579355) (lf 8634103132980131954716) (lf 14966579355) (lf 14966579355)) (node (lf 927851487757353094) (lf 119859250413626) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7315497005) (lf 999917873659625480) (lf 7315497005) (lf 7315497005)) (node (lf 83571943735320) (lf 999917875538673700) (lf 83571943735320) (lf 83571943735320))))) (node (node (node (node (lf 1335431) (lf 94560953106443) (lf 7674737338654227218470) (lf 1335431)) (node (lf 88521290514576) (lf 119852807651368) (lf 88521290514576) (lf 88521290514576)) (node (lf 15638143177) (lf 116554004594752) (lf 15638143177) (lf 15638143177)) (node (lf 16040730801) (lf 828744804203675660) (lf 16040730801) (lf 16040730801))) (node (node (lf 1433745) (lf 524299) (lf 7674755370644922777670) (lf 1433745)) (node (lf 12550791331) (lf 8412535047308448284716) (lf 12550791331) (lf 12550791331)) (node (lf 8781650092566125297862) (lf 1035944470581657684) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3293449) (lf 1044923084412551188) (lf 3293449) (lf 3293449))) (node (node (lf 116558434312338) (lf 7527091320773662916632) (lf 116558434312338) (lf 116558434312338)) (node (lf 29140480991253) (lf 918836583665713204) (lf 29140480991253) (lf 29140480991253)) (node (lf 122060489244874) (lf 855780694478536752) (lf 122060489244874) (lf 122060489244874)) (node (lf 3522871) (lf 1071957876451164182) (lf 3522871) (lf 3522871))) (node (node (lf 102815008776339) (lf 819740902141902876) (lf 102815008776339) (lf 102815008776339)) (node (lf 175926223028272) (lf 8412634131997808754742) (lf 175926223028272) (lf 175926223028272)) (node (lf 65427854647335) (lf 8781370829800298774536) (lf 65427854647335) (lf 65427854647335)) (node (lf 3424613) (lf 909828290536620064) (lf 3424613) (lf 3424613)))) (node (node (node (lf 581639) (lf 954857684640038923) (lf 999900284157935664) (lf 581639)) (node (lf 1351717) (lf 128649974513704) (lf 1351717) (lf 1351717)) (node (lf 120410282221763) (lf 918844280918343752) (lf 120410282221763) (lf 120410282221763)) (node (lf 111830139851395718072385586) (lf 828750301761896460) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5435957257) (lf 1026937269984591883) (lf 1071975472126869578) (lf 5435957257)) (node (lf 1351139264859242508) (lf 981879282807078956) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 1728595) (lf 1053962167626055770) (lf 1728595) (lf 1728595)) (node (lf 3227925) (lf 7674701299961603538964) (lf 3227925) (lf 3227925))) (node (node (lf 100615985504407) (lf 116558433779736) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107859607) (lf 13422362676) (lf 101717107859607) (lf 101717107859607)) (node (lf 6376087639) (lf 118761215451216) (lf 6376087639) (lf 6376087639)) (node (lf 3522881) (lf 1044957169407737878) (lf 3522881) (lf 3522881))) (node (node (lf 10478164982626875817996) (lf 7822320292945868685340) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 13758963907) (lf 125356540198966) (lf 13758963907) (lf 13758963907)) (node (lf 135805726941351) (lf 7305703361494888349704) (lf 135805726941351) (lf 135805726941351)) (node (lf 3359091) (lf 1044949473497317408) (lf 3359091) (lf 3359091)))) (node (node (node (lf 900803498022609030) (lf 119852807651339) (lf 891817192172601406) (lf 900803498022609030)) (node (lf 15302230181) (lf 116556286296104) (lf 15302230181) (lf 15302230181)) (node (lf 59928551710733) (lf 128656283091016) (lf 59928551710733) (lf 59928551710733)) (node (lf 7986798679) (lf 7305703363693911605260) (lf 7986798679) (lf 7986798679))) (node (node (lf 1543675923) (lf 15704580202) (lf 1543675923) (lf 1543675923)) (node (lf 12819243183) (lf 918828890037256236) (lf 12819243183) (lf 12819243183)) (node (lf 1531287651155091476) (lf 720652914447876108) (lf 1531287651155091476) (lf 1531287651155091476)) (node (lf 3440925) (lf 7010456384819777716246) (lf 3440925) (lf 3440925))) (node (node (lf 119307817394327) (lf 85769960357916) (lf 119307817394327) (lf 119307817394327)) (node (lf 12416630936) (lf 119852807929908) (lf 12416630936) (lf 12416630936)) (node (lf 193520355377184) (lf 6493920521460625080328) (lf 193520355377184) (lf 193520355377184)) (node (lf 3391821) (lf 7453277323980437848090) (lf 3391821) (lf 3391821))) (node (node (lf 2080595991) (lf 8634031075386093895708) (lf 2080595991) (lf 2080595991)) (node (lf 47833655337027) (lf 8412634134196832010298) (lf 47833655337027) (lf 47833655337027)) (node (lf 13355992209000642732106) (lf 1044939576281907208) (lf 13355992209000642732106) (lf 13355992209000642732106)) (node (lf 3441021) (lf 891813892295540772) (lf 3441021) (lf 3441021)))) (node (node (node (lf 112711552868493) (lf 918836583665713163) (lf 127557308973136) (lf 112711552868493)) (node (lf 819750800901554310) (lf 837764092583641132) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5302214727) (lf 8634103159368411021388) (lf 5302214727) (lf 5302214727)) (node (lf 3162371) (lf 1044949472155140108) (lf 3162371) (lf 3162371))) (node (node (lf 7748434236364146507923) (lf 819738698689347608) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11215908654132681310224) (lf 8634103141776224976940) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14564360344) (lf 101165405528090) (lf 14564360344) (lf 14564360344)) (node (lf 3391789) (lf 7305658333195195957270) (lf 3391789) (lf 3391789))) (node (node (lf 7969822190145161576596) (lf 918820090991247388) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 35738356244527) (lf 15704342580) (lf 35738356244527) (lf 35738356244527)) (node (lf 15772442819) (lf 5903651732698609958920) (lf 15772442819) (lf 15772442819)) (node (lf 3424599) (lf 7305649331493499338784) (lf 3424599) (lf 3424599))) (node (node (lf 1318945) (lf 126454307012636) (lf 1318945) (lf 1318945)) (node (lf 1035941177349128326) (lf 126456320278586) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13503516619794991923246) (lf 8781650052977196253192) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 83571944112152) (lf 828759099599880230) (lf 83571944112152) (lf 83571944112152)))))) (node (node (node (node (node (lf 155653) (lf 774704900767711243) (lf 855785095410728998) (lf 155653)) (node (lf 2214830097) (lf 837764092583575592) (lf 2214830097) (lf 2214830097)) (node (lf 180325276262408) (lf 954873077803057216) (lf 180325276262408) (lf 180325276262408)) (node (lf 16040943823) (lf 6124985642184786214924) (lf 16040943823) (lf 16040943823))) (node (node (lf 112161730035853) (lf 12483354682) (lf 127558248497246) (lf 112161730035853)) (node (lf 26940786663461) (lf 981879282806980652) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449862223) (lf 128656551526476) (lf 7449862223) (lf 7449862223)) (node (lf 3318163) (lf 828744804740546580) (lf 3318163) (lf 3318163))) (node (node (lf 46732801155093) (lf 6715389545532692463640) (lf 46732801155093) (lf 46732801155093)) (node (lf 3691421747) (lf 128654404042796) (lf 3691421747) (lf 3691421747)) (node (lf 52232909905995) (lf 855774097408770084) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244337) (lf 7453277321781414592534) (lf 3244337) (lf 3244337))) (node (node (lf 50031738724379) (lf 1035913683047710748) (lf 50031738724379) (lf 50031738724379)) (node (lf 96111964126363120197550110) (lf 102266795671606) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 13134604257418382426148) (lf 6051252706886319079432) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3490139) (lf 828753601639006240) (lf 3490139) (lf 3490139)))) (node (node (node (lf 106663500726406) (lf 112155286634507) (lf 972888581327110182) (lf 106663500726406)) (node (lf 3422871587) (lf 1026920777309929512) (lf 3422871587) (lf 3422871587)) (node (lf 128107668906121) (lf 125351037157440) (lf 128107668906121) (lf 128107668906121)) (node (lf 130857454665904) (lf 6051225687487578062860) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 1433759) (lf 1026930675263766600) (lf 972891882009526342) (lf 1433759)) (node (lf 128655344124076) (lf 7527109346167288709164) (lf 128655344124076) (lf 128655344124076)) (node (lf 5436448785) (lf 14630469718) (lf 5436448785) (lf 5436448785)) (node (lf 3260685) (lf 7674593213570546450452) (lf 3260685) (lf 3260685))) (node (node (lf 47830433718291) (lf 918817891968090136) (lf 47830433718291) (lf 47830433718291)) (node (lf 1499191) (lf 109955995140148) (lf 1499191) (lf 1499191)) (node (lf 761947) (lf 104465953677374) (lf 761947) (lf 761947)) (node (lf 3522875) (lf 8191246163922941165590) (lf 3522875) (lf 3522875))) (node (node (lf 981871590655615122) (lf 102265050841116) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 5570617411) (lf 8486457137089800208438) (lf 5570617411) (lf 5570617411)) (node (lf 128108608643271) (lf 1044925282630533128) (lf 128108608643271) (lf 128108608643271)) (node (lf 3359083) (lf 7305766425083811184672) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1122313) (lf 11543085063) (lf 7674737344151785357360) (lf 1122313)) (node (lf 55528357437477) (lf 13422362664) (lf 55528357437477) (lf 55528357437477)) (node (lf 129207314800843) (lf 8043735289215570313288) (lf 129207314800843) (lf 129207314800843)) (node (lf 1859763) (lf 1044923083875680268) (lf 1859763) (lf 1859763))) (node (node (lf 10805715085) (lf 1106006) (lf 1044957173300052048) (lf 10805715085)) (node (lf 97318390243469) (lf 7822320301741961707564) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839151123) (lf 1053967665184194660) (lf 5839151123) (lf 5839151123)) (node (lf 3227927) (lf 7674755343157132083220) (lf 3227927) (lf 3227927))) (node (node (lf 819742003734659206) (lf 10201530392) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 100617327796375) (lf 1035940071326974004) (lf 100617327796375) (lf 100617327796375)) (node (lf 14967062734) (lf 6124949611188743929864) (lf 14967062734) (lf 14967062734)) (node (lf 3227975) (lf 7305631313796454940698) (lf 3227975) (lf 3227975))) (node (node (lf 88521223348365) (lf 918820091662532636) (lf 88521223348365) (lf 88521223348365)) (node (lf 15369674947) (lf 918836583665762362) (lf 15369674947) (lf 15369674947)) (node (lf 9076843046387410583718) (lf 1044931879700398088) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3408249) (lf 828753601907441700) (lf 3408249) (lf 3408249)))) (node (node (node (lf 221195) (lf 1105972) (lf 909835988728627270) (lf 221195)) (node (lf 30239724199971) (lf 119854821228584) (lf 30239724199971) (lf 30239724199971)) (node (lf 12249124504285802504204) (lf 8634031101774372962380) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 206716307161204) (lf 118759604977676) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 3422740499) (lf 702645107438092312) (lf 3422740499) (lf 3422740499)) (node (lf 12819226791) (lf 8634031084182186917932) (lf 12819226791) (lf 12819226791)) (node (lf 52232641470535) (lf 1071933685383413772) (lf 52232641470535) (lf 52232641470535)) (node (lf 3277089) (lf 828750302432985110) (lf 3277089) (lf 3277089))) (node (node (lf 101715631349909) (lf 774704902110019612) (lf 101715631349909) (lf 101715631349909)) (node (lf 1531963) (lf 1026940568519524404) (lf 1531963) (lf 1531963)) (node (lf 6778806339) (lf 8191020976244990836744) (lf 6778806339) (lf 6778806339)) (node (lf 3211601) (lf 118759605092378) (lf 3211601) (lf 3211601))) (node (node (lf 6375858207) (lf 1035913683047989276) (lf 6375858207) (lf 6375858207)) (node (lf 56630687883331) (lf 8634031091878768312378) (lf 56630687883331) (lf 56630687883331)) (node (lf 15772442827) (lf 7674755336560062316552) (lf 15772442827) (lf 15772442827)) (node (lf 83571943604235) (lf 972881984123027492) (lf 83571943604235) (lf 83571943604235))))) (node (node (node (node (lf 286731) (lf 981870486713761803) (lf 118759605190694) (lf 286731)) (node (lf 4362346513) (lf 981879282806915112) (lf 4362346513) (lf 4362346513)) (node (lf 13490512009) (lf 954875276826345536) (lf 13490512009) (lf 13490512009)) (node (lf 131407411994831) (lf 7305577262904345001996) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 385031) (lf 116557292929088) (lf 7674737351848366751806) (lf 385031)) (node (lf 1333091880732491784) (lf 11543150636) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 16040730831) (lf 116556286312532) (lf 16040730831) (lf 16040730831)) (node (lf 3514795) (lf 828747003763834900) (lf 3514795) (lf 3514795))) (node (node (lf 83418980732527781374738436) (lf 94568200896536) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3691405347) (lf 918834384642424884) (lf 3691405347) (lf 3691405347)) (node (lf 104576584825608357357895706) (lf 101166210834470) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3391797) (lf 855785094336987158) (lf 3391797) (lf 3391797))) (node (node (lf 85232590957989897410068490) (lf 819740898383806492) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 860289795624386718) (lf 100061330014262) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15369789605) (lf 7010483398720960593928) (lf 15369789605) (lf 15369789605)) (node (lf 3375457) (lf 1044926383752790048) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1409392645) (lf 119852807553035) (lf 1044949473899970598) (lf 1409392645)) (node (lf 12013838499) (lf 918836583665713192) (lf 12013838499) (lf 12013838499)) (node (lf 58829979623499) (lf 14630469696) (lf 58829979623499) (lf 58829979623499)) (node (lf 974899) (lf 7453178237092054122508) (lf 974899) (lf 974899))) (node (node (lf 1187857) (lf 13422878792) (lf 1071975471858434118) (lf 1187857)) (node (lf 26941055082509) (lf 8412553061706957799468) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448525) (lf 15435874390) (lf 14027448525) (lf 14027448525)) (node (lf 3211535) (lf 7674638249566820237332) (lf 3211535) (lf 3211535))) (node (node (lf 47832447049751) (lf 83570937298968) (lf 47832447049751) (lf 47832447049751)) (node (lf 11437512784544503578646) (lf 119852807749684) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 761941) (lf 14497022075) (lf 761941) (lf 761941)) (node (lf 3309887) (lf 1044946174291296278) (lf 3309887) (lf 3309887))) (node (node (lf 1286173) (lf 85767678853148) (lf 1286173) (lf 1286173)) (node (lf 1728707) (lf 1026920777310191670) (lf 1728707) (lf 1728707)) (node (lf 131407277777063) (lf 7453232278088559411208) (lf 131407277777063) (lf 131407277777063)) (node (lf 3211631) (lf 972886381901168672) (lf 3211631) (lf 3211631)))) (node (node (node (lf 40134926082057) (lf 9060220980) (lf 7674755358550294872112) (lf 40134926082057)) (node (lf 55528894341157) (lf 1035940071326973992) (lf 55528894341157) (lf 55528894341157)) (node (lf 1053962173398221003) (lf 1053952271081717832) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 958565) (lf 7674584201973245181964) (lf 958565) (lf 958565))) (node (node (lf 11879456905) (lf 14630838362) (lf 11879456905) (lf 11879456905)) (node (lf 4228259887) (lf 109962706092076) (lf 4228259887) (lf 4228259887)) (node (lf 14698569923) (lf 15436021862) (lf 14698569923) (lf 14698569923)) (node (lf 3490073) (lf 8781587009179482718228) (lf 3490073) (lf 3490073))) (node (node (lf 18143619768329) (lf 837755296490520604) (lf 18143619768329) (lf 18143619768329)) (node (lf 135801968320663) (lf 116554004594740) (lf 135801968320663) (lf 135801968320663)) (node (lf 14966964382) (lf 7674476113383164837896) (lf 14966964382) (lf 14966964382)) (node (lf 3408201) (lf 1044923084815204378) (lf 3408201) (lf 3408201))) (node (node (lf 86321998758028) (lf 8633995046589074866204) (lf 86321998758028) (lf 86321998758028)) (node (lf 15369674957) (lf 1053944574500143162) (lf 15369674957) (lf 15369674957)) (node (lf 128108608659657) (lf 936849886690279432) (lf 128108608659657) (lf 128108608659657)) (node (lf 3506553) (lf 1044926384021225508) (lf 3506553) (lf 3506553)))) (node (node (node (lf 42334217805837) (lf 100064618348598) (lf 127556637884486) (lf 42334217805837)) (node (lf 88859811084653856798556166) (lf 1053968763756265512) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027432077) (lf 1053954470104973388) (lf 14027432077) (lf 14027432077)) (node (lf 1007723) (lf 7674737324360576057356) (lf 1007723) (lf 1007723))) (node (node (lf 12013707411) (lf 702645109048705048) (lf 12013707411) (lf 12013707411)) (node (lf 35737416622125) (lf 94566053756972) (lf 35737416622125) (lf 35737416622125)) (node (lf 65426780905495) (lf 747680009770287126) (lf 65426780905495) (lf 65426780905495)) (node (lf 3162407) (lf 972865490508840982) (lf 3162407) (lf 3162407))) (node (node (lf 119309428007061) (lf 8043555121041219354652) (lf 119309428007061) (lf 119309428007061)) (node (lf 1414197357163462682) (lf 14630469684) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 15504023779) (lf 6124994647185017716744) (lf 15504023779) (lf 15504023779)) (node (lf 3375445) (lf 7453376403172240179226) (lf 3375445) (lf 3375445))) (node (node (lf 14966595743) (lf 8634058096983858167836) (lf 14966595743) (lf 14966595743)) (node (lf 98531217821735768226848774) (lf 102262635151418) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7315742765) (lf 972891877848776712) (lf 7315742765) (lf 7315742765)) (node (lf 112159246352395) (lf 972888581192892452) (lf 112159246352395) (lf 112159246352395))))) (node (node (node (node (lf 548899) (lf 1053928083772227612) (lf 7305766428382346068006) (lf 548899)) (node (lf 725166411895472272) (lf 11543085096) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 14564335817) (lf 1053954470104891456) (lf 14564335817) (lf 14564335817)) (node (lf 16040927409) (lf 8191020978444014092300) (lf 16040927409) (lf 16040927409))) (node (node (lf 81605370723245044590002182) (lf 128651921014848) (lf 1044949475510583358) (lf 81605370723245044590002182)) (node (lf 12550774947) (lf 7822239236948668891180) (lf 12550774947) (lf 12550774947)) (node (lf 14966972615) (lf 8634103163766457532500) (lf 14966972615) (lf 14966972615)) (node (lf 3211529) (lf 7305631310497920057364) (lf 3211529) (lf 3211529))) (node (node (lf 117108525670547) (lf 10200973336) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550824099) (lf 1026920777309929524) (lf 12550824099) (lf 12550824099)) (node (lf 122610245066907) (lf 1071947979034574886) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522869) (lf 118759605059606) (lf 3522869) (lf 3522869))) (node (node (lf 102814874558611) (lf 8412535038512355262492) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015575691422) (lf 7822338321638029361206) (lf 105015575691422) (lf 105015575691422)) (node (lf 61029808365639) (lf 972865489569316872) (lf 61029808365639) (lf 61029808365639)) (node (lf 3514795) (lf 1044931881311010848) (lf 3514795) (lf 3514795)))) (node (node (node (lf 73735) (lf 819749693805658123) (lf 891813893100847152) (lf 73735)) (node (lf 15235080355) (lf 1053944574500093992) (lf 15235080355) (lf 15235080355)) (node (lf 113813212455107) (lf 15435874368) (lf 113813212455107) (lf 113813212455107)) (node (lf 811091) (lf 6051252709085342334988) (lf 811091) (lf 811091))) (node (node (lf 5435957261) (lf 13690830855) (lf 1044949476315889738) (lf 5435957261)) (node (lf 1351106279510409228) (lf 918828887084367916) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14027432081) (lf 1026940569861783642) (lf 14027432081) (lf 14027432081)) (node (lf 3326223) (lf 118759605043220) (lf 3326223) (lf 3326223))) (node (node (lf 84023517546408279848181766) (lf 112160387203096) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015777091751) (lf 918844280247222324) (lf 105015777091751) (lf 105015777091751)) (node (lf 6241820701) (lf 1071961173174108222) (lf 6241820701) (lf 6241820701)) (node (lf 3408193) (lf 999917874599149590) (lf 3408193) (lf 3408193))) (node (node (lf 51129237069845) (lf 85769960554524) (lf 51129237069845) (lf 51129237069845)) (node (lf 15235342531) (lf 8634058111277509328950) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526599) (lf 1044926382142177288) (lf 131407143526599) (lf 131407143526599)) (node (lf 3309935) (lf 972888580924456992) (lf 3309935) (lf 3309935)))) (node (node (node (lf 79791760605869320014209030) (lf 116557292929076) (lf 999917876343980080) (lf 79791760605869320014209030)) (node (lf 125355869642914) (lf 981901273039798312) (lf 125355869642914) (lf 125355869642914)) (node (lf 59928820162635) (lf 8634103157169387765832) (lf 59928820162635) (lf 59928820162635)) (node (lf 8121147495) (lf 7453232280287582666764) (lf 8121147495) (lf 8121147495))) (node (node (lf 14027202705) (lf 15436144742) (lf 14027202705) (lf 14027202705)) (node (lf 7449600047) (lf 8412634126500250615852) (lf 7449600047) (lf 7449600047)) (node (lf 1531287651155091538) (lf 666609718516678668) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 3277083) (lf 5903651740395191353366) (lf 3277083) (lf 3277083))) (node (node (lf 88520954929301) (lf 85767678656540) (lf 88520954929301) (lf 88520954929301)) (node (lf 9076626847213796245654) (lf 1053958868151468084) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 193520355475536) (lf 5534689829625983565832) (lf 193520355475536) (lf 193520355475536)) (node (lf 3162443) (lf 828753601236353050) (lf 3162443) (lf 3162443))) (node (node (lf 2214846487) (lf 8043735265026314502172) (lf 2214846487) (lf 2214846487)) (node (lf 125358554316994) (lf 109963645616186) (lf 125358554316994) (lf 125358554316994)) (node (lf 1925227) (lf 1071957875511640072) (lf 1925227) (lf 1925227)) (node (lf 3375485) (lf 7674638258362913259556) (lf 3375485) (lf 3375485)))) (node (node (node (lf 81000834017453136398098442) (lf 1026920777309929479) (lf 127556906319946) (lf 81000834017453136398098442)) (node (lf 100617059360931) (lf 15704342568) (lf 100617059360931) (lf 100617059360931)) (node (lf 5436465223) (lf 8634058123372137234508) (lf 5436465223) (lf 5436465223)) (node (lf 1007709) (lf 972888579582279692) (lf 1007709) (lf 1007709))) (node (node (lf 14161207443) (lf 8633778871607937433624) (lf 14161207443) (lf 14161207443)) (node (lf 35737416572945) (lf 8634058105779951190060) (lf 35737416572945) (lf 35737416572945)) (node (lf 119311307448473) (lf 1071939182941552662) (lf 119311307448473) (lf 119311307448473)) (node (lf 3326247) (lf 972867689532129302) (lf 3326247) (lf 3326247))) (node (node (lf 119309428007049) (lf 819740897712701468) (lf 119309428007049) (lf 119309428007049)) (node (lf 104466155454618) (lf 15301640244) (lf 104466155454618) (lf 104466155454618)) (node (lf 15772475619) (lf 972859992011096072) (lf 15772475619) (lf 15772475619)) (node (lf 3490133) (lf 6125057710773940551712) (lf 3490133) (lf 3490133))) (node (node (lf 12819095703) (lf 1026906485001322524) (lf 12819095703) (lf 12819095703)) (node (lf 8486430125394151096454) (lf 8486529196882861523002) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1957999) (lf 127557845450760) (lf 1957999) (lf 1957999)) (node (lf 83571943833624) (lf 127557845680164) (lf 83571943833624) (lf 83571943833624))))) (node (node (node (node (lf 1597575) (lf 3489988619) (lf 972886382303821862) (lf 1597575)) (node (lf 88521290481808) (lf 8053489704) (lf 88521290481808) (lf 88521290481808)) (node (lf 14564270217) (lf 1026937269984591936) (lf 14564270217) (lf 14564270217)) (node (lf 1908945) (lf 7305586270103599759372) (lf 1908945) (lf 1908945))) (node (node (lf 1695889) (lf 918844284206678088) (lf 972888583474593862) (lf 1695889)) (node (lf 15772115119) (lf 8633895976193365557292) (lf 15772115119) (lf 15772115119)) (node (lf 1712209) (lf 126458065109076) (lf 1712209) (lf 1712209)) (node (lf 3326217) (lf 828752501322055700) (lf 3326217) (lf 3326217))) (node (node (lf 116558702747794) (lf 8412535036313332006936) (lf 116558702747794) (lf 116558702747794)) (node (lf 1387172460461703204) (lf 981886979388424244) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 122060489244826) (lf 891809491497566256) (lf 122060489244826) (lf 122060489244826)) (node (lf 3359035) (lf 8191210135125922136086) (lf 3359035) (lf 3359035))) (node (node (lf 120407194820755) (lf 100066027552796) (lf 120407194820755) (lf 120407194820755)) (node (lf 175926223028256) (lf 8486421108292781178934) (lf 175926223028256) (lf 175926223028256)) (node (lf 13208400242012121219142) (lf 828752500516749320) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3457381) (lf 936849888300892192) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1122439) (lf 981879282806915083) (lf 127555698294832) (lf 1122439)) (node (lf 29139809902627) (lf 8053588008) (lf 29139809902627) (lf 29139809902627)) (node (lf 129206375243971) (lf 8043699260418551283784) (lf 129206375243971) (lf 129206375243971)) (node (lf 2023651) (lf 7305631306099873546252) (lf 2023651) (lf 2023651))) (node (node (lf 3288604689) (lf 1053958870097805396) (lf 1071984268219891786) (lf 3288604689)) (node (lf 11068532859376786243596) (lf 1026915279751872556) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5839167571) (lf 128657491050586) (lf 5839167571) (lf 5839167571)) (node (lf 3277077) (lf 7674737328758622568468) (lf 3277077) (lf 3277077))) (node (node (lf 6715326495144419672198) (lf 8634103130781108699160) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802102669479) (lf 954875276826345524) (lf 135802102669479) (lf 135802102669479)) (node (lf 6376087631) (lf 1071971068778758224) (lf 6376087631) (lf 6376087631)) (node (lf 3547567) (lf 1071984264730230806) (lf 3547567) (lf 3547567))) (node (node (lf 10478164980977407000588) (lf 8633977032190565351452) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 14295834819) (lf 126456051843126) (lf 14295834819) (lf 14295834819)) (node (lf 131407143297191) (lf 7453277314084833198088) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391859) (lf 999917875270238240) (lf 3391859) (lf 3391859)))) (node (node (node (lf 109960827576454) (lf 125353386082356) (lf 118760007991358) (lf 109960827576454)) (node (lf 30239321546787) (lf 14227767336) (lf 30239321546787) (lf 30239321546787)) (node (lf 59928820162573) (lf 13422755912) (lf 59928820162573) (lf 59928820162573)) (node (lf 7986798647) (lf 8191147079233580695564) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812111379) (lf 15704342539) (lf 1812111379) (lf 1812111379)) (node (lf 16040468655) (lf 112161729380396) (lf 16040468655) (lf 16040468655)) (node (lf 14564368595) (lf 101164466003980) (lf 14564368595) (lf 14564368595)) (node (lf 3490077) (lf 7305604289999667413014) (lf 3490077) (lf 3490077))) (node (node (lf 101715094462601) (lf 10469310492) (lf 101715094462601) (lf 101715094462601)) (node (lf 1515702) (lf 125351037157428) (lf 1515702) (lf 1515702)) (node (lf 193520221159456) (lf 828743704423596040) (lf 193520221159456) (lf 193520221159456)) (node (lf 3457357) (lf 7674638252865355120666) (lf 3457357) (lf 3457357))) (node (node (lf 4228112411) (lf 954848890963263516) (lf 4228112411) (lf 4228112411)) (node (lf 56629748359235) (lf 8486421110491804434490) (lf 56629748359235) (lf 56629748359235)) (node (lf 13355992207901063921738) (lf 7674737322161552801800) (lf 13355992207901063921738) (lf 13355992207901063921738)) (node (lf 3473789) (lf 936849888569327652) (lf 3473789) (lf 3473789)))) (node (node (node (lf 112711552966797) (lf 954865381221548043) (lf 1071971072872398928) (lf 112711552966797)) (node (lf 1035923583015338118) (lf 900814488306352172) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6375989323) (lf 1026932873280389196) (lf 6375989323) (lf 6375989323)) (node (lf 3187075) (lf 999917873928060940) (lf 3187075) (lf 3187075))) (node (node (lf 1220629) (lf 83567179005976) (lf 1220629) (lf 1220629)) (node (lf 11879702701) (lf 1026915281094344748) (lf 11879702701) (lf 11879702701)) (node (lf 119311240331416) (lf 909811795379175450) (lf 119311240331416) (lf 119311240331416)) (node (lf 3440941) (lf 7674593214670058078230) (lf 3440941) (lf 3440941))) (node (node (lf 7969822186296669536392) (lf 954848888547082268) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35738356244511) (lf 983092) (lf 35738356244511) (lf 35738356244511)) (node (lf 15772442787) (lf 7453178234893030866952) (lf 15772442787) (lf 15772442787)) (node (lf 3490135) (lf 7674584212968361459744) (lf 3490135) (lf 3490135))) (node (node (lf 35736342749213) (lf 1053928082765594652) (lf 35736342749213) (lf 35736342749213)) (node (lf 1646665) (lf 1053944575440011322) (lf 1646665) (lf 1646665)) (node (lf 1648378493627121710) (lf 5534689831825006821388) (lf 1648378493627121710) (lf 1648378493627121710)) (node (lf 83568655269899) (lf 7305703377987562766374) (lf 83568655269899) (lf 83568655269899)))))) (node (node (node (node (node (lf 286725) (lf 819740903148535836) (lf 891813892429758502) (lf 286725)) (node (lf 4362346525) (lf 94562295316520) (lf 4362346525) (lf 4362346525)) (node (lf 14027399367) (lf 1053952271081603136) (lf 14027399367) (lf 14027399367)) (node (lf 16040943791) (lf 6493920523659648335884) (lf 16040943791) (lf 16040943791))) (node (node (lf 253969) (lf 12482723851) (lf 1071978769453793374) (lf 253969)) (node (lf 22542605918217) (lf 1026915279751774252) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027448523) (lf 13691191372) (lf 14027448523) (lf 14027448523)) (node (lf 3350935) (lf 7674521155976508391444) (lf 3350935) (lf 3350935))) (node (node (lf 29139004465157) (lf 774702703086764056) (lf 29139004465157) (lf 29139004465157)) (node (lf 3959857203) (lf 11543707692) (lf 3959857203) (lf 3959857203)) (node (lf 52232909840411) (lf 118758262661156) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309873) (lf 7674638250666331865110) (lf 3309873) (lf 3309873))) (node (node (lf 50031738707987) (lf 1053928081825628188) (lf 50031738707987) (lf 50031738707987)) (node (lf 11732412989545260630046) (lf 900819985864589366) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1603345245797105700) (lf 6125039683181291503624) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3162463) (lf 7305658338692754096160) (lf 3162463) (lf 3162463)))) (node (node (node (lf 872488965) (lf 116557292929064) (lf 1044946175365038118) (lf 872488965)) (node (lf 6644097059) (lf 1035927976698888232) (lf 6644097059) (lf 6644097059)) (node (lf 8560262142083443769480) (lf 8053768256) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1007735) (lf 6125012663782550487052) (lf 1007735) (lf 1007735))) (node (node (lf 1695903) (lf 1053952273028038728) (lf 1044949476047454278) (lf 1695903)) (node (lf 128655344107682) (lf 7822257251347178405932) (lf 128655344107682) (lf 128655344107682)) (node (lf 5436416017) (lf 1053967664244621398) (lf 5436416017) (lf 5436416017)) (node (lf 3293453) (lf 1044926382947483668) (lf 3293453) (lf 3293453))) (node (node (lf 30238650343447) (lf 83568655597592) (lf 30238650343447) (lf 30238650343447)) (node (lf 30239992635415) (lf 112155286831156) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241869909) (lf 111063023444042) (lf 6241869909) (lf 6241869909)) (node (lf 3162431) (lf 1044943975268007958) (lf 3162431) (lf 3162431))) (node (node (lf 981886983952629915) (lf 900805692213428252) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11880144581317376917571) (lf 954863184614424630) (lf 11880144581317376917571) (lf 11880144581317376917571)) (node (lf 128108608643239) (lf 6494001586253917896712) (lf 128108608643239) (lf 128108608643239)) (node (lf 3391851) (lf 1044939577892519968) (lf 3391851) (lf 3391851)))) (node (node (node (lf 22541666164741) (lf 11543085067) (lf 972886382974910512) (lf 22541666164741)) (node (lf 29139809902597) (lf 112155958018088) (lf 29139809902597) (lf 29139809902597)) (node (lf 129207314768067) (lf 8634031099575349706824) (lf 129207314768067) (lf 129207314768067)) (node (lf 1728691) (lf 6493992581253686394892) (lf 1728691) (lf 1728691))) (node (node (lf 11879456909) (lf 704523) (lf 127558248759390) (lf 11879456909)) (node (lf 96768634421388) (lf 900814489246040108) (lf 96768634421388) (lf 96768634421388)) (node (lf 14698586323) (lf 128658162139236) (lf 14698586323) (lf 14698586323)) (node (lf 3277079) (lf 1044946174157078548) (lf 3277079) (lf 3277079))) (node (node (lf 1253401) (lf 774704900767809564) (lf 1253401) (lf 1253401)) (node (lf 105015642742935) (lf 1053954470104891444) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610177917086) (lf 6493884492663606050824) (lf 122610177917086) (lf 122610177917086)) (node (lf 3260743) (lf 7453205266386399789082) (lf 3260743) (lf 3260743))) (node (node (lf 720662262378037388) (lf 8043699236229295472668) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14295867593) (lf 954865381221597242) (lf 14295867593) (lf 14295867593)) (node (lf 9076870068535266164902) (lf 855785093397463048) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424633) (lf 7305658340891777351716) (lf 3424633) (lf 3424633)))) (node (node (node (lf 614411) (lf 425995) (lf 936857586492899398) (lf 614411)) (node (lf 56628540137507) (lf 14630469672) (lf 56628540137507) (lf 56628540137507)) (node (lf 14027432139) (lf 116561923440716) (lf 14027432139) (lf 14027432139)) (node (lf 206716307161204) (lf 999900281742016524) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 5570224147) (lf 6346382606463792283672) (lf 5570224147) (lf 5570224147)) (node (lf 16040452263) (lf 116559775957036) (lf 16040452263) (lf 16040452263)) (node (lf 52232641470487) (lf 936830094205911060) (lf 52232641470487) (lf 52232641470487)) (node (lf 3178789) (lf 7010483406417541988374) (lf 3178789) (lf 3178789))) (node (node (lf 119307817394325) (lf 7527046286976412385308) (lf 119307817394325) (lf 119307817394325)) (node (lf 34638576115739) (lf 1035947767908483124) (lf 34638576115739) (lf 34638576115739)) (node (lf 7181492323) (lf 1044916486537379848) (lf 7181492323) (lf 7181492323)) (node (lf 3244369) (lf 999900282681540634) (lf 3244369) (lf 3244369))) (node (node (lf 10805829787) (lf 1053928081825906716) (lf 10805829787) (lf 10805829787)) (node (lf 56630687948871) (lf 116560715481146) (lf 56630687948871) (lf 56630687948871)) (node (lf 130857656139978) (lf 972888579313844232) (lf 130857656139978) (lf 130857656139978)) (node (lf 85770966892555) (lf 972886382169604132) (lf 85770966892555) (lf 85770966892555))))) (node (node (node (node (lf 548875) (lf 1026906486007955484) (lf 999900283486847014) (lf 548875)) (node (lf 87045020344130017658339344) (lf 1035922479140667432) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 119311039013063) (lf 112155958018112) (lf 119311039013063) (lf 119311039013063)) (node (lf 1076488969238724782) (lf 7453151215494289850380) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 385055) (lf 116553870213131) (lf 972886383914434622) (lf 385055)) (node (lf 11745468579) (lf 6863008545114027376684) (lf 11745468579) (lf 11745468579)) (node (lf 13893198023) (lf 14227783764) (lf 13893198023) (lf 13893198023)) (node (lf 3547567) (lf 7453178241490100633620) (lf 3547567) (lf 3547567))) (node (node (lf 83418980840616371656237060) (lf 819738698689445912) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12550856883) (lf 954863182198259764) (lf 12550856883) (lf 12550856883)) (node (lf 104576584816600607743361050) (lf 855775196920397862) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3424565) (lf 891813891356016662) (lf 3424565) (lf 3424565))) (node (node (lf 87421711769747) (lf 7527091322972686172188) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015844192430) (lf 1026920777310011446) (lf 105015844192430) (lf 105015844192430)) (node (lf 15638241445) (lf 7305631303900850290696) (lf 15638241445) (lf 15638241445)) (node (lf 3408225) (lf 828759099197227040) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2483134469) (lf 9060679720) (lf 999917875672891430) (lf 2483134469)) (node (lf 15235063971) (lf 102260353220648) (lf 15235063971) (lf 15235063971)) (node (lf 99739700883462732043010058) (lf 1035953265466703936) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1007715) (lf 7674539165976971395084) (lf 1007715) (lf 1007715))) (node (node (lf 1140957193) (lf 112159246434380) (lf 1044957172628963398) (lf 1140957193)) (node (lf 59926672416805) (lf 8486340038001930223660) (lf 59926672416805) (lf 59926672416805)) (node (lf 14027448521) (lf 15704342614) (lf 14027448521) (lf 14027448521)) (node (lf 3244303) (lf 1044931880505704468) (lf 3244303) (lf 3244303))) (node (node (lf 84022336846697872777953286) (lf 10201071640) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11437512780695877238806) (lf 125351036977204) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 761933) (lf 130854232744046) (lf 761933) (lf 761933)) (node (lf 3326271) (lf 972891878788300822) (lf 3326271) (lf 3326271))) (node (node (lf 18143888236565) (lf 1026906483658850332) (lf 18143888236565) (lf 18143888236565)) (node (lf 1859779) (lf 100063611895862) (lf 1859779) (lf 1859779)) (node (lf 135805324288199) (lf 7674593206973476683784) (lf 135805324288199) (lf 135805324288199)) (node (lf 3244399) (lf 8191246169420499304480) (lf 3244399) (lf 3244399)))) (node (node (node (lf 79790579942186610048679940) (lf 109960223064116) (lf 972888581998198832) (lf 79790579942186610048679940)) (node (lf 88255274378863047984037892) (lf 1053954470104891432) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1053962173263995074) (lf 13422477384) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 958549) (lf 8781388846397831544844) (lf 958549) (lf 958549))) (node (node (lf 14026940553) (lf 15301640199) (lf 14026940553) (lf 14026940553)) (node (lf 7449485359) (lf 7822338316140471222316) (lf 7449485359) (lf 7449485359)) (node (lf 14698569875) (lf 15704457322) (lf 14698569875) (lf 14698569875)) (node (lf 3162395) (lf 999917874464931860) (lf 3162395) (lf 3162395))) (node (node (lf 18143619751945) (lf 85766202261532) (lf 18143619751945) (lf 18143619751945)) (node (lf 7010591510958326464662) (lf 981901273039798324) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610177917086) (lf 972854494452875272) (lf 122610177917086) (lf 122610177917086)) (node (lf 3424585) (lf 7453223280784909303834) (lf 3424585) (lf 3424585))) (node (node (lf 87971467526284) (lf 918820093944234012) (lf 87971467526284) (lf 87971467526284)) (node (lf 116561924391106) (lf 12482773050) (lf 116561924391106) (lf 116561924391106)) (node (lf 15638257865) (lf 118759604944904) (lf 15638257865) (lf 15638257865)) (node (lf 3539321) (lf 828759099465662500) (lf 3539321) (lf 3539321)))) (node (node (node (lf 80999653353768227677749252) (lf 900819990092513334) (lf 936859785516154954) (lf 80999653353768227677749252)) (node (lf 88859811120682653817520134) (lf 126451891093544) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114362968260748) (lf 13690912844) (lf 114362968260748) (lf 114362968260748)) (node (lf 1007707) (lf 972886380558991372) (lf 1007707) (lf 1007707))) (node (node (lf 14161191059) (lf 702645110525100056) (lf 14161191059) (lf 14161191059)) (node (lf 35737416622121) (lf 11543429164) (lf 35737416622121) (lf 35737416622121)) (node (lf 12618104422856248672326) (lf 792716006044074006) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3227943) (lf 8191075027137100775446) (lf 3227943) (lf 3227943))) (node (node (lf 101715631349897) (lf 8412490002516081475612) (lf 101715631349897) (lf 101715631349897)) (node (lf 12819325107) (lf 1035953265466703924) (lf 12819325107) (lf 12819325107)) (node (lf 15772459235) (lf 828744803935240200) (lf 15772459235) (lf 15772459235)) (node (lf 3391829) (lf 7674737332057157451802) (lf 3391829) (lf 3391829))) (node (node (lf 10671579287) (lf 981870488727535644) (lf 10671579287) (lf 10671579287)) (node (lf 98531217821735768159698950) (lf 12482953274) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315693645) (lf 8191291192222633558024) (lf 7315693645) (lf 7315693645)) (node (lf 9060401163) (lf 972891879727824932) (lf 9060401163) (lf 9060401163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 10470088732) (lf 8191210143922015158310) (lf 77978150488493595035746308)) (node (lf 725166411895472272) (lf 4295393320) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 15638077641) (lf 112158239719488) (lf 15638077641) (lf 15638077641)) (node (lf 1958097) (lf 1044916486805815308) (lf 1958097) (lf 1958097))) (node (node (lf 1187975) (lf 9060679744) (lf 127557845893182) (lf 1187975)) (node (lf 15772000419) (lf 819749695953223724) (lf 15772000419) (lf 15772000419)) (node (lf 16040714439) (lf 1026937271326900308) (lf 16040714439) (lf 16040714439)) (node (lf 3227913) (lf 7674566191972782178324) (lf 3227913) (lf 3227913))) (node (node (lf 117108525703317) (lf 6863008534118911098904) (lf 117108525703317) (lf 117108525703317)) (node (lf 12550824083) (lf 1035927976698888244) (lf 12550824083) (lf 12550824083)) (node (lf 122610245001371) (lf 101166881873968) (lf 122610245001371) (lf 122610245001371)) (node (lf 3359031) (lf 999900282413105174) (lf 3359031) (lf 3359031))) (node (node (lf 120407060603027) (lf 8486322014807327686684) (lf 120407060603027) (lf 120407060603027)) (node (lf 860289795624386718) (lf 918834385313693750) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 56631493189671) (lf 8191075019440519381000) (lf 56631493189671) (lf 56631493189671)) (node (lf 3539297) (lf 855785095008075808) (lf 3539297) (lf 3539297)))) (node (node (node (lf 188423) (lf 837764092583575563) (lf 936849889374634032) (lf 188423)) (node (lf 1466531) (lf 12482723880) (lf 1466531) (lf 1466531)) (node (lf 120410416455883) (lf 15704342592) (lf 120410416455883) (lf 120410416455883)) (node (lf 811059) (lf 6125039685380314759180) (lf 811059) (lf 811059))) (node (node (lf 2214731785) (lf 13690830859) (lf 999917878088810570) (lf 2214731785)) (node (lf 1351139265060642852) (lf 954857684640202796) (lf 1351139265060642852) (lf 1351139265060642852)) (node (lf 14027399313) (lf 125358956118106) (lf 14027399313) (lf 14027399313)) (node (lf 3178773) (lf 999900282278887444) (lf 3178773) (lf 3178773))) (node (node (lf 84023517546408279781031942) (lf 8634031073187070640152) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015777091735) (lf 954873077803057204) (lf 105015777091735) (lf 105015777091735)) (node (lf 6241755165) (lf 118760544362566) (lf 6241755165) (lf 6241755165)) (node (lf 3440961) (lf 127557845565462) (lf 3440961) (lf 3440961))) (node (node (lf 18143888187405) (lf 10469507100) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161633475) (lf 119858981978166) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526567) (lf 8781397851398063046664) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342703) (lf 1044946174962384928) (lf 3342703) (lf 3342703)))) (node (node (node (lf 110511187435657) (lf 116553870114827) (lf 127557845778480) (lf 110511187435657)) (node (lf 15302172834) (lf 1026937269984591912) (lf 15302172834) (lf 15302172834)) (node (lf 44535388921869) (lf 125357748158536) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121147479) (lf 7674593209172499939340) (lf 8121147479) (lf 8121147479))) (node (node (lf 7674638256168252833928) (lf 15435874315) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1450159) (lf 8486421102795223040044) (lf 1450159) (lf 1450159)) (node (lf 12544308438262509879316) (lf 666609718919331852) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3326235) (lf 6493947550754970746902) (lf 3326235) (lf 3326235))) (node (node (lf 101715094462613) (lf 1026906483658653724) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653869361651826838) (lf 116556286296116) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 193520355475488) (lf 5903624711100845686792) (lf 193520355475488) (lf 193520355475488)) (node (lf 3195211) (lf 7305658335394219212826) (lf 3195211) (lf 3195211))) (node (node (lf 4228128799) (lf 8412670146501176623132) (lf 4228128799) (lf 4228128799)) (node (lf 125358554317000) (lf 7822338323837052616762) (lf 125358554317000) (lf 125358554317000)) (node (lf 61030211084363) (lf 972881982243979272) (lf 61030211084363) (lf 61030211084363)) (node (lf 3391869) (lf 972874287541518372) (lf 3391869) (lf 3391869)))) (node (node (node (lf 95118293082253) (lf 1026920777309929483) (lf 118761215950928) (lf 95118293082253)) (node (lf 127005875298467) (lf 983080) (lf 127005875298467) (lf 127005875298467)) (node (lf 6376005711) (lf 981896877006602316) (lf 6376005711) (lf 6376005711)) (node (lf 893021) (lf 1044946173620207628) (lf 893021) (lf 893021))) (node (node (lf 12013756563) (lf 702645112806801432) (lf 12013756563) (lf 12013756563)) (node (lf 91880723694654925561987088) (lf 981879284820557868) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14564360392) (lf 738675009538785306) (lf 14564360392) (lf 14564360392)) (node (lf 3375401) (lf 6494001593950499291158) (lf 3375401) (lf 3375401))) (node (node (lf 6789122479188201341064) (lf 85766202359836) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1564735) (lf 15435874356) (lf 1564735) (lf 1564735)) (node (lf 15504007363) (lf 8191029983444245594120) (lf 15504007363) (lf 15504007363)) (node (lf 3539285) (lf 6493992592248802672672) (lf 3539285) (lf 3539285))) (node (node (lf 14966579351) (lf 125354795368476) (lf 14966579351) (lf 14966579351)) (node (lf 1035937878814244998) (lf 8634103149472806371386) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 61030076833871) (lf 1071975467697684488) (lf 61030076833871) (lf 61030076833871)) (node (lf 900803497418096664) (lf 1071975469576732708) (lf 900803497418096664) (lf 900803497418096664))))) (node (node (node (node (lf 1335443) (lf 100059182333963) (lf 8191246172719034187814) (lf 1335443)) (node (lf 88521156264080) (lf 426024) (lf 88521156264080) (lf 88521156264080)) (node (lf 15638012041) (lf 1035944469373550656) (lf 15638012041) (lf 15638012041)) (node (lf 1908913) (lf 7674521151578461880332) (lf 1908913) (lf 1908913))) (node (node (lf 1302663) (lf 954873081225707592) (lf 8191264204709729747014) (lf 1302663)) (node (lf 15772115107) (lf 819749698234925100) (lf 15772115107) (lf 15772115107)) (node (lf 5436465229) (lf 128657088397396) (lf 5436465229) (lf 5436465229)) (node (lf 3178765) (lf 7674584206371291693076) (lf 3178765) (lf 3178765))) (node (node (lf 116558702772373) (lf 7527109335172172431384) (lf 116558702772373) (lf 116558702772373)) (node (lf 1387172460461703188) (lf 1026922976333217844) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 122060489179290) (lf 909823890007081008) (lf 122060489179290) (lf 122060489179290)) (node (lf 3391803) (lf 7453376400973216923670) (lf 3391803) (lf 3391803))) (node (node (lf 120409073901723) (lf 7527109337371195686940) (lf 120409073901723) (lf 120409073901723)) (node (lf 175926222913568) (lf 112162400469046) (lf 175926222913568) (lf 175926222913568)) (node (lf 13208400242012121219110) (lf 7305649318299359805448) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3506533) (lf 118759605141536) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1237127) (lf 1026915279751708683) (lf 1071957878195994672) (lf 1237127)) (node (lf 29140078338083) (lf 524328) (lf 29140078338083) (lf 29140078338083)) (node (lf 129207314784459) (lf 8412634141893413404744) (lf 129207314784459) (lf 129207314784459)) (node (lf 2023635) (lf 7453205258689818394636) (lf 2023635) (lf 2023635))) (node (node (lf 5436088337) (lf 14228185172) (lf 999917878491463760) (lf 5436088337)) (node (lf 11879686309) (lf 1053936877918748716) (lf 11879686309) (lf 11879686309)) (node (lf 6107603027) (lf 14630715482) (lf 6107603027) (lf 6107603027)) (node (lf 3293461) (lf 972886381095862292) (lf 3293461) (lf 3293461))) (node (node (lf 711652314142883974) (lf 125354526933016) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 135802102669463) (lf 112155958018100) (lf 135802102669463) (lf 135802102669463)) (node (lf 6376054863) (lf 5460866824533992112136) (lf 6376054863) (lf 6376054863)) (node (lf 3457347) (lf 6051252716781923729434) (lf 3457347) (lf 3457347))) (node (node (lf 10478164982626875768844) (lf 900805695434719260) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 15369576643) (lf 128655075131446) (lf 15369576643) (lf 15369576643)) (node (lf 9076870068535266394310) (lf 7674638242969750470664) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3506547) (lf 127557845647392) (lf 3506547) (lf 3506547)))) (node (node (node (lf 109961364447366) (lf 125351036878859) (lf 999903583229689918) (lf 109961364447366)) (node (lf 56627600613411) (lf 128649974693928) (lf 56627600613411) (lf 56627600613411)) (node (lf 12249124504285802504266) (lf 954875276960628812) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 7986667575) (lf 1044931879968833548) (lf 7986667575) (lf 7986667575))) (node (node (lf 3422724115) (lf 983047) (lf 3422724115) (lf 3422724115)) (node (lf 1433767) (lf 954857684774584364) (lf 1433767) (lf 1433767)) (node (lf 14295916693) (lf 855760903269236748) (lf 14295916693) (lf 14295916693)) (node (lf 3522845) (lf 7453178242589612261398) (lf 3522845) (lf 3522845))) (node (node (lf 119307280507017) (lf 774704901304713244) (lf 119307280507017) (lf 119307280507017)) (node (lf 12416630936) (lf 128649974693940) (lf 12416630936) (lf 12416630936)) (node (lf 1859683) (lf 7453151213295266594824) (lf 1859683) (lf 1859683)) (node (lf 3490125) (lf 972874286870429722) (lf 3490125) (lf 3490125))) (node (node (lf 6375596059) (lf 116558702215196) (lf 6375596059) (lf 6375596059)) (node (lf 47834058006599) (lf 8633995063081749282874) (lf 47834058006599) (lf 47834058006599)) (node (lf 13355992209000575549514) (lf 972886380290555912) (lf 13355992209000575549514) (lf 13355992209000575549514)) (node (lf 3506557) (lf 118759605174308) (lf 3506557) (lf 3506557)))) (node (node (node (lf 94568470151309) (lf 981886979388424203) (lf 122060287705182) (lf 94568470151309)) (node (lf 1035927981061849222) (lf 918828887084269612) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449731147) (lf 125358016593996) (lf 7449731147) (lf 7449731147)) (node (lf 3195139) (lf 127557845483532) (lf 3195139) (lf 3195139))) (node (node (lf 29139004465171) (lf 1026904284635398168) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879686289) (lf 125355869110316) (lf 11879686289) (lf 11879686289)) (node (lf 14564262040) (lf 936833393143447578) (lf 14564262040) (lf 14564262040)) (node (lf 3457325) (lf 972868789043773462) (lf 3457325) (lf 3457325))) (node (node (lf 7969822190145161576584) (lf 85767678754844) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 35738356211759) (lf 7527109351664846848054) (lf 35738356211759) (lf 35738356211759)) (node (lf 1876069) (lf 7674539163777948139528) (lf 1876069) (lf 1876069)) (node (lf 3359067) (lf 972867690203217952) (lf 3359067) (lf 3359067))) (node (node (lf 4362346527) (lf 128653330300956) (lf 4362346527) (lf 4362346527)) (node (lf 44535120453641) (lf 128655343566906) (lf 44535120453641) (lf 44535120453641)) (node (lf 1648378493358686254) (lf 5682263784414951669772) (lf 1648378493358686254) (lf 1648378493358686254)) (node (lf 83571944390680) (lf 7674638259462424887334) (lf 83571944390680) (lf 83571944390680)))))) (node (node (node (node (node (lf 548869) (lf 837755296490422283) (lf 909828290939273254) (lf 548869)) (node (lf 2214797329) (lf 954857684640038952) (lf 2214797329) (lf 2214797329)) (node (lf 14564270279) (lf 109959216431168) (lf 14564270279) (lf 14564270279)) (node (lf 16040911055) (lf 828743704692031500) (lf 16040911055) (lf 16040911055))) (node (node (lf 253963) (lf 109960223064128) (lf 130857454469230) (lf 253963)) (node (lf 26940786663433) (lf 1035922479140732972) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027448519) (lf 1026937269984608340) (lf 14027448519) (lf 14027448519)) (node (lf 3416479) (lf 972859992816402452) (lf 3416479) (lf 3416479))) (node (node (lf 46732801187861) (lf 8412490000317058220056) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187603) (lf 837769590141796404) (lf 3557187603) (lf 3557187603)) (node (lf 104576584825608357357961290) (lf 792724802137096230) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3326257) (lf 972874286601994262) (lf 3326257) (lf 3326257))) (node (node (lf 85231410240267290920763402) (lf 85769960456220) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911309487) (lf 918834384642506806) (lf 105015911309487) (lf 105015911309487)) (node (lf 1603345246266892324) (lf 6493974564656153624584) (lf 1603345246266892324) (lf 1603345246266892324)) (node (lf 3318163) (lf 7674593220167616217120) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409359877) (lf 116553870016523) (lf 972891879862042662) (lf 1409359877)) (node (lf 11208532131) (lf 12214255656) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 704576) (lf 1663051) (lf 1663051)) (node (lf 974947) (lf 828747003226963980) (lf 974947) (lf 974947))) (node (node (lf 1695919) (lf 109960223457352) (lf 999917877820375110) (lf 1695919)) (node (lf 128655344124066) (lf 837764094462738476) (lf 128655344124066) (lf 128655344124066)) (node (lf 12396576851988690042896) (lf 125352379449430) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3326221) (lf 828759098391920660) (lf 3326221) (lf 3326221))) (node (node (lf 47830836387863) (lf 1026904284635594776) (lf 47830836387863) (lf 47830836387863)) (node (lf 34638307581975) (lf 116553870213172) (lf 34638307581975) (lf 34638307581975)) (node (lf 6241869901) (lf 114361558278224) (lf 6241869901) (lf 6241869901)) (node (lf 3244351) (lf 7674755344256643710998) (lf 3244351) (lf 3244351))) (node (node (lf 981886983818403986) (lf 918820090991345692) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1630403) (lf 116560447045686) (lf 1630403) (lf 1630403)) (node (lf 135805726957799) (lf 828753600028393480) (lf 135805726957799) (lf 135805726957799)) (node (lf 3441003) (lf 7453376406470775062560) (lf 3441003) (lf 3441003)))) (node (node (node (lf 40133852209157) (lf 100059182432267) (lf 8191246178216592326704) (lf 40133852209157)) (node (lf 55528894308389) (lf 981896874993221672) (lf 55528894308389) (lf 55528894308389)) (node (lf 981897982156300482) (lf 954873080219074632) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 135255098540210) (lf 7010501415318493364236) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 14026940557) (lf 1026940568519524363) (lf 1071978771601277022) (lf 14026940557)) (node (lf 1433647) (lf 8043681230626878980140) (lf 1433647) (lf 1433647)) (node (lf 14295916739) (lf 15301804132) (lf 14295916739) (lf 14295916739)) (node (lf 3293463) (lf 972891878654083092) (lf 3293463) (lf 3293463))) (node (node (lf 18143619768341) (lf 85765396955164) (lf 18143619768341) (lf 18143619768341)) (node (lf 135802505322663) (lf 112158239719476) (lf 135802505322663) (lf 135802505322663)) (node (lf 14967062686) (lf 828739306377019400) (lf 14967062686) (lf 14967062686)) (node (lf 3293511) (lf 972865490777276442) (lf 3293511) (lf 3293511))) (node (node (lf 87971467575444) (lf 8412634117704157593628) (lf 87971467575444) (lf 87971467575444)) (node (lf 15369609417) (lf 102260353269818) (lf 15369609417) (lf 15369609417)) (node (lf 9076870067985174806694) (lf 891813890416492552) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3449251) (lf 7674593222366639472676) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1155085) (lf 837769590141796359) (lf 118760544862278) (lf 1155085)) (node (lf 56628540203047) (lf 125352379449384) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912724082829) (lf 1026932871938097228) (lf 114912724082829) (lf 114912724082829)) (node (lf 206716307161204) (lf 127555697999884) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10134659219) (lf 702645108243398680) (lf 10134659219) (lf 10134659219)) (node (lf 16040583343) (lf 981879282807259180) (lf 16040583343) (lf 16040583343)) (node (lf 47834326425623) (lf 936830094608564244) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195173) (lf 7305631311597431685142) (lf 3195173) (lf 3195173))) (node (node (lf 101715094446217) (lf 7822194192156302082076) (lf 101715094446217) (lf 101715094446217)) (node (lf 1414197357364863026) (lf 1053962166686400564) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 6913024067) (lf 8781316786604770230280) (lf 6913024067) (lf 6913024067)) (node (lf 3293521) (lf 127555698114586) (lf 3293521) (lf 3293521))) (node (node (lf 10805829783) (lf 85769960734748) (lf 10805829783) (lf 10805829783)) (node (lf 98530627489893313900199942) (lf 1026922976333447226) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315742821) (lf 8191264170624869285896) (lf 7315742821) (lf 7315742821)) (node (lf 9060024331) (lf 8191246171619522560036) (lf 9060024331) (lf 9060024331))))) (node (node (node (node (lf 286739) (lf 1026906483658555403) (lf 127555698212902) (lf 286739)) (node (lf 88521357631641) (lf 1053936877918584872) (lf 88521357631641) (lf 88521357631641)) (node (lf 128107668906183) (lf 1026932871938015296) (lf 128107668906183) (lf 128107668906183)) (node (lf 1958121) (lf 7674512144379207122956) (lf 1958121) (lf 1958121))) (node (node (lf 647199) (lf 9060401216) (lf 1044943977952362558) (lf 647199)) (node (lf 12550791341) (lf 819749694476828716) (lf 12550791341) (lf 12550791341)) (node (lf 14966972619) (lf 8634058127770183745620) (lf 14966972619) (lf 14966972619)) (node (lf 3383707) (lf 972862191839690772) (lf 3383707) (lf 3383707))) (node (node (lf 86321931657363) (lf 83567179104280) (lf 86321931657363) (lf 86321931657363)) (node (lf 12282388643) (lf 100061329932340) (lf 12282388643) (lf 12282388643)) (node (lf 104576584825607806998102042) (lf 936839990213214246) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3473717) (lf 909828289865531414) (lf 3473717) (lf 3473717))) (node (node (lf 102815008792731) (lf 7822239228152575868956) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015844192414) (lf 12214337590) (lf 105015844192414) (lf 105015844192414)) (node (lf 127558718603428) (lf 7453205256490795139080) (lf 127558718603428) (lf 127558718603428)) (node (lf 3440993) (lf 7305703374689027883040) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2483200005) (lf 1105960) (lf 127557845696550) (lf 2483200005)) (node (lf 1368227) (lf 1026922976333217832) (lf 1368227) (lf 1368227)) (node (lf 99740291179273090748661770) (lf 1053967664244621376) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1007699) (lf 972862191302819852) (lf 1007699) (lf 1007699))) (node (node (lf 2214731789) (lf 112155958018059) (lf 972891882277961802) (lf 2214731789)) (node (lf 59926672416781) (lf 8633913990591875072044) (lf 59926672416781) (lf 59926672416781)) (node (lf 14027432137) (lf 983126) (lf 14027432137) (lf 14027432137)) (node (lf 3260687) (lf 891813891221798932) (lf 3260687) (lf 3260687))) (node (node (lf 84023517438318590189256710) (lf 109961363914776) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101717107957927) (lf 128649974513716) (lf 101717107957927) (lf 101717107957927)) (node (lf 761885) (lf 909831586588475454) (lf 761885) (lf 761885)) (node (lf 3350935) (lf 8191291199919214952470) (lf 3350935) (lf 3350935))) (node (node (lf 18143888236557) (lf 1035913683047809052) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624729795) (lf 12214517814) (lf 13624729795) (lf 13624729795)) (node (lf 135805324288167) (lf 972868788104249352) (lf 135805324288167) (lf 135805324288167)) (node (lf 3260783) (lf 1044943975939096608) (lf 3260783) (lf 3260783)))) (node (node (node (lf 79791760533807327459983364) (lf 112159246352436) (lf 972891880533131312) (lf 79791760533807327459983364)) (node (lf 125905692565667) (lf 112158239719464) (lf 125905692565667) (lf 125905692565667)) (node (lf 1053962173398212802) (lf 8634058121173113978952) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 958517) (lf 828753600296828940) (lf 958517) (lf 958517))) (node (node (lf 11879587985) (lf 15301927012) (lf 11879587985) (lf 11879587985)) (node (lf 4228243495) (lf 918828887755554860) (lf 4228243495) (lf 4228243495)) (node (lf 981901281160872082) (lf 720650715424620552) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3195163) (lf 1044957169273520148) (lf 3195163) (lf 3195163))) (node (node (lf 1261025489527685128) (lf 918820090991149084) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 9076653869361651925158) (lf 1026937269984591924) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6376103969) (lf 8190984947447971807240) (lf 6376103969) (lf 6376103969)) (node (lf 3457353) (lf 972867689800564762) (lf 3457353) (lf 3457353))) (node (node (lf 1302559) (lf 112160655638556) (lf 1302559) (lf 1302559)) (node (lf 125358017413314) (lf 7527172404258653405242) (lf 125358017413314) (lf 125358017413314)) (node (lf 15638241481) (lf 999900281473581064) (lf 15638241481) (lf 15638241481)) (node (lf 3187075) (lf 7305703376888051138596) (lf 3187075) (lf 3187075)))) (node (node (node (lf 81000833945388945089052676) (lf 918834384642424839) (lf 118760813297738) (lf 81000833945388945089052676)) (node (lf 88859811120685952419553286) (lf 15435874344) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1695823) (lf 8412697194487219961932) (lf 1695823) (lf 1695823)) (node (lf 1007675) (lf 8191246158425383026700) (lf 1007675) (lf 1007675))) (node (node (lf 10403111059) (lf 8412417942723020161048) (lf 10403111059) (lf 10403111059)) (node (lf 35737416605737) (lf 8412697176895033917484) (lf 35737416605737) (lf 35737416605737)) (node (lf 12618104422856248672278) (lf 101165137092630) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3260711) (lf 1044923084546768918) (lf 3260711) (lf 3260711))) (node (node (lf 119307817394313) (lf 8633850931400998748188) (lf 119307817394313) (lf 119307817394313)) (node (lf 12819325083) (lf 1053967664244621364) (lf 12819325083) (lf 12819325083)) (node (lf 15369789635) (lf 7305586267904576503816) (lf 15369789635) (lf 15369789635)) (node (lf 3424597) (lf 8191246166121964421146) (lf 3424597) (lf 3424597))) (node (node (lf 12819095707) (lf 119857237147676) (lf 12819095707) (lf 12819095707)) (node (lf 127007486189767) (lf 8634058113476532584506) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315693613) (lf 1044949471886704648) (lf 7315693613) (lf 7315693613)) (node (lf 1105931) (lf 1044949473765752868) (lf 1105931) (lf 1105931))))) (node (node (node (node (lf 1204359) (lf 10469212171) (lf 7453376409769309945894) (lf 1204359)) (node (lf 88521290514584) (lf 109955995041832) (lf 88521290514584) (lf 88521290514584)) (node (lf 14027399305) (lf 13690830912) (lf 14027399305) (lf 14027399305)) (node (lf 1958065) (lf 8781316788803793485836) (lf 1958065) (lf 1958065))) (node (node (lf 1302673) (lf 1105984) (lf 1044957172092092478) (lf 1302673)) (node (lf 15772115117) (lf 8043600165833586163756) (lf 15772115117) (lf 15772115117)) (node (lf 16040845519) (lf 125358553464916) (lf 16040845519) (lf 16040845519)) (node (lf 3260681) (lf 972865490374623252) (lf 3260681) (lf 3260681))) (node (node (lf 85772108734610) (lf 819738699360550936) (lf 85772108734610) (lf 85772108734610)) (node (lf 837769598262853778) (lf 12214255668) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 120410684874907) (lf 101166881923120) (lf 120410684874907) (lf 120410684874907)) (node (lf 3424567) (lf 127555698081814) (lf 3424567) (lf 3424567))) (node (node (lf 120409073885339) (lf 8633895967397272535068) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738356162593) (lf 8043699250522946633782) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029808136231) (lf 1044923083607244808) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391845) (lf 891813892027105312) (lf 3391845) (lf 3391845)))) (node (node (node (lf 319495) (lf 918828887084204043) (lf 118759605272624) (lf 319495)) (node (lf 1859747) (lf 125351036977192) (lf 1859747) (lf 1859747)) (node (lf 129206509478091) (lf 983104) (lf 129206509478091) (lf 129206509478091)) (node (lf 679987) (lf 6493974566855176880140) (lf 679987) (lf 679987))) (node (node (lf 3288473609) (lf 1026937272333533268) (lf 127557845991498) (lf 3288473609)) (node (lf 1351139265060642828) (lf 94563771875372) (lf 1351139265060642828) (lf 1351139265060642828)) (node (lf 941365585509941392) (lf 126458467762266) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3195157) (lf 127555698065428) (lf 3195157) (lf 3195157))) (node (node (lf 100615582834835) (lf 954846691940007960) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802505339063) (lf 981894675969933364) (lf 135802505339063) (lf 135802505339063)) (node (lf 1826911) (lf 118761215402064) (lf 1826911) (lf 1826911)) (node (lf 3506497) (lf 1071975468637208598) (lf 3506497) (lf 3506497))) (node (node (lf 10478164982626875818004) (lf 7527172387765978988572) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 15235375299) (lf 8634103147273783115830) (lf 15235375299) (lf 15235375299)) (node (lf 135805726941383) (lf 828759097586614280) (lf 135805726941383) (lf 135805726941383)) (node (lf 3482023) (lf 972891879459389472) (lf 3482023) (lf 3482023)))) (node (node (node (lf 83572548509830) (lf 119855827861556) (lf 1044957171152568368) (lf 83572548509830)) (node (lf 125355869642914) (lf 1053958868151468072) (lf 125355869642914) (lf 125355869642914)) (node (lf 51132458688525) (lf 126457259802696) (lf 51132458688525) (lf 51132458688525)) (node (lf 8121147447) (lf 1044926382410612748) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 15704342535) (lf 1204243) (lf 1204243)) (node (lf 11879702695) (lf 8633995055385167888428) (lf 11879702695) (lf 11879702695)) (node (lf 1531287650685304852) (lf 693631316683603980) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3391773) (lf 828747003898052630) (lf 3391773) (lf 3391773))) (node (node (lf 101715631349911) (lf 1053928081825529884) (lf 101715631349911) (lf 101715631349911)) (node (lf 9076653868811560468630) (lf 14227767348) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1585318752055590944) (lf 6124985639985762959368) (lf 1585318752055590944) (lf 1585318752055590944)) (node (lf 3342667) (lf 7305703371390492999706) (lf 3342667) (lf 3342667))) (node (node (lf 6375612447) (lf 8486457122796149047324) (lf 6375612447) (lf 6375612447)) (node (lf 1630279) (lf 918836584336949306) (lf 1630279) (lf 1630279)) (node (lf 59930565173323) (lf 8191210127429340741640) (lf 59930565173323) (lf 59930565173323)) (node (lf 3416479) (lf 1044931881579446308) (lf 3416479) (lf 3416479)))) (node (node (node (lf 112710479126669) (lf 12214919222) (lf 999913478834339920) (lf 112710479126669)) (node (lf 127005875364007) (lf 819749693805723692) (lf 127005875364007) (lf 127005875364007)) (node (lf 7449747535) (lf 119860458373196) (lf 7449747535) (lf 7449747535)) (node (lf 1711434936395595868) (lf 8191291194421656813580) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 14161240211) (lf 85772107743256) (lf 14161240211) (lf 14161240211)) (node (lf 11215841098488869093392) (lf 119858310889516) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311240331416) (lf 792718205067329562) (lf 119311240331416) (lf 119311240331416)) (node (lf 3522857) (lf 828753600967917590) (lf 3522857) (lf 3522857))) (node (node (lf 7969714099905612644488) (lf 900805692213329948) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 35738356244535) (lf 128650914381876) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504007331) (lf 1044917586049024008) (lf 15504007331) (lf 15504007331)) (node (lf 3359063) (lf 7010501426313609642016) (lf 3359063) (lf 3359063))) (node (node (lf 14966841503) (lf 8634112140179386712092) (lf 14966841503) (lf 14966841503)) (node (lf 1035941177416278150) (lf 125356808634426) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 61030076833839) (lf 1044957168468213768) (lf 61030076833839) (lf 61030076833839)) (node (lf 954846692946640920) (lf 1044957170347261988) (lf 954846692946640920) (lf 954846692946640920))))) (node (node (node (node (lf 1597587) (lf 109960223064104) (lf 1044943976341749798) (lf 1597587)) (node (lf 1335331) (lf 100059853537320) (lf 1335331) (lf 1335331)) (node (lf 119311039013001) (lf 1053958868151468096) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638077617) (lf 972859992279531532) (lf 15638077617) (lf 15638077617))) (node (node (lf 1433735) (lf 109960223178824) (lf 1044946177512521798) (lf 1433735)) (node (lf 102266259734690) (lf 100067101294636) (lf 102266259734690) (lf 102266259734690)) (node (lf 5436465225) (lf 14228062292) (lf 5436465225) (lf 5436465225)) (node (lf 3195149) (lf 828753600833699860) (lf 3195149) (lf 3195149))) (node (node (lf 1237015) (lf 8412553050711841521688) (lf 1237015) (lf 1237015)) (node (lf 11363716796102272647188) (lf 1053944574500094004) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 120410617757850) (lf 118759067967536) (lf 120410617757850) (lf 120410617757850)) (node (lf 3440955) (lf 7674737329858134196246) (lf 3440955) (lf 3440955))) (node (node (lf 120409073868947) (lf 7822257242551085383708) (lf 120409073868947) (lf 120409073868947)) (node (lf 1597507) (lf 954863182332723254) (lf 1597507) (lf 1597507)) (node (lf 13208400238163494748198) (lf 7453223270889304653832) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3539301) (lf 999900283084193824) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1368199) (lf 1053936877918584839) (lf 7305766433879904206896) (lf 1368199)) (node (lf 55528894275619) (lf 1053952271081603112) (lf 55528894275619) (lf 55528894275619)) (node (lf 120410416439491) (lf 8633995070778330677320) (lf 120410416439491) (lf 120410416439491)) (node (lf 2023603) (lf 7674566187574735667212) (lf 2023603) (lf 2023603))) (node (node (lf 5436219409) (lf 14227767307) (lf 127557846040656) (lf 5436219409)) (node (lf 11879686285) (lf 11543248940) (lf 11879686285) (lf 11879686285)) (node (lf 6107619411) (lf 1035953266674679908) (lf 6107619411) (lf 6107619411)) (node (lf 3162391) (lf 8191246162823429537812) (lf 3162391) (lf 3162391))) (node (node (lf 819738705199775878) (lf 126454038577176) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015642841255) (lf 981896874993221684) (lf 105015642841255) (lf 105015642841255)) (node (lf 6376054815) (lf 5682227753418909384712) (lf 6376054815) (lf 6376054815)) (node (lf 3162439) (lf 828750302701420570) (lf 3162439) (lf 3162439))) (node (node (lf 88521223397517) (lf 109961632350236) (lf 88521223397517) (lf 88521223397517)) (node (lf 14295867587) (lf 12214796342) (lf 14295867587) (lf 14295867587)) (node (lf 9076870068535266394278) (lf 972874285662470152) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3252619) (lf 1044957170078826528) (lf 3252619) (lf 3252619)))) (node (node (node (lf 900803498022609030) (lf 128651921014836) (lf 127556101013566) (lf 900803498022609030)) (node (lf 30239724216359) (lf 8053768232) (lf 30239724216359) (lf 30239724216359)) (node (lf 12249052440094493458444) (lf 8043735291414593568844) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16577781943) (lf 891813890684928012) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570207763) (lf 1106040) (lf 5570207763) (lf 5570207763)) (node (lf 1564847) (lf 8043735273822407524396) (lf 1564847) (lf 1564847)) (node (lf 14564368533) (lf 891789700288266252) (lf 14564368533) (lf 14564368533)) (node (lf 3178785) (lf 972862191973908502) (lf 3178785) (lf 3178785))) (node (node (lf 119309428007063) (lf 6715389547731715719196) (lf 119309428007063) (lf 119309428007063)) (node (lf 12416630936) (lf 8053768244) (lf 12416630936) (lf 12416630936)) (node (lf 6913040483) (lf 7674512142180183867400) (lf 6913040483) (lf 6913040483)) (node (lf 3539277) (lf 891813891624452122) (lf 3539277) (lf 3539277))) (node (node (lf 4228112407) (lf 981870486714236956) (lf 4228112407) (lf 4228112407)) (node (lf 56630151028807) (lf 112162668904506) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407411962059) (lf 8191246156226359771144) (lf 131407411962059) (lf 131407411962059)) (node (lf 3539325) (lf 127555698196516) (lf 3539325) (lf 3539325)))) (node (node (node (lf 112160656195725) (lf 1026922976333217803) (lf 15571026104) (lf 112160656195725)) (node (lf 1035927981531652230) (lf 954857684640104492) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6375989319) (lf 126457528238156) (lf 6375989319) (lf 6375989319)) (node (lf 3227907) (lf 1044957168736649228) (lf 3227907) (lf 3227907))) (node (node (lf 29139004497941) (lf 10200875032) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318457409680) (lf 126455380754476) (lf 97318457409680) (lf 97318457409680)) (node (lf 119311240331416) (lf 1071941381964808218) (lf 119311240331416) (lf 119311240331416)) (node (lf 3522861) (lf 1044926383081701398) (lf 3522861) (lf 3522861))) (node (node (lf 7969822190145161560200) (lf 981870486713958428) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 35738356211743) (lf 8412553067204515938358) (lf 35738356211743) (lf 35738356211743)) (node (lf 59930162520101) (lf 972862191034384392) (lf 59930162520101) (lf 59930162520101)) (node (lf 3391835) (lf 1044925284241145888) (lf 3391835) (lf 3391835))) (node (node (lf 35736342732825) (lf 10469965852) (lf 35736342732825) (lf 35736342732825)) (node (lf 180325276262470) (lf 12483231802) (lf 180325276262470) (lf 180325276262470)) (node (lf 13503516619794991923246) (lf 5903624713299868942348) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 10201653272) (lf 972874287675736102) (lf 10201653272) (lf 10201653272)))))))
set_option maxRecDepth 524288 in
private def p35464 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb4036520f81b2051c09651fb83e247ea906c0e90045482e12390eaa413079c0545207844e0952902c13701f1480e170860c80b700ec02d46af8b9a016a049c6af01251046208805aa403034c8ffc487015147f625f90f6a3f7034c8fcc48901511a1634280708d771ec435d51f787fa129a8fac2a905ed47ce1cb820c89c7138c87847618e7e1a42354c0930ec21aa2341c03300ca1a0c8ed51f18d9e1d028f7d1270b8d1bae3758092a3db034c8f547558fa21d528f5c2d5015147a601980930d521f3c3488051000a1eea8f3c2fd015146660499199025d479601f82d7015147860ed806323c1478e1939182a3c3038419391a8a3bf009403846b181261ac43c387b30bf9476e23880330742476a8eec03323b70ff41f446ad81261ab434a80508d671acc04944f789be13da8ecc033029604ba8ebc5c904a91d9634a8764a2f71aa404947bba2f609aa378c7d70f7618e2352c6a50de14756019828500520132381c6950e05474e23584b6a33f052c05a82870592460a17cc39705f1460e019919f0f0e1bc4134800f000a460a8cfc0330d321b1c8cf46eb8dd609ba394c7b10e51461600a8093230a19f23a4c72f0e911a163428092a3a30b048e7c22904a11aae3558092a35b46b4106518d844e46328e6c16306c1472e01980ad00da013c8e4c6950d41471e29184bf0a7214228b7c03f22dd471616c8390a3870bbc1ce471d8fae1c72353c7690e5e1a9a1f8c041090e0e9c1f846a58f0e1a928e0c0c505860bfa8dfc7c50e6924d649a80ff0206276249ac935020e23ca8dec2d704f1199633291bb8cee1f0c3eb87d4827f00f4073813e8ccf192425e85250ccd1a2e3458772a2df0b5c8b751b9a26a15523bfc7d70efd1f163e387c4a36f1ac4049476d8fae1db28dac64f028e0c7238dc64f060a0c72347c68f0e3546ce182831a872b07bc1ca46878d0e19da0e1c0c3038546c6324830506d21c6c3f087c10cc946be060807c8ddb1efc37651ad8dc21a563df8694a32700dc1439192a357052c10651a9806a024c8cc8134a34f1f8438d519781a2086a8b3c64f0636459c3325193804e013234fc7d10d3d45d68ba82f6a1e318e433b90f10f711bae8cb86ec8d0b1aa43e7869c8d071d2404986850d6519ee37586f10cf61a0c3488747232546963568092a327464c02847438f7e1d0a8d1c3a109d20fb28d0c0e12329467e02680030259467624280a8a33746640495195a32a024a361c7bf0d85466636191978f7e1ab28cac6af223a04b2382c6830e09464e00383e88387070c03e46bf8f9e1afa8c8c035005202d40a5918f809a45ce04991730d214636171803f066609e2369c7b10da545fe8bf86eaa317076409651898f9e1baa02bc03b00ad1b3e3e886cea30f08a4153473f8f9e1cfa8c2c7d10d551bbe04b82fe8d8b1b143d886eea30704b402691818d7e45fe3e786908d6f1f4435b517d8d061bc23d2c7d70f4945ee37880930d061ac28bcc2df054545de07781a8a2eb024c38091738f9e1aa28b8c03f05c645be113827880bb00ec02e47d380820e9c1fa4719804209421c7c7d30ced0e361c780a307191a363468718a29f453c38d4233846208cc323466789aa1dcc333868b8d161f2a8b6c52f040215528b5c6530cc545a607d8176a28f451c38d51678f861c2e3eb870a8d131f14344873507311d8633d8761094d45960688218a2c719648b0c3e109d945660fb83910e63029c2a545578cee155c8ac87d48d1f1a3c398515f84120e6a8aec7310e2b1f8438a515b8aa61db48acc7d70f19455e102839aa2ab08448a8515383f2454608a81c6a29f1f843845115863a1c3633b91150e194536094832aa2971b643b7c7c70edd1b2e34586ca8e431e0c3c98720a2931dac3bec7e10ef9451e3f087c08eef1f843bb514586e60c4c15051438db245063e3870ca27f197409484eea27b0b7c14f513b85ba0a8289cc663226f154c89ac7c50f8e1e3a899c64d0976134a898c01f079944be1b98229225b0b7c150512b8076032c02b51298076108c02e50f9875e43e2893c48d075e113a892c2f70dd61f3c3805123812e026c2a247258f9e1c9210ac09b014a0852890c04107e1016601d80c902c2016288fc745223b1ec4362511b8142008a88cc64b0b0e445e33b8799222b1f1c3ec422d845608b43235113808212341f85111891e113a887c4970151443607684cea21707ac2a25109803e046a0b6c0c9007605b402b5107819200ec0b7841b00b144160b284fe8f0b1f3c3c2421d812a027410c4217843a025c10b44218076108402d510381460862880c03b0196016a87fc03b083a016a87cc48d088d084e0f582128a8f0ea487c45438a8e02942a150fd8076033420b805aa1f700ec066841700b143e62328485088d435633b83990faa1f5c39946878fb21a2438687d50d0e1f0c86a50f78a4e19b421585e921eb141c879c6770efa43c63f087d2a1df0b8415150ed845e0a7a875c6490cca160c874c7c30f2f1f5c3cb50e78cda149c2f890e5856a438e33b86fd0f6e1f6a870c66d0a4e10ac28650df8b76434286ec5230a11436e07b81a28cd3192433450d98c92195c33344c7898e132401150d78c924356333862b0635434e337830906ee0d9a868c22f05ba0a02867c5230cda14e425f8506a19b128486546638c92198a865c3e107fd) (ReplayFast.packedGroup 6 0x1cd2974c07b03994b9e2af8582a5cb12ec26a52e381d20682970c2df07254b7e1d783f2a5bb11a496dc3a907994b663b987d4a5af148c2aa52d5898a138294ac5e725294b4e3b687970b0218cc26952d18a6211823d1c07b032e072a2ecc38f0f461762967c7b90f52176a966c3ab07994b2e0cb92c9887a147a963d2b909a94b162b685e4a58710f428c52c18db61f5295fc78d0aa54af60cb851aa57715c401152b98ee61f2c33152b78ede135295ac2df07214ace3e18662a56308242ad52af8ae215bc01152918a5e4a42956c4c50a314aae31e8518a3cf0bec8f352858a4a4a12954d1bf07354a9e08a84e08377041c0dd475f8ebe1bfc15c52a586ea0e6a951c16b038d4a8636c86dd0f8a4a7e33b86250cc54a761c7929b860a469c1b55299860a0daa94bc22905414a560329286a5271f143d35289a5121b62948c06300c24a3e10281b8a51b471c9448780a5170dac38f92898f8a198a943c5610bb54a1625e850c872b0b7c1b78394a50700dc3a3874322fa4a068d2800b04d549fe032847d0ea549f606180a89ed30e9c20391209dc33b840ec927c9dc33b8476c81e11ed13b860ef81db03c63b8293ec1dd03b63c6a3b0c3e90ec2014293dc1eb01a247e293cc03509d21f4488f8134a4ef00ac01a80af24ea1f1c35f869ca4eb06d4036438385960e5c1c152738ae61792938c2cb072e46dc3958382a4df1d8402750db83da03bc0d045138a26436a936c2d905fd49ae06590fe84af191c11680230ade095a934c39703aa46b2933c1df064e04b2932c41909c1498e0d081a501ee1462930c69100a1486620f805ea16315ec90c509d8a02151284cc4890a9516ce2d9847508fe42622d9d0b108e642721d9c5b30b6e191a1d8c3b30762191a92fc61f1ce949768d883cca4b708a412a5259844247548bfd17f04d1495e20483f2a4ab472403752538a461cf2904c03d2411494605384b6a21f07dc887524f8c0602a2926c5310ced492e1a483410c8d492624983f8a21f0b9c88752478d721a82922c6b70215490e1d384932241490685c8483216948fe3668188a47b0c141b3523b8b16191a91cc41b00b948de191838a8b5316a41fc5235a23a0052919c487096d48c61d39120a45f0c8c1ad522d80420f3a915c7530d661a443a480512453001c1f3522789d204d2912c7870bf5488e1d383f8a4430aa4040520f892a0fda900c2e7072147de88b8582a3c316341e8477b8ef618e28efc33503e605028eec36307154766063846b0101472e33b8739073546c61d683ab0c8d468e02691812315467e173839282c303240b08056a323034425b517b8eba1f5286ec0e702791f860a5918a86ab0fec27e434d869a18fc1aa47df890617f2342c0610d091eee01b87ba8dd700dc37547dd8cae46c23edc0bf23ed1a0e23c86828cf700e433d47d983a6464217cc2cb05f11f5e16791e08fa311ec8d147cf80c2472a3e3c1d3241d1abe01d86ae8823010420847bf808248023dec1d323b11ede0e9919e8f6b11cc8ee47b380c2477a028c03300a10136019804c809f00cc02740538066014a2eec66b0bb9176633585d88bb719ac2ed450f8cda143a285c66d0a15141e33685068b0b192c2c2418780c6061a134c03704d101c603080708313018c0c4418b80c6062a1f4c03907d101b6030806c885f019421743e780720f9a1f6c03907d90fae01c83ea84db00dc1364271806e09c2135c03704d509be01b826e826b00d409a412f806a04ba098c035026104ce01a8132825b00d4096442d80ca10b2037c06100dd01ce0308072863f193c18f431d8c9e0c72190c64f0641135e32684d689b3193426c44d58c9a135218dc64f063510c6032843086cf19bc1b3450d8cda1432284c66d0a111ec633690dc86d719bc1b543698cde0da2269c64d09a5161e32585868b03192c2c045838c96160a3bcc7c70ef11d363e3874c8e2f1f1c38b47998f8e1e623c9c7d70f791d663eb87588df31f5c37c46d78fae1b5a33fc7bf0cfd1ae63df86b88ea71f3c8bd46798f9e19e239dc7cf0ea51ce639d87388e471cec39147138e761c4a37fc73b0dfd1bde39d86f68dbb1cec36e47918f261e423c1c7930f051dee3c9877a8ee71e4c3b9475d8f261d723a8c7930ea11b6e3c986da874b1edc1d247a98f6e1ea23d0c7b70f411d6e3db875a8e9f1edc3a7479b8f6e1e6a340c7e10d011e8e3f087a28e5f1cbc3da47898e5e1e223b4c72f0ed11e1e3c387b28dd31e1c37446e38f621b8a33ec7d10cf91b9e3e886e68cef1f7c33b47d58fba19da3dec7d50ced1ee63ed86768e7b1f6433b46398f7a18e2340c7b90c710e9639e83a4802b1a0400a467f8cfe005233ec67d002919e633c8014a35b02d401991aca317038401a918aa437074490d521f8182015a8dec03f237946ce32791b2a38f19b48e350df807e437a13cc03f04f10a0601f828084fb00fc13e427b807e09ea13fc03f04fd0fce02083f2827700f409d4143807a050a02fc03b00bd04f601e813c87eb01041fa43f780820fda889c3af222510860668420a1a300fc86851ada35a013290ec2a904a1486e03180db035a061a90cc5790045485e38786fd8f6e1bf28c9c0b72325050601e8140a42b1cac1c243f980820fe2393c6c30e4d484e0f5854a8e571e1c39547578e5e1d5a366c7cf0d99484603080b10556)) (q (ReplayFast.packedGroup 6 0x6ac0d6807f1ede11a428c81a28d7700fc020901d004e027c08586bb0d2e47548c98fe72382411a9fec1b528213d0e9fe8f43036238ea9fec1b5035a38a26fcc0a1013a37e23fbc7f31b4a1fac1fd80a1013a010401e84fd27fa3c8475e854502924b543fe87f90fee4fee334852b0d1644ca3f9c09d012a1fcc864c16304351fce050809d0fe605ac6fcc54b27f9379e35f812c8fe703ec6d287eb07f613f49fd87fd0ff2195433487c30f821c2c3bb87f3063a18dc2764ddf808200f477381491d2537069c886689b6b1f9c3a94db1887a17926d5c327059e466a6d2c7eb1b0300ec02093f11bbd35d628a85489ad70fec27a47eb8fd64fc4a0047eb87fa127c25084a507f6028404e803d007600c4307861d1b02379c6b5854b1be2373c6ba8dc109fa13d426d814502d605c428c8d631b2a03640e987eb1b4a37e416691949b4b027c04e8323072643223f5c03b00c21fac2348d4e9ad7140404e8095007e00f401d80311b5e369c6d88d6b1b6a369428a82cd1b5601941d0842d0eae1acc0e98d85283f05c410d4de787f6129424f83fd0c1e3604050809d0076152c6f8851b09b613d26c0c0a1013e027401f803d007600c400c85491be2373c6d88d751bf20b442cb8de71b02018c0ec86ab0d661b3c39785f90ba613f4153816b02e20d8c6b1921b1b29379e01d803f014202742a48db11bf20b4401e8d750062005c0d184fd028a05ac0b881cd1ac636549d580d903a6379c032919506460e54864541d82d613f2a0dc3a108594cae0ec932a8ed712f4269876b0efa469c28481ad243608341b3c37906cd50663618132a82f1f0ca0ac70b0635504e12391b2a6e34dc43344d3f9a7e35040d88d789a7f06d40d68d3ea7d7027404a814504364faaa08c06f248f491c085540f8076018403287eb1a8e11a46e4540d8fda4662a05c2d10592374c3098db6a81300ec6e8540780763592a02c52b0aa91d8600980050ec1500e01d8d96a7d700f401d93ea824304940909184a803010401d90ad27ff0ff46fb53fd808200ec6f883fd214d4fee020803d07fa3c840a58faaa7f3475434882670ea54fde29584d2a7eb010401f803b1b523ff67e282891ff53f1e01f803b1b5a3f1c1448ffca7e70a0c1428dbea6d74dac18d47038e060bda860c09d008200f479690a3064e165c848919f21814fc605093ef813a152a9f6c03b1be14fae36293eb1ab600f401d81471ad94fae01e86c500763622362c6c50296053474146c59d220524771413584e21b1409a53e9802e04629f3c09d012a086a864c03d007635d41938dd6a06340c4856859721914f961418dc2a7c7065c0e353e18e160c729efc03d0296053474453dd8fea082444353db8296053474253d9857a0bfa9ebd3570e354f5601f803b1bde40ac1428feea7a7012c6c453d1807e00ec6d38ff905123f0a7e6c287050a3f329e7c03d00763c446e5814b1f354f36020803f279715ac2e153c9808200ec6e3828720654f1e00c8254a78b19643bd9162a7871a5c3a283fd07ce001c02753c18bc2178c2de438383aa0e0a9dfc2c90f7519ee33d826aa2bb45741cd53bd854e4eee1868372a77307b40ae813ca76f0884168826aa76b030402f53b3892a0fca9d8cf93050e3e2a9d7c0a50136056410d53ad8136026430653ab88d24ea61d48446a74f033c10c53a5859a02c48d253a3846609e29d0c50503154e7e0f182d307094e7601a81e1236d4e6e06181bf00f94e661db864682a7054c09e53978182016a9b1d3630bf14e561049393a55219a22efc4910bbe0edc2244903920601ac47453918f861e5c2c0538f8be211729c6c5ed0b014e2e2b08580a6b718a4315935aa71307a497f53878eba1e729c2c7b90eb6118a9c1c43708d94e061de8022a6ff17bc12182ef05754df6327870ca6f71cf49bcd14106354dde324852f0cc94dd698085548c7318e43b984d2a6e710ac8674e8b9d223a2c0d78e06a6e31f0c385871aa6df04540e5536da6820c729b5c79b0e1d4da618180ff06394d9e181831ca6cb11f435853638f0e46da9b0c2410e1b1c348d9535f8856141a9aec4bd09a9453632e914ca6b713549acc31d26af1c4c3ba5355898a147a9a9c025009916862d08646a6a31ee43cd8580a69f19bc3c953418e264d029a6c6630d1b1a343e6534b860a44529a4c025009e47243d94e2d836a06b47165347a5b2134a9a2c6490cc61f0c9a1c7970f2618b42c153418f9a198a720c1b11c814cfe16e933d845e09ea99dd18102594ce616b9330a66f193c385879305620c8299ac235046e191a999d0cf0a721dfc3c68554a663089c13d532f806e088433c5257874e495a996c47d0742165c1f6532b81c24662994c06508f61d4a993c2cf03c64692992c0b101763502991c0c5057e0202990c1ef06de068298fc0cf263b07a4054531b819e07ac054531985aa0af498bc229053d4c560648056a6270e6c39987350e161f1486b5311a1d2198a987c5610b054c36324930ba3764362937d26f07cd4c2606880c31c1d4c1e2dd8280a60b076407081868ecb1d942535303a39201b2980c7910fa94bfe16f80a8a5fb03640708dfca5f719f43495199806a466297cc58d04a94bde2ba92f58cbe191a979c1ed01de050a96fc48d25bd466e0e9919b02654bc61b7913ca5df14ac2a9878d25db1db426c52eba282) (ReplayFast.packedGroup 6 0xec01f8d570062184430f8d671ab24cb43a193a49d2701840328d3d08d23572416ce6d02ca0ffc01d83fd09ee027404a8551283e35521ffc1651cda13dc04e809500820ffc4168ebb0aa2507c7494e9b84d23a0e0a2832306b9356e1108268905b05948608e6c8fdb1a2c33443ff9cda0fec27b85370142025425b846509ea136c28c849b0ea20ffc46447518a72230a0b2c0411f2e059430d906a8b2b1c4c19041659f2e0fec3f6803b1cda1d446ad803b1ba23c8c0b286110c3e366c2ca8d888ea313dc23f8f9707f6006c3f683cd08d61194736803f007a00c4741875120e63c5c8078e6700ca078427480ad105a40ec75e814523c120b601f900f007a3c5c00d83cd08ca41cc0188619210e4fa4168932d028a20823a8cf9707f61fb4791861f1d7e209441686690a561d42741cf9707f6006c3f683cd08d6114427b803f007a00c47418e9f1c0e3adc0f08025015a3c8c74d828507be187c75347ed9f2e00ec73684f7008200fc01e84df1ab63abc7418e9f09d23adc8648e9127ce187c0a287ed1d4d432601e8e830076356c0fc814b02ea1fe27cbce6d008200ec7cb84df1ab63abc1fe8eb09f2f00ec73684f707f600fc01e80311f2e11fc8648eb11b963c4480481e109d241e479181651fb64f3c7cd8029050a02d402686910e7e1afc09987bd001200449fc83eca19313dc7cb803b1cda0ff46ad81650aa236227cbce6d09ee0104757906502ca15447cb4fe78caa198a75cc68b09a520a614288289cdb13dca008e6d274e507475c809d012a43249f74eb9a74e3f9c02090a31d7215447d54fe7807e00f41fe90271e5a413c7f387ec9cdb500427b94210c3639b23f6c47f0062078427487ed1d7b02dc14382c90ea646643488003009939b601f803d1cda415481794231e6939b61fd80a1012a12dc2288041007e00f401880171d7a4114790901b016e078414382c908ca11ac84d8e6d2652009434e869100de01340d58145022d508e27482871051508601d861b1be55076020941d1d7a0ff4763541d807635829d3c041274e419ca08c3fd20e9500602086210c3a42a49f2d3df27c94fbe01d8d930aa237aa9f2c03b1be54f7e1fe90bea7b70a1492c53d185561ecc8e4804ca78f0ba414393f4a77f0c8c1c953a7807637321efc2c904420aac342807107be1a84376826aa6cb0a0c9df5341832e4eea977c52526b94bb69a0871aa3c3137c9f450c189be430289bc4df02d60462860c16b27d1418e2a58df09d73027404a90c89d4318ac18e4db38f861c2c9b34d63808200fc80d4751a5da1f0a112c22504461a0227bc03b09ee1d449f88d6290431d143a1911d234a002409747518ea20d843a884f7007605ac9f88df08fcf15842f385828ea30fec01d84f71cde37322ccd3e51b65165601f803d0076369c6b68dd31b6e08840e984810b2e0a0c05d87e7277d04863a887ca81c70b2401886ab236e4efc33e917d0b32165407180e504d21a0409087c10cc61ff227bc8211d420feca0e84f69d433a8435d80191d7219a43e587cd0f221ce42ac85530a5e4be401f8ea90c36407282cc55f0b01407605a803f007a3cb48138fed0296074c0148221009a46b43489189203a0e64823c2cf23c5407601f9027007a3cb416487b704d60c8c8604fe7807a3cb404e8095028a052c10d8fb69d733a8435d803f00324be44168ea99d520a1414490270c3e3ffa754cfc91fda0a1c30f8fd49d43208427b8e9507f6507274ac0a127de4312410c82127e23b3a72fc03127be074c8c745c58e160c822e0c5c50c761702410c6bb1042010475d861f1d5200fc7508287105a0ffe33487c90e9e0ffa410c4f70d76186c72f88211d2a4f1c74e4e95807e3a8c01e8e85050a3a5475587e7105a19a430987cb1d961e4424082d10fb2156274acec7007e3a8c16480b704420a1401e8e85013a3f6474a93db03a61edc8ea91e306461a4475c9189233e09ac2cb8eca9fb3027404a941e904300fc75183cb0b1a3a74142882d104219a429691369cbf0fec30d803f1d463c8c74e82851cbd3d7e012918e89ef1aec27b8eb10c363ada27bc4f71ebe05960b293e69ebf1aec83f861b20e913de1fd803d1ebe051427b8f1302963e727afc6bb07f6028404a8041007e00f401d80311ebe05f43f190671e26402c83a8f9d03a612dc05a907f0c221194840906f05a2165c9b24f5f87f639ba791c01b23c13afe7e693d09cbf4bbc41246bb87f601043f586bb20ce397c7578e6f89be13d272fc6bb00821fac01d8dc720ce00f4786803f200a127c25084a507f6027407d8149004e036473786910d261a6435f869f0d6e1c1493390591d7e397c7918f5f02ea4e9c0d58f6f8216134427a4f5f8fd6010435d835520cd3c8e01e80411e1a036401d8dc7004e052407d803f200a0254018903327920b2417b82a9010201f423481ab20c6042c03284d10ea613fc0ec8175037e3d7a75fc03b0082371c013801900de1ecc0d882a925e23d7a737c03b0082371c01e8f0d029241ac01f900523aa3f643f9c58d278d1aee3f58041007a1aec9f88f228d771fac3f980a1013a010435d854b1d7d37e62c682c304a51fde030802500de1a8434e86950d861d4c026825f02591aee1fd84a509421fac6d287f71bf213d42688171028a027404a8041002e009c06c93f11f5a136c9fe8e6f0d76))) (q (q (ReplayFast.packedGroup 6 0x1d5434f867d085e08842e98d9b05420aa415e8071016236da6edc3550076038c01e8d6d03f60364050809d025e13a42a58dce9b6b00ac03080d903a620b405786a10d3a1b0c33f875304c604b26abc3fb0fc7028404a84b68d7b028404a91d286ab07ec1fd80a1012a0ff41aa80ad0d7a41e48e98e668d7b0d5405b81fb07fa187430d903487ff025400d83cf010237742be82a90d7a1ba4126435583f60ff401f835507fe402483c91d50fe63f6a1ffc0e3004e0d5402683ff0c3e1fcc75f43ff86aa038c01f900f2326188481d435583f60ff4071802707f6028404f809500321a44349873b0d3e0d5483c84b708a2119423590731cce11e41d0842f1aae01c21aac69306aa186c1ff80e303f60ff401e8f1101b20fec35b869f004e006c3f183cd1ac71344673cd6302151f8e22884691b6a39821ffc0e303f60ff401e8f1101b200fc80486930d6e1a4401383fb003641b403283a1265e3f6c791858d09a20f3c08581ab19ce11b21aac6910d7e1a4c071802703f603ec1fd803f007a00ec01881750fc6376c1aa8f9d1e26402c72c87c703a60364837847907420ffa6edc03b01c603ec01e81750fc61a4435f869303f60ff4013803f00623e6c78890090f8e074c06c812f07b20f741ffc3ff0cf90d5601d80e301f600f40ba83549b8f0784274812e87ff098c3a941fb808207ec1ff906a9b6b01bc6b1c1ab04390ffe1ff81fb0082038c01e8f0d0292186c83280b9007e40140188d6320d2078423a861d2066376c16491931b6a1a426b1c1fb0082186c83285370d7507ee0fd80411b8e377c8228ddf01c60ffc02080b71ca2052472f8d63050e0b243f98fe5245e49626eec095003601fc1e681ab1bb9397e02090a89cb3006c232854725aa0f32728c041007a3c8271dc2ab00d9386e0f0812c9bbf3f640fd4dc78c3a01047ec90a89abf077c82341fb808207ec6af8f8f0c3a3eba6afc0e3008200f40fd8ee701b200fc7c280fb07fe377c00b91930d221afc9338fa31abe06ac6e393211e85371e07183ff03f601046af81ab01f6377c01f8f8523261a6438282c9050e02dc04a91f500f9357e020803d1dce036407d8ddf007e3e148c986910d7e499c7d186930dce1adc34f80270216134401f80411f0a0a1c05b83fb012a006c00c8faf1e460f341e88f7908a215f4110806f049a38ec154807d25e2071a0fdcd5f03f6371c1ff80e3029a0fec020803f007a354c80c8f1f2086464c6ae90a29bbb13440854ddb808200fc9e490049b8f354c6af80410c3a42926c6c2bd04a1357606c814d004e1f6634986b71edd07ee6af83ff01c6053405a8095008200f40d581b5035a07ec78f8e6b1eda074c03e82bf002e00f40208f1f007e40648218ddb050e478c990908a83f7038c0da81ab07fe053405a8041012a00fc01e80311b1a1f6477c8e1b1e4a01fc03e84690552187478e8f011bb601942389193050e1a4434c87530e0a07ec17a47d9802e06ac04e80e307fe36340d081b50082025401f8dc71ca2407c03f861d08d23fec80b806508e2339c1b78d5d1f8a404c16587d89b8f074c07181ab002e0ffc6c681b5029a02d40208dc71ce2187472c8ddb050e478c9908e689b8f0ffc071809500fa0afc0e98017013a06840a680b50082376c7368ddd1cbe371c238909e9cdb0254234807e9cbf376c04e801703a606840a680b5008237746e3847708e2183c8504ddd80ca41041b7828723c642226edc041002e0b241679321207d371e0e9814d016a009c01887530d2201346738d5c9b1b06b40d5814d016a010404a803f007a00c47a18f551db63dc403f81d308d23dac30e806508e23d5c8c982c922e5357e1ff80e307f6028404a84b71abe359c22880410c3618840a680271ce241244168d81a392464a6b3c0a1012a0fec8e94d5f814202541fd84b707fe0104071803f1abe11ac7284d5f807a010401f8ef901b2028404a84b708a2053405a802727fa134427a901a9abb4f1c02093f51ab30a147e74d55813e025417f4d538aa21aea416c1b51059339e04a82c100f93396015882d815e01ba414c10b0d721b423a0c02b09ef02bc9fe43ff87fe186c01d80411bc10ffe01d80411bb6371c1ff8ddd02e236342a88d808243198c090840087ff00ec02083fb09fa37721efc3270f6d0996155807082cb1f2433440e39cda0fec050809500360ffc07183cd09be059413283fd096e3b22132c3fb00360f3426f940682cb39b41fd801b01c60f3426f83cf07fe059427b80a1012a00ec2c6826502e212dc1ef8d550aa2357a1efc03f007a0ff47428ea31d3a13a4414426586aa39b2071c1651cda005c89b882d07fe13dc01e80e309d23a1430d8e8881c720b427b83ff08fe0594736803f007a354c3a0861b1d0a3a8c6738ce503c20f7c70784691d860e8430e8eab00ca0b2414380b700623af48d28145008e1d0c07183ed001e09948d443df8c36114401280ad07be3aac01f8ea3013e025401882ff0c260aa476582d10d090f7e0568025007e3a8c0188019050e0b241ef86851d3a0aa42c682528e83354c228847f007e00f47648ea51d1211942358ec51c2a01941d08025015a1d049968ed10c323ab414382c91cbe3f6474c4741815a027c00c87410eaa1a7c21787b31aaf174c15482a09aa700ec23f803d1abe354c749846508d607846ae8d3d1aca) (ReplayFast.packedGroup 6 0x11943f143dd83a602ec8cc425f8d82097c35543db86460e52185c0d90ea61ad47b7425f87ba04ba12dc3fb04b61af412f825b01c6009c3ca835502e205141fd803f06163e2c71a87f30fc602b47b984510c3e3e0414493d08617096c310825f04b61e541aa817103f6038c18580ad016e38da185c3fb0fc611942288171028a0c2c01380d9006238dc7c983db0fe63dd2185c02701b2464c14382c90d221a6438282f70616390c71e87f300ca0e849978e3286170aa406c91930d221afc93386930d3e009c018801700320f6c03781ab03620c2c3f98f4b25e23e92185cf7726423cf212fc25b03f6038c0a2830b1ace0fec0508095096e1144018825f016a009c1ff86c1223a1a7c34b882d23aa188472e87f31c890ffe1fd80a1012a12dc228803104be036404e8dc70f7a0f641ee8db50a9639fc30f8e5a8617096c0fd80e3028a0fec0e980b5004e03640508095007e00c425b84510d7a11941ff861b1cae409441693fd08f20e84350869d0d461b0c33f86cd0e761d4c3718dc70f8e0c2c21685230ed50ffe03080651ca5096e0fd83fd01c6009c3ca835502e2051401f87f9016a096c1ff902b0fb2013430e87f31f8d1f661fe803f004e03641fd80a1013a1a4434986bf0e761adc6e387bd1bba40a41ec83dd08a211a42a290210a0210b21ffc0b507fa00c412f87d907fe1ff48ea88248ffb0ffc018825f07f60ff401380d90d221a4c35f86b70f7a37741ec84690c3a412c7e98065265d0ffe05a83fd004e03641fd803127aa3fbc02682210d221a4c1ff86bf08d21ef485983d900ca19f23ecc03104be0ff43f990510586355212fc1d3016a03648c9828705921a4434a86bf23121ef41f083dd2501096e1fe87d904b61fcc73c425b87fa00fc12d87f32055096e0da8061016a009c1fd803100321ff4026825b0d821a7c90e806c84b7074c05a802701b21f1c3de825f04b60f641ee91848fb302d41fe802701b200fc018888f0fb240ac1ed8fee911f02d41fe80a1013a00fc72a8e4b23aa1a4435f8dc70a9639da3ecc0b507f60ff401380d9036a223c44a87d90099225630e8fc6911f02d41fd83fd004e036401883db0ffa464c412c61d1fa51ff60da8d5c87b701841ed47f987f60ff401380d9007e00c47c38fb90ff238fc03080ad0fe63dec1edc22107b647541ec92fa8ff31fe43f98f7a8ff300fc7c3802700620a1411083ff08d218747d88f9100ca0e8497d919287b708841428061015a475434886bf23124cbc09783db011a09aa3fbc76d09a51fc626786468fd706d40d68e2e8f2b07ec3f8879509d223023cac1fb0fe21fac071814907fa036407d803f007a00ec3fe817703f215643ca87390fee4f9481388950c3a413c8c986910d7e499c1cd47f78c363a523f8c3fb0142025444784b708a207ec3f580e302920ff406c80fb007e00c433487cb0f221fc48178e590d7a42dc73e8479074202b46da85590ab6078429787f68fe307ec3f586690f961e441fd80a1012a223c25b845101c605241fe80fb013a00fc01886bd0fe24b542a287f907b213a41ee902d1cf636d42ac47f1807e00f401d8f231d5220943f8852b02ee07e42ad488f83f61fac1fe93e501c603ec1fd80a1013a1fe427484eb217a198c2a287cb0f9a4b543c887391e4600fc8138fed050a15642a9852f20391fe607187eb029207ec1fe802701b203ec01e803b0ff219a40bb87cb03f21e442ac855b1b8e14ac29792450d811fae07181fb01f600f401d87eb111e05dc67383dd0ff1339e3f5803b01c603ec4478d93007e36bc0fd83fb014202540188ce71cb21af46f28d4d074236d422884b699cf00ec6c98d531bd5223e0fd888f27ca358c07180d90fd600ec6f584730142027c04e8095006208640d58ce71aae37546a38da506460e2c1b18d6d0126466436984e927da4c1488581971afd35b601d888f1ada37aa6d2c1fb111e4f9401d8deb01c603643f584731a8e027404a821919ce358c01891951adb07846d24d63807e00ec6d782c905a236fc3098df49a8f00ec6a34d578076027404a821919ce00fc6d78031059e0c9c0ef91951a8f02fc30e8dbe99cf01840318d4d037e35fa447c03b013a02543f5821907f6028425b8d671a9a06ac228849b03f2418c071802b01b207ec2748dc7111e1b0434f86b700de042c058852b073a156c3c887368fd700ec07181470fd6364a1aac35501c603ec9f547eb828a4f9a1aac1fb01c600f401d801906aa35b406c8d571b9611cca0487eb03c213a472f8db719ce00ac0178d471bf2366a673cce71cc200ec1aa83fb01c600f46b680d91aae372c0fd84730fd607842748e510d821adc6ef9409007e369c0188d631e46366c110867d074237242348d470166502c8cc4d63807600f46b680d91ac5339e01d835507f6038c01e8d6d01b2394436086b71bbe502400d83cd079e13442c68d9b005e339a730ce510d821adc1aa803b01c600f46b680d907f60184000940f1a8e11446ee4e5f807600f46b6803f1b4e0b2405f940c8fd70d5401d81fb1aae1fac6e54e5186aa00ec0fd8d571b96038c01e8d6d01b2371c3f54ddf86aa00ec6ab8dcb1aa636226edc17509f9355e071803b007a0d546b680d903f60fec35e8d470056355c22884651b9211e41d08ddf0d82376c0f093f11b9d377e030803f0076369c04f80310032)) (q (ReplayFast.packedGroup 6 0x8626f5c64925411f7633787dc8ed702ec3b54de381724f0a6efc0612749377601b93269a8f078493c47db88ee1f6a341c0b90d05099632a8d46805b00b41324dd583ba4e826e4c5e727150b6616c931e9aaf00ac93a42f981760be23e8c0390fa11f3e01287ce846308c46ab47f983e21fe222fc0c508bd20b6015882c82a7079c0a94dbd81de4ee26ddc2e5260d36d60fb919e9b5b14ac9724da581821aba3e3c0350f8d1ece05687b28a2707c42894d9f85ba43b26becd7d010136661d484489b23112c2248021076a4af4152421582b208526c7c2a1014e11226c5c5970cf536060cb851c9aff018c94c4d7d8132026c1508021089135e624b82e1015135c66b88d9f050e3f426b8c283050a36ea6b6c4931ed135ae12582b89ad3065c4ae4d67844e09e240cc2471031358e12185ef25cd357616b827e9ab3007412a4d57865e09f26aac6430b85354e2b6858e9a9f02dc33d4d4d8c8a0d4a3b0d181009d19ee3b0867a9a97125c6a4c1f70a91351e25d84f09a8b435c4c447eb8fd639047a346c58d8a37326a1c6590caa332a6a0c65f0ad616f269fc2bd225d339e6f993df21512046012881099cb0af42c6896d8452094a4aec4c50a3525560f892e2918302cc23b8684915b191c8d8888f8aee008a412c22f22752046056930300991ff67fe82871ab11fe62478d748fe715e421d85e48fc71f8c3f9895d048e25b23f9c241048626023f1c94512aa092c4a34795819e086a373c1f307251af611382808d4b0b5c13d445f857e01f21aac6530abe4e44331425b8a5a117a0fdc55f0cc61f0c3cb86f10ce21602071c0a1012a00fc01e83fb01c607ec12d83550dce009c1fe8efd1e5a3cd435e861f1c3e3c1c0568287096e18442288f370b2e1fcc77982650d4a4eda373c03d007635ca1aac03d0076096c1aa81fb0dce1e547ec8d688f2b00f43ca8fd90c363bba3cac3fd007a3f6477446e7807a096c0fd80e301f600fc0fc8795004e0ff40a686e708a21f8c0e687f91df63cc470e861d105a360478247f9807a010401f861b0c2a388477f8f3b0b8206d42cb88108fc71b9c1fd86bd08a2053405a83fd007a028404e803f00623bec79884690c3a3c9c782806508f20e8416491930d221cec3a9842d03ae14042a48f2e8dcf0fec0a680b507fa009c01e80a1012a00fc00d84b71df63cc41e7857d0b1a18747788f05050a08848ea86930d3e1b9c3b5824d244238723cac25b007a00ec6a98d71007600f430d8d768ed706d471d46bb837e01fa34bc4b909a513de29284bd09a50ffe3e182638a4a12f43fb425f84424d9212dc35506c207ec07183550f2a096c1ff825f02e200fc01d82631aa63612185c6890cd1098e0fd80e306aa1e5412d83ff04be11cc0b8814501b200ec1318d8f2806019435d84a503c213a48cc82c90c3a361a131c0e303f60d543ca825b07fe354c12fc3fb02e2051401d801b04c60f3c228830b09ee1a5c6f18d9104be02ec3b5425f81b200ec3b581d3074211e403280a1013a00ec01882c907ba097c27487550ff237b234bc3fb028a05c4131801b061613dc1e7845101b2028404e803b00621af46a488251a8113de01f803b1b5a1af46a1430b87f6006c1e7845107a2134406c803f007600ac18584f71b090c2e03383fb00360f3c22880a1013a00ec01887fd1b22363c23c830b0d2e361c992888f03c2152c6ca46978076187c6cb430b85920b446c386191b31098e0b8814501b20fec01f803b0062006c34b806100561f8c6f18dad1b2211e41d081d3036a02bc3fe8451079a1344085830b0d6a1afc33c82630f8d1f8e1fd87e3079635aa44ad3010ab5223e01887fd0056019c03080d90076005c8ca825f064e1a7c6c5806f03564c8469f47fd8056018406c81d3015e1ff4416469782e2051406c83fb0142027401f803b00621a5c35e87e31a9235046a18451104b019423c83a103a618846a280bb05920f7412f84e90eaa353c3fcd09d08591a5e0b8803b1b221a5c3b5cdbd0c3a37ba34bc03b1bc611e4032803f1b5a051406c82c907ba13a49f88dec87ff096c3ca835502e2051407180d903f603ec1fd80a1012a00fc01d801b07fe1a5c1e6844709a220946d68d9103a61fe46de876b059202ec6a5807f038e14546f6847f09d250323fcc69707f6006c1e780a1089220942b683ff04b6027c01d87f91a9618748e0858e904b07ec25088ad09d21aea3fcc3fb00361a5c0508795079a134422383ff04b60d540b8814503f6038c01d87f90ed51f6630085c08ed700ac28080d91b22074c0da810b0d6a1afc3668dc7031237b428a8d7c8d2f0fec3ca83ff04b60d540b8814501c603640fd803f007600c422884690d2e1f643b587f91b5a36440e981b5015e33943fec6a10d3e1b0c12f812f01220f646da47f984b61e541aa81710c3a354ca01476b84b61e541aa817100761daa3ecc03b00c218746a8469788d20fec3ca83ff04b60d540b8803b0d2e01843b5cd4b1aa6350234bc46908a20fec3ca83ff04b60d540b881fb01c603ec04e803b002e1a5c6c88d871a8211cca0180bf0ed607840ec8d951af214540e681a28ed700ac01d803f1b0a0b24018868505561fcc6c1469788d211441fd83ff04b600ec34b8d531a951a5e0e9825b028a038c06c81fb007e00ec01881b5015e339434f8d5304be36b41648dbc87ff) (q (ReplayFast.packedGroup 6 0x22dc5b94fd19c6a2fda7e7c3771d45218621c842710c23f1a754c0e3115521861e288610afa038c75448a381c6229a443c0e3110d218643088a51c82038c45148a581c62292430c6490c9e21827e3c19f0526008a7e2c18325313e8e32a86649f23007400f82a7014e113a7c6c0a3014a3db27b8c2df1d7307bc1c849fb8efe4afa448c1812531203600f81188e4320344488efb0e42109c75c8b571ee227ea75cc80d0e42224477d8f8d1d723e8c7b884270c9a3f1c7c84fa39df63e8c7b8cf7100f6186c30e8e849f47109c7c6864d1f453ae67c68b7b16d612f432684271c823ae45b98f710b923e5e8b58b749f1b333465d84bd1f193e3e00e81a89cdb163416244b1896202a271bc1030639236600d8e6c9123203439088d9052638dc7c78f971f8a193c2138891084e3f1e25e864f1c823ae4331865519513f162138fa49f63179c9434fa58c9e3e8e7208cc69f2f0a4c71b864f084e3e467208cb49f1f203465d8c9d097a33347c6ceb90cd13e1e10780a89f0b084408c48d9852638dc46c4f7f8302072a71bc07b078238dc736c0a1089d38de1e0844f0046026c052819303960724087821a91b3109c7364721901a23643908e369ef719ac2b286531ef31bc49594f778cde394e327934a8e43193c2138e531eee390464b8e531eee109c3278e41196a27d4213864f1c821c845fb4f77993a32ec4fe842717fa1c860c192850e424a6277dc49105c23db271bc8d9101a38dc729cefb054e008411b844f0956394a7b8cf6f054e3bee0538efa9edf08dc114858e9c6f109c73b8e369edb0a9c010844e9ed707b407781a29eab198c3e1870b0eda38f27a5d0cf229236b27a1d4170cd13cf69448e5a9e772f8439e8633256d3cde1ba91569e5f19ac3278e410f262f844f987c30c4e198a77cc7c30cd13a863c9873d0f8645047508662965f2cbc4c282051df13c9e96c84d49e470e3c3be90cf19593c8681a8f8d0aa240e278fc26106593bf6083810311ed3ac62b28be091b3203446c8efc9cd317143e148d9892212ac052809b1cd2449c21382191d863ac446c83c700b6187478f84f519ce3ef410289be9e3f13d46738c0891b3193c46c4eb19d623272734c2931cd13c7665e8ccb18b632bc1f08539214d3b0e5988b6b13123b0c5b048d99c82325c65a8ca9097a2362758ccbb097a3ac277fc64f1dfd39a62348e851cd13c36975839c9dff39046184efd901a3bee1d4844e9df32d9c9998b5c9de30e748df86628f171df43c54eef9c822d8c5ad8ec3840a4cca736ce951cd92036761880c9d5f12ec7574ee78032027c1534ec3886a10e47738e9900f6072c0e4851b01da3b0a774c0a304353b0e75d8119041e3b0a773c439086a3a6476dc07b032a06447618eba9d9744d43344ec5a532453c8d94ec3803208a48f382c49d3301ec147819705261e8c0e4851b01da054c31e86451d320dcc9c481e9043600fc449c39302c60d4a406c80d0a3619044498ec3084e2d5c64e8ecb0c9e2242761c80d1126146c32084b91d863b14765864d084e390465488d9998e23644fa4ed18cc619545b04ec5884e3b14765c4651ca711a47294ec58c9a39aa761c80d0a3612e47588b789d7f1c7439991569d6327f40838eb09d770a9c04f802291b3041c75748938a36133446c88929d6332b46668eaf8caa4b1a46cc29311b13aae389831c91b310e446c80229b6736cc86c48d98c9e109c07188d91c823aa645583c7119d3a9e1028ea3a5524362449c51b0526133421c8e95084e008c44983c710993a768a0831c9d3302540114e958c9219345aa4e5183ca02a2722c03523352036234880c97c319ac96749fb8c9e3274448ce41192d2036232880c909b038c426480d8a2e10e4213880d112227ec72a81811ca237b417493190c3a22ec722864f1d2a39044ea8be1040a0c141ce868f06d53a564ec8c9314ae08141238f7e9123203428b8439112227ee4fd863b1ca7394c74293191d2718742c74e85858a397e2c686229ca7185c1709187058927ee99a82a7013e0b5401182c501ea48ea448ce531caa436c28b8181084e0f446f68e85112219344fd8e411cbd398610089269cbf27d40838e5f09b24f5c5e449fb93f62d4c73049fb8ca219341ad865f1d2626844fd89e513ee0c1425d81fb13e13a4e0838e5f09b24f5c5e54e85884e39de3268e6d96f239ae7208b7291234cd44484e61926a35667588e910aa23ad25a9c179083605d2448c2a705aa39a2429c1071cc1204e6ac82c4901b10e40cf8293101a214c5a9480d8526067c0c08439101a0f1c01180e3109a202472f8886901b1934149819f030210e421380231122224c72f880d1c82204a734c2550589398626c935706412d4e011889d81c6227245dcb4f16a622de3258e4090a7109c1e3802310a622ec45b864f1c81397e0838e5b2296136272dc205036d224e42d8e4110bd22464488e41112539163278c1b183e39145e248e78412239a72cc22f05ba0a9a72ac099012e0a9c00e81a09ca703a408d4e51a4b60b12725c0bf22e939162f38e3a9c6f2d3c5a98b1f0c9638da720c66b1c6f179c71b4e3f9d2e3b1c2a88ecc9c7b135431b831c9c7719bc94e4e378ac24b3a71ac305251538ce8dd86689c5f195c58b4b1f8cde19ac58f4e1da1b22c5a2ecc66b0bb137e63358b789bdf081444a4ded83ca) (ReplayFast.packedGroup 6 0x2a2a8f1c5e916914786327937aa3ab090452a51d3a6b213628dfc247142546ee29887b89d33026c24282ff0c4535161f086630f921e842cd4b1583f24a92542c3030cb61a024eac5e70bd62a123d4c65316290f4e1e98e9913aa1ea48c989dc8f53275474c84270f523512735d2bb0b1d363e29787928f53193c64e8ae5193e19ac2f5852f0f724ddc3d486270bb535165ab89d59d320f4c735919313aa19344b889ff13fa14ac33585eb0cee1cf46c787130f8a414411c8d44a327412c21a81970a3619141b982df08d20a840e48f3b00324e2289acb7b0a5644d24eace992326041c4ea85330c9a30d455f866b0bd61f543b991739b5a309a4ead1931d3245cc5828205020e3334299864d0cd617ac33b87d50dba1dcc0db89d509a9464e8b98b7aa26b37e43268a8b16f217ac3ea873d226a1dcc3e2830d22d62dd42b5865f0d2e191a8b9c53320c645cc5bc8e6b1d3217ac3268df90a661cf43e29135061a45ac5ba856b20a2197c89785170c8d45ce74c8a8aa29719349a34e6b9cd633347358427206a331a735ce6b07a610d474c914b2326412c8b989fca33f092c442c88521b1466e125830322cd464e8a58e6b07a63a6421a91930bce19ac29590a0a327412c4fa9173832e146c322837305be0a8400c8f3b2712071c07d914f8a563d528a5cb79084e452681a8b72a2773ec494990d8a26b193458b86570a56199281ac52b0ac2179c3268be0a0531ee43cd87e69f0b03143114f3b80ee07247c281ca9cd739ac79d8f2f19993cee74c8e6b0a6619342138f3b1c82041c33585330c9a2bec2f5873d0ede36b46534f3b9cd63cbe29990629cd739ac5bc4e7783f20e72735c5330c9a109c7354d9188c24e1c2c14d8f8c9a27e432986649afb092c65fc30306352dde12587e696e30ed49cc45958b2a19da5a0c5c920a217043118d4122dd2b4e11c905093ab12e40c0851a930b179c4c248bb8bd617a453e489380d611822ecc0d305fd0f4e74c84271b1e44d42ec88930a5e0f4c0a988bb13b1054e6c78d7d104a054a45dc96713aa092c7d887a70f321f9a449c52b0bb1054e6c881970392029c052843f2236146c0e59145046a18f408c81531125176674c8d8f226a176445d83d3193a109c45b866b0c9e35f44ea8985183636440cb81c90cee029c0fc873907360dd48a243d39d32363c89a897b1b2210fc1e948bb8bb23a646c7913511763274327842715a522ee2138e991b1e44d42ec88ba95a719ac45b8c6115c2261489d49f393e617bc2f68ad693e72be42f88c78930b17ac2f48ad28bb33a646c79135104a40cc2138b71130a19346668c7b1c822f842ec89f30aba15942f981971cee32fa4c2cb711d32363c89a8d7d104a109c4c28b77168240d44f84b77832e072c07d8f549683109c3268e411e5d26163269033084e37e45a08a89168a26142f8819703961f5428d80fb0ee612e426a4b418c9a2ddc8148e410be615744c08b41032e39de2e3863d0a352dc674c8e771b1e44d42138b71199a109c3268e411e75438e87182b89cef3a646c79135084e39da6c7c01d003e363a89dc06b226f1f543ae8460a26b0ea4224911b046e08a48784e77a0c639da878c58f0b9e0f32831c1071ea9407629591349d33407421a843920c63a6487891358a5e2772878c52b20c5407680e9063138314ac297852d138143b610291caa19308141ce50c18bd2273a63dc5e90bce31ea850c64d0faa19943b9862909a5422e2f485e7138d422627a900aa02f041c9ad9016a0c71c84149904b20330ea480c50518ad617242c7504b899a067c28d50438e221c4c3b986770c5e13525b7c5ed06a92d065a08b6f207e2db2820c64f0cc940fe2f48eb09e7719ac327810718fa17a479d5035916e27f40838ccd1eab4d6c7aa47f789761fda797c9c70bd23cba5bbcb770bb140ce1d7848d089140a65bb8be0a04319141b94b778bd222dc5a04b7196e222dc5bb501d832e146c26683b50526406688d84489f23179c3c94f8d860612fc8784f6d976a436465e4ec3884e3b0a77dd15713b93aee1ad8174970319ac2b085e723ed22161819416902735fc44246af90c2204c7c68b81043211943574e558f861dfc8674b818132026c7b646af9026109c72a86ae965f1c6c18e830316fd1abe80c84db084e204c4308b2f078a406427e8f911f1a3bec72c9127203a17041d4844f1d76026c11b86af0b8e197c0a1835b199a2e040ba501d9df6109c80e93350ca2333433187c30efe32b48678cbaa03b0a9c16a85d10c452e0607d86690f861c2c38d831d06062e0280cc81310c23e448938427078a11941d48469089e3aec04d8229058a187402d8ce718b222dc62a48619026218446c829300f63ff67fe9012a02f39a43315013898e13841d4811300453ff61d484df0046064c0e54fef8cae2eba7ecc11124093f4e1d480229cc339844d64fd1814a0e4a77fc20511e53bbe2aa91350cc53b6e27083a92419218640983cb10c2109c72ac8b71caa27d477f820519524ccc65a4e559c6a2cc4777898090c3109c61a89fd040a32ec9998cac9027131421c84350a36218476d88129c6b19243258b709027131428d8861086a39547738e35033647ac1e58469102538d6262851b10c2060421c84271d764cd41e586511fa638d43278e411fa23e9271acccd1c6a2ff27e9c42716f2))))) (q (q (q (ReplayFast.packedGroup 6 0x272a750c539195913b627687790f013a7632b8bbc9cd319548204e5b9d421894318936c914b43ac3e1863528291abe315936a87b30f643578fa490c339a433446af8d5e2de41e983d9114a1abc65d852310c1229680c86af07b2193c2138cbb087e19b42918f22887f2c0c2f78cc487b31abc5bc86af07a635a41ec84c50a36060482588a5199a131428d8d6913fa30d40c08e5b01f603fc96a8d99087e250427983ce9cb714bc46b8f3d1d3a1b62653c64f0db21b748a086770c620c72452c3a9079222940118293079222941d480230ae2131418986470ca2333461a89fd0cc61f0c36b852f190648bc5814c758c3a0b1246bc52f1cb50f6635783d31ad20f14452843920960f2c0118b79043e131428d8181084e0f622b1c5ef06a90f6661a8ccd198a27f446d88d718b2081429786690f861f243e587cd0dae1e4439c8e5b251e15542ad9157073a03f408280b303c611d416586ab0cfa32b42b184c107b20e92139c273070e0d324f6c4bf0a0d22de296852318dd1abe35788b71f492366291852d18e922de45b8b7b13da329c03d83d30d5e23641498ffc994f0f4c45b86af0c9e19ac1e58cc70bce1584653873d160a092c8604ca78a4632f2508c65f0aee191a4f6c3d3116e1abc4f68ca710c22842975d0cf195d28464f6864f0bce19ac39e87990fce092c1238a109967031403e4ca78d5e22dc4f683d310c2329a4f6c5230a5e27b2653c3d30c9e22dc357866b084e0f2c6598afb0a4617ac1c7877d219e329a971c04b02a14a86320863d25414b669858b16a59f148c5b5512da25a0dca7e8c0a71fa125fe291852f12fd3a863248ea09763148c5d848b78d5e22dc7d252c78a5a2e7295fc5230a5a31da95bc4a10aa522de95b86af116e148c93a865519454ade35792b707a6218435792b707a619243358427079632d457e85eb071e1df48678ca8a577194c32a8caaa56f0f4c29183cb19694a962bb865f254309d42e352898c921992906c2051de143063cc85829d0b0ea41e7480981f64d9a357c3d3098a146c0c0904b1ad21abc74290c1253a2dec94489ff0c9e30dc33588090dba483433b52898c9e19ac64285e90faa1b6c5828c3713fe48be035928ea1830f4c1e586aea06717ac5824e858d5e0f4c74283cb07a635a493c501987960f4a74ec62b1d393a1635783d307961abc74283d31ad24304819866b20320ea4224848509222d04820865313f140661e98d6913113a16357866b1d0a3f1e3248e329e971f143344e858bd2305c2f585e915b617a41e9904b1d0a3ac4262851b03024a244044eb18ca631fa742d051049e4062404d28f00ce36641d484850922446c7428571049e3a4a357c3d30d5e20246b489fe901314bc4044b6da2261702404c809116f109c45b4809998e1abe357867507a620245b68ef90f2e4e2a74cc5651a892db66b489f4901314bc357c6af16da202255dc5e715752db62138b6d0cd619249174b6d8bce233e2f58afc90b7029c74c48098d5e27541e986490cd61cf43cc87c5098a412c86c938b10b62c4c8b5830d115a2db2357c8cf07a6131428d8d690d5e10e42978fc701c60f1440446af919e0f4c6b486ae919f0f4c262851b030235a475888cf253a3d2c61b529d8a5e14b44e64f4b898a27fc63d866b0c9e1f5436d8e5b01f603fc2708def190a250c25084f318b5233e75883d3119e3d2a949c4f309c13d2e1e98d6924f23d2a945c4910c45271e296852f138d3d2e327866b084e3d2c39e87c5116e4a1e86c8bb8a50314b429789a6919f13148258d69119e49e6296852f139d40fe2968c7c919f109c45b864f061a109c467903f115b197c4564eb187a635a475852678a5a14bc4bc4eb1884e2d244c48b730a6a22da1e9ceb107a632728a4cc910a4e3192893c5e90bce318256fc52315bd2b7625f8adc9f1b148c29789d28e43148c7c646898d12198a1e9c3d30a8e0f4c758914924ce3e9464f864f0cd63ac41e991271922148c39083a915ca113c2f584910f262d043e1916b1935499e758914907a6499c64884270a46179c335864f0f071f543c190cf191949d62f393112715499e7588c969cef0ba473b51499d622d5a88bc5ef0f253d5612582471409395672a86629d87445c9c54eb19d623b0c1e99149224e499c1d4844d089e12ac2488b41014e14ac2138cbb16f233344fe8cc9186a194c7aa866301f61f0c3e6877f0e724a140c081c7162a4512933ccc5206b14ac3268cbb16f22c0c666866d0bde40d289ac7990e693d2e2f485e718f93ac676183d31e9645241d4844f224e124422684ab1682029c32684270a5644d49338b05199617ac75852678a56109c92c92670cd619349175267897a19ac32684270bd62bfc55f89710aca194c7aa866301f61f0c3bf86f1250a0c640c09145038e0dd40fc9312a4b319ac57b8cb70bd649163299040a47712f48a551498a561c841e98fa5875211327bcc3031ef13d2e7a58427229214ac7d2852b116e19ac3268afd0bd648be820862717c140d612586869e970f4c7a5852b0e413d2e21390351e9548760818f549e97193465a8c7d097a43dc29c8ca89d87487476183d3084e3d2a5c0c24b17013d2e0838cbd1e9632ba910c0c300f948767978ec2957717ac55d503f916e31f481f8cc0a41b17a464251f58202244a761c3d30a6606ac76151eb8bd6) (ReplayFast.packedGroup 6 0x5540ab81c6896312445b8844e895312a4258530384964dea97ad30325e94d560cb935493e7148c91d4985930a27ca9d3c3b107f140a6335864d20514a3632a928ca70f029425b444b891e112a983c20926e9456e250915b09ed4c0e3c0876f09ed4a8e25f8539227d43868e38c6d21c2323292cc719079940ce26a930726e93e8e9ea851e9d634b841b9484f82e24a8a178c2f105d6024a332c52d0a562cea0dfc09b0a95054e0df884f02a619923c1c66b1999054e0cb878302a64964322851f07522da624784488feb195495c91328f07173c3fa83bd0c8a0c4c18a911b0892147a0a9c19702a61472332c1bf109e45243328e9511761e0c5b48b671f462d62544c18126051e0e42781bf0cca2d5c8a48a888ccb06fc332878319792b6618191148f07213c8a4864f270e2b647584665837e1e0c9d3884f229240cc3279145276a18a433253b5a06645148a5535b84524d6a9d3c84f19211e0e0df8783109e452486b923a8f074e9c4278acd0cda193c8a48c9d08561e0a9d3c84f18c94e66104839ca29314ac8a4534b897a10ac3b8c4a109a611743ad8770a623195c95c84f6959b2b342f885e915c52b3663185eb15992a2691d88bb91764f0c54452f5897a1ec292cd1632259464e0e381cb01860202870c4bd21c1458e01083cca2c3098c81947f58fea44bc2c751558ad64bd28a2c66b262143ce94f8713063618c43158664a0674d2c2f485eb15a13e5e336866b191d2e8e32b865317453b46181865706511fd6321857122591dd656f82410a46294a26bc2ef073106fe0df884f0fea065c98f854b086a147c31e8493092e190441285c7078e12e4053914506ea14dc26b8b7b1da21f045ba8b3916c21ddc8b144d789ae327c29584d30eea1dbc3c787130aaa07e40e380fb063a18c48a590331999135e33487c30f821f34385876d0eee1ce4750839b03f2071c07d831d09ae18ac6248c8d22c2326a750cc271812458c6194a17828a1b123fad1931b011b167ee9075210240dc6e6900b01720b349ed4273893202a20dfc1bf078209ca0dfc84f078e13d41e0858d037e150c1e985c90c3618741fa846d272e4f448298df1214e42f47f883fd0512285a139cf6f04e5162685f8fbd0aa2431214cc019053202a2139d3cf274d06fe42783c709ea06fc139835d0b12005c01d803d012a0274071811904361b143fa4589909e0f049d3801d099e16247b74b5da2421702139c1bf109e0f1c27a8ea9078e0f04139910d0b123dbc9d34589878217243309259274d09ce9d093a7003a15c426786470cc2414489792f306b63e5a0dfc543109e0f1c27a8589037e005c04a809d0232086c0e6846b1c7e227407181030fe906fe2c48543109e0f4c1e093a7003a04641b083c7061a4f240c781bf039a4ed400e813d0782133c45683f50a8609cc5ae8ea0837f06fc10d84b308d93a8627a81cd08d6339c362892e96bb186c307849908da01dc05445898a86213c1e983c709ea3aa41e08ea1274e443492c8589066e4edc0e08f6f0c3611b22c4c3c1274e3dbc18683c70782186c2c4846d0c8e4e5c0e181c116ba05f2750c30d078e0f049d3801d0ae2133c456864707ea3a8419b833d276e4e640c782991ede02a430d860f09313a867508f6e9f2f05ec9cc805a9d43186c236939702fe05ec0df8b5d86924eda5a2cf132016373481b8f9d07be416a4fdc6570ca62eea42fc13d0699213e42784c51ad2065c28f8857891e4baa427c3c30796113475083c90a862d149e889fb03022d7427e93a1216a215c42f842b109d2d7608a91550102072a5a2cea107920f2c4fd8181225e41447cb8b7a93f74f449dc8df9168a2ce425089fb16b22d7421593de93f7154c4fd878d15062da42f88b478c921e4a5a2cb3f167a12fc9dc8b45168e4f1c45d864921e527ee8e3853913f52d9e336866b16cd4f7e29185530f16142a9eac48f0a954f465b5853916c13e5e32493b91bf23e5c3e190d70f254f3e04f82a0a78f2d149e38b3ea7934e2c1b981e9038d4f1e8e390e116794f0e2f88b44a77314b42918b3ea76f4e841b953a7a742008c9d2c19322594e86189831500454e6610881cd018205da7becf7d072e3f529c7c6631717195c32a8b8aa22b193c88a538b838e072c061821aa70f19b43358cb8a53f1f3494f53658a5a148c5cb535b85aa0a82750cea126b313146b48197265b147c247931f0a954bae1e58d98a4b30c4c2b886469d433a841e590d7a1ae17a42f58adaa1af2c0c2f88c829d433a841e592bf197a193c33683c907961ee43ad8ccd190a2c1462d842b09424e3a758cc85199a0e3c215877d25d53a8675083cb07860f2495f864f0cd61cf43e293591d62435c4659259265a3db286bc66b0c9e0e3c3be87b90eb610ac23080670396060482086290a193ac6327873d0f8a19dc3898eb115a6435a9acc0fb1cb53ac675890409d43193c9888cbb0a461f543c883cb0792320c62c84a10a463a842a951a1806a468256cd3590bd217ac56c5359960217c4640534b95e617c4639534784820c6a996c30d0b9215ac32f8647098e09d4993c5c30b7e4c9624a9120a63f028c0fb9144a62703ec9b64a0f848e283a988c66d19754c1e07d930383f2071a980c241197d4bee32b9040a47719b491d50198f263ff6399839c82a7464c0a94f3d85560c82791c52f0a5a)) (q (ReplayFast.packedGroup 6 0xb0481447518ea2232a333ca7514b629bc5328a1d11fe040c3298666a053425c814541d9ba240eca06c287201d40d60c6810f041e0712814c5cf035640d48148361007601540b3816d270202a40c681c4a12f0ef41fc502987f606ac81a8361028a425c0b89028a06b41fc2099034a12f0fec0d581452052104c81a816b0399415e82b9097072e3efa85fc6030c02178414a8291052e15b4154940d0c1e185c30a858f07860b049d990bea81f3aa4a0b50bf84f606ac2e9940f217d505e26380230226138285fd0a9216e0e8485f540f8356174c26f81cd039607940d48017015208441b09034a61f4c3c51e540d8c0618042f0829505220a5c2b685d30552183c2c782c104f613d41e683a7073e4c640d590be80e7398c81b906f20ea02c422a847100e542fe8178e7d20aa42a485b803705920184058847900e6115485f90fd096e37cc04b80d1050e4ad47de917503aa4252a05c36106b604e40bb540396922f7c7fa8c84a7bf2f948d98b56a2b74f7c3348c5b197a327c8ad8c84a7bf1f0c3e5876d0f224f7c27b8c49256e31929efcc7727be154a9e1c07b08d94e966e688111cc54dbe3278e3aa6d71c743b6935909ee2e9c8698be4a6b32ed48698bf087ff30dc6198c2118560ffc8b5532da0b640dc1cb8f9c9b6f3fe47e68db6a61f289c8698a34a61719a43e1870b0eda4b6426c871b16ad4c0e0c8851ea5b32fb48998be4a53f03ac0768646a33f026c052821aa33713840b881cca06b41cc81a83a120d544fe02d821100b93e1e1088f86a27707ac0e34cb999722daa81ad07320d640ec733907908f202c422a8073885e500c039503389ea339c814cdf30f9e39f27fac3051e853fae01e905f201e3c5c19388769e9f19843234ef38a96146a74ec3e120d132e68a48b3916922d5c9e8915a976700f404e839106992e0632a8c6c96ef133428d485f86c2217a5b3d2bb0cc52c065b093b9097e143257acc212386296a579c1970a3d2b767e48ff51fd63fb47a78ef31b423f547f282c90b2e0764341467b87fa19ea54ec099012e0e4a480c9fb0cc5233e0948f12911f197c2df47218cd6327221fc38901510a6625e8adc82a7054c14c8cc50532054c21f85230e424d6465a47218a560a640a98c96887f10fc335829902a6233c53b8ca88cbb14ac64b443fa8160a6632e8299061a1c84480888f087e148c5d9919f15e510fe14c865d0e422404447830d0602054c21f864b253e1c4c18d824b27864daa447c30d060219140cb92bd0a3e123c44780fb1d3a4db2480c7210cba501c5808783227e32e429190328e432de432ec65d05320c3489f87211202148c5bb919b15ed240654e8721a27e4b3c14c830d0cba44fc3908af512022a0a57ad13f0cba0a64186903516cd1c8689f93ef0e422a7689f865d0bce0a64186830122764b642f3866b1193192c9814721a27e19743358299061a2d345c0465d96f615842f3866b05320c3432588c9153a2bac32e932d0e422bd2464cb7b205215842f3866b05320c54189864b0496430439e8523227e232446c83bf004544fe9968298911f072c2348d988d5f1abc2c145758aea223a37fc19706e50a66987913f05324c2c37f536ba5f62a6a98fc5ef20654c2e2918b030c9617bc985530fa27e0a6437f85e70a4619b498f8e6915d94b663368e6925f62a528a9c64b261544fe5bc82990dfe179c291866d16c229de32a92889203148c5408a770a7212fc86c928d0f821f2c0c087770f2244fc2aa9153120140d62f385230cda192c96c4ae782ca160a529c52b14a50a6681a86ff02a60a649ac843f261e2bcc57385610caa482c505530f82a60a649ac843f206a1bfc1258cbb1946158432a90eaa33717bc125930f233548ee9b587e6a3372ddc8cd8bb2a2772ddc5b393c3208140d614c935916d540ce325824b1e771cf4720c7992282387618d86350b051bfe70e8b7b0a4619b481494070dfe0604291866d280e192c1c7877d238e32ba37fc64b06e630dc58283750cee1ce437f915f1ad6250c033936e9c3b40a49ac8cbc9753179c9874b778caa195c5d4476f8b9a13f221fc5e7087d0a668148649053245149f7876f206a179c3dc879b24762bdc5bb8b6a970319242f387b90f361e4c3e18e1d25f62ddc54f476fa7de19245728c9d17022d5a14cd0290c92054c14c852b0ede2c0c21f930b16f11dbe81482990a56065c324866b0bce1cf4720876f084e147c6c084b90a6e40ca14cc197225a08dc00c882506e64e945728c9d27fa44ec5d3838916ae4c7c2968c651e760a6421a851f1b0218f4249910f0b8e0d5464d531f8c922e0289dcc9d032e0c8c758931f0a3a109c89d5029a052502e0a98cc6a0532c148148ccca65b19149965029a80e327c2958b7b049640a2a04c6f90e65501e2f785e716012d9e2f7864b16ce4c2e12590f296cf2d9c9858b10a8071cec34e41658f360592a00c0bf059a45d27bcc6571ef14bd629c92f4a7fb17bc2f38ae2a61f198c874930ea7eb4d5c26a53a5803a4e9271bc3031c6d46fe12591bea7df14ac2918c90a7d306040e353e7862a44b28dfd1bf1515439e12082ef21cd4f9612582ef05694f7e2508c5095bf14ac56f532d832e4cb495e4ec38cd63b0a9e7c6ff0f3d4f1e295852318852d36295852316994f0e336866b15e54ed6336866b19614dee130859c82ab) (q (ReplayFast.packedGroup 6 0x554154901322f118e652d84f714c9177e04c80970721096e0aa84f504b60f042c69013055247647738f190bbe327c2958783195e333425d85eb2295177e15482a301460a9400e82e106464e5c33487c30f9a1c743b687390bbe1b140a2885e8bbf4e5c15482a30146029c1b0854b07e60a9400e85df0c7a133c1ab851d02ae06043ba92990c723f8c7be8bcc8eeb2d5c5b0867b8a5644ca31cc241253228d22efc2a905460b1c17080a3014e152c33d8361054a007499a85190ca20cf40d483ff15ba177c0fc817701f63c74967852b0ee9177e8e1839d15ea299415689f284b705541548081079a008404c829e82ab05548ec825b018a020417f83cb0782029c2ef86388e9b42b49ff90c28c730fcc9cb86388bbf187412dc15523b21d34311825b25ba11a424885df2756163c262823904a208b43288b050cc61f243a787c30e162a9c8d98a8aa05b181414f425b82aa1d348ec86231a864eb404083cb04b535de1ad8d769a8715b4561d1cf0b1d096e8ec939704b6163c1288021276618e627a8ce71595096e8ec93970c8215742b7856d2766096c28c84f5228a339c5628a7b15862b1c9e38aa11a8612fc32783050c711d360aa902d25ba11a4040809b2756020404b809b098a152c28d818115622a2c3a6871f25312a9e5508aad154e41868668aa29e330c3c78c5053807e027c5d9502395ca408c25d8aeca07b0cf41988646a07304dc0bb502da0260554151809901020f2c15180a724ae16341518099010211ac17082c7014e028c41293970a9613d433d8f6d0a3212e4811cab1160a2c0c5458aff060a3dee3248f7aa027183c9624f6d95ee14e45764db7a6b236da0aac2c102a93d8e2a184c505193c6618880229d7b122425b4e938c1a188a6bbcdd120d640ec83c900f07fa0a1c5214cb99aee13a46f04be185ca09ea146c5430a3e06442a584970912188a12dc4970a96028c30641c1806e3af20aac07b00ce3c640aa842725ba0ea4975844d0142123c262851b0302065401193350ca2070433187c30e3a1d6465c852d1eda096a0e0cccd190a332c5bd85650bd214b43278be082ab0a34310828d05f63d8c1e18155212e4e5c1fa84fd1d2607041b0861d0b1e15c4a0b827b013a0e443414e9389c219047494ff18412374e2968ff0851b3c6403d909700ea0a347b78dd30c450a3678c8ee71ec60f0c0aa909720260a3427e9416a027186c8094dcfa01a373c81c8f150f6e3e7a809cee7267e01d41fa84fd2046070426e851f2025408e27e8ee725aa404e1b0825f8a86126405481cf206e41d4837900b1fba419c840907d08ea02fc032825e9fe312842ad4f6382aa3c6403d83cd0ade163c30e807b079a008499f82a701460b7c03a821b09fe01ec8989397027a0d845a24f1d9e3a198c3e1876d09b2324429c8c8c9dc30d84333900b1fba0a146e64683a0ea41bc805905b20ce37348408f6305a2165c0ed86829ba749441534781804606343c08498831b008c054820f031a071a3c0c5430bab065428f442b879a15bc74941559e3201ec84b8155014e0a9c0108f6f079a186c1fa84990a6e150c262851f03021d3438f878f197214b42a984a118b2316c62b85650bd219246b88be082ab055408a939700ea3c6477383c30f024cfc15f807b212e374c28c842b0baa379661385391855175699f85d49ba7150c85f854a8f03045426384db051a02a4107940b02fd175695f9145022a138477381451bca06040ee81c7109e07e40ac93891ba60d343c0850519762dac65e8bb50baa4bea6f2d2bf228a4f443a6864f0e3e1cf465c9299160317a45fe442b822a138425b83f316020a9c05182c705be152c28c842b038e213c0ac9085201a41c483490771b9e3b842cb868296033b9c14680a9041e42fc0e3842b83022c046b88ccd197a10ac64241559e3201ec84b83cd226200841d383ab054e028c16381548cf7431c7f89053216a429c8168df1217a11f42cb82830cf5055603a807b096e4cfc15f939700ce055428f8519030214dc6f24fe189424e126f2cde51c7714ac2968c649bcb37947f08669199a327c5ff8c8516f617a43268e3a9fc31f0c3e5871d0eb21e4465c85531edb118425085e918b137966b88ccd193e2ffc6428b7b0bd219342958e3a9ae3192433487c30f961c743c88cb90a5a154c22984a117a638ec59c4cb996924a645ef4155828a45140d4854922920ffc7b6832309ea1b1465c915b02aa3f8485c9241204641346f2909b215e165c6b8867b816e19ea7f0c64f0e9a3c7438f878f0e7a19a498587c301f61db40bb92d903f24a642ad850508a631da7b6d14926d61f0c4808f6d199a316c64f8c850bd24d2a78cc07b212e4b14148842725ba0ea499f82952276028405284432236404c95a93329ba740447f08dd31e3240f48308283016e411a12fc59704bd4cce089933309f94d6614482831b4d4cce95f8b010302071c42781f9275e0d343c08c2b2666309a3c0d2bf0e9a1c7c3c0878f26b2433c2ad8c4d094231b2580c74d0e3e1e04580929917fe2fc49468bec96032c045b5474d8f8a1d34a0fc66918b632bc64290cd199544ee96e807527563aa426280a92026064426f913b0a3542fe0c8820f038d425e84b82e1054e183c7b750978ada183c2c750298c0618042f0829505220a5c2b685d3055242fc2e7858f2632) (ReplayFast.packedGroup 6 0x3c4e26292ad0a3e07c47b182ff0a95285e2f885eb17b9216e975849110b5213e17f86228ee317c42f58c1284e70f0c1398549853a4e842639417109e3f4a26ad0510b9218047508d9f16d908ae1158e9509aa054c3c18ccd16f62c1464f8a7517fe17ac295936089ab350c1158019186e2dec5828c9f14ea090429582ef0ee2152450b8bff084e10f48d98cbd0e121c4438584bd0efa1dcc399928509aa0e740c080fb21e11dc662d8c9f160a3a5464285f10ee2109c8094771894214ac3b8845d0c5e45ea561cf8f053d15262e488a30032186c30e860f270611b43f992570b1a10f49d0933f053a15240118193039607240739105239a0164789862920ce41f42748a5e8eeb4eb431145498a921fe415bc1f706e508ae3ba82b720a242bc128822704563a1c1e0856b1d5244ea15bc775056e054c561801920ee408a89dc257227541de27a90551cfa0aac83b8ff29d27028c05290ad1d2544fe255928a8eeb0adc2e486690f861c2c3b6902302a61dd489f91b30482296c33d8a60a27f2f9429592d8a047054c81150f183f20712770c1c9239a072a15bcd43003243c415b8a17a58a184423643ff8a56156a15bc5c921e210f421d86690f9a1ce43e1876d15860064307861b267e473c8a583ff056e456c9b5832322f207240e5913f220a473450b8ee0a2f34fbc3b6871d03024a6496c515b853a008c0c981c9162a4eda8a5c89d01c613dc45050f1a1e20ea413950f1a39e15b487850c39cd606540e44ac39586054c861513b915a446e1ad90e789ea41fa863c62108d92dde0ca8b76a1870b5415142ff814e0bfa561c56d0c3a2b0a85fd31920a142e616a829ea15f496482850ad812e4e1a84bcfdd1cc60aac81b508583da04f2377c0a30ddd42062f88c7685ff026c17f507784520a92115c22b04a1199e6e6900b206e0a1c333507183da41be077813a9dd707bc0d44e87803a09426b9c02121e135866b98e971ac2052c743472d8bf61cbc3964d9381b204ba6b9cd931ae605347754d93828e05246c945b388f616ca834c2df054d3f8e6e69037050e402a74ac64f1d293f861a7815f06ad3f36171827a9f0b0b9c3064f5d9eba0e5c7a34f7d9f7a37cc82a8f350f6e40ba78ec4e926553bce5ff8377177d3a869628229205936de88d8023096e027c7494b45899a0654161881f96d2147a161c5190a3611240ca911a831b0d6c5a24019803206341e5881f0b920b0c0a991d9010218047c248578c7e4f349d0481f831a0f0c1e58019103e054c04080970136215c223827290af065c2628ef2903f063400c8297103e215c1ec481f8582207c00c829700ea06341e183cb0b1e190432185711aee12dc15f828f1d2535de050911b14db505c427c1131aed207e00c8075031a0f0c9cb858d0c1e186c30e933f05260a3c4278a6d103e505a536ca6d272e137c26d8d77103e008a6bbc19301f2071c0ac93c8909f0d841fa940f022a213c26d8181032e1e04453c0e3114e227c94688a094db4e5c18693a106b6207e0718629103d063600c92dd031a414416081530d07180496245b78be22942231c4a108c5063600c818d02a64b74139d2c50c1e350a0c6c07b079a06342b782c10b1d063600c82970b1a186c0c6425f8b2e29b20c6c60f0c3a01ec1e683ab074e006c010807525ba4e5c147933f15e606348d884f504be0d6c19b93bd0a86063c139418da67e0c341b8836d06b613d43414155948212845274077a28a0aa486b92bf0f2500660aa9051031a36dc00c83cb0786020404a8229282d00666db91d902aa15ac2e4905104a200841e680770b6e0bfc00c45b78042029c3049121168100661288021044e006412bc63d264d00668ec862304a2089c115801d00324e5c12b8a110b6e35da6dbc15505870b04828418d82aa172482884f50796137c0c691d90102025c04d80c50c461804975919304a200740d48f632559063627a84df07860f2c0aa905100ea093c161818d15b9366e32f8c579e32191a56ec5c90c4612dc05384870b82350413c418da0a201d43038609049e13f4754818c84b731942f48c9c82ab096c0aa82a923b22b741e58081018a188c6a193ac95bb096c0aa82a91a86315c062808105fe0f0405384f5055247641f9939715b9315e12d81550552476431182a91a864eb404083c1276647649cb84f515bb339c6248c5918ae2ce4295866b0bd6491462d425b8c3a096a15bcb5709ee2daa12dc1550552096c96e84690102026c9d584c50552020404d809700ce152c28d8181056d1d2e2f8871f8a5a118215bcadd056e1d2c3e1941e856f1be438e82b716624a645e6425b8b1a0554154939700ce096c1ad871f0796020404c827f0c522b7650e8a43146a2944327866f0be22b7238fc25b06b616349cb84f5206e3f746e68289261e29d438f87c5120118a66db8d9b1f9a3f0a12dc25b02aa0aa41e58081012e026c2a592ad0c522bd66428c3716f629d465e864f21cd18a612d815505520f2c04080970136152c3144add8a5a3f82314cb670f821ddc3e4874f0f861be41e58add15ea12e431786290a324afc94485f116923796120940295eb019c6f284c515e9379628c8af5856e379475042b785de2a9c15b85f116912b765308a51148643345374aa784820bbc159425b82aa0aa46cf825a93e709048d946c586a603cc323425b84b6)))) (q (q (ReplayFast.packedGroup 6 0xb26abc0af1aad36ae3278e349aef00dc9fc47df85a61f7a0fdc64b03f5315e01b8daa96bb00d48ca4af583aa49c2410c03510412b360e98d928f7b052c6f183fd223a1ef4008800324dd0abe1578acc95bb3c3438d42af8ce20abc99b8ffc959b1e4c39e873322823cf41ce4a6d8c96445a456c64b2685229e293873c9147041c38d48a18a6244ca44ec6cf2609226e8a1871a90db4aa4331485781fe4db2426c2db26351e06102852f0aa9199e6cf85c68b730cdc323444b8d9e1a4a1e9c5b90c8d08463e19161159901de0fb839080e7197c2e1401ba742199a00cc01b07960f4c03b807320a2093c11c801b0786172400c844b04221e0426f9417109a228c071888520a621b23c0c1cb039a467c0f2821b23220bf421f86228423006403b801b00e61724828824f08960f4c1e1856b0422414c2a4c65f098e315a108c07320a208e4108884d1146038c442886c8423006c00c8115039a01cc10886070c123e1a108c01b00e601dc00c8115039a414412783d3042242fc56e444b86c20d6c08a865f0a921e021e9c07700e64144127801b0786172442b83d2885717a40d4c52d14ed01ce039801b0032112c2158017013a414c1b08ee1022a06a42628780885701dc00d8019078610ac3418073098e008c08981cb039a065407787811136029c17d9191088e188c57a920291373ae413d834c8f03466c1b0444b80ee006c00c842b0d0601cc1ad838d04fa3fac03b8019078610ac34180230226072c0ca844b058a42dc57a90290a8e188a225c0770786006421586830046044c0e580f5032a07340f284c705fa0bec31086170f2a19841fa87810c8e15b422643d39d52199a039c07700e61a0c1e9830d052e006c1e1844b0cce005c04a8db68ccf131c53680228897006c1e1807700e61a0c1e9829700320bf417d86210c2e199c225809d0142038c9ee836104364bac44d8f991c7211547cd46838ae2093c2c74667861a3e3c26383891aee4bfa225c115039607341fa8181032e11342a18499114e3e1a1e9c0771d52006c00c83c3051e0a4c83b8f8e80e70064215807680b3396421f85be803701dc02c90510b92093c00d83c107a601cc21f8623095611945ae86831cb110fe3008609054d0f4e02c801b078201dc828824f0b92006414b8073051e215c1e9846d095612cc30a8b5d007e09e421f8f8e87a70f042e483d3227e119422787f90a22188c1b991551b6901ce03b801b00b2188422591132785006e02c83cd074e006c2e4856b259a44c403990e68897188430b8b4080e70d6c32f88ad065e170a02cc0770032016403986670896228412782bd113a1634736861508ca4b12333c077003210ac33388a1057a39b4259821b031e07a40e5837301d60462333c42b052e0b1431083c127860f4c24791110ff24fc486182d9276d01ce02c80770032199c225824f114201cc44ec2a701323ba2039c077003201641b08667089622848cf889d232213fc15481ab0ba64b6c1e6839f00e537760f281a8913b0af403b466780b201dc00c8297113a093c02e82bd267e199c0cb81cb0232007c5a2466786c2199a450c1cd039203a408c489d858a1874898858f0232190c9e481cd031e1e52333c4ff0ccd0a367798c3680b301dc14688a100322274225858d1cda43f423284ab07820fd499f824f028a0aa427a80590c2a4b1477382a70046028c16f810f01de152c0bd835b06463772736d3c30c4644fc2f09202914301dc00c828d113a112c0a2858d07820fd488082a903561884819489f89564e0a44ec14500ee0aa400c829709ea3d8c1278e6d267e01641e0889c80b306ac0e581c91dc201647f193a4913b06040cb819300462274071889f25ea2282736c621215e39b49e14f63803201dc14b82a903560b1499f82fd0c42016c9e18f631cdb0f4c3fc8ee088571874736428d80ee0064215844b049e43c414690b7a6320a9c04c80a705c242da146d2cd25b64c6457a828d0a3143c600c80770856163422550b7896e188a225cc750b1e3dbc2b68de4885701dc00c84f50856112c2c6907ea15f187483f444b80ee006427a842b052e051477081970896150c1ad830d064616341e6925d074e0cf419d8337057a377685b8e7d205e415484a90a9218a3cd4032847b0162078c6ee84e9283110ae21582c4a0ef0e541c981e9039135ce2b88d728897112c1e94f8f8046064c9db4f639b9a3f749d2828520153c4e08792049d633fcc6f98285205d379616282fb054d2bd681492c490b707a4758470d8be230322a4d3cd098d135619e864684e70f84657422b848a46ca03bc22b04e6172475484d510b6054c1e58f1315ea35c486b870d0c9201dc77c44d58786180426a854925891c363248f8f15b509ce13981531ae208ac1e58f6321ae379453a8b7b190a2ffc32782410a5a1c326f2c1530796435c6b886491bca3e3e2968e329ae319bc3358bfc84e708ac75483cb04e63e3c7b18d7114ea2dec6428bff0c9e09042f8852d0cde1c326b8cf63098a379483b8427255a147c29b81811ae141de33487c30eb219242f8852d1c66117433784a117a53d8e5828adb15fe2b2c33487c90e9e3d8a7c7c22b1d520f2c13992bf20463e3c57acaf516093e3e32486690f8a3e3c39e85f11bcb2d246f28a50a04719b43378bf09f1f1f243a78adb15fe2b2c7b1d0cd15d9) (ReplayFast.packedGroup 6 0x43a42c251698f2e4586a0a915b8c6a1612885c5152215452e2f686ae8263036409842238442088c18d426d84420a14136514393ea091c4ad513f848e256289dc5850c6a0c6a7ebc5ef1fad445e348804ca20b11ac03f50f183be364a861c55f26a142fe1148fd2a1770f6428c4ec38bce3b0a4edc9db0206261a32dc297053a094a288c65b26f50ed61da8511089d42de94f802286a70d3c1a981f30d8a04f24aac51f12aa14627ebc24b0d5d3f2e12386ae909b125c4264f63887a360215bc1f1056d368e1308f628b333f2c2cc8da29f973f2c14382851fad3f2e7e5828920013bb60ec81d103ba3bb26b7c033006a00e46b74fd9898a0c340cf8fd8a15f044407c50858caa14e489c5053836a00ac057806d0be220b253ccaab14f2091c5014f3f897e4d7a71cd0531e7e38e283bc60124e5414e0da8e389b1712046c5503385c20a9a736c65b04c239b2814c48707ed40967ef903b0506403a810c64d0a661e4a74bd025213e165c85d4e8f9c223a3c0d78e969c7338e40d68e269e7f06c479f4f3d850e395a097c0291e790386070812ea02b4cd414f4feb83de0dbc9314ec19d920ff47604fad891e4ea27c4cecf09d23b027bcc3ad079d3b660ea8ed89e7b0a240264f37859e1d4a78dc40507e13b861d0847907d13aee012804e9c6712146cc436986120da26ebc1f10341373e0fa81409b2b007c1e74d69819a4862478c8f1041226ba6b0c22f1a9f0b7413c4ccf9ace026402b4c81a716079c0e34bb381de4212496c14111db025c02f48df891a0ebc1fc48d3801a004c3dd48cb9196082410288ec9197249410089aa9187230c49682011369230e104820511ed17fe24185fe914b00d401b832c91170cb4445803524691abe45286270d5d229645286628e0702dc3818050917b14e496b46bd85ca1af2345c68b1fcd22ae3278f7884a309d4128489d8a5e4dd244bc64b268a189c31291f6876f190428d851f076e2da2445c329065a077c09748878ae616fa441c4450a31092612491b290ef14a43c9486b8c9214d4719403d807a4edc077802290c7165c835484b8592353a417ccc30bda320240ac29b051e054a402c1e503411ab601986ac8e0f16c492b42f7817e0bdc25387690e0d1ffe01380db035a02d40c4844b009d08c611883f9274e008419d827c8fdf033401d81f723f11f9616e80a88ec311e41d083e68ea31014921467b81b607440c4423785460a7c11b85e48ab307849134553883e033475e4467818e119c03f445b9fd61cca10ec71b26ae36b208bc0b700a1038e29b8554813f0a14770409d8caa4bb2018c8630062027446f88c3013e0d847f387c30eda038c45584f30439028605a87c7004e1d8204fc09f10ee3f9c3e1870b0caa00fc01e803b0606225c65f936d047203ec9f587ff02ea07e477882e90c5220ba04fc09f007e00f45d9830d06a50276050803d007602740bb81f911be230c32a8fe70f861f2c3b68791022e1d4496a821d8cf622f208bc5551e7a148c45e92d51195027604e8095007a00ec3ff821b1ac10286018801701f6218c10e845b0ffe045c46f88c3014202742a5803d0caa4bb47f388830f9635a43c8875111964fb479985230296155222dc8c301f600fc01e8115102a237c32a936d1fce0c0418187cd10ee1ce41ab8f37112d087646180fb117a36b43b987cb11863f9c46f4123832e4082018c8df112e048c3a8812310c600c4102821c8063048c43180310a5e048c431821d8ca2198c3e1871d0a6e1fbc40a40318ca2198c3e68739073a1f2c3c8855b017e00c41cd82cb03c611d431e85370f861b5c38e85530ea61a4428d818101c600ec3548559043a205494788d701fe00ac22d804f199e41022acc63d0a6e4af432886630f9a1ce41cd839d0596078c23a80bf00621f0c36b871d0aa6024c394855906ee220a2acc2cb03c64a641c24553a5221f921aec52d0f25048e09180a1013a230c1ae854b112e0c8c32886630f9a1ce401f803d0076218c2a9839b073207e41748dcf066e40546eb87b71e35154e32886630f961e443c088150ab20c8c3e087770f861c740a287ef119612fc94684ef03b2462c2a986c106f222723f7c63d257a220c448851a8aa7198c3e587910f821ddc3e1877f0a4612fc94690cf0aa613bc031847123410d76431887706ba194433187cb0f221e0407181230c7a00f401d830311564db440280fb0fde22f22acc7cd0e721f2c3c8820b0ab202fc1ce44c381b2130c277459d84ce1672402c03d007613cc953821d100a05dc181931286bb230c09186510c7a00f401d884b10d6221c181835d111613cc953821d22d24db21aec6630f861db401e803b1b5a3cf407d835c8fdf50141aec1f91d75048e4618095013a086c32880a1008200fc01e803b06ba197c46988970a96218c3f787ff0412038c7768f891f5a3654778812307c6052414380b71dc221821aec095013a086c050835d112e152c3ff82091f3d3ff62f084489fd71c747cc4fe38306471a7cdc10726cd1fa608a92928fcb1f946bf92bd0fd13e6618283689f1b13cc96a4f6386120ca279ec52b1ddd3c3629984d89de74014774c4e920193b9e33783050d013b86014932f24c13aa627487bc9cdb0c241bb83289c6b0b8499a93bc9bc716ec5f0476b80561daa566c147159916ce29b85b29b6f14ac7c6402d8162)) (q (ReplayFast.packedGroup 6 0x1cfc35f812d001200443ef8e171bc7378c70591db0f6923b605e91b1009e0fec1fe8e0b1c2a16c41fa46c983be00d405e8001000e000c014812d1c021b2436193390e9216443da8e0b0b76385c3efc47705a6469208bc287022d135618880f309a91ac617383eb801a0e4a0fbc159232d003600693451c150796702936b1c2902f605c80bd0fbd00361f58e0f001a37ec0f38dff03ea4d82006c3eb1c1e11cc0068e03039e38440f28dff017a1ac42748e1303ee07c47048dfd25fa0b3c193806316ba05140a58d3d083623b2358c3eb1c1e07946ff8473017a1ef43588d3c83cb0fac7078473001a380c95481e503d607a469e8dfd1c26382405c84e90fad0faea138e15082a0fac1f88e0a87d74a2c70481ef1bfa018c0fb8e1303e637ec9e68e15001a380c0e7847f09d207041f5528b9c2a0fac9fc8dfb03ce37fc05a81ed1bfa018c0fa8e131c2a00347018287001a380c1678037039e184417c8e1725161c029fcd425001a380c70a93f9050e0faa9fcc00d1c0638540e79047016e0faa9e6c1e903e637fc0a58dfaa68b02949fc533ba66a0a9a99bce1308fe382c23d8e0d279a444a814c5bb081a40a297cc0bb016e1f7e9a28dfe801b358439786b100191b1e9998e08809316c413d400d9bf65094024800d1c2101266ff81e91c1207ac70981e51bfa028c117827b04f250a42c883231c2e462c36387870fbd00360068e17045e50a2006cd3d1c8a003401492f91c0100360a5800d283e02d40e78049009a002499d4049a84a00cc00681cf016a507c8d1918f1bfa0b4c0f78e08801b509404b804900191ac604b804887d7187c7024049a806381a006d33f1c2a34f401981cf0b2216ac2d88e171c1612040068dfb03e607b40f38e091bfa37fc1698063016a1ac2006ce150b56385c2d88e0b090234f4118800d1c2607dc0f5804884630d6c7034049846237fa006ce0b09d2385c2c881cf064604cc364874907d60fb4024800d00222d741699336a853028c9e7827aa84f43f469e54259c22051470a9423883213f2410c8211c093916240847708fa382c7078e0d081a444a1f5c4e907d508c6a0f82309043187c70742319c2a34f405a8e09014a4be470082891c0a381c3098e171042382c2d882309043073c1698481104213a470981f11bfa4bf40318b5c90432084722800d23b60fb297cce15044e4be2a10d3f91c15507e1918d60a5ff010497f54199bf613a4709827505c607dc1c954158b7649c2a07c1f302854cde99b8e08a3cb0b2c1698e051c2e034c24591e4a81705140968e1103a605c46ff5405a552032c02b805b16a6032ca01c05702e63842267c03f0686191c8d880f3098e133a007c1df006a0c9c09a91a523521bb40078270826b00240058134a7ff37ec1a28e08a7f33da470853f18a96384a9f7ce0d11be382a9f6c14502964fae09d8dfaa6a313a49a853dda66643449e7c5ab1c294f362068e10a79307dc2a553c78ba60a9a9d8c6131c294eae01d80cb015106861b181ab03414e960ea82cb0ea5055e0ab8e06a3db0b248f68e04a717122c2a55137a61211cc23a8e0b226e384a9c3c227270746c4011537b9c0e0ce46fd536b8c26385a9b0c5511c254bd670892f524714d7e70883fb25ea01729acc0c9261234f49a4828900524d2a9a8c1431bf51fbe23f87ef1c254d2e05c8050a6930ff49a2cd3d2553441c70847ad85c212442f0860c8dcf4aa470187ad0e861b9c8edc591267d1cbe19c8e068dcf0ff424087b523b60fac3978e0d0a7e1b9c709534382ba43ea1dac48f07694cde6b093338666381a995c3951bf94c4e0e781d726174264709511784de1bac8c48001222d10861438e151a7a4aa42108e0ea55338549758d3d1c0e4aa470852f582e6381a975c0bf05a20a1c1fe8d8a9c67119471952dd8c2238523f7c4730fde383a2fcc5d30bf144f616480370f7646dc8ba821f0f0e0aa42fc92f1227a174c1b6912ca26f07ac249854a9f0b3e1470481db0ff237f27c2c48f0bc23e12373c7f91bfa076c0ec8e091bf60b8c1a286e68e5f003416680bf08e600e435986a90e5e17ec29683a119a633542f49136a5b3050496bce07259f057c70852a982e644a22d0c5a70b413a2e03a81cc97df19ac5f74e398bde17b456d4c339c723a2a5ddcc3317f20ddc5dd52a7977230c41bb8bf6a5272afc54f8377156146ae05a91aa92733bf449c4bef8cda19bc5f74de3892a378c2dd802107f14a2e24187528ec702b49a4442f894e1d8c3aa842ea4e312541fc46a78d4e129a443c601110d49be00883e69e7b3f7c80782851ba1354672e8f3d1aa147d69d88d969dfb3bf48fa89889d5b3ab42cc5263a4de498a4a8c52b0a5e2542937c20904022532931c8fb040a238a756c1731ad13a967568d65050e3a92930c0f5034149665d38be506ee308292bcbed175e0ddc6134f55942a3d5451b52458be20ae28a3c66f17a520a64148188a1db43648a390d29d1f1fac7474f958a5e43b2785cf9502963c2a920c4bf0a114066297866f040a40626f7c52f1bdd355631f8d54a46b137c1e851f18fa247c46ea4eab8cd617a429a87928f3f372493a879f0c563aaa913c01f0996375e28f8dd70a31486629789a8a3f319d47e551cd8a5e27ba8e4c2932343008c0cf93b6a3370c1c07e831ca32b17bc15d93cf0b0545ee8e487b2a2f3) (q (ReplayFast.packedGroup 6 0x10c428091228deb183470581f71bf6005c006846f08e602a470780cd261234f41ef8dfe89d71534112c5f91c0607dc6fd82250dea381497c84eb064e1c1616f8e088deb0b54112c60d1c1617e4701859703ee37ec06b8017001a089437a80ab017a1b1c0548e0f064e12242428e091c2638348ee91f08deb07dc6fd85f91c0613ac1938e09044a0faa275c60d1c1612040fb8dfb03b2022403180350d661d248db917d0bf2380c2cb80d716ba1bac1388421002638141f483fb0096440469e42258c1a382c24085f91c06165c0fb81811bf6076403180350112035c6698cd506460c4407c84b90d8e46dc3598b5d23521bac8be874909d610841388013044208941f486f500960a2a363c60d1c1607dc6fd80d7002e003405580bd0152383c24484851c26351c70645f985ba1b1c00e85f905c64ccc13c45f99c2a17e405e92f9104117e670a85a50b56507c3068e0b1c2e12040fb8dfb03b2018c04480d7003e005c00e8b5d028a38442fc8e05237a366c263841909f517e60fb8dfb0b22382470a85ab1c2e507c01a860d1c1612040ec808900c646dc3c3818706c617e472c418783ee37ec03181d901ae02245ae8145006a1aac3678af5030e37fc0d582168c1b07dc6fd860d0e0a380c1938e09064600349704705a83e183232dc3271b6a3822306c01f1c22183420383f48c1b18342498e1303ee37ec23781e1090e383c05e80d70112123470680651c222d740a283ef09f9183600f840f2241080e3838e1480a3080c02845ff850e045c101c00504d107de10181f70a9b0b8470b41f7840607dc208c2d51c0907de0fb8e0305ba080a0fbc203013207dc14384211a7a382c2088e1483ef4be40fb820301de37f403180890bfe384c241854d1a7a4aa46ff803725f246dc38282df05f238222ffc5ff08ee120470787511c1517fe01b92f903ee080c0778dfd00c602248db870505be38242a68d3d25520be46ff454d83ee03bc6fe80630112080c053801f001a153470585970dd60c8c96c454d87f244842c883fb23d107de10180a7013203bc6fe8017001a07740e881db1c2637fc704910f25520b641718e171a7a381470183d31c164bac70781f71c210f4e00692fe85034d246c58d3c8407080c704800d07260cd4703408b88de035c00e8495092e12447058e131c1a14146ea83a10115080e1408e03006e03bc6fe806301e2022400e837503b6080c10a83d308de125424b84910d66382c7098e0d0eae14141d08dcf08610f4e10180f301e20f4c2d08e1487a7080c077837501e200741e98e0d0bc20d121e9c01f04060f4c9388e0b042a03bc6fe80630112076c1408e03006e153435987570742183400685d3213a10c21e9c203042a03bc6fe80630112076c1408e03006e007c07880f30a9a1acc3ab8375003a384c2ff8e0d0a0a0d142e9843107420f4a2ffc5e10a36113a2a6c54d1c2611fc1e9d2711c15085600b800d015602f4054848b1c1d080e0778dfd03b60dd41408e0301e2022406b8017003a003470b83d3015602f40548e0f090e12247058e130b2e384410187af0bfd080e05e8e0f0912384c2428e0d0a0a1b4c0c481ab040608546ff43d39c2e0f4c0778dfd00c602240ed82811c0600dc39791b70f0e007c32d8e131c6a165c6f18e0a9c6b0dd407880ef011200742ffc5ff1b9f174c1a2465b8e5e007c9248e0b1c0e196c9678dce8cb70a047018597006e03bc6fe80630112076c8db917d06ea03cc078801d06460cf413886eb0c8e088421093bd1c0238142b6865b26311cbe240847d27dd0f4e70b82811c0600dc077800d07a61cbc237848327e11cbe2e985911c2e37f40ed806301124d8a2a6c00d0a950f4e077837501e200741a2c373054d0a063978280811710c41b193c681130b1c00e808904f20f4c70b83451c16022c04480d7001a0c8c1888e350b22182c15080f3099a37ec2a68e131a8e17847064e3581120b1c363c01d04f50f4e04482c7003a09e416983d31c110d1604483450d8e022400f82d3282a385a1e9d33301110d1604482c70503007413c408b81120b1c00e82790112022c70b82d30d8d022e04482c701ae0074045848b092a125c2488e0f1c16384c70683d305020c8c94583451bf613a42ac911f0ec10d1600e8089058e0f4c14080ef01e60d2c1a28e34a5170ff49af8d3c87a74f3c044408b858e007415382c7002e022400f801d2742022c13d82a18b6a0f4a045c01f06c6022416380d7001a03cc26680f71bf6113c6fe8e0d0c1a16442dd8e0b23e215347094089858e005c00e800d1c060b2470280890116479c150408b9c060b3c704808901164f24709467f899a1532045ce0305a2385c2f08e0d0ba60b3c704808b06de37f41b180890122035c2828dd50daa1d5c21883a12841022e701800d059e4ad470440899c060b3c70482c7001a0e441688e170922383424a8e0b0742125c7098017059238141678e090122022c04480d7003e0d8c9d0836f1bfa14146ea86d10daa1d5c21885d31a7e3804110867f005234f49358e14a3db0b4470b800d091647b20abc1e103ba075c6fd8dfd1bfe03bc00681570279476e0108de387ea103e70a840f1c211efe23b84811c1e1efc70548ed83be00d405e86910e7e047c00480110ea60b3c1658e031c0a50146f18d3c8fbf077c01a80bd02961b2447686910d2a) (ReplayFast.packedGroup 6 0x4bd469e83831c2a4bac3078e1680930b7402440bd80460ef412a4049807e00340248e0f233a383409a80bd1c1504d60248e0f007e00348ff40bd8092383c01f800d017a384c24487e4817b01247078383001e003496e8e111c2e02f409a81d703c237fc6fd8159027502f616683a108f2019497c92f51a7a00cc007800d234a1d0c05e87d104e20fb205ec2cd25f24bd469e803324fe1a44007800d0b224cc4700812f028a465c6ff80bd27d9012670a838325ea34f40248e0b08e64cf42c885ab1c2e0b3437385fc809316c40244383870638121f3c08b1bfd0f761fe934a8707187470a42db850a0884014934b049a1ba434c4281828a04ea119c23304f509c69bd935084bb00342a893f0844b0b348d241f7828a017209ac1e103c64ffa024d1db009102f60a5937a8117381c191833906660cec1978dfb0fbe3822044c13d1bf5014620984b680970b14978404583ae4ca200bd33700270034237854a801f1834705808b1bfa003c23f84791c261fe4706400f811637f40fb8dfb0112035c00b800d026a384c009800f008a385c1f384970152012c707930923f603346ff8e051a7a052c1ee404b80a2012c6ff405180a2003c0228e1707ce04d470980bd00260e0c701860d1c1607dc6fd80350112005c954884d269234f4702922b044a1d1c3a4917d0d3617fc0928052844b183470583831c064d2400b80451c2e04d4709884d1c0a01449548d3d109616440fb8dfb011200d4009800f017a0f9c91587611f0a3832028c0451c2e0e0c70181351c26005c0258dff2552213469e82871c09012e00780451c2e0f9c09a8e13017a004c3068e0b03ee37ec04480d703a61ef48cc865b1a79011609a8e13001e02f4009808b1bfa183470581f71bf6022406b8017001a011470291fb1c1e012c6ff81d30f7a34f49d580cb091e015c706814500ca4662025c04b001e04d47098017008a38141c18e0325524c6c69e82ff050a0af4700404b801e04d47098017011637f40228e0523f6383c3068e0b0706380c2cb80bd002607dc6fd8089044a074c6ff92a9050101163068e0b0706380c2cb81351c26003c05e801303ee37ec0448017084208940e98dff255249ec69e92eb1c1d003e00983831c06183470581f71bf6022402282e11c2e165c0078704808b4be42084013826a384c00992f9082202f2009c60d1c1607dc6fd83831c0604d4709808b1bfa035c00b801303a604ac6ff92a905b634f410a8e171c1a165c1d0804524f6383c97587b51c0a1d1498d911d233e502c7034045814e484a009c0131c120b7c022832300260fac70440458026382409a8e13002e00342a68e1727160b6c88793b125ea0352009c60d1c1607dc6fd8e110706380c01a808901ae0c9c227854d1c2e0f9c8d286ab16ba1a54376814500260f841f18e15008a01442ac4045828a0e0c70181f71bf600d406b825d0cfa011491c8d3c802707dc6fd808901ae2d740a28035234a1bb43a183831c06183470586eb04e2004c70a83e9009615668948d3c8a9b113c1c18e03026a384c0458dfd0c1a382c0fb8dfb006a022406b80170b2e15348d28b5d0dd61d0c3768145084209c4702801323f60fa470783fd225634f22a6c1351c26022c6fe8017001a0194706848f0a2a448c054444f826a384c0458dfd001a029c22780651aea3832227c2d51c0a0e0c70181f71bf600d404491a50dda15343068e0b0112165c210826e87070b740458dfd01ee007c00b801d04f209ec6cd85a51c290b6e24b9212842b123c88540bd802e003405580bd015212247074135826a380c00e821505b64be470282d70d8e164413d42db8c1a382c06b81f71bf608540f084e9011223148d44215826a380c191801d1a9d04d60fb8dfb026a0c9c16d8e08826b0e0c702860d1c16085470b859705aa07dc6fd81e109d2022406b86c7026a46a216dc3831c0a0b5400693be842b0e0c70282db042a0f9e0458dfd003e0074032844f1c1908561c18e0505b608540fb8dfb03c2183470584e90112035c8d48323064e1ac4704438383ee37ec0f0860d1c1613a404480d725f20f9c69e92a91bfe156470b83832332196e0a292391c210e0e00e80651c1a0e0c2fcc5e12065156697c81f71bf607843068e0b09d20224275c597084208921c1c08b1bfa183470581f71bf6035c1b1836f1c120c9c2ac872707050f9e97c81f71bf607843068e0b09d2022c6fe8089003e007414382250b2e385c1f380651c1a0b84227c4910bc20a9c0cf844e87cf07dc6fd808903c2381c3068e0b09d2035c8cc8e832351089694188d307d9022e04582251c2e17e470181f71bf60764031860d1c16022406b8017001a0b6c10a83e701524eac06780d31a7a37fc707814b08e63c745ae8e130646196a1f3c2251c2e07dc6fd81d900c618347058035011211bc248849709161acc7068e131c1e1d241d084e925160f9a045c1f71bf617e4701808b064e382419184eb07d5022e70284eb0bf2380c3068e0b03ee37ec00b800d0116382437a846f08e61fbc05493091a7a1edc6ff46f59c0a4be41128e1703ee37ec0ec80630c1a382c04480d7001a46a42748e13030f125c2a5408b89d64be41128e170bf2380c0fb8dfb03b2018c3068e0b006a022400b801d001a1bd435587d7030e1b3c3aa84e906c6384c04582a70152174c2f08e0d0742)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e01d841b282d003605d822480173b5c0d78e18800f11d405984550a0a062436a86d30eae1a8c216800700dd001605a8ea8800710dc939400180020c8c1184001a5ea001400080130006381406a82cd07d5000e00b8e090016380c00181271bf64bd469e80051bfe052c00980ab001e08bc0068dfd234600a46c68e00802f004c0698e0f0016380c00181271bf64bd469e80051bfe052c0008091011a02ac16986c91c2e013434888ed1bcd00369908e8b25e1002e0028dff0026000404a91ed1c1e026c12e40038002000c70182c905a20792001c0051bfe000497a8d3d001a000c70482cb23ca3814707808b1ac1000e0008091000500160008013019e38141658e09059a385c16493dd1c0500060098001226e000497a80050026005c06a4005800209c470580130136026400680d30f7e383c2388e171c1a0ebc2d48e148003011c0028e030002000e99981271bf6004c055809925ea34f413c827f22e238041448e051c2a034c06785b11c1e37fc70594190f7900060028e03008e00040a28e0706660d62000c003024e37ec0ec8dfd008e00147018001022e002c19f8347009208bc02540498026025400793868017000c0938dfb03b237f41ca80468007011c0028e030002049c6fd801301564bd469e8033231e000c0148b5d1c020c8c1014001824e37ec00980ab01324bd469e800d00c6021c00080091bfa01341b786910d7e48dc0964005a5ea34f40028e010442004c0558047011e0124348918904d20c8c005826b024e37ec09d83951aee07646fe400b800a3804110808f00921a448c48269008e004c05592f51a7a00cc092800b0ea501260028e0125ea34f4014808f024e37ec00980ab01360134708814b1bfe4c241ee8048800b023c0098095001e014c09a8691000a1bcc376917d0e92022403290bf1c19022697a8d3d0026049c6fd814b1bfe4c2470880ab006646949ce80891c2635b470583fd24520f72002c08f0026049c6fd92f51a7a014c0a58dff261204d434880051d36381a002d2f51a7a004c04a800f043e001401183dd074e382a09ac04725ea34f40938dfb011e004c05580332312002c3a981d91bfa0dbc2ef400b80c6002c6fe83db04d1014e0478047024e37ec0098099001a04ec02981d91bfa0dbc1c84053826a381404781271bf6004c055809b25ea34f40198753234a463c0e086910dda0014029826b07f60f842c883f71c1504ee0938dfb002602ac97a8d3d00c6021c6fe83db230504d60478047024e37ec00980ab25ea34f40678dff03a6460c191811700c64caa08bc1271bf6004c0678dff03a6034c70780ab01364bd469e80330ea61a4408b8052811f4bd469e8287050a023a08bc3fd284101267b48e0a808f049c6fd801301564bd469e8e09008e38140678dff0296045c701832727b638546728e00808f012497a8d3d008e0a2414381571c02089c7014047802602ac97a8d3d0066049c6fd8e0903be04f48d286ed0d861d4c36f8691013604d47018327208e1bac2ff813b0b22011c1ee92231c1504d602492f51a7a04d40148e010407089c00981a1813209e209ac049024e37ec70481df25ea34f40198013015604f43a986910132003c006918f27da37fc6b381351c0104f60098095001e0194706813d217e38020abc01301324bd469e828704f2380a09ec049024e37ec70492f51a7a0a2408b8e03064e207208bcd61009338240248e03022e003c11780651c1a004c04a8fd2826b004c04d8134825f04b48c0812e822f0c8c0938dfb03be004c05592f51a7a00cc3a991a50dbe1b0c08b813b824e37ec0ef801301564bd469e8033001e0034707930901a637fc70287e1072e2bd46fe81a12355045e0938dfb03be4bd469e8033002602ac3a9869101360254007849b022e381406a8e07065e0cec9c38e01026b4d641018e0a822f004c97a8d3d019e0f9a024c323024e37ec70481df002602ac97a8d3d0092411c9ed8287011f380470a8ce51c09012619181271bf638240ef80130156026c97a8d3d1c22052c6ff9309019e38141438f691c160ff409d8001001645fc08b4013811e382c00980490926055c7094049811e382c00980491bf6077c1e98e088093023c70583830092380c16492f51a7a0a1c007800d028604f41918145026a1a448c4826f0b22488a09ac08f1c164bd469e83830092380c14392f900a60fec9184013811e382c1d3808f1c160a0489082810026023c70592f51a7a0e0c0248e03050e4be424a848d1c2e383403283f50b2204d489e8e088503023c2078e0a826b004c1c180491c060b2497a8d3d050e4be4019800f001a1eec375800506460c9c8c782811bf5004e708808f1c1601040068e451c2e004c709847508f6383c706840d233a182496f4127801e0034093408f801e003409a808f05ba049e96b813c824b0c8c007800d028a04949f54089828a003c0068127011104d609a8e0f08223844007800d262637fc2108dfb03c2384c227c489242510860ac813c8823012470181351c1e10441c182c925ea34f414392f9001e003416e8143027a0c8c0a291168823165c1f542dd826a383c16e83eba5ba385a138c47f04e10b761c180491c0637ec09a8e0f05924be4006848109d613a498542718026384a09dc0330ea64694356922b0d221bb40028053025209a209ac0491c06) (ReplayFast.packedGroup 6 0x1c79940ed80aa015c04c9331044e05b420e805500ae0264998840b0076089c66780bd0cbe1a940a3811f270e035c19193150b7a191c6c280f7099a1fac1a8912301da047c0e98eed03c23d22076c057224643f420d921f0b22015c04b840b0c02480489782a91ab203b483347eb883a01546678057013200ec11380bd2662197c20593870b7a191c07b8ccf00ae0264998918d044e18049de46a5999e015c04c93310cbe089c01d938704f34a7c0b6c56b04a903b63f580ed1ce6351c73d40eda4ee3d1c7d980071f7502f618880bc80ab107487e822700aa1a945f0862280ab107413c9207007601546da865f08160b941de8f1901da05b41a88607002503b6113803b083a09e420582e5240e16d46e7803b044e09e490383bd1e324e046da841b1bc603b40bc4de3844e00ec20e920704f2102c17283bd1e3237568c68373087d0b961138d4104a909e6113827905ca45bc20e8dd49b6b107487e8227007636d412a81372701051e6f1841b21fa4c548958ccf00ae487c19180ab1bce37147968df103be3edc3e381471c5a1b0c370820d21220e5c8274df1883643f48c690749b8b333c32f822700760d0c9c380f31b89379e87e8ec69bc7089c01d82550b160ef49c080f71bc6333c02b80991b364cc26f1c227007609549c080f501ee162c6f1841b21fa379c0b690749bcf089c0bc8647067636d26f1c227007603bc05e4dd5a1fa188a6c8cd851ac2364499f4d85875200ec1138fd305ca359c78c8d85078e481a6e7c3bd270203dc6cd40ed81da37168aa82549b6b45bc13c82e50c453646903840b1a8136367e08faf0b2e3e2a6c5c66f17fd112e33d844b0099361e04d80970a9532e665c8df683bf361c0ec81d303be3d026c3cd8703a2076c7724d879db23b4a2cac64f0a66041c2ca403f807e008c13d8279099a45526c2c49117c24ea426682a09b0712447fe4d77899a03e2426c84d134535d629c8c4c9ad70f6495641a18342016a6a7c03b216d35368df8a1d0486091c5454863a10e218c80745b99e3216e26a2c6410bc9013601380b5029a013269ec5cf1221339646b852f2581335631f86430b7d330e03e846c95f7501c57d85eb1985334e11c91b297130a241ce4b65887a49ca5b1c26f0b8d2d7625f853927892d560888b458622481257ac66d0cde2c6a561c18310a528663258ec2942318ac9f049db8192016a2ffc5ed0bfd1fb63f693f688e302cc238445b88b60e6a49cd10902ed24de77e893913ba03fc5ab492991da0c821f5c183020e0faa488c683270123b659089a3020e2f92426c84d1369234e056935288e3115423886848203234c4ed810101fe2d52469c93711ea041c488489b8a5e2672429c37706d121361bb899a90970c14123923a904314cc0838e52903b14ac90c480d8fae2dca3ffc5e719051fbe4e78f2f18c90fae44d83ea8fcb30c42f38c348fc33cbc5c447df96f226840838be2863f4d5c18f47d7992e3cbc4fa47d18c7e191499d47bf81e2503a02cc6430c7e191499a80588ec742d485e8e7b1be211543b14041846a01023dac5e725110106279911307ea41dc2799121014e01049d082a689db12fc27687b48f7b0444011440f8bda103a16ec1d105b91eee21c92268f6f17ac15a47b58a4e3cfa3d7c01d1689095e3208256837714cc0dd47578a5e4a3a3aac479283510860f384208ea302b475d467b835a19ea3a3c03f0fc91cbe0f691768e4f031c88246c586221b12383c64f21e511de23b94008e0b193482146f58caa3512379c5ed1b211bb6299901683f7194c0fd46eb81762bd212bc4cb04ad1ba62f78d6a8dcf0c3c50843f1a2260fc423646d5818601fa364c40524651aee06186ba81c3076407046c7875211a41e746b186de025c04c8eeb158603a474545158a2a4442356c2e10bc24a5a34cc63d1a99181e256860707de2d0233ec1130ae90b8e171827e8cb7196c10082091361196e77f89288c1b19a43e187970f8a192411046059d9645b22ffc6490e7a4a243cc86272719177e1e480188b630ddc18445a9871e469c1b445a5a3723f9a2acc52f0e79035602a807501a9153694486630c5a4e42275d2230849136626287e886130c248a6448d897a4d74284841181f64fa2207c53125a510361bb8369035a3a8a1fbc1071e190fae0838533036d099e7858dc48267018401980ad1ebd00460568025009a1a4435f873f00c200cc0f0847f1b8e13a48c780110266099c1f643e79842041c4da43dd832e464a1edc3c700310f4e7c18ef70296369a1d8c18306d10e46123864f1e750e0e2f7824b0f2e1c2c70e4359806a00cc0a7434782be2eca19fc52d256d0b760a687fe85030c44187938084e320341e8426f87624482135c01d004239ac1e842698a66214a12ec5cf1aa508c62e7858e844b0ddc60442218e7a18b42c042038bda17a466241e580420a7c15282e10fe507060e081e51b0e0a147c041e585120a0c6c241c19eea360c1438f7282af19bc944413d848e04ee1829166826b193c86a412796c628645418d6316c9049683b90f92781045e302924e812b18b4875408f848e2992046d2c51ef21792045c533020e4f5c26c40898be201ac29a90e280df0c340244053a05e0c9c79a404b88261382024d2bd15e60adc9ea4047853a008a014c6430c760d3a00bc47503c61d4a009c2e72639)) (q (ReplayFast.packedGroup 6 0x4d34768449fa1b21f3439c87cb0f22195c8ab82050a5e0df41bf8ef10ab6129424f91749e573cac8504a27944e221450e4f3396ae22145d34f2d96f217ac53f4f2b8c5e134a304c52b017a198c3e1876d22662ebc304888509762d82794c00b0336147a793c66b26193c768768bf69db7162c76d4f198cde19ac5574f0f80f211b2786cde703993c2e2b593cb074e4c9a4bdc52b0a5e25ea73dc3c31cf53bfe09b810f1aed3bf63358a7295ff194c57f45b78b6e284a73dc56b1cf105ee27a817a991f39ec0da8fba98bf323c2f48c5e8eeb03143ba4eed852209ea775cb790bd22cea304d2b909a516fe32f860904ee16fa772cb490bd22de2771c20511e13b7e1028dd294f717c453d4edd8cea4ddc29689c89db7136c3234ed996d20f6276bd0ad22c93b4e6e68eb3029a3e72767c4b3095602a2764c09b014a0862763c0fb162b2c549a04ec39b0e330a75dc3bb1bc50d762f6835c9d5f002c2904ea98bde1cf2129c02104a53a6e0ba817909e6016a747d1bf14393a2e29787e29d1313143234e8382ee0cd40bf4e7f898e191a73cc4c71b3539de25684b5015103566f380a91ab20352739c20318f939961c38e649cd70e241b94e65871202a2729c4c709c20efc3de4ccf8a86152c0f8851e987b30f46678c529ca3002c28c49d593aa2de261ecccf0bd230f2722c531243938d6243826e962b2c549f14cdd8a463372716c2cb22e92ece5d983569c5709d40394d77832a35da70fc4c50dce0f141dd80231b3615cc3d74e1d8226008a630c52d0a56318270cc66b1989385e3d98e7c9723149425e93f50e3524be62d836986d208945c889bf1d4e30221b4c2251722385c5e98c0921b23f3c3e181f904121c744978369022a4fa270bcb91044a195c0c58bd318aa312460490d91f9e14ac3e181f925121c7453685ed06d22b2c62081811c2b01ec0e44bc18a6e06044ae4b6d9ac22db25c2c10726d9089670a8b851c2a08945e04e1597a60ddc5c84cd799ae49ca152d3350549384e7b583569c2303fc9764e0f89fa3e72706c4c709c1382e297852d136d382604c91028f9f06c43e747d18fa2072a703c5390aad381665f9367047203ec700430986ee08248ae83089c07148c8424e01a5d239dc2a44c818a5a2cca5b1d07119010c7e320864516c500c6018831e9af300c46bc4dff8062394201fc031007d002e018800a8f7b00c43de4d3d806234f22dcc0310b71244601889108cfb00c433e428180620a02135c03104d515d60188574822f00c408b4dfd80624e0a009c031002537ee01891c89b3700c46cd4df7806246826f8c031255d37a60188f8e9bcf00c47c3401b8062006a6f1c031282d37760188f18895300c42544dd580624e826e7c031276d37160188e6a9b6b00c476d4da380623f4a6c8c03127013616018938885b300c416c4d598062479a6a3c03124f9338e018910e815300c405440238062008a263c031098d337e10288bc8b2b17bc2ca4cdd8a7216922cac24b0b29335e88985c6999f17b42f38c3e93b73e2474447ab881e4aca333c5730ccd17ee2078ef8831719b4335914718a231646a389db031600c40cf829d0786008a0c5c0310cda31443358c59228e351c64a89db098a147c221844522420a5c5658c410cde0a742f08ccf1f1e008c4df808301ae01ac66b8ce319ba337c24082d30bf6076c3d586cf03153256018829d001600c414e8c95078246824edcc491a8e19cc626801918b63abc4ed89be9a9f0efc0234d478cd631648a38c550ce619c414b8acb1672454c62d4ccf92ba131428f8443279132561b792c88247048c57949db820e2ce2441c0310016220c011404780620f3c964819f008d229e29b8d6a911f00c485847eb80624af4149800a8fa337740e647058cda43d2097c0b7025d1a961b781a485f700c403d854905f60bf497481cb1ca212ac9e18437091e10d435283d91bc91a9600e82931bb91a3613a888e8d1747d40da8d508cff01940318edc8b6b17a494445b38cda229a2a4c07b05890216042804e899f1a2c246c53322650fde292848c86a302d405b8ef086870a246d7431f853a002a18ec5e505c24052172c2df0fa10a86382831d0c6218dc793427986ee368c346916a83bf11543d940058b6637a4859909f1f6a001479541af9f7239e493b8ec88343399c0da8fa080773ce47df8e7f24ee3b3a003c00700b6026c918803a82db0fdc083831e807700ec11380070342016c04c933102da16d412a81df0cbe06bc92e830d087d06be01d8227000e068402d8099266205b42da825503be017432f81af13b60f0478c80231a9e366c07b8dd509ea05e20efc3c30a9106be1a1803f099d05b6003805b01324cc411381a105ca001c02d80992662089c8eb414780c20194715411f9f3e39940d78f6481db192c3268c94817b19547f74055995a33349468cba807f191c005c4cd0996008a003c22700760154667805701324cc432f80bd270e09e40768055199e015c04c93310cbe107401d8227017a102c9c380d72362487c98a81471b8a047c903858b1a82373c01f8d8522463b8c76b8f0f1c323c5400581d1000d047e20e805500ae02649988dc5028e03b4667865f0076089c05e840b270e026c04b921f262a106c0b6811f05ca19fc150416d883a364208fd18d01ae0b9415080f703be3a3c76f8e1f1e52) (q (ReplayFast.packedGroup 6 0x6a4605440f981a103c60c488b8bbe222a40fc4c5103e2572445cf2b186121d66078c2326e630a2404c80916f121ce33580bd25111a269b38b2c874717a498640e581ca2ef407289410d120e8c07286570cc61f2c3c887c30e162de49b48cbf26ce255c12389351dce0f2c1e488f28d130e8c32b86630f861c2c0728dc513610e8e34483a30cae198c3e087150f861c7438580e516f221cc0a7c875029e4c047304875a1a628ca439c1530d1303943448b788ff73d7c64946898746195c33187cd0e721f2c3c887c30e1603947028cbf1c6e08e4344835f11fa177c6228ff118c51a2607286888fc3324c0a88a568d13195c33187c30e1629cc0a88cc48747039432b86630f861c2c1d18c2f0bbe2de471b8c1e8747039451c86570cc61f0c3858b7902a3091c65f40e581ca054448b835f0d1223a41d1891b042e08143f043a3874623e2344c0e502a223e433583a31236177c2fa8fc70bd20f6c48c43a387462432273ca1f16120e8c5c6415182a2039434484e706be085c3f081ff202d1f867ce891f1f410546072868909ce19a43e687390f961e4436585590cea179c2f4865b144621cc43a8993162615549c9839d01fe156c0f182cb08ea05422acc6690f8a19ac32485591f8e292c1d1892712911a2627380e51612262c3f08a1f07462e344c5866b124e17a41e58b8689cf139c07285df0bea1a242f483db161648745c9468981ca139c2ef8a9b0beb0f6c79f44e781ca139c58b83a31771139e33487c30f2e372451143a38ac2179c1238ae6829f195c65f868905063b42072c907029e2e240724245a2220f6209fc56504c20f842cf40e5842e0d7c0728239027e2214122413f81ca017411c86570cc61f0c385835f11f632fc10b8975121e2c8c10093d281cb085c1af80e509fe230c7ce40e5a0a2085c1af813f0bea0394122c8e71c1d039610b835f1c1e195c33187c30e1632fc11d824506061f0438a87c90f4219ac77188eb0aca0984542859f065a03941d184e70ff6222a475c3031dc646d478f45f5842e0d7c9318e0e827f0d7c32b86630f861c2c27e85f5079604fc47589230f7e243a47dc8fb142a4da44a64b89829e173c1af907f15270f2427c491f8b9e13f2483c14f0bbe0d7c00c85cf1f3d23f682882a90b9e23f4341827c91fb15f41fd85cf20fe3f7c807923908261dbe6e882db20f105460a892e301721aa22d8c4ff20fd108e6d193c2829f0d7c3b78f2b029e2dcc32b86630f861c2c65f84230fc64da4483930111f9108e15486570cc61f0c3859367197e00bc3e68739042e23bc7d08f9d073a3a8c27e837d07f6108c5498d88829f3cac5b9876f1e56408432b86630f861c2c65f87cd0e721f2c36587c10e2a1c740a990b3123e04a42d88209029e2e2451750218cae198c3e1870b0f9a1ce4616ce050cd640fc7e385e918f92a4e1448702924f14bc7e3476f8cae198c3e1870b0ede3ff45498926953719ac7e34a3796522c944508b268edf195c33187c10e2a0d7c7fe8a37124e2cb41818c230cae04a41968b6304c230b409488cf0ede3c5a4afc64915361e4c525895f1fae15627decdd315ad35f66be902e8f571eac4f848f3937623cc7f889ca9ef7230c7de4f2b8cae49d248fd0d3123d3b4e933879295272cb49b489ac8a6317c42988f2a92e72c345d08fd71525050625d8657028124b62f585e915210c96296930c84cb179c81041418aca3dec1f0859f064a099209fc13f125a233a09fc8cf028204fc0f38ed28ab315644b950b3a1a62f9a473c20511cd24962f58d8e8beb2494594936913550f962b285f507ca166a2cec5650bee1672858c5e912c92abe50b8aaea143148c4e25017a02e262a634cc691d56278a773c9f1127637169b48b788f7f193c75547af8c9e3b9a13cc65304f1025631280948d4b0f046e2468d8aee1a320f7c1ef0d490db600f87ae828f018c0a340ed8c9203b2172c36d05c90d061a087be855f193c15742218c96088284fc033231d42762959288812b19c404a509181764e92756cead20492a163278a84a10f19bc9be50858bde4f92823c52f245d410e2968b94a05f434c5fa4b63827e2d8a730c377155d196e32d85e711df23bc1028e6091df26b410488eea02f08244744ffd8cd21f0c7f7c7971b911eae4e587ab13b13f4e5f791491f8d3f0682f8fbfa54e17bc9494fbb8a5e27627dbc52323993ed62958ba092bf14bc4af4fb38a5a2e627cfc4f920fd2d6627b913316b11fae9f181f90aaa14dc3f54f8f898e1fa24f0c52f13c13e2e29789f09f1314ac97d4f87830206e2276c53909d93e161e289c69f0314ac29789d69ef33de44ec853113953de6299853518c53dd66498f2f13e13dce8d98cbf16fd3d960ce8eae9ebf17b46314f398cd63ce43908df91f3627f27a4c19d1e92147432282b69e93067428f4f47803e373c14781990151182611c86091e651ea632b87a89e83067c8964997833e4f9a4a7c94f0bd2255a4c6c98d0bd2265a79fc52d0a562e4a4c7c52b0a5e263a5dbc52d0a5e253a481c90312312a6e5db8a990bce2a6a5dbc5eb0bde2eda79dc5eb19893ce63358bbc9e4f4ff457085eb1925292e2978992944b08148e14a0d941a292c5358a250be23c9a03ac1931bd2072c0e380f900ea4ebc6c24c3f8a66041c8e94ac1987e2b042f48ac8987f17ac2f88c3e9de3) (ReplayFast.packedGroup 6 0x1f2c3c890411ae21fac8a241b981fa30d206ace7701a904fe69e8018825717a455140fd8256093407e81b9027e11441a883c709ea0e8c442823920a20d6c13f87d320ce0cb43358657208217ac14c43a38cae198c3e1876d0cd625ec98685eb1e5a44cc5404351827e06e4095824d0cae03f433187c30eda0d444bd83c709ea0d6c83f85c90fa6419c1d1913316c10e8e5a58b3507c22d421a8c2a908a2221411c9051078e13d41ad87d320ce09fc14c832d9f0209844a8427f8cae3bc480583751aba09fc704932c8533195c33187c30eda0a64797913313c609844a942998cae198c3e087150606229444287cb0f221f0c36b81410f024834102847f05060b242ad826505ed05064e889d707c226e209fc1b90256093432b86630f921e8433589c105320cb41a884f506b641fc2e481410bd221ac09f897686a309342e7812b05521a0c1ad907f0c12173c1fd857d20a23f7c13e841308361dbc8074299837204ac4e086570cd641042f487ee837309341ed81b88283195c33187c10eee1f243d08b3b167a2ccc0a08b42837309340dc812b0cca0a6432b86630f861db4335930d0bd22d6459d429986da0a6400c432d91764c3214cc66b261a34f445d41b9849a04ac07e8885047235cc32b86630f861c2c9b380fb0cd60064118855d115606e48a48fa5208217ac2f4832d05322b42196c5cf04620eb432186410cae198c3e1871d21a634f42a1835b210641fc83980750a062fc20dcc36d1b2104ae12683cb025504fe4be8983027e251a095c12b0cae03f433187cb0f221f0c324842b03723aac59e8781040a14dc29c8fcf167e35ac58c41b9a4ce19ac1d18978825710ac32b80fd049a221411c83cb0cd603940a283c920a206e47058edd025614bc29689c28257195c33187c90f4216742b288850f861c2c9b3802f06061f0438a874f0dae04ac1f083e50b3e10041308351213e4a4440041b981fa221411c824d20a20f2421586570cc61f0c38583cb0f821c5418188a50f9a1ce43e587910f921e8433580e5028a192482085eb0bd206e44e18c69115e30e48cd859d0f0248348ab8205093e0dfc2ad82f3050611d48cc832c837319ac32b80fd208217a44428239049a41441e4842b07960c0c32481b9091a17a42f586570cc61f0438a8303114a22143e587910f921e843e186d70f0248349488539187631c424f856507c20a0c2cf448d8cd626dc4e489c50aca2d720dcc66b0cae03f482085e90bd6221411c824d20a20f24215866307961f2c3c883c3103e06040dc8d6b091a14dc3c089648373195c33187c30e3a214c3e08715060604ac33590410bd217ac442870b26ce00bc45287c90f421d3c36b899d179e2f6c43c82050372127c2b2859d0a222304865448d903e0e546fd442b8bbe093621586570cc61f0c3b684e50ad225ec126898116b612345a7456989ca10ac79587d689cb3cac21584e516b64fec5a744e59e5610ac32b80fd0cc61f3439c87cb0f221f0c3bf871d0e161f042b484e50bd219d49b380fb060619ac32b86491c0a434c8938bd918ce12ec3f5868118de175c867456981fa3cac21586570cc61f3439c87c30e1619ac8208c611c0a13960a984e482570dfc095832a885710ac32b80fd0cc61f2c3c887c30cd619242b4868909ca1b9444289d51b1e2602372c7e304461e0457485370a7235ac57746898cd6195c2f38ba91d164c322b4c1531e56139627290ed1639139632b86630f861c2c44290ed14f24c04517442b81fa03942158f2b16e615a47c284e513c115a632b86630f961e443e1870b0cd64d9c82080fb0d1232a4272cc550cae198c3e1870b26ce221401787c10e2a0c0c45282a90f9a1ce43e587910dae19ac32489f52336483413291570f024a4417682f3050608ec1bf853d065a461427285690d011a262f484f3078a4b548458c6719be31ba215c6570cc61f3439c87c30e163cac6168b7284cb4a4424f424d8cd6179c98642238cd6249207ec26508561a24126881d0cae198c3e1876d01fa2ca48998b2681fb15f432b86630f821ddc3e487a10f861c2c335864926ce32fc3c98239005e17ac82886e51f3603f46018c19111a30742b283e104462a12372c9a5135626a40a089ae849b1a2432b86630f86192412689751d560f2c592424d8afa195c33187c90f421f0c38587c10cd632fc11c83cb20a209349409288849b4d9c017866b0bd617a46008889181a30444d3856507c22a1407e82238b3e1304130932f04461b9412646899ffa30c2207c4a523090996215826507920f1c32b86630f86192420789751d562c92207d2810e16103c3fb8f9b1355103e4d487bf18150996215866b0cae103c1e286630f861a244ba8b2d04ca2c9a344c81d10ea19ac3248f90881f10ac32b80e50d121ed433187c30eda28dc9408657081e21d660d8f2f1359103e33187c30cd6179c53b840e8f6b13cc96a92810cd6195c33187c30efe1ed443a468981f610ac940866b0cae192433187c30e163e44344442b8856006446146b5a47e1ad2215c8c3078e195c445866b085642742f493fb181910ae3358c190856302a461c6571116198c3e188c311ce195c33187c30e1619ac7958c1b165a427465f8abb04720bea473c76d01f636cc5938dad1651230e445866b0cae230c60d8c0f0bd24272461c6630f8619ac2f3840f213a)))) (q (q (ReplayFast.packedGroup 6 0x41f2246c66f17ed118e65b8539195510ae65e8539195d10367dc83fd1f5d10063458ea487cb36fc82783fd20890eb63008b6d20ed0e8e300866680a742540298f7c865b0cb46d343278a860c9a1a8c5971be90d0e83394111b990cb680283fd20110c9e126907c864b0c949f98da1050e3f52192cfff06863f2217bcda11fda0ff47f242999b5e406c1fe902684ff417478a83272019099615e935a849b35d46284249804e009400042219ba241e41fe906a83730e5c3e38ef482a3054429a852712d505464b2852915a103f6262881f0752147a072c30d0f76377202ad2f70aea366a016c6551d31005e00b80551779005e0168055002e03941e585f5131d03960a8802d00aa19ac07286690f861f144af81530a4603f4295897281fb06ac0a280fd09a21c743858fef16262a645bf8b2f2532092406d923d02160dec35a4151805a005c02a80e50cea15640dc84e70cd21f3439c87c30e1619d408a81511c0249d411c8b1317621e8c7b941b98cd21f0c3cb8dc91f69054632a81151c0238bc5d582390d5d03f63cb8dc9171900b607e802d002e015433487c30eda05445869133161d05461ed8105820a2e7c7978990820b19a43e1876d22662e9a07ec017079600b602a866b1f8e179c5dc401780aa4b1c02a80170cd63f1c2f48b930fea2e5200bc0550cd6005c4968fc6802f0aa402a80fd0bbe19ac7e386690bd226343e187cb0f9a2e1c438886f16161b5c3c88739040a1e048ab839d0ab614dc23a8a2103c60b2c1798093002e1ca434e802d020a1a143ab818112ba2e5c0c18384805b19a43e186d710c200b40de40fd80aa03f4821865524ea3eca07ec05501fa21ca0a7c0bd0cc503f62f385e9173101560a880fd00aa2de432b86630f861c2c3e087150e3a053c55e93011471054607e805516f205440a981b90cea19cc79183cb1f123eea0dcc0fd00aa05445bc86570cc61f0c3ac870b197e054c0dc87cb0f2208841269301055a48344ab424d92de3cbc1028ae307960f247de8ac0844303f402a815116f2195c33187c30eb21c2c0a981b90f961e4498682212602093413280fd00aa05445bc86570cc61f0c385875903724c343e5879104424c044ab42659f36295a126c0fd16f2195c02a81510cc61f0c38583cb0f961e440a9875903724c3411093010792062c07e805516f2195c33187c30e1632fc11c87c90e9e05448288a0d14ba4334526422192de3cbc57183cb15ae0f2414c41b9957a26c4797852f183e0f2c609877100d60f242318c0482a303f402a81b916f2093432b88850cc61f0c385822102a605444f88af91f1608147cd920d19260ab49868ca5276a229c2d241518cae198c3e08715060622943e1870b1fae0544420896f1e5e2b8c1e2849f1591093632b86630f861c2c38e87c10e2a053a110c0fd00aa2de40dc80e5130a09340a98220849b261432b86630f861c743858d7d15ae3c6419241b981fa30bc07e8055157a3f5c5bc40558cae03f413286630f9a1ce43e186d716f2221411c830326da06e402a83cb049a041c8ab920d06ea0ddc1748be3058a019c3ab81810782373a126c0fd049a06e402a83cb13b214ac32b86630f861db41a8426581fa06e45bc824d00aa0f2c181865705ee26c202ac0fd16f20c0c12681b90cae09fc331936d0f861c2c02a8265020e1f82132c9f10cae198c3e1870b065a2de202acb79078a0e8c5bc83030cae198c3e08715114a1f0c38e870b0dae4db41548055125e10345fa815104c901561df8dd51d4e0dd41b98dfb030201521d1c6570cc61f0c38589f1065b05444ab427f96f209fc61742f7970a307a13fc6570cc61f0c3858151147106e60dc80fd16f2221411c86570cc61f0c385827f065a0bdc7cd920d1ae64144174835b14ae09f481286290b9e4e5c16242f785ee03f412686570cc61f0c19686750eda27641a8d13313c90cb613f81b901fa09341e486570cc61f0c3858b7926ce1f2c3c8871d06a2272c6358205081a0cb43c0435186a2195c33187cb0f2208147e787811ba614dc6258bd1117a35ac627435196f2221411c86570cc61f2c3c887c10e2a27944dd833f20a214dc29c895713ee27ac7368d6b13410bde12680fd05ee3de498686570cc61f0c3858f3885ef06e407e86570cc61f2c3c8824d05ee272c635852f040a1e040ab832d917a14dc5ee8d6b18e50bde0dc80fd0cae198c13f83c9049a1f2c3c889fd0a6a4c3414cc2051ba6062a13fc24d01fa2de40dc82a901ca088433a827f0cae198c3e08715060622943e687390f961e443e1870b0dae272c63c8c6b040a455c90681510aaa156c1be82650a7a0bda13fc0e501fa09340dc82030443195c33187c30e162de43cb87c504fe3de43d58f9b0442324a13fc6570cc61f0c3cb87c504fe272c63c852f044109fe79186570cc61f143e1870b16f24d9c07d87cb0f221e5c986862d04fe0a6496a84f30b023b7c62a42998cae198c3e187c50c9216cc3cb8221196109fe11089f0849b03f432b81b90cc61f0c3e6870b0e7209347028b78849b03f40dc824d0a56195c33187c30e1620243e587910eda1c74869931122662fa43f58ca0849b03f412685df1939093607e824d18c632243fd852d16f2195c33187cb0f221f0c385936714ee03ec3378f970fd62f8a126c0fd190603f45bc80e5022a195c29682030cc6) (ReplayFast.packedGroup 6 0x432c1f0802d0f02455c906859f0242078c143847682a316d466490cd18b1027612d83c9013a0d84460409d811a096c1e192bb0cc61f2c3c887c90e9e1f0c38e870b013a0a5c1e48151034a22bc38d80fb1bba0a5494c84c70046060490241a598da309c6268edf13d1054695d86630f921d3c435409d810602342b6825b078637741e48d5302a220a42db809d036618740d2909709fa137c26d860f240a17943408c33113506ce2b683c31bba0f246a984c51d121f8430e909709fa367c1a681390ccd027612d8d5302a20f2441485b72576198c3e5879109a2027430e881d1b3e20240fb8628813b4aec33187c90e9e20a43e587910e1a06cc230809d01f613443da81450b4d1c3638688fb159d20a695d856d0c1e1794213927910e516de1b081452576198c3e4874f0f861c2c1e484d10b6e202695d86630f921d3c57681b308c2169e95d86630f861c7494c85a70306226a2dbc5f10b6e21ac4f98bde8b4f4aec33187cb0f221f243a787c30e3a1c2c57681b308c220a494c809d035a2b6c6e98aca88c32a848308aac836711842d390cd14f90546046825b11f22024046825b07860f241b088f52576198c3e4874f0f8a19240a892bf10d6214c0d9415182a2230c3368af69013023412d880911f123ee2f88ac51dbe25a247cc3c911f2230627e805d042e230247cc3c31bba23cc00e84c9022204dc99f80f925e20d3247acfd911e70a74011480986c2023412d83c31bba4aec33187c30efe0f2414e84c700461ef47ec813701f20604479880911ea471c5688a4711d2271247ac7c90e9e1f0c3bf85f1238e2b1c8668af0901320242f88c1691e71c3457685f1148a270c474c2ef24191c363868ab691c731742f48c8884b74aec4e088e911e6096c47148f391d24aec33187c90e9e09746468c9b18ca433462448e9a576198c3e1876d138244cc47447af97c617a45ea44bb89761eba475c4bf0f5d23a64f48f2f16c1239e1f38b3091c74a243358df90e42418c4fe48d3a67e0d5a429c2410e0d1ff63fe88531b39133e4bc8b3b099e2cf218fd29f02350a961498e788547197c41282a321de0a94053831e91872bfc94443fd8a8641f483390751b9a0ff412648af97a62fe48668bde90d72ce45ba8b61219a2d22414d37123664a6491e802f01b6076c414484d877a37a203acdd51bc6131c01184df00e9023604680168f570a7400d468b945a28ac51490cd146102362b688a5011916d633585b48b4f2a1c2f88b4288c329ec5994415a16225ba18ecfdd1b9a0a2481b4317892e4b1205ec18b19a234d41fe8d38811b005c6a9808d017a0d6c1e58297071a1a2c18e42dba2f6234a05ec017011a0a5c1c68d53017a0b6c1ad86630f861db418b831d9126416a18bc9c124b244cc92b42db862e005c04682db052e354c2b683c3098a0d6c82886890cc23a2420a84df0f6a0c7407880f512ba13946c381eb1d3510561c6905b20ce089692b822507c22eea18ec29500450c5e00b808d052e0b6c6a9856d063a458c898831710d61eac2d38da325890c7600b83c3011a354c307861d258a0b14223809b00fd0b6e1548d530afa0fec20c8415083a0d6c6b08fdd201641d416d8dcc84cf14d4230423583e202a2046d051011906ce52885b314c9023600b8d530ada02340d9860f1b6106ce00b8d53011a0f2c6b0835b12021f0c3b6863903663f7480581a7050649ac81b41b39aa60f2c2e784f4811b023400b8d530b9e44c46b98da32025023600b83c3063a13146a989fb0cc61f0c38e870b010635841ad85cf115e18fc6ea838d0366137c30e9015046a02640518e09011a016c9308c3301e205d431488e3109a099a460cf9d034e498a18ec017078615b445786450c7e375418e8447014e4052457c0170ada22bc14e84c71e9d22be00b89fb0cc61f0c38e870b06b615b445781b29127106427a42b18a6a224a0d9c38d010634ac7ee8e6320b64a4c42682b100d62d247e38b9d17be4d9c0d99298915f136c7a748ab9c260dca453c7c30e3a4c3a452c23100311eae33087aa853f119430892c4834f37347ee8285267e402a0d2c1a7034a0074051829e9137273c2f88970911b17b42f78a9082572abc50b812a91173cf4895902490df326c64b886f14b52226296889a90eb180483b8d6121f21702439c6630f861d64944866f13462ac44498bde90df358c572486b8ada1eaa430cdf1007d214e3fe8da9050636e2420c57319ad20be15a940909ad20765048a051416337c4a2480995724a3455b48018b9a188a3fdcc7b105d1fc63f889d1097e274a3fbc2430ab11fc625e84bb13bd1fbe291852d148d1fae336866f15511f8e9318f9c84e709cc62d47e18c7a0b7c03b47c7991632641f08c468f7719bc3358bfa8f6b508c96a47aba3621fc238ace390e2901de75c80770a351dc62ae85108edf141c4f68729897a321a35ac2090d691c5663e85f115f91b967608d648d6b24ac10089b28d17213492c9257099e0a32344d2df241e17922b4c56911e91a067649213100a25749d446738336146a2a6c6250a99199e86d84e48ccb426476146098016146a2fac1970996111428f45d78cda2ed22cecdd921260ff48474569840a24aa2acc64b23ed08de1f993b325be029c11b4511a05a1792046cda3205a0232273c5391969127e2a1849e89cb3e8c28d449f8856)) (q (ReplayFast.packedGroup 6 0x1f762b68db086bb192c1ae478b8f1622f23dac65f1b3e221a340c4270e09199e2918a528b63131437384368b3f2dc422644b38a56327a1a9c6410c8a0d4a21bc3bf1bc50ff67328f4683e34b0c6d892c91b0e07c46bc427384e6332a1d1c1371aed0da62968c84869f14bc2cf42e38a562b92144c52b16ad0a1e37a815280ab0c3402a4243874641da0f2c2950fd5071e3f481a7852a131a0a7d0691cb20d3a093c19500af043c8c94013802e004c14b8105002615f402b8621024d015e1ad8013020a005c2be8127052a18749e184371ab2358417e807b0846095481a82fb00ae178c94f8f3d0ca2229c3314127a4b61522009c105002e004c25784b3034e053c3108615024e0d7c02f8dd120760d7c2be82591fbe0a2414341278dea12ac2a38126834f053c1c6857d06b6096482f8fdf2526090c143414f802612bc2be80170c2217442b990771b62151a093c5e5102a379c0e3888e8027069c08280170afa0d6c093814f0026174430087f3053a1bd46f49077153a017c0f24013829e049c1ad8105002e069c37a80130b6209f61df8476829f049c0828017034e0ee423b8a9d24da053c3008800829f041400b84770afa09641ad8a9d05c6015c9368666824f15f41ad8105002e069c37a814f024e1744009905f08ee09647ef80210fe60a6c13e86030c2e379c81d90251f420e5c7aa4013a0f23f4454e8d4924da420c311855100263e82093c105002e069c093814f8c0241dc3da8815086e379a093c3c5020a005c37a87f70d0215f40a787c310523bbc0fc812683cb13f488983fc834f15f40d38369002e0d6c40e81e5087a11b483b93970ba21f7240ec35b103a053a333c629050d069e1e2835b034e053c3e180170ae618042e68db10ccd069e1ad814f0f861e5c1c6857d034e417c5dd8fbf20b1069e2be8259083210747ee81a71d1d20761c685431052207482e4829a7a23f5c7b6481da04615f47df92931f8e3f5c40e46678afa0e347e0866688231c2c38e84108deb4b2c32086f4903b1f0c38e852316222c6c8698b2a8f6b071c3da46678cce1fde56f8fd716991fae5bb8882838f064c08781c68fbb08dc11047b58fe623ca37ac43d1b623d8c7a481868de3426423646b180420952208c71b08223e6223bc29d1bd1103e2f787f6847f395c2cb8e70820b08fc08283b1852e005a082c23f020a103c32590231f6e183423b86b1040a1bd432b888506063a8c331857f06ee1f0c3788bf10e3a12fc1d846f5840a2ed45c18cdd0306495c22d46b1933643b44d1447798562e3c4da8bcd03064a3492b87dc881f005c14b8e2f0cc61f0c38e8b3116d62c844c48ac3162d041611f8477002e0a5c21e907713f6198c3e187cb0dae1c743c88105098a4ab49648537030207c484c846d00ce103c94c8bcd0eae268a207cb310f022622082c01708ee10f483b89fb0cc61f0c3b6871d047e0a5c0828b211662434c58b4105881e04146d990d311d904164c78104881f308447391728763495c5f683b113d10dfe2af86f4847f005c23b864b0d02198c3e187cb0f9a1c2c3c887390fd61ac44b88abf15162a7c4218845241a455c102852f233636cc442830305960dfc306802f0afe08fc33883c50de22b2c57687810ab6130429e840e8d63198c3e187970afa17bc3da86b1101313141e28d4e8fd71fac1fbc5ef07ee14ac30647eb95ca25c47978a8a8d03195c3408e2e8f6b198c7eb87c312fe3f5c536866d16d51dc67678f0e8d63131421e8dd7003a1dc42c046819fae2a7a333c64b0f2622b457a824b0fd5169e291852f12d509760d9866718fa169c33381b3138e30c45b98e5b01f61ed432a92890cc618c433587cb0f2209747ba93b513e2215c76f92d5127613cc629425d8366199c2d389c718621ed432a92890cda09744fa8cb50cce06cc4e385a7091a0a5c1028afd0b4a37ac5e090468b4f06cc2d386b10405169e0d986670cea30c434089f50f6a09745fb86550cc61f0c385871b01f61f2c3c8877f0b4e08147f18dd3196a3e3462a47b58cce06cc65446818cce06cc5b9425d84ba325a333c6810cce3f2c5db860c8e1b14bc30646818b6e179c64186810d6306cc14b87148d0316dc3408bdf24f219bc53b8c6c8d0316dc33389cf0b6e19d460b85ef0b6e2f7c5c08205116a22cc331920d0f861f2c3e6870b0f221ce4a09839b18da0dec1bc85a50ab614f472546678b6e2d222ffc1071c7903fe07f93708b6f14b42a645358ae6366a23bc5350b6e2e7423b8b488a6b153429a85ed0b6e3f2c4c445b794a22edc2a6c5ed0a9a17fa2dacb570bf62d222d3c9f5127a38445fb459f8a5a42821ddc6b103dd003e1dd800e88ef091c4424461856e152a1d1d11307450fde7eb8b56850f284c5348fd7143909764fa906316e5049e3bf876d0f2e21bc1fb8127196a0e0c57b425b88860f620fbc4c51b3506ce828808c813b368c728408d83660f2404e81b304ba07dc69e8d730b9e08c4046825b0c76190c99f8211026e41a41ab425b8462190c3208d3d0b9e064c789821186c23e7a0fbc1b3079206cc04e88a504ba054c6b986430c7607dc1b6886083ef19a41088fd28367006404e41a5861a2ecc1b9415186c241fa04ec25b0792027495d86630f961e440d292790f9a1ce43e487a10e9e1f0c3248151190631fc60b88b3116a273c62082230aca) (q (ReplayFast.packedGroup 6 0x11d403880ab0d4e1eca066c06f201215447c180cf1ff2025c04c809b1a8e393c0648da708ea01c41d08455019a077c350869d0e861cec3b0853908590336037900908aa01c4055809905520aac7e192970ba610ba060c451074501c6805807101363da2038c3fb00de4024055832d200a032c06080c9007211cc7fc8e4f1f06403c03080710d3e033480882cd0d5607440e98f531b7a3bda066c0cb1ff200e4037900908e603247c180c11c9e0184038869d2122400c39d80cd01a6403406890070eaa14046a540d181963fe40648f830182393c030909101a2400a069c06f201203242a88f8281a3178417283b50b424eb2066c06f2012114422a83a3200d01c6066845108aa401c1d48071079a137c74f40cd905a3a7c0b4912880e30a243b5858d1f8501be0378615202101be8058f1b200a12040698ff9059a03346d38033018e393c012806101a23e0c0558097082612cc6ef86ab0d2a1a7c0378071213e01340a283d321ba3a7a038c025281a16341448253055201c46ab84511d3e137c1ea406f80c2369c01987530e021aac34f80251ff218a47e1806f213d12ce0688f8303ae361c8064289879e48d4228882d1d3d064671d901d07b60644259865d1fae0a222b8c5cf00310aee89a8d62829b0bbc12086750f861f3437c870b029a0aea171d34106ea20ba145c28b1b620a54321863b1bf906460c88e3a841f22440e5419189660b8c107901d00f615c411c8549032219d42ba4191a18e10d40c88d588ae319a487485708aeb2d347e586668ae319d42c3452b8e361c248d383050a920ba41b58add030207e470a430780161754011428b832a1334964420fa03a0f6c32e4191a03a01ec0c88e150396484c1078b77023105369a38321060e0bbc39c86f723860a2c0a6852b0e81145e451929b0e110abe0b88216837b0abc0de86d90db6329c8a0873706420ab41ce44dd85260a740a944d98c9e19bc33b872324790a8632682a0895312a421144cf89524f0a22cc64f269d115e1e38d9887ab16341ea42f19332041c5d2423d8d46115c22c847b00ca02bc6ab820d047a0bc487244b58a02150a258c2d309061cb49cf444da39e2292224ca9309f9111e79d8afc881b1db438585330bfd10061778400880b197c73d830d24b9100612087b7242e27ca1dbc4e91e69089e59c91b317a5014e02983a9044e11342238d53014e026c24893d90c45089e02982270c460e8e1d48d828547093c011425fa512198c3e1870b0eda097c5bc85e9099d097e18d91b30c6e134c3d7424981b2386a116c249009d089e12f82270ff20ea4151904b04590bd610289fe858710346cb42a3a632097e2c783a91aa611242b882270a2e1fe46a9809b058637dc03f8de505fd089e12f82270b1d097e2b683b6844f0ea46e7931880a738cc24293a900a6097c11382a305ea368c31e851b1aa6066c73b8291239d0bd61418e328547354c2b68281050b08a401f42279c66089c6a98053090a4ea42b68283001607fc28d42838452354a116c2290045089e12f84b51c66354c24293a900a618f411384050459089e1138da30ce61d1a12fce331aa612149d480530ada4b6c4149191096e13144ae80cd03fe097c1138da31b6a03a40778d670676376a12fce330ada354c24293a925b61314029895d03fe0ea489087d90ca212dc06980cd018e13448c8882904723dbc6d18db51bee035c07484fd262e0514154825f04eb47d42008ea51aa200ac9238d5684bf29d433487c90e9e1a2c09d8a1c845b1f6433041ff8c8e08b407a8da280a7426404b81eb03ea1b24856841708260f24310861501463dbc0ff835b1a8209ec02941ff82fa3e7a0c3cfdb1b964024832907b050a097a0b2c03900ca11e48d2414f85920a0c6ad406f81760aac90881ff05e901660a2820111e1015657091d5169d003e26c80170cbe136400b8165001e0154262806f25aa0db426286e7013a15d46d181871ada39642e3405589b2059433487c30f2e1fbc6e4860d0bda320a007c1150226136400b84dd00aa0d84373805909ba136400b81150afa05941b086e7001e137c07d85cd0c360f3c1d38343187a18346408fcb0f3e28fa02cc01700b2053a007c115001e01720b2c4d902ca131400b82a302ca136400b85b10c8615d433e83a31c3e13f20b2c2750aba19f40b282fb047245e4334416589b205942f78dc082cb05946e48585141e2de213ac275077e366c00942a3877e366a13ac4d90c8a1a3400984c704ea12c41e282a2896312c48f742a3a786054c151468d8c8a12bc71a84c700264a9413a861100e51366346829d0ae6136432f830d1cfd1fbe9dc91f90fdd1a3626c907707521a3432f85731082377474481249083197c43582428d1b180483b843b0d1a21ac6cf85350b9a2102435c573052a39e2346d077087615cc300868d1cf113664358601075a358400985c110ea13641af886f880e41fa435c5cd0afa004c7429076908318f442041258b9a049432f887489cf139c6544861887a41da42dc5c90759215e32691ba90a7092c182923a908b1afc39f84e908fe49bc6e3482f85de20ba421c85b06e520a604c9250903b34fc8e2408d879602321a9c63d06a50ffe10283fe830f02749818186902b1a0c01141af835e3cc2400c66d1c0d094632f85c920a2094478547f79d9e11b23f5c3cb0365) (ReplayFast.packedGroup 6 0xf041dc83bf236213d431180b925e619846d285af031902e631192f70ba102ce28f8293001502b6056843901630a4c01140ad815610e421a801d279237da055c29707b2360428e851909963fac6fd40939e9211b41478ece810b0a3c2544071815e02c47c9406f878e06ca036c18106ea4eea028c2610029013e02984cd00ed01064f383e1137900d603d820e804f366c9d14025802e0d6c146905e802b402c060900b008200547c18109200a00547c180251dee009c01a84e9201a402c0b782130356487c00a8f831c9e02cc056403986de41a201ac051200e401477b80350ec20fec0ee8026806b034c74f80cd0e8a447409880e121e20c8c7a983952005009e77b900500a2401c0698e9f019a369c0138035009e00e43b0404f81a20cb201acda7006a3bdc80280151f0613a480681eb009e4264196404f81a63a7c0138051200e401423c80cd00da402405c8765009d01b600a844f1f0500e63a28749223a1a6c0428d92806b3bdc01a80d1201100d62288051200e00547c1802508aa393c36a80810d7606ac7a980350172369c883900a806b07640698e9f01b2401400a8f8300a2401c01a86c10d861b3c0b28189058e141480681eb1a8e125c80882cd057e3fe201ac49b01a63a7c06c8051200e401423c8039002a3e0c03280cd1b8e403480581eb220e369c1968027009e0a24348401580e202ac03881f901a63a7c06680df002a0fec01a8ef701b201b456686c10d6e402c87e8da702ea009c08584d109fd01b627480ce806b00541fd8051200e01c423d81d700ca034c74f80cd21fa369c01380b5006a3d4c0f6900f1e3601b4802850107421cbc049909f02ca14e43a183ed0b2201ba049c025058e02a4245901105a60dbc801406d802a43f46d3900f006a3d4c05a803300a2401c038847b03ae019478d900501260f8403691b70f0e18442fe9010812743f480780351ea601b4028900721fa369c05a803300e211ec0eb80650d661e242a0406d83da009416380a90916404416682e4806b369c05a80d31d3e009c01980df00a2401c038847b03ae01940668505089619ec36986cd0d46024c36f82c7041a0bb47fc861f0bb2077c154806d1c9d005680580db1ea600540f680352686369a01ac051200e01c423d80d31d3e03340128033004e02d402786910e7e1cec02282c70152122c2439011200a0e843b08ee10a7217dc218401580e2034c74f80cd1dee00546d38027016a013c3488845019d0056805841303f2014480380151c9e11ac01a8c4c81b7402c0388051200e034c74f80cd01b6141416e867b1b4e1b4487d86c302ba3bdc6e380ce81bf034c1c58e9e80e3402c8068d6d018201c406881db01be0cb20acc2f921221c0206fd3971c9d01c680680c101a63a7c066802502b2369c01380b5009e1a4c34f8071091212dc228846b070101c606680d31d3e40340ac8da7004e02d4027869b0ed21a4434a8d6d200a40240ed8e4f00e23bdc0e9817880e340340ed8e4f201203046268d6d200a01448038479074203340698e9f02b2369c01380b5009e1a4439f83e90cb21a6c3b48695007201940128d091a1605e40e8807103aa3d4c80180ef25e6338c1a490112362164c011821f0cf2037406f877b098505e6028900708f200e4032875304a63fe40bc84a683bb009402d41db81a63a7c0da80ac82f3114499140b382de35a2028d00b01a63a7c06681dd1c9e076c8028051201202b405981b503623e0c7a991071b4e0cb4116869103ce3bdc422817883cf03bc210405180a2402a0eed00b01820094234807f07520f342ef86c682f3085480640ada01602b40acc0250836016a056d00901a63a7c01580cd1b4e05e43a880ad0d22114422a86cd200e076c80281dd201a1fe47d68f530a0219ec0ac8f8283bb03342a888451f06042477b41db880e444a0bcc3fb065a010680787d30b5a168c1d384f509fa136c020864680a31194028415981a63a7c0d880db0d221b340c4802503ba076c8069003091e3612084c10902b2402a084c1e7004a086a00ac0d31d3e06d401580cd1dee036400a86b902161344805841f09e900d677b80d321f63c6c0bc90050aa63ba200ac01501a63a7c01286a1105a114420b86c91d7a3bca00ac1d301a63a7c06c8035036a00ac03280cd004a34246858acd0d821b0c88e869f0d6e1b84416810b021211442688417079a3af41cf900d047a00521c5c1ab036a1c9c7274051890a00940284381905a393a1a0c0bb23e50b9630f8ff88513076406686bf0d9a1d4c8c59305058e0e0419183630716400a056c751015a4952069c0d32015094e012800d05964044671900281a7030406941dfa3823cf202fc16900bd01be2e8861f00dd034e84484df2015034630d900e819f3c6c80240cd828a033427e900a819b402c060c419201d02ae2a8900880e307540e9900306823bda037c58d0c5100966c38025200a026c7b4900a804b025c04c809b00de402480685511f06351c72780c91b4e00940678ff9201601c4066900701561144060901107520b340688703281a18a42c68419079d03467fc82a905563f0c72f896c8157033480380970132026c03790090aa23e0c6a38e4f0192369c0678ff908ea02ac15482ab1f861ab494b90110ba60b343ed92250ecd02ae04b8099013601bc80485511f06351c72780c91b4e))))) (q (q (q (ReplayFast.packedGroup 6 0xac642e8d7f10fd0a1e3bf871d00c6019414382bf1afe0ac215fc77f0e3a21ec6bf8286857720d43bf870b0df2018c032806104720ae418d86750bd617c431b888110f21434750843d10f90ac6942887c850f018c0328286854306ec4034289906220e40dd83db10050a1e42a928510b1098614b887883a30db409f41c785aa17620d4ce250b2e237c714415791aa055c03087ad01c1055e03280611ce904a62d58be0801f16dc129801315b6003c00b857d052e24bc00780130afa005c9168d951b46223c2f285f302520dfc60b815717b643b45cd415783a20982094cc0d17ae43b45ca400f801e055c0c881290026094c9c787c303522acc1358ab48353004c0d487f5181506a600b85ed04d606a414b8bc4835311645934157801e004c60b800f271e1f043bb81050252003c00b825302ae095c1d88a8f15724a3466e92a3030207e48a8890482af17b4094800f035219bc5e64129801e2e2c009801704a62adc60685ed0a5a0a5c0ab8bc6801f005c129800f0252071c14b8a94838f04a40098105002e0984007825726ca0a1c08280170026071c1448b971232082466e42898bda175c53b42878026094c5488a97111a19b40d44129802e003c14b81291fce1f043bb87c30e16041400b8261001e095c0098253050e06049468af6850f095c14e9193041e03ec9519367150504a6094825315d904a61d8800f801e2fb40078baf0cde0a1c2f686490a5a19dc39190d2801f0a1c2f6800f0cde06a2007c2870bda098400b810504a614b47f387cb0f9a1e4439c800f10d2219c54681c7122a08249588b070b4a12742518fcb22be0e7429f8e2c801f0a1c29685ed020a098400b825316de04a4082800f155904a60e3835f12422d8c0948cef14ed0a1e08282610026005c129828705120a845be8aa3038e0d7c5b1891d119e04a420c8f16854345ac3e18013173a1c74869428784c2004c00b810504a60a1c144cb95159e2f5c0e38377272a24c2143c2610026005c0828253001e2b545ed8b9b038e0c24499426b8caa4ae445042618322153400986690f861db40c88c65226631b2129cfd704a60fdc007856316e9094e1298fd71311096e2be825884af13142fa8dd50091094e2f7870c829f27341028c14817708a416240b5816a02ec6e140b7816e0b24892814e848b28ec102895882030404748423f8d6a15a211ec55f081d00de01b8f36845b1f4c673421f93f2041c64d41cd8aae07e40e680672709086e68a90d4842b28e4102895684030804472820512090806104820112c506b67cc81ad0e35084e1e086b0801b075c241800c841f025475d420da58a0e3402941e79c7a03ec17d82392275077e04a84fc83bb0aec26b41db8bda14b41c841d5887a333c96141d38f2e091c8b041d1801e04120dfc4c526aa4af40cb81bf07522da414b9192837f1e8c14340d381a63b62050c149014106360ea83408313195472a418386223c4a0bcc48f04b505be2f882b082cb15dc71540c18ca603020acc01d1e51000e305800282631924343412598b626fc7978c48809f0a4414a9077052e172496d8d91009e0492084c66b1f2103b61e0881481c308fc740409589e602544a140df8ac2156204ac3c909e6025449e40d380f2091204ac4f3078a034c12e8239012a23dc49985ed124d034e1e284f3001e24fc95d89330abe17b4489920b11fd034626292cc819f399400b40cd820e0a82062c30d1155030632c8cae817317c439e404192b201043fe40ab8306145a03cc0ab077e01e426283cb078a011c6ea82871ad602e415b8664815701e414380ab087a03047a4829b1d9e3b0a055c0cf019a034401083d1095e02ac2bb80b900f20a1c06940ab819e034401083d1019a031405540d388da1dd466140c587ae02e42578079050e11b466180c50136188c901822f0b86361c95540d180f203446d1809d1e9201e4143866481a300744cb40cf819a01e464a83c707823754067826b1e821a92067c079239d033630d80cd08da01e414391af0c1e187405583d7032203440608e510a3212e431e8641112608bc11485c701be0f1c07680cf01a6332a067c1912576198c3e1876d019e1e4c3068e1881bf064419280db2576198c3e1876d09a6296a06dcccb14be0f8452040d38f0603b457d90c3198d033e0c884d31e4d033621e80b9819e0f62055c0d301820f64069904b013a0c4c06080b9019a186c307861d00f20a1c28e851908da330c31e92210136224c06d836f104a08a405540db881209ba055c7fd2156406c84d8fab208a423423e80370155034e05c80d180f2033c7a4861b050e06fc66140cd8c3601e414391af21fe11b421e8d8707b102e603c8287017246bc87e846d087a03341ec40b980f202e4066c2871b0e01f406680cf887a10d421c85152792373a066cf490de102e603c80c1104a02e2060c43d053a394205cc0b9032201e41438259019a18f432080c1095e002c14e83d908da330c22f809b0c4616649018efd1426170c7b480cf1f8e3fcc1569054819f299c4ac8a1b0b2a2962060c2570fa60302066d2c32175030627a90a88173412c03c91cf0d4902ce824901f1e4a3ebc84783df1bc102b66a68a6915fa09045b940ab80ca0562049c2f5186d01e605680930166067c03d80ab0a263d2403c8219052e0a4c147803906e20afc6bc80231d9e) (ReplayFast.packedGroup 6 0x404073822919fe4bc469941019a0a340c67a811319d1039e11486ad1a5e4bc467d409f9a5a34043568d24812300340eb81b5009a1544349869f105a14b4829802b235a024402180e70c3234b2048c1d7036a02bc0268811005646b41cc87350ef21c5c399876d0df219b4225800d0aa21a4c34f882d0a5a414c35b86910f0a462435f81010252027c0488d310c3234ca04fc6bf036a00ac06c8acd2266042a048c0010c6218bc312866d06560ad413693db0122150427883e107c6027c06b8135066a503a09accf30c3233c2094c6bf1a3233dc1ca8323066a092467641018c6218941948249002a040468f8ced1a3233dc089c33502be07cc837410185520b5c08040159a0e343c30c8d12801b00040eb81b5009a1544349869f105a14b482986b70d221afc408802b235a1a5415480330906003409982c705a20b4c1cc80630e6a19b431286310e2e112c1948249002a04046888d0d19d6057c8ef410182020ccc11792f1237a33da080cd190bb234c200ac0151a4633e411792f080c70e6439c813500c60432073cd17043502861d78d828087075c0da80af009a1a4c34f882d0a5a414c34886cd102200ac8d680330a6e349c69480430f721d6c05080cb808a1172050c52d1a52349c15481f905d63c8486a82cf06fa0de400a80a1243608bc7888f61217207b4077837102860d2c6fe40439a52349c02686930d3e414c0da881103ae00ac8d682a90a9e0fec06582eb21aa010c16782d3002a41ec3018824819700040268691006602bc01581d7213e011423f906d22264192021c3fb00860b3c169801520f608bc91881290441032602e80c902d241fa064c05b00ba05140648fa1019640ec9cb8e671d6e039c0d08d570d461b8c0c6905f02023c5c93b8323153904060ae907e81cf40ec73382a90556473c7ef40c389f23aca028cbad00a2297a05ac4890469021e1b08064810303ec01a407d82a601c62b6844c80cb047410b823f0201018e326924c80c310ac8188cca808f09342a190c4801302d40388e428003238400087c30011000600088e10013198c32a88c480032194000871d10250006000826111c206ec3ac86f900ca018400481b3008e1ba441b85ed0e3d011e3ac806500c220f43a588b080131c2c37c826504720c8418d8cbf01f60c048b480090786011c03180810106030c1ee9193077611da031c58d07920f0c0328061059239d473e8e67222635040ab833b1db5011e43882bf1065002641e82bf1161000613081bb00020f2c12c400183760efc38581bb050a098438e8d7f0efe1b5c3cb82650ba6018c0328061050e18d431b8303053a131c00483cb078a011c03e8001063216147248e23118e17841b7850f1c9a12c4723407d84ca0a741e584c700c6019403e84691d1a0c647a6400984ca0a7401183030012021c031806501f6044c07480e70642051c0e191af196611a47a2867f1af63d640a5812e828f099414e802301d21ef40318061028e389c2f085e306be38c473c929f11aa0cec0d4428783760f2c130828680fb099414e802308d247641e2939b06de064c077807d235e117c144809b0a6a0fcc150863b11a50a86132889900ca17946c3860f000a415a144c89911c2004c948880e850f2384385831b11a23f5c40c4285877e3752130c29704c906ee38e8265050a06ec166828503760a24130823910ca099414b871d0e161e5c18d915b0561098638e826504c20a841328297050d0a86132806500c210f414b8865054201ec2a4925f27850a260dd871d05120994130c8511afe0982144c3db04ca0a5c150886483770b54144823905ba06ec03280630efe4a1411c871d0df2226403082b305de206c411882b1afe01e415d42dd8df22264030883905660bbc41342d58df2226403088d105aa20e49bf882685ab234437c889900c206ec374937f103506ee41b883100ca018c3bf928510761c7436b826500c235fc0dd88350dea200a144c6d711c2018c03081b305121be444c806105aa2154553882685ab1c744328d7f00ca018c3bf928511c206cc132856d0dae226445282d500f24a4440542d585422122142c7cd0e722384228828505aa0b7417281b311a10b9603280630efe4a1438e870b0df21b5c44c806104720afc41d8831197e35fc0dd8321106620d4763880285bb114438e82e504720b72172c26511c206cc17242dd8e3a1c2c13282dd05ea32fc6bf829710d10bd638e82651132211c869829710910b7643288e105aa018c38e870b0dae09940308d7f1c8a06ec18d830105ba0b9614b82b085bb0994127829712420a1c4038eff1b22006216ac4510e3a1be413288e1117206cc11c82bf10720b3642a8d7f052e21ea15fc06124890a163ac82bf117d099613288e111b60a1494a426591b6238413282859e961e9a132c2cd11aa099446888e1002e197c03280610ad641442e485bf230e0c34142859f1cea0b0494b42858ad6414447080170cbe0c34142426591c20b3446a806300ca099431386330c6a198c3e1870b0e3a1dfc46883cb20a2064411c850d06d60c6c42c80791091099616688d500ca17742f988d111c2005c82885c91a823c6c1328622859b238444c80650ca6159433185db11a21f0c2f486d7116a0f6c9488816859301940308d831ce90afe03280610bda4b42150c71d0dae018c0308d7f0541)) (q (ReplayFast.packedGroup 6 0xf0c2638543054645541b080d7026e04441fe8be124e205141e483cb01f211bc3018ec90916016c03f81ef1ade09d45218a75058616743a682150122118c004802d1e120284800411b801a183c127814b052e046c1fe92031a7a101208dc00d0c1e0d840a5807f0c2a08e415480a51d92044c0b38d3d0346046c02d84f51d064eea0b3c497092a04dc8988165064609a49e8816702d600ea0b3c42502ce059413493d1191e38fa0b2c1910fe2134c3b987cb0cd227fa0a5c61501da0ff424882c108d90036307824f04720aa41b08145029613441e483c3098e0f2c2a1932500b6377415187bd00fe035c09b80f90c2a10fc99f8f711bda0d5c13a865114860b0c3a6824527a2118c09d800d1459052e11c814b02af19a43e1876d0e16005427b93de8297005464f8bff13fe2dec04983ea82930f6c0e841478cda494a09ac193027d044e08987c30cd2327a089c2970e4232740c88c650bd21e4c3278b5680a302fc23a8050821b179c22c403786b600da073ca01140625140458a06801b32e44ed83e1001a39c206cc0db02aa428a057ca6314e2297c52780db09d9015603c80ae809f01e401586690f9a1ce43e1876d0e16096412e805501b2013c58a80fb015a0c8202ac25904ba4d041ba86690f9a1ce41298055181e135c52440558cd21f0c3b685310be2015460d82e314a9013e53f8a8104d629f2015c1130ad6197c18686470056043414984c68057013c015825081b32acc55a88a1156d00ae089856b0cbe0c34323804f01ce0a4c01f84f5259a0064092802b13d23cbc646402b8a8606441ed831f061a191c25c83630cd21f043bb87c30efe0c8c32a802b0a7213bc766850901b2076449b8181028a4eec09683e706ea1b049c986cf2435044e089813482872f54797899c826b2b4c09480e7026719a43e1870b026346cc4944129809e09443f5824f1cf5044e0278018821b0944027c3c9032215ac08680e700de093c1e486690f861c2c11c831b060218dc31883c70cbe1db43248793009e134c471803f18be380c0c4845318c9013e08683c9078e013a086d1cf00dd039e07383c90ad6039c3f5865f0b920f0c78581f727a2150c8629083065e3b6a073c66903221f0c3b680e682030d8401340e796c244cc5ab40dd8cd21f0c32487930cda0052010c30d1bf6008401f40cb870a1cac02840af84b20972000c001230902860008c56813f00048cc409180021baa047c0010d51018e00086aa80a300048db404d800245d2013c56b046215ac2e5805100e6009c835816500c60132013c0510b96009c6a940638b96001c6e8806320e6124422b406387f616447708745223a0a042e5856b0cbe45546c8832301ae03cc07b929f1e2e3d9c75b81d9029204b2013c5cb0ad601cc0038dd104ee05941fd865f077a009c6c880f301ee4a7c78b8f671d6e350c8e8814905521f3c73340518b9621ba026c5cb10de3502022c0c92839010e100825311dd00de0288cca806b3f449e44033806a1a3c7004015997a00465b5803715ee00447eb8cb48023004401b8af7006631441e483c71922420400a4011802232d42ef8c9103221fd46514037802232d401b8c9100860f6c79789ee8087004465a81b30472010c7fa8bf08087004465a81b3047200dc8a48c77052e451465d85e9026100de0088cb500660f246284011811e00cc62880111922452c1e28c768067299465e86690f861e5c385802b196a2dac12391b307061f9c5f88af7052e32ea015ccbd0cd22dac3e5879107f630ac00c89ef1e5e3b7c64883cb18ed005626889ef1b6e0332008ca6516d6091c65e8f430c6e1fb2006c00d03ae06d4057804d0aa21a4c34f882d0a5a414c35b8691102200ac8d6803300220aac1758045002a215c3ad845c802b042c08680dd0c9e4de405c40118aa2004402186190c2240ea008c02b036a075c8d68811009a1a4c35b869f105a414c296800d00c6154434882a9002a18640088d370f721d6c01b82cf01ce409a01bc033015e032a008c037002212547b44011836a204415486190aa2184c07390a520560044798403782be23fa00ac0150002075c0da80af009a1a44366802b235a486c33d83790a76427a00ac001009a1a4c34f882d08a2075c05786910066019c0fc80fb002a0b3c01b8d5f008a11fc29e8091013e057c1a381c51195027e82280a12099024678180a11e0100560eb81b5009a154434886bf10220aa401591ad002a11fc29e8acd0122027c19190df1ea24bcc77a401583ae06d402685510d261a7c41684510d221afc40882a9005646b40fc80fb02660df41248113002a3ffc783833925e5005608080150c2a3c12089c067038a3b547ae8f510672057c481409f8226027c7a890291eb5044e7ff8f07045e0ce46dd409f813e04061a381b8813f12541178d9f1b7616ec1b8833b274d02468228ffb1e023d5c00ac33902be41c2006c00d03ae06d4057804d0aa21a4439d802b10220aa4336866b08960244934809f022633dc0808015104a178468e847b08620e7c1d094151a3504063378725059e357c1c2810119d9044e33787250c3233f40738d0f059e357c1c2813502030c8c97940e7904a08bc3008be0813f0aa469081c71a750246000866d089600340da804d03ae02bc34886bf10220aa401591ad0066024415582eb213e011429e8acd013e) (q (ReplayFast.packedGroup 6 0x38249048ded215d00860168683000e00342b585bf054d00360038017071a0a34016835b20bd0026003802d0d06002405182a680130024003802d0d0645642a1854b2132029c24984971682052413d800d0c8218ec27290db06ae0092006c02d2132152c24b86230d06001c0538493168209ec2a18149091e00ec6c380090552163c01f82392382002c328866108da13944aa832321b600341e481910042332c74b81af1b1a038422a814e804335c412f400d864608e46b8805b001a19a43e187cb0f22036c09d8889016e3f1c5e185e91795003662d82c3029e12840d7400980120d84016844920fd002601d85431b0e00b4321858f0472001c004800d00b600840fa924321320884069402182fa39bc0ba400d9a7a03ac0788b5280130024140835a8013016c0a4835b066237741e180d8800f008401680090a8600ec003800d007200d4230849702920d844318fa11f3e41fc02c81de806b00242a18021005a1a0c321830d062a163c00b80351b460a8c09183c3010d001e00380088043002401d8020800f00f432183151a7a001a01ec2b708c24264249849716824cfa01dc1eb1b0e150c0a48218804300242a180211a7a0c54266819f056e139201ccd550b82125c23040218012150c03c8d871d7a00b4068803902f2125c57986230a3e44040cf8df1033e00b42c782a30786442406c84f502fe4bcc19e8335004100e62a180d11b32333a006c02d0926118431f83151a7a3c2c3e94009805a00342c78009000e00e4785865f06b6005c15e80c9008100e60068009005a00e401d803d0786446a01ec02d0b1e373c6ea82a301ee3d3a01dc039005a00243e983d90d0600ec147839280773f4401e4039801200b400683d9061a00ec01c83c323620cdc8734039805a163c151838707120c3434182c100721fdc89884c7249616e407c84df20fd00ee191802d00121f4c00680070b1e0f6434182a92776006414782bd058200dc7b580c5069a194402f82a301d206643fb80d706c2051401b914522620d3c2688e0d055e05cc13a80af1486192433180b300761f0c9e884630f260f844a78a450f7e297202fc01f04263a4c0d14007a67e3584016858f000e1a0c186865f0056455473d84051bfa4a7c07b80f307b60dcc8c6817b00c90026016800d0b1e1a0c1de800900be373c69e8dd501ee4cfc8aa8d6080bf3f348b8918d004d00260168683001200de825809c801300dc016800d0012181c1e483c707f60f64154805f00e63c6c20580610cbe00ac013831f018a10ac043833502ee051436a876280e701cc030c01706b6127a02fcf69083617040398617002e0d6c020d41d14e900de006800907b23604016858f1a7a0b041478683109a181c01b8097071240d4067835b0892127a01bc607072603540804009805a00342c78683001234f44268193051e0b040e481cb02c207a40878e77233e11242754009805a00341de83d90d0600dc0048fd107f20a3c1c9803d9eca046a004c02d07b21a0c69e8009033e3aba004c00d006e0e1c1c48e771a7a0c34016858f007a1b1432380f7103a0024311403d805a00342c783c9078e044c1c383891cee1a0c19b830d047200e415e82c10c464eb40b28041023e09a49e84037805a0ef42c786831b9e37ec01e8d3d1baa0a3c15e80f70332191c73b86610c460d34004d3ad0011003631d856f001a017c2b586410c860a3c01b823300c20dcc69e819f018a03a407783c908560d6c5bd827f05e23ad201bc05f0c860034147856b0ade18ec3208233006e018600b8dfb018900de016868319960fd401e8dfb06ae10ac1ad80371d3a316a02fc643001a04d41b9400d80c23f44052809b0c820f640168519018e185c245849500fe006410c811d001a10ac62d874d218a13d402f815d02e63a6a006c02d023a048427a800d0fd504860168588823b13f47bd407f8c8214647e8809b005a1a0c1e38d3d023a10ac2c582c5007201fc0c183c909f2431208ec58b0365031e32083d90a3201847e88323014a026c05383750c8615ac01682a9018e1f4c24383c71a7a188c1748121047220748e080ef032603a410c83c902263a5408e803b27a20c2c37689b4823b0d3c8a2811c824345140d983c911b23a5408ecc3702224352063c09b0932188425684ab0032162c03f82c480c3190c2b5863b0c820f640169203274e146408d8d590c46018473280c70b160b12030c01700c1046e90180970712033c030d0d100c1044664285e91999036e3248d7124ce2de48f1879281b313d449c40d3989a316c7f387c30e16089a061c7cb0f221f0c38591b3179a02de5e98bdf1dbe268a016c58d005902861b0811d0185024603c80d307b210cc15b8544808338247648dff043239ac421402d98ea00b41ed8727014202442e793970b920aa4307861d267e0f2c0c8832300821f4c1928a4314ea296c14c82f707ca4aec3fa80b702420d4465540a1805a11a480940918b9e4e5c30e85c9267e00b42e78041002e0c9453a4041879613d2016c5cf0b92186c307861d00320b1499f939703661f4c6658041005a024431487fd055e070405083e1040a301a050c205184902460aa824501b6061c1578fa8805b0c9406c400d8c2e0f0c1278009098e377415187bd22aa04dc07c8be103de0d32004c5f30646093c154860f001a0d8c186811b09a2) (ReplayFast.packedGroup 6 0x83a068c6690f861db4129897115162b9408392ee819f44fc4c340cda2862622064c4f7133d031e01e8ce0817b1e2c7f140af80f20052046c55d1d110206040871a80b32dec1828bfe808b148c3d88a890aa900c65ab89dd1f8a2f92006c01700ee15b4006802d00fe216c1ad838d0d12417c112906a801b01dc00680450b92006402c86630f861db43858031002a13dc31c8ae5011a2d5c65f8ba6806301dc02285c90ada1a24018829f0b1a358400680190322022c03c843d1b6211b44498613272e0c9417b80bd07ca039c1568fc6811b09045ab404580ee216c03b8031001a27ec6a98239015e198c00a87c30eda13dc799403180ee00340d983d5079a4b6c96290770d7a1c6411c82bd06b600c2006c077001a216c00b400d80ee00348e7808c801b01dc006802d06b6354c11c8d61057a00c602280308153005433686491c723f1c2d993b907062b6a03bc00f002330c403b80c717722dcc57e8011002e192494388850f9a1f1439c90ed17ee095c00a81470e2a0ab40548398818f2ee400b82971e3902de57e84d714d101de03b801113262c4c7978ba080ef30c45b9801700ee02dc94387c30eda325c57e853118fa02e637a84f7002902de78e8bb880ef0ec495392870f861c7491e8bf68063289c53a4027802a009c057856d0062179402980b7077a354c2b680310452179422182df006f002c03b80371baa1182018d33f01720b9c30193c900620dbc75c40318a3600c41c6920106a604e434c40b9816e02bc6a9860300a608a40058d910a3e14640cd854a816f0a0c05780d1016e368c44180b9199d02de05780d10ada02dc28c8d530a3607fc33080af003a034405b85190ada00dc6a9851b03fe4cfc07787e1069902de6a980b71d0d02e62218316816f02bc06880b7003a3bb414b856d00a61f84362838c816f4b1428f819b1b0e045a057c56d1aa60f0421e87dd05c208a4005802325924b0c0ac819f1af21dc42884027802a009c6a18683001602bc00f8535075902be6d19076804f009c1de83c7002a354c6b087d907de08a40058023015e49cc66a80b70c12118410640b7872a014a057c5e1076603d428f4091812201ec147830d218e1fdc05d818f07120d12054c37504f9029603d83c50522227c05984fd052a10da04ec297000d026e1868e6506e60a6c0c780a8806700cc29540998bde232202fc20318fa1f9c6414011864604146188323020a004412e8239110a2dca008c65725660c8c0828b73002227d400b86570e161c7414b92a717ee06b44364011864604144fa864915fa026400890d90f861f34385805f0e722dcc65f82ad219102661918105013201e45fb827914d102661918105002e02644fa809b20ee10f4008820519ba32a204dc323020a27d400b809b06460a5c9538bf71d7e434a04dc25d04720c8c08289f518fa2bf438a809b0df6450465f8b72813701ac15c409986460414660408f817e081c2ad4049898a0122019c0fb0065022e04d8c550032026c62a808b03220f2c705408b98b6023c0458649031619a43e1879318b217ac565408b98b6026c62a808f0c92062c00386690f861c2c3c9808b0bd202640d98bcf19a62cca04cc3db07960262045c00716f22f4438d91b301f608e40d983cb05f6311404589ba8137023c62d8649031619a43e2809b0e7a179c62c409b98b6023c33487c31fde2de48fc8a42811f02744df852f0136316c0c5809d137e31543348c090f9a1ce43e587910f8a192439e85ed189a1954454820522ae1e04906855b03c614f416580bf011d027662d809b013a315405280af159602e405b80c5887a0a2c30a93c28173316c33487c30eda13dc62440b7832219a43e1876d0e161e5c59b81e7188502be565807b113e0a44059807b09fa02bc21b8621017502be27e93c3087a02ba059c1151e1902be1b08326814b316c04d8c550cd21f0c0c5835d188102761298c548137316c324818b0cd21f343e287390136006459c8a43013a382c05c89bf144a300204ec0190796049204dcacb18b619a43e1870b0ada00b42c78239052e089a04cc1251671025e0cb80fc810f14cc066407f852e0032039c6690f860644032c6490f2619c4335870716f1018627d815080bf19b443b40598cae194c5d187a91e5e2652023cecb0aa901060648220807f26842f58960807b33641578cda8077196425d4025800e192433481b30f861f1411c80250072222439e8707163d00e6385866f23663b4a012c021036608e4003800d0c9200d409492bb004a04ec5808bde804b19a406d87c28043044494e80070f7600340168683004a131c5bd864f0cee1c8c5ff8f77210e03ec11c858f079200846f884fd11222d12012c007004900d60c88d710cd206cc3e182390e161e4c77291b306421f7c2f48142804b2dec6b88bff022227fc4108c9e8043001c010803500b5008601680210fa60034004800702a2009400f856f07860f041d483ab00723b5c4028ce70a42011a01cd10901b240f40bf4025805a00840a887d3001a00241548025007600e4862403b805a205201ccdf32152051419180d7226204dc2288f35076e07840968c4d0d82339c34f87271c2d0096006802d0d060f2c3de802500463b5c81c4025800e00d4016800d00121a0c0118ddd079a131c0128ec90b1100d6016868301320a9a012c589042e)))) (q (q (ReplayFast.packedGroup 6 0xac228801313aa010c5fa85eb1555010e33487c30e1600144f98afc80271f0c0028e19001e19243c98013008630c2009c0051556004c58e4043800a331457e840116e500ae0028e190c92261481f879280271f0c3858005029a27cc5e4400f80a2003c00981530c9229cc509895b04463be2009c055143a022c02185d3001e0d8c00c800d12b6004c19186690fd61f243e587cd147a08e40158a610f421e4439c8f4322ae29bc95d87810c6a0f84258859a80ab28f40288a13008601bc11c864900e20f1c041895b14a20814044806b018d01460288297001d0146007800700870014534400f800a29a450e800f0cd21f0c3858a35003b46cc11c87ea801f2874007801392b63cbc52d400f87b606cc11c8a1d0cd21f0c38591b31469001633487c30f2e00149c6862d06b9001600e800517be0014009857d008631b4007830d0caa198c3e187970f8a014400a804904ba49e411c8897052e017a028c0050086192414b87ff028d0076002801d18da195409e8a50803b00145a440138322001400985b51f96153452840138086001433487c30e16179c2f68b4919062944a09829717bd001632486690f861db4002801d00aa004c03c801509ee01442f38c9c80a34b4c39087928027007402180130cd21f0c05783bf01620a3c149805103a61e5c6e48055061a00142be8079002a03743f2805b068a06049468a5c80b7132433487cd0e720dd41b7839b16aa196a02ac1911ffa02bc009867523f2010c00e80050cd21f0c3cb83bf0b0241642ae82a514d501461498031877e01d200ec6690f861e5c6e480af006219d435786690f8647e4002871d0e16010c02a80c5002619a43e1870b015e010c3cb871d000a00c433a86af00aa00741aa80510cbe14bc4fb4055810202fa018c031000a35c2018c0050cd21f0c0188b470bce2ff2018c6690f8602bc08686690f861c2c05791b3048e0014539401d800a02bc33487c30e161f0400a8bef003a46cc018805b00aa15fc734405b803a02bc33487c30e1646cc1238a608063148c00a401d815e00c412380430cd21f0c002801d17de016c51985e71f8d016e00a8529129500c633487c3000a1e5c3f38bfc803b01ec02d87d1003a00c46f2405b8f2e03ec2e28dc9017d001605780050cd21f0c018c23922d1001604280430afa001401880a104e20bea018c00506c2021405283bf00ba00c4020805b0c3e13f483f405b811613f41a1404187ea444c83b403189fa085c18e87e2800b010c00986690f861f243a780af010a00c4052805b052e029c2be808b052a394c064907708da17443e9939709be010400591690dca0abc2a1815f002a0c643a68463000a140c0fd40c988d20b12053c32305223b3c09c84650afa0a5472982911d9e073c24d81450116114415490770ba24cfc75683bf08d645a4201802305b6035c72e812f1c41016e31080430026029402d90770ae60a5421d8e7880b7010c009808505fa0a5c04580af0cd21f0c2be85d10fa6010402d80a703a645a411680150a8605ac3a686e508c60c640fd84bf14c100c6021803101960a5c06440cb85f6188414a810f0845032617480af002619a43e687390f861db43858043014e005427b8c21073a033410291b30191029e21e80a68063004c0218549052e00c406580d1052a002a068c043052e055c066c6690f861db405782470c71032e2a490770c02188c23382c48063021433487c30eda1c742be85d120ee10f400a84f70061031652b840d12ad021633487c3015e45a40e98085078a296c3e1857d081a0332042c0af0cd21f0c3cb8043010a0bec11c9160810b010c05786690f861c743858081010a1e9407d810f0b8a08e42a4807b095e431c2118427052a13747d880be810b0f1405780130cd21f3439c87c30eda010c06280cb010a03ec2e282390a920a3c06a93bb1c2a0e2416c80d1099e10d4977801481ab064c08c408580f64ba40e5818f0f2a063c0c9807b01760212068c1f905d20e7461040cb815e19a43e1871d0e16010c062808112420f143b68be5020628449779275002a2ff41dc843d052a0c1a062c3c5014324dc05040bf848e28ca057c0bf015e004c02180c5087a01e4053c29520ee002e072800b25924b0c0f881d521b6456431d80a704660d5a062c0af017e010c00a86690f861dfc054c297015102960528042817f010c05786690f86031400a8263014a2d5a057c6690f861e5c6e48b78815326245908fe316c1023628c801480ab19544754051877e377404685808087094c0218ab11df2094c3858a8b2826284a021c57d04a6010c02881910a5a148c297801504ae20244b240518152003c129860d00a200542f6807915b5014633487cd0e721f2c3c886cb06460d8c55f890b25624e549cc8209017e0b2c023835903c614ec0654043801e19a43e687390f961e443e183230afa094c054864900aa04240a9804306c625bc4848abd107e0e6c1ce860525620b2c0f1921500a101560a9825300aa169a054c0a904b6097403c82530cd21f2c3c88f6d12e21e0455f40558afa0152054c0a9015e094c57240a9822a054c0df80a901730efc3d540a98cd21f1405487c2815f02e426882530bf6035406880ae81ab25947978a7c8173054c05c80d5002a049c2fa88f281ab13440c885011c72037205cc6690f861db405c40d3852a) (ReplayFast.packedGroup 6 0x1c008800b002e19a43e1877f052e007c14e933f061a00e41ba83730302063c01a8f8f10bd007e33487cd0e720014003800b003e11dc1ba802480370dd401c4017800e0a5c00b8077061a00442e8800f04b200dc31d933f003600a41ab81a51fc2056c758401b802e01dc008800b000e00dc2bd85790c821744978888f0036060c03040378016001c00b80770cd21f0c3bf830d00221744002803b0bca109c14e803f25e2010c3d5802300c200dc02b4043802e01dc18680110ba2002c00380050bea11045b88d4909ce0cdc841403f8dfe11dc1b9801509ce1fcc0c088b70a1500ee0058007002e01dc12c830d002217440028603013600e41ba86ff2246139c0568ff6807319a43e68739000a009605b8c30802f0064005c007002e0a5c005802504ba08e401c80c30cd100e600b8039000e0f24012829704ba08e4099800a804b00e41e38039002e00b4007800700720f2c0088b670f9a1ce43e587910f861db40c8801701da035c2b68689004a4aec27a8061184242a483f814502820d6c26a8205241a455c3c08f350ab60bcc17681e308ea0edc04f4039801600143eb86690f861c2c01c800b0022001466089f517ee30c465491b301fe08e449e825d078a0efc04585d107ea0f8483590a902e208147d74039800e0a5c00b400b800a2dcc0038017052e00e40088b750ca62cc44c4820510da0dd42978007002e00b434186690f861dfc3b680a916c2005489985a500162d5c29b8053255900e60028b730022003c01c8b21162e2dd413c8b30807301fc00b402589ee134c00a84b903e1005e00b8a8b002e00445b387cd0e72003c4c48a251661005e0128017000a1f5a012c017004a001457e4025802e096412e83c50cd21f0c38580110ba20014007824113e6009403c84e70a863fda012c3bf078a022c11b8bf31fd20f845f34017804a003c12080170cd21f0c3858039079604c201cc017004a01e400a83cb001e090433487c30e160c6c31583210072041c4748c20807319a43e1876d09ee2772012c01707962b947978970802f473c12e4011802e00140128010806f0644213843d002a139c3b74035802a0644273850924821ca2012c00720ee0094188830f1b45009601c8025002e001c32f85730c8e41dc21384b90cd21f0c3bf8005006e3a2400a88b7006900de32f85730c8e12e43348191006e00ec2e6804f048500ee02787b48073001c2b9865f0c8e12e433487c30efe005c002803b078a00e201dc007000615cc32f864704de00ec30092a1098d00ee00385730cbe191c25c86690f861dfc00b800500730644300907716ca109c01a8014804b001c00b80250072064400385730cbe191c25c86690f86005c002876d09a6325a01bc7c30efe001401b8014807315cc32f8647097219a43e1877f000a3a2400a88b7006f41dc213803589ce141a012c0070ae6197c3238017034e15cc32f8647097219a43e587910f861dfc00280432362218400a84e7221a011200ed07f0836507200bc00720a2473c009c5c920ee0ea482882290c020a4415e8623090a11942a3803700a5001e0098039008e001c00e801700aa0f2c01686830cd21f3439c87cb0f222d5c4c48b31040a0ffc1ce849b05d240cc3114017802600e40238007003a0f2c0238007002e268c7978be4802f004c0078039008e001c00e8025005a005c33487cd0e721f0c38591b30e3608e4828858f0c8618ec01a88a318423bec1ba893701da04dc46940358026003c01c8047000e0074012802d0cd21f0c38591b30472163c2ae90510e361f0410f89dd007627a2012c6690f861c2c1e5802513e625c43e1870b11462b92012c03f1e5e2a942f58be2803b19a43e1870b0c92009409588bb003a00d2003c0470072004c003805100b622ec8a78107082a17ac2f889ca80b7001c33487c30eda01e400a92ef00b625c42f589fc80b7041c02ad1eb16f101460098007008e00e433487cd0e72003c02883cb1842015410291c315c901564b385eb13b10146009800721ae00e2023c013008e001c0a94047802600e433487c30e16011c1ed85df03661ebc11c91b31dd5011e0098019007219a43e1870b008e0f1c0d9812b19a622ea023c013007213442b880190cea005c33487c30efe1db41ed81491a7a005434b821109a2060c0c091c721c232b201cc013001e00e402386690f861c2c32480dd0f26052402a40478bbe064201cc6690f86004c324805b00a206cc11c871900e600e402e8889008e0d3a02ec66900ca1f0a028c6690f86192402880dd0f2601e46b8405180a2064202dc6690f86192400380251ae21e4c1e5819080ab18c43358b03268e37e2028c3cb0025011e2c6881f033a131476c8d6b199e426424b884e8027001400989f50a5e011c33487c5000a386432484470e79011e009800f000a27d40218047040a30c2023c005195238645b989271ce60f140458cc50cd21f2c3c887c30e3a1c2c36b85e90a5e233415480470ab614dc273853d0a7e12946b5895d17ee0604618822b060a1d5c1b3868480870014406402b95fa27cc5b94013802e004c0158055000a0c34028866900861f0a02ac017061a0242028c191009222da015c02b002600145fb86690f861c74385800501022dca015c02b0cd21f0c00280439c32192473987928057001481f401382a619a43e18005001e)) (q (ReplayFast.packedGroup 6 0x1940ee803a805b1b6c7c380b0804f01ac83b84270ebe05ba010c021004e00e403a85ef015a161a013c0210f32009c02280750c963aa401c4027800e0f14336804f014a0182010c007078a01d400e8013006e018400d803b2826212c38880110f22007c05f8780803f000c00cc005015e333c00ac0af000a0232005c0a30e61002607d866f01222a248e54007803a002400f8191000e3a5433787d50ee644cc0144009801200540154009800e007c043801a800f001c00485f1007100260058034800f002c021801900b600240108007027d0066009800b004e08e400c8675003a0c1418d87110ee600a400f810725c9009e02080788033006c021800b006a002c2f68075005a0064024802712220d841ad80970305010e000802b001600d400f85ed0bd201d4008801d005a02ac6a9801b04722e4416080fb1efe3b12020c02d1aa5002e0208043001601d42f380110cea0074182801f187e474c00d80fb020601ec1488073113e3c32021c00b00ea17bc00980388083002c03a85ef0071004e000802a80170f6c005801d0052007c00d8107043a00aa005c00b002217ac000803880170f1c27a83db00260f040208043002e002c128885a80170074032805f016e002a021cd43015e404a00bc0bf096a429a005c6750ce2005c0058c27020e01da009c56d07b600b41e38013013a1f4c2c784f500ca08e4854805f016e010a036c181084e02c2017c6b70a5a3ddc843802f09a206ac085818526dd012604f89112599000614b8037000201b4024809d00ea0a5c00885e7009e0114050801c80db00dc024801b013a01d414b80110bce013c325806c8143028405c406d814201b205ccad9004902a605780b0814b02bc83b40a1818a007a040c011009e037a03fc0ad223101f625c80050a72148c38240238c9e14b488a80fb039a13840408070802b012403e800f80920054336800f014202a403a85ef00fe19b431a85ef11920072007c015017e029400f84bd032201240a980a900ea17bc325800f0d0241da007c065014a007c0c880150cda01d4054823d0046003a052c0490172054a050c1910092054c29180a501420a7470e91928153012401c4023802a14943368023014f4c7c03a4023809201f200ac0a50092054c01180a9002a02c424b8d44804701240a980a1053a37540118461000d028605080a7016100560528014818b0074083801a8187001427040bf8a7200a2045c4a5011502de1f0808a802b147400a40b18a3e0052057c43d002902a62218014814f111400a40a5832e0052050c4cb0029027e26680148137148c40040918cde16a2036cce500da3e52022c52f0035010e0218045060a010c0b6800a80ff02b42ac407980ae01d2038c4a10115015e2f6803480930a5c04e80110062064450c8074800301fc6d580110cd601d42f380310092015c00080710115015e29b8d6b00ad0006008807f1b5601d42f38031009219ac93c87b90f3619dc36e8081000201e2040d3070129000600892d501f603f43f3818111ae000203cc05700520054040801080e349e43ea879126ea0cfc038404980fe004403a803100f23edc50c4031809201ec04880790a860f6486380bb00610246024807f002201d40488036812f065400a409380220246015801d00670c14019823924750126008807f00ea179c024809100a20074015805d09b1024601a807f1b56025c0148011002a015c8fe4049803a004403f80750bce0124335805900ba4784042c2470075012603f8dab002200a41868049002a015c040c4bf21ee00d203fc3cb0bbe008203bc2050379000600080ce80eb0004663405980020162010c001004101ce000894280e300040a7406f8002024a032c00119950186000827280bf00043e3405d80020da202dc0010ff5015e000842a80ab000457d40538002362a028c0010519013e0008782808f000446e404580022faa021c00116bd00fe0008c148077000453a403980022c1201bc001186d00d60008c84805700045ff4029800232ba012c001177d007e0008c9e803b00045bd401b800227fa00bc00115d500460008ccc801f000450d400d800228ea005c00113cd001e5bb8014800b131400a4001800a001c5ab80010bbe002a003c0050002002c1ed81b30472005c7fa85df17c9001600286690f861db400d80010022002c1ed81b3267e003c00c8571050234f415e84f7003a005477f8360800b003400780110036000400583db03664cfc1ad82bd0ae20072000c00b0036001c008800f00020a4414a827b052a09542a480cb0c3a0d8444540018002001400b801119822fdc5b98c7d0ca645ac18287c30f964db43bf879101f6139c00a8527067e022c0028c31002a006c0058007003e325c0698ca90412169200fc00b097a0112000c005002e1234005801b0022001c0078cc1119a2fdc5b98c7d207e30c4329916b060a4a243e187c90f824db43858777045646cc11d8ca903ca14dc2d2913903f207f424e841106f214b4261913908a6128c00084c10ace0f8c1d2401b8016001c03886690f861c2c0078005005600145fb8017800e005c005829700e1005e00f801b002e0044007802504b20d6c99f8629083a4092012c0070036007c377829b05fe4eac8e78d61001e0d6c30e8f3c803f0a5c003401b80160c340038297003e006c37f401f800a) (q (ReplayFast.packedGroup 5 0x3c01c800100a61f5436d875d0056001c014838f0efa3f8c002801300de472c0d88365222a0072009c75700da099a007c00d00de006c0048035000e0aa4035800f0cda020c01e8cd919b6030c0b18216801f0aa4056800d003601d4004802d0069003601b800f0056014c03a8009006a17b4023864b0a5a0d7433b87330f1a1c4c006837b06f2004c1ce80152562023c24e801d28264c7c02640158026003c006802b006e0de41bd80750c96002401a85ed000e00a4023800b00e6025408a87e9018601f400e802f013610a425180628027003c006802b006e0de41bd80750c96002401a85ed000e00a4023800b0412082c0398095022a1fa4061807d003a00bc2148062801b003c02980750c9600ac00480350bda14b433b8723247a0072005c00900ea002c000800f0e2a011401a807f008a002438a80750c5a01bc05690c100e21e3c2ad400b80a6002403a801d0076076c01a4009801a00e4004801d001619b402280a6801b0024014801b0002002c004802b00de02f2005c013000e003400080050012015405780150162361c00580b51985004e0048007001a000400e804500ea00e4056806f263e3904027878f01c60052006c01d00a6001c002800900ea192c01b801b005601bc0068f9508b6179c0c080a9002100360038029078a0024037802b0036011c01b800d0552014c02280750c960dec1bc80130022179c843889d203237bc123853d01160132009c00900de001c1e28003015e41dc00c87d31d9217447d7400d80a6002403a8045263e00e2004c01d006e003c03a802b0012004401988530071002600383c5001e016401580530006002403d829107e2227c00c80b309fa005a004c00700ea00e405685ef013246cc291870f003e1e6c0108074800700dc009800f004e002403d8007078a01d4049806100060a4400f80b3096a02fc27e836120f9002601a852d0026003c00680510086007403a864b006a17b47bb803700120092006c013004e001c1eb8031034e003432f90770ae6180437385bd04aa173430e86c7058900360038013004e00c401480230026003c00e805300ea00fc0ed800c804701d402b800700ca030403a855f004e004c0d3801d00860c1400780530c9600d402e84e30045010e009800f0055009e009800f005600dc00e80750072092c8d9870f0dfa421401d4021a5ce0192009c01d004201140098075006a17b404290868027004c013402d8c960222013c04300421c540228075000e00dc01a801b007202b40358081004e01942af86f30ab2160c8ca84270cda1e741cb80050059010e0108715008a00d400d8039015a00dc03a8081004e) (ReplayFast.packedGroup 3 0x180070bbe000c00383c90006001c00083cb006900060228005000601c4000801b00de00ac2ad878d003a1c2c3df91b3002208e40204005806e00140058083001a007401a8009007201bc00d864f00e201ac0638dee801b001c1e480028017001c2ef8002801300e42f88034800b000c1e580068007001c0078039000200ac006801b0052011403a864b001200d42f68053071e1df47f18005006e406417487d50eba1b6c03791cb06f20dec023800b0006004c0338069002a06dc07d804b24ca030c31184f3080e02ec44a82170bf211c47d34015806e002401a80750bda003400d80450c96)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35464 : (runProg 6 (evenMask 217) (s35464,get4 s35464 0) p35464).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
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
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [60] 0 0 (by decide))
  have Z6251 := (m.poolC false [12, 23] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6291 := (m.poolC false [12, 54] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6499 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6583 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6687 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h48 h52 h63 h64 h66 h84 h85 h90 h98 h107 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u21 := (R u85 Z1023 85)
  have u34 := (R u98 Z1712 98)
  have u112 := (R u48 Z2454 48)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u127 := (R u128 (R u126 (R u120 Z3292 120) 126) 128)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u96 := (R u128 (R u126 (R u120 Z3305 120) 126) 128)
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have good : Claims4 f s35464 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4051 u84 84),(R Z7586 u52 52),(R u1 Z4 1)⟩,⟨(R u48 Z771 48),(R (R Z5057 u84 84) u90 90),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨(R (R (R Z1842 u34 34) u44 44) u52 52),(R Z5587 u96 96),(R (R (R Z1842 u34 34) u44 44) u52 52),(R (R (R Z1842 u34 34) u44 44) u52 52)⟩,⟨(R u120 Z2852 120),Z6887,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z4407,(R (R Z7765 u28 28) u44 44),(R (R Z296 u66 66) u69 69)⟩,⟨Z969,(R (R Z5199 u90 90) u107 107),Z969,Z969⟩,⟨(R u7 Z1996 7),(R Z5748 u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3323,(R Z7036 u52 52),Z3323,Z3323⟩⟩,⟨⟨Z453,(R Z4768 u90 90),Z453,Z453⟩,⟨Z1235,(R Z5308 u124 124),Z1235,Z1235⟩,⟨Z2295,(R Z6363 u28 28),Z2295,Z2295⟩,⟨Z3545,Z7241,Z3545,Z3545⟩⟩,⟨⟨Z599,(R Z4946 u90 90),Z599,Z599⟩,⟨Z1564,Z5427,Z1564,Z1564⟩,⟨(R (R Z2581 u34 34) u52 52),Z6776,(R (R Z2581 u34 34) u52 52),(R (R Z2581 u34 34) u52 52)⟩,⟨Z3737,Z7412,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4146 u84 84),Z7618,(R u65 Z33 65)⟩,⟨(R u1 Z814 1),(R Z5091 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1863,(R (R (R Z5616 u63 63) u96 96) u127 127),Z1863,Z1863⟩,⟨(R u128 (R u120 Z2924 120) 128),(R Z6915 u52 52),(R u128 (R u120 Z2924 120) 128),(R u128 (R u120 Z2924 120) 128)⟩⟩,⟨⟨(R u71 Z329 71),Z4482,Z7822,(R u71 Z329 71)⟩,⟨(R u85 (R Z1072 u69 69) 85),Z5223,(R u85 (R Z1072 u69 69) 85),(R u85 (R Z1072 u69 69) 85)⟩,⟨(R u48 Z2041 48),(R Z5792 u107 107),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3375,Z7100,Z3375,Z3375⟩⟩,⟨⟨Z496,(R (R Z4825 u63 63) u127 127),Z496,Z496⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5339 u63 63) u90 90) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2347 u125 125),Z6531,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3595,(R Z7274 u44 44),Z3595,Z3595⟩⟩,⟨⟨(R Z646 u69 69),Z4975,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u1 Z1672 1),Z5467,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2640,(R Z6802 u44 44),Z2640,Z2640⟩,⟨Z3789,(R (R Z7451 u28 28) u52 52),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4239,Z7712,(R u71 (R u65 Z127 65) 71)⟩,⟨Z875,(R (R Z5136 u84 84) u124 124),Z875,Z875⟩,⟨Z1909,(R (R Z5662 u63 63) u127 127),Z1909,Z1909⟩,⟨(R u121 Z2961 121),(R Z6942 u44 44),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4614 u107 107) u124 124),(R Z7845 u44 44),(R u71 Z361 71)⟩,⟨(R u85 Z1108 85),Z5247,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u57 Z2097 57),(R (R Z5856 u63 63) u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3424,(R Z7156 u52 52),Z3424,Z3424⟩⟩,⟨⟨(R Z544 u107 107),(R (R Z4900 u63 63) u127 127),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1379,(R Z5367 u90 90),Z1379,Z1379⟩,⟨(R Z2427 u63 63),Z6716,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3644,Z7298,Z3644,Z3644⟩⟩,⟨⟨Z683,Z5002,Z683,Z683⟩,⟨(R u98 Z1744 98),(R Z5509 u96 96),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2662,Z6836,Z2662,Z2662⟩,⟨Z3858,(R Z7488 u52 52),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4306 u90 90) u124 124),(R Z7740 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z926,(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),Z926,Z926⟩,⟨(R Z1949 u34 34),Z5711,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R (R (R Z3069 u107 107) u124 124) u127 127),(R Z6996 u28 28),(R (R (R Z3069 u107 107) u124 124) u127 127),(R (R (R Z3069 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4731 u63 63) u124 124) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u85 (R u71 Z1171 71) 85),Z5271,(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z6087 u44 44),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3471,Z7185,Z3471,Z3471⟩⟩,⟨⟨Z583,Z4923,Z583,Z583⟩,⟨(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124)⟩,⟨(R u57 Z2512 57),(R Z6744 u44 44),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3689,(R Z7357 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u7 Z723 7),(R Z5023 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1773,Z5545,Z1773,Z1773⟩,⟨(R u85 Z2761 85),(R Z6867 u52 52),(R u85 Z2761 85),(R u85 Z2761 85)⟩,⟨Z3881,(R Z7530 u28 28),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4074,(R Z7592 u28 28),(R u1 Z12 1)⟩,⟨(R u48 Z777 48),(R (R Z5064 u84 84) u107 107),(R u48 Z777 48),(R u48 Z777 48)⟩,⟨(R u98 Z1847 98),(R (R (R Z5597 u63 63) u96 96) u127 127),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u120 Z2858 120),Z6892,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4427 u96 96),Z7776,(R u7 Z309 7)⟩,⟨Z982,(R Z5204 u90 90),Z982,Z982⟩,⟨(R u71 Z2012 71),(R Z5757 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3333,(R Z7051 u52 52),Z3333,Z3333⟩⟩,⟨⟨Z461,Z4780,Z461,Z461⟩,⟨(R u57 Z1248 57),(R (R Z5314 u90 90) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2318,(R Z6409 u28 28),Z2318,Z2318⟩,⟨Z3563,(R Z7246 u52 52),Z3563,Z3563⟩⟩,⟨⟨Z621,(R (R (R Z4951 u63 63) u90 90) u127 127),Z621,Z621⟩,⟨Z1591,(R Z5433 u96 96),Z1591,Z1591⟩,⟨(R u98 Z2589 98),(R Z6783 u28 28),(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3757,Z7420,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4154 u84 84) u107 107),Z7624,(R u1 Z38 1)⟩,⟨(R u85 (R u65 Z843 65) 85),(R Z5103 u84 84),(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨Z1873,(R Z5626 u96 96),Z1873,Z1873⟩,⟨(R u57 Z2940 57),Z6925,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z4509 u63 63) u127 127),(R (R Z7828 u44 44) u52 52),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1076,Z5227,Z1076,Z1076⟩,⟨Z2057,(R (R (R Z5806 u63 63) u107 107) u127 127),Z2057,Z2057⟩,⟨Z3382,Z7121,Z3382,Z3382⟩⟩,⟨⟨Z503,(R Z4834 u96 96),Z503,Z503⟩,⟨(R Z1363 u28 28),(R (R (R Z5343 u90 90) u96 96) u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2358 62),(R Z6551 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3610,(R Z7279 u44 44),Z3610,Z3610⟩⟩,⟨⟨(R Z651 u69 69),(R Z4981 u96 96),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5473 u107 107),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2645,Z6811,Z2645,Z2645⟩,⟨Z3806,Z7469,Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z160,(R Z4259 u90 90),(R Z7716 u52 52),Z160⟩,⟨Z881,(R Z5142 u84 84),Z881,Z881⟩,⟨(R Z1920 u69 69),(R (R Z5671 u63 63) u127 127),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6953,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4642 u124 124),(R Z7852 u52 52),(R u71 Z365 71)⟩,⟨(R u7 Z1135 7),Z5254,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2119 121),(R (R Z5865 u63 63) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3430,(R Z7165 u52 52),Z3430,Z3430⟩⟩,⟨⟨Z548,(R Z4906 u84 84),Z548,Z548⟩,⟨Z1386,(R (R (R Z5372 u63 63) u90 90) u127 127),Z1386,Z1386⟩,⟨(R (R Z2451 u112 112) u127 127),Z6725,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3651,Z7304,Z3651,Z3651⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5007,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u98 Z1752 98),(R Z5515 u96 96),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u120 Z2693 120),(R Z6842 u28 28),(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3862,(R Z7497 u44 44),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z265,Z4315,(R Z7751 u28 28),Z265⟩,⟨Z938,(R (R (R Z5182 u63 63) u84 84) u127 127),Z938,Z938⟩,⟨(R u98 Z1957 98),(R Z5720 u107 107),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z7002,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4736,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1182,(R Z5279 u107 107),Z1182,Z1182⟩,⟨Z2207,Z6179,Z2207,Z2207⟩,⟨Z3495,Z7197,Z3495,Z3495⟩⟩,⟨⟨Z587,(R Z4928 u107 107),Z587,Z587⟩,⟨(R Z1470 u30 30),(R (R Z5395 u90 90) u124 124),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 Z2524 57),Z6749,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3696,Z7367,Z3696,Z3696⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5028 u63 63) u107 107) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1788,(R Z5555 u107 107),Z1788,Z1788⟩,⟨(R u62 Z2780 62),(R Z6872 u52 52),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3919,(R Z7550 u52 52),Z3919,Z3919⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4102,(R Z7596 u28 28),(R u1 Z16 1)⟩,⟨Z795,(R (R Z5071 u84 84) u124 124),Z795,Z795⟩,⟨Z1854,(R Z5603 u96 96),Z1854,Z1854⟩,⟨(R u120 Z2910 120),(R Z6897 u44 44),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4446 u96 96),(R Z7787 u44 44),(R u7 Z316 7)⟩,⟨(R u85 Z1053 85),Z5211,(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨(R u71 Z2019 71),(R (R Z5767 u63 63) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3351,(R Z7072 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z470,(R (R Z4797 u90 90) u124 124),Z470,Z470⟩,⟨(R u121 Z1277 121),(R Z5319 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2332,(R Z6435 u44 44),Z2332,Z2332⟩,⟨Z3569,(R Z7252 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z629,(R Z4957 u107 107),Z629,Z629⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z5453 u63 63) u127 127),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2613,Z6788,Z2613,Z2613⟩,⟨Z3762,Z7439,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z88,(R Z4191 u90 90),(R Z7630 u52 52),Z88⟩,⟨(R u65 Z851 65),(R Z5110 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1897,(R (R (R Z5642 u63 63) u96 96) u127 127),Z1897,Z1897⟩,⟨(R u57 Z2944 57),Z6931,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4531,Z7834,(R u7 Z337 7)⟩,⟨Z1095,(R (R Z5234 u63 63) u127 127),Z1095,Z1095⟩,⟨Z2069,Z5824,Z2069,Z2069⟩,⟨Z3388,(R Z7132 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z517,(R Z4850 u107 107),Z517,Z517⟩,⟨Z1370,(R (R (R (R Z5351 u63 63) u90 90) u96 96) u127 127),Z1370,Z1370⟩,⟨(R u62 Z2365 62),Z6583,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3614,(R Z7285 u52 52),Z3614,Z3614⟩⟩,⟨⟨Z657,(R Z4987 u96 96),Z657,Z657⟩,⟨(R u65 Z1700 65),Z5482,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,Z6815,Z2649,Z2649⟩,⟨Z3823,Z7474,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z164,(R Z4271 u90 90),(R Z7725 u52 52),Z164⟩,⟨(R (R (R Z911 u66 66) u84 84) u90 90),(R (R (R Z5147 u63 63) u84 84) u127 127),(R (R (R Z911 u66 66) u84 84) u90 90),(R (R (R Z911 u66 66) u84 84) u90 90)⟩,⟨Z1924,(R (R Z5686 u63 63) u127 127),Z1924,Z1924⟩,⟨Z3018,Z6964,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4691 u63 63) u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1148 7),Z5260,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2136,(R Z6015 u44 44),Z2136,Z2136⟩,⟨Z3445,(R Z7172 u52 52),Z3445,Z3445⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4911 u84 84),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1390,(R Z5377 u90 90),Z1390,Z1390⟩,⟨(R u48 Z2463 48),(R Z6729 u52 52),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3658,Z7321,Z3658,Z3658⟩⟩,⟨⟨(R u7 Z707 7),(R Z5012 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u98 (R Z1762 u66 66) 98),Z5528,(R u98 (R Z1762 u66 66) 98),(R u98 (R Z1762 u66 66) 98)⟩,⟨(R (R Z2716 u84 84) u124 124),(R (R Z6846 u28 28) u52 52),(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩,⟨Z3868,Z7516,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z270,Z4327,(R Z7756 u28 28),Z270⟩,⟨Z943,(R (R Z5188 u84 84) u124 124),Z943,Z943⟩,⟨(R u7 Z1981 7),Z5727,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z3181 62),(R Z7020 u52 52),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z427 65),Z4746,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1196,Z5287,Z1196,Z1196⟩,⟨(R Z2213 u44 44),Z6215,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3505,Z7210,Z3505,Z3505⟩⟩,⟨⟨Z591,(R (R Z4936 u63 63) u127 127),Z591,Z591⟩,⟨(R u85 Z1490 85),(R (R Z5406 u90 90) u124 124),(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨(R u121 Z2542 121),Z6759,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3712,(R Z7381 u52 52),Z3712,Z3712⟩⟩,⟨⟨(R u71 Z746 71),Z5043,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1813 u107 107),(R (R Z5565 u63 63) u127 127),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u62 Z2792 62),(R Z6878 u44 44),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨(R Z3978 u84 84),(R Z7561 u44 44),(R Z3978 u84 84),(R Z3978 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4123 u84 84),Z7613,(R u65 Z26 65)⟩,⟨(R (R Z808 u96 96) u112 112),(R (R Z5080 u84 84) u90 90),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨(R u98 Z1858 98),(R (R Z5608 u96 96) u107 107),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u120 Z2914 120),(R Z6907 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4467 u63 63) u96 96) u127 127),Z7818,(R u71 Z321 71)⟩,⟨(R u85 Z1060 85),Z5216,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z2024,(R Z5781 u124 124),Z2024,Z2024⟩,⟨Z3357,(R Z7080 u52 52),Z3357,Z3357⟩⟩,⟨⟨(R (R Z490 u66 66) u90 90),Z4802,(R (R Z490 u66 66) u90 90),(R (R Z490 u66 66) u90 90)⟩,⟨Z1296,(R Z5329 u90 90),Z1296,Z1296⟩,⟨(R (R Z2342 u110 110) u125 125),Z6499,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3579,(R Z7256 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z637,(R Z4964 u124 124),Z637,Z637⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5458,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2633,Z6792,Z2633,Z2633⟩,⟨Z3778,(R Z7447 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4215,(R Z7694 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z864,(R (R Z5123 u84 84) u96 96),Z864,Z864⟩,⟨Z1902,(R Z5654 u107 107),Z1902,Z1902⟩,⟨(R u57 Z2948 57),(R Z6936 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4567,(R Z7839 u44 44),(R u7 Z341 7)⟩,⟨(R (R Z1101 u21 21) u30 30),(R Z5239 u96 96),(R (R Z1101 u21 21) u30 30),(R (R Z1101 u21 21) u30 30)⟩,⟨Z2083,(R Z5833 u124 124),Z2083,Z2083⟩,⟨Z3415,Z7140,Z3415,Z3415⟩⟩,⟨⟨Z525,(R (R Z4867 u63 63) u127 127),Z525,Z525⟩,⟨Z1375,(R (R (R Z5362 u63 63) u90 90) u127 127),Z1375,Z1375⟩,⟨(R u48 Z2402 48),(R Z6675 u44 44),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3619,(R Z7290 u52 52),Z3619,Z3619⟩⟩,⟨⟨(R Z676 u30 30),Z4992,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u98 Z1739 98),(R (R Z5498 u63 63) u127 127),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨Z2657,Z6832,Z2657,Z2657⟩,⟨Z3833,(R Z7481 u52 52),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z4283 u90 90),(R Z7734 u28 28),(R Z189 u66 66)⟩,⟨(R (R (R Z916 u66 66) u84 84) u90 90),(R (R Z5155 u84 84) u124 124),(R (R (R Z916 u66 66) u84 84) u90 90),(R (R (R Z916 u66 66) u84 84) u90 90)⟩,⟨Z1934,(R (R Z5704 u63 63) u127 127),Z1934,Z1934⟩,⟨(R u57 Z3032 57),Z6985,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4718 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1163 71),(R Z5266 u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2162 u34 34) u44 44),Z6043,(R (R Z2162 u34 34) u44 44),(R (R Z2162 u34 34) u44 44)⟩,⟨Z3454,Z7179,Z3454,Z3454⟩⟩,⟨⟨Z579,(R (R Z4919 u84 84) u124 124),Z579,Z579⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R Z5382 u90 90) u107 107),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R (R u48 (R Z2479 u44 44) 48) u64 64),Z6737,(R (R u48 (R Z2479 u44 44) 48) u64 64),(R (R u48 (R Z2479 u44 44) 48) u64 64)⟩,⟨Z3672,Z7347,Z3672,Z3672⟩⟩,⟨⟨(R u7 Z716 7),Z5017,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1767,Z5536,Z1767,Z1767⟩,⟨(R Z2743 u21 21),(R Z6854 u52 52),(R Z2743 u21 21),(R Z2743 u21 21)⟩,⟨Z3876,(R Z7524 u28 28),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z289,Z4379,(R (R Z7761 u28 28) u52 52),Z289⟩,⟨(R Z964 u84 84),(R Z5194 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1990 7),Z5739,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3317,(R Z7029 u52 52),Z3317,Z3317⟩⟩,⟨⟨Z436,(R Z4753 u84 84),Z436,Z436⟩,⟨(R Z1207 u56 56),Z5299,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R (R Z2291 u107 107) u112 112) u124 124),(R Z6255 u28 28),(R (R (R Z2291 u107 107) u112 112) u124 124),(R (R (R Z2291 u107 107) u112 112) u124 124)⟩,⟨Z3528,Z7220,Z3528,Z3528⟩⟩,⟨⟨Z595,(R Z4941 u90 90),Z595,Z595⟩,⟨Z1555,(R (R (R Z5414 u63 63) u90 90) u127 127),Z1555,Z1555⟩,⟨(R u121 Z2550 121),Z6764,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3719,Z7404,Z3719,Z3719⟩⟩,⟨⟨Z758,(R (R Z5050 u63 63) u127 127),Z758,Z758⟩,⟨(R Z1817 u107 107),(R (R Z5580 u63 63) u127 127),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2848 u56 56),Z6882,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨(R Z4014 u107 107),(R Z7578 u28 28),(R Z4014 u107 107),(R Z4014 u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4055,(R Z7588 u28 28),(R u1 Z5 1)⟩,⟨(R u48 Z773 48),(R Z5059 u84 84),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨(R (R (R Z1844 u34 34) u44 44) u52 52),(R Z5588 u96 96),(R (R (R Z1844 u34 34) u44 44) u52 52),(R (R (R Z1844 u34 34) u44 44) u52 52)⟩,⟨(R u120 Z2854 120),Z6888,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z4418 u63 63) u127 127),(R (R Z7766 u28 28) u52 52),(R (R Z298 u66 66) u69 69)⟩,⟨Z971,(R Z5200 u90 90),Z971,Z971⟩,⟨(R u7 Z1997 7),(R (R Z5749 u63 63) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3326,(R Z7043 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z456,Z4769,Z456,Z456⟩,⟨(R u57 Z1239 57),(R (R Z5309 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2306,Z6367,Z2306,Z2306⟩,⟨Z3547,Z7242,Z3547,Z3547⟩⟩,⟨⟨Z609,(R Z4947 u90 90),Z609,Z609⟩,⟨Z1574,(R (R Z5430 u63 63) u127 127),Z1574,Z1574⟩,⟨(R Z2582 u52 52),Z6779,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3739,(R Z7413 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z4147 u84 84),(R Z7619 u44 44),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u1 Z825 1),(R Z5096 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1864,(R (R Z5619 u96 96) u107 107),Z1864,Z1864⟩,⟨(R u120 (R Z2927 u118 118) 120),Z6918,(R u120 (R Z2927 u118 118) 120),(R u120 (R Z2927 u118 118) 120)⟩⟩,⟨⟨(R u71 Z330 71),Z4490,(R Z7823 u44 44),(R u71 Z330 71)⟩,⟨(R u85 (R Z1073 u69 69) 85),Z5224,(R u85 (R Z1073 u69 69) 85),(R u85 (R Z1073 u69 69) 85)⟩,⟨(R u48 Z2045 48),(R (R (R Z5795 u63 63) u107 107) u127 127),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3376,Z7102,Z3376,Z3376⟩⟩,⟨⟨Z497,(R Z4827 u96 96),Z497,Z497⟩,⟨Z1341,(R (R Z5340 u90 90) u96 96),Z1341,Z1341⟩,⟨(R u62 (R u48 Z2351 48) 62),(R Z6535 u28 28),(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,⟨Z3596,Z7275,Z3596,Z3596⟩⟩,⟨⟨(R Z647 u69 69),(R (R Z4978 u63 63) u127 127),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u1 Z1674 1),Z5468,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2642,(R Z6804 u52 52),Z2642,Z2642⟩,⟨Z3801,Z7454,Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4249 u63 63) u127 127),Z7713,Z141⟩,⟨Z877,(R (R (R Z5137 u63 63) u84 84) u127 127),Z877,Z877⟩,⟨Z1911,Z5664,Z1911,Z1911⟩,⟨(R u121 Z2962 121),(R Z6944 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4618 u63 63) u107 107) u127 127),(R Z7846 u52 52),(R u71 Z362 71)⟩,⟨Z1114,Z5248,Z1114,Z1114⟩,⟨(R u57 Z2099 57),(R Z5858 u124 124),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3425,Z7158,Z3425,Z3425⟩⟩,⟨⟨(R Z545 u107 107),(R (R (R Z4903 u63 63) u124 124) u127 127),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1381,(R Z5368 u90 90),Z1381,Z1381⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),Z6718,(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,⟨Z3645,Z7300,Z3645,Z3645⟩⟩,⟨⟨Z689,(R Z5003 u107 107),Z689,Z689⟩,⟨(R u98 Z1746 98),(R Z5510 u96 96),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2663,(R Z6837 u52 52),Z2663,Z2663⟩,⟨Z3859,(R Z7491 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4310 u63 63) u90 90) u127 127),(R Z7748 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z928,(R (R Z5170 u84 84) u124 124),Z928,Z928⟩,⟨(R Z1950 u34 34),Z5713,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R Z6997 u28 28) u44 44),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4733 u84 84),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u71 Z1172 71),Z5273,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2200,Z6099,Z2200,Z2200⟩,⟨Z3472,(R Z7192 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z584,(R Z4924 u96 96),Z584,Z584⟩,⟨Z1447,(R Z5391 u90 90),Z1447,Z1447⟩,⟨(R u57 Z2515 57),Z6745,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3690,(R (R Z7358 u28 28) u44 44),Z3690,Z3690⟩⟩,⟨⟨(R u7 Z725 7),(R Z5024 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1779,Z5547,Z1779,Z1779⟩,⟨(R u85 Z2764 85),Z6869,(R u85 Z2764 85),(R u85 Z2764 85)⟩,⟨Z3895,(R Z7535 u44 44),Z3895,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4091,(R (R Z7593 u28 28) u44 44),(R u1 Z13 1)⟩,⟨(R u48 Z778 48),(R Z5065 u84 84),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨(R u98 Z1848 98),(R Z5598 u96 96),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2863,Z6894,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z312 7),(R Z4430 u96 96),Z7777,(R u7 Z312 7)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R (R Z5207 u63 63) u90 90) u127 127),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u71 Z2013 71),(R (R Z5759 u107 107) u124 124),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3337,(R Z7058 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z462,(R (R Z4783 u63 63) u127 127),Z462,Z462⟩,⟨(R u57 Z1250 57),(R Z5316 u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2319,(R Z6411 u28 28),Z2319,Z2319⟩,⟨Z3564,(R Z7248 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z625,(R Z4953 u96 96),Z625,Z625⟩,⟨(R Z1600 u96 96),(R (R Z5434 u96 96) u107 107),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u98 Z2596 98),Z6784,(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3758,(R Z7421 u52 52),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4159 u84 84),(R Z7625 u52 52),(R u1 Z40 1)⟩,⟨(R u65 Z845 65),(R Z5104 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1879,(R (R (R Z5631 u63 63) u96 96) u127 127),Z1879,Z1879⟩,⟨(R u57 Z2941 57),Z6926,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z334,(R (R Z4510 u63 63) u127 127),(R Z7829 u44 44),Z334⟩,⟨Z1088,Z5229,Z1088,Z1088⟩,⟨(R u120 Z2059 120),(R (R (R Z5810 u63 63) u107 107) u127 127),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3384,Z7123,Z3384,Z3384⟩⟩,⟨⟨Z512,(R (R Z4836 u96 96) u124 124),Z512,Z512⟩,⟨(R Z1364 u28 28),(R (R Z5344 u90 90) u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 (R u48 Z2360 48) 62),(R (R Z6555 u28 28) u44 44),(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,⟨Z3611,(R Z7281 u52 52),Z3611,Z3611⟩⟩,⟨⟨Z652,(R (R Z4982 u96 96) u107 107),Z652,Z652⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5475 u107 107),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2646,Z6812,Z2646,Z2646⟩,⟨Z3820,(R Z7470 u44 44),Z3820,Z3820⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4262 u90 90) u96 96),Z7718,Z161⟩,⟨Z882,(R Z5143 u84 84),Z882,Z882⟩,⟨(R Z1921 u69 69),(R Z5676 u107 107),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6954,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4646 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1137 7),(R (R Z5257 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2126 121),(R (R (R Z5868 u63 63) u124 124) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3437,Z7166,Z3437,Z3437⟩⟩,⟨⟨Z551,(R Z4907 u84 84),Z551,Z551⟩,⟨Z1387,(R (R Z5373 u90 90) u107 107),Z1387,Z1387⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),Z6726,(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,⟨Z3653,(R Z7305 u52 52),Z3653,Z3653⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5008,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u98 Z1755 98),(R Z5517 u96 96),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2695,(R Z6843 u28 28),Z2695,Z2695⟩,⟨Z3863,(R Z7499 u52 52),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z267,(R Z4318 u96 96),(R (R Z7752 u28 28) u52 52),Z267⟩,⟨Z940,(R Z5183 u84 84),Z940,Z940⟩,⟨(R u98 Z1963 98),(R Z5721 u107 107),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7017,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4738 u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1184,(R (R Z5283 u107 107) u124 124),Z1184,Z1184⟩,⟨Z2209,Z6183,Z2209,Z2209⟩,⟨Z3498,(R Z7198 u44 44),Z3498,Z3498⟩⟩,⟨⟨Z588,Z4929,Z588,Z588⟩,⟨(R (R Z1472 u21 21) u30 30),(R (R (R Z5396 u63 63) u90 90) u127 127),(R (R Z1472 u21 21) u30 30),(R (R Z1472 u21 21) u30 30)⟩,⟨(R u121 Z2535 121),Z6751,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3707,Z7377,Z3707,Z3707⟩⟩,⟨⟨(R u71 Z740 71),Z5032,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1790,(R (R Z5557 u107 107) u124 124),Z1790,Z1790⟩,⟨(R u62 Z2781 62),(R Z6874 u44 44),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3931,(R Z7553 u44 44),Z3931,Z3931⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4106,Z7598,(R u1 Z17 1)⟩,⟨(R Z805 u96 96),(R (R (R Z5072 u63 63) u84 84) u127 127),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u98 Z1855 98),(R Z5604 u96 96),(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R u120 Z2911 120),Z6898,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4454 u96 96),(R Z7789 u52 52),(R u7 Z317 7)⟩,⟨(R u85 Z1054 85),Z5212,(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨(R u71 Z2021 71),Z5775,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3352,Z7075,Z3352,Z3352⟩⟩,⟨⟨Z473,(R (R (R Z4798 u63 63) u90 90) u127 127),Z473,Z473⟩,⟨(R u121 Z1279 121),(R Z5321 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2334,Z6447,Z2334,Z2334⟩,⟨Z3570,(R (R Z7253 u28 28) u44 44),Z3570,Z3570⟩⟩,⟨⟨Z631,Z4960,Z631,Z631⟩,⟨(R (R Z1604 u96 96) u127 127),Z5454,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2625,(R Z6789 u44 44),Z2625,Z2625⟩,⟨Z3763,(R Z7442 u52 52),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4195,(R Z7690 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z853 65),(R Z5111 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1898,(R (R (R Z5646 u63 63) u96 96) u127 127),Z1898,Z1898⟩,⟨(R u57 Z2945 57),Z6932,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4549 u63 63) u127 127),(R Z7835 u52 52),(R u7 Z338 7)⟩,⟨(R (R Z1097 u21 21) u30 30),(R Z5236 u96 96),(R (R Z1097 u21 21) u30 30),(R (R Z1097 u21 21) u30 30)⟩,⟨(R u120 Z2072 120),(R Z5826 u124 124),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3390,(R (R Z7133 u28 28) u44 44),Z3390,Z3390⟩⟩,⟨⟨Z518,(R (R Z4858 u63 63) u127 127),Z518,Z518⟩,⟨Z1372,(R Z5352 u90 90),Z1372,Z1372⟩,⟨(R u62 Z2367 62),Z6599,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3615,(R Z7287 u44 44),Z3615,Z3615⟩⟩,⟨⟨Z659,(R (R Z4989 u96 96) u124 124),Z659,Z659⟩,⟨(R u65 Z1701 65),Z5484,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2651,(R Z6816 u52 52),Z2651,Z2651⟩,⟨Z3824,(R Z7475 u44 44),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z166,(R Z4274 u90 90),(R Z7727 u44 44),Z166⟩,⟨(R (R Z913 u66 66) u84 84),(R Z5149 u84 84),(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨Z1927,Z5694,Z1927,Z1927⟩,⟨(R u57 Z3020 57),Z6965,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4706 u63 63) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1149 7),Z5262,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2157 u34 34) u44 44),Z6029,(R (R Z2157 u34 34) u44 44),(R (R Z2157 u34 34) u44 44)⟩,⟨Z3446,Z7173,Z3446,Z3446⟩⟩,⟨⟨Z573,(R (R Z4912 u84 84) u107 107),Z573,Z573⟩,⟨Z1391,(R Z5378 u90 90),Z1391,Z1391⟩,⟨(R (R u48 (R Z2475 u44 44) 48) u64 64),Z6731,(R (R u48 (R Z2475 u44 44) 48) u64 64),(R (R u48 (R Z2475 u44 44) 48) u64 64)⟩,⟨Z3661,(R Z7322 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u7 Z710 7),Z5013,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u98 (R Z1763 u66 66) 98),(R (R Z5531 u63 63) u127 127),(R u98 (R Z1763 u66 66) 98),(R u98 (R Z1763 u66 66) 98)⟩,⟨Z2719,(R Z6847 u28 28),Z2719,Z2719⟩,⟨Z3873,Z7517,Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z271,Z4345,(R (R Z7757 u28 28) u52 52),Z271⟩,⟨Z954,(R (R (R Z5189 u63 63) u84 84) u127 127),Z954,Z954⟩,⟨(R u7 Z1984 7),Z5728,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z3182 62),(R Z7023 u44 44),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u65 Z428 65),Z4747,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1199,Z5288,Z1199,Z1199⟩,⟨Z2283,Z6231,Z2283,Z2283⟩,⟨Z3506,(R Z7211 u44 44),Z3506,Z3506⟩⟩,⟨⟨Z592,(R Z4937 u90 90),Z592,Z592⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R (R Z5407 u63 63) u90 90) u127 127),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u121 Z2544 121),(R Z6760 u44 44),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3713,Z7398,Z3713,Z3713⟩⟩,⟨⟨(R u71 Z748 71),(R Z5045 u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1814,Z5572,Z1814,Z1814⟩,⟨Z2825,(R (R Z6879 u44 44) u52 52),Z2825,Z2825⟩,⟨(R Z3986 u90 90),(R (R Z7562 u44 44) u52 52),(R Z3986 u90 90),(R Z3986 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4127 u84 84) u90 90),(R Z7614 u44 44),(R u65 Z27 65)⟩,⟨(R (R Z809 u96 96) u112 112),(R (R (R Z5086 u84 84) u90 90) u124 124),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u98 Z1859 98),(R Z5611 u96 96),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u128 (R u120 Z2921 120) 128),Z6910,(R u128 (R u120 Z2921 120) 128),(R u128 (R u120 Z2921 120) 128)⟩⟩,⟨⟨(R u71 Z322 71),Z4470,(R Z7819 u44 44),(R u71 Z322 71)⟩,⟨(R u85 Z1064 85),Z5218,(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨Z2030,(R (R Z5782 u63 63) u127 127),Z2030,Z2030⟩,⟨Z3359,(R Z7085 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R (R Z491 u66 66) u90 90),Z4807,(R (R Z491 u66 66) u90 90),(R (R Z491 u66 66) u90 90)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5332 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6507,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3589,Z7262,Z3589,Z3589⟩⟩,⟨⟨Z638,(R (R Z4965 u63 63) u127 127),Z638,Z638⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5459,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2634 u52 52),(R Z6796 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3780,(R Z7448 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4223,(R (R Z7695 u28 28) u52 52),(R u71 (R u65 Z115 65) 71)⟩,⟨Z866,(R (R (R Z5125 u84 84) u96 96) u124 124),Z866,Z866⟩,⟨Z1903,Z5655,Z1903,Z1903⟩,⟨(R u121 Z2955 121),Z6939,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4574,(R Z7842 u52 52),(R u7 Z342 7)⟩,⟨(R Z1102 u30 30),(R Z5241 u96 96),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u57 Z2086 57),(R (R Z5834 u63 63) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3417,Z7153,Z3417,Z3417⟩⟩,⟨⟨Z540,Z4890,Z540,Z540⟩,⟨Z1376,(R Z5363 u90 90),Z1376,Z1376⟩,⟨(R u48 Z2403 48),Z6687,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3620,(R Z7292 u52 52),Z3620,Z3620⟩⟩,⟨⟨(R Z677 u30 30),Z4998,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u98 Z1740 98),(R (R Z5502 u63 63) u127 127),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨Z2658,Z6833,Z2658,Z2658⟩,⟨Z3835,(R Z7483 u44 44),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R Z4290 u90 90),(R (R Z7737 u28 28) u44 44),(R (R Z190 u66 66) u84 84)⟩,⟨Z919,(R (R (R Z5156 u63 63) u84 84) u127 127),Z919,Z919⟩,⟨Z1940,(R (R (R Z5707 u63 63) u124 124) u127 127),Z1940,Z1940⟩,⟨(R u57 Z3033 57),Z6989,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4719 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1165 71),(R (R Z5267 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u98 Z2164 98),(R Z6063 u28 28),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3456,Z7181,Z3456,Z3456⟩⟩,⟨⟨Z580,(R (R (R Z4920 u63 63) u84 84) u127 127),Z580,Z580⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R Z5384 u90 90) u107 107),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124)⟩,⟨(R (R u48 (R Z2480 u44 44) 48) u64 64),(R Z6738 u28 28),(R (R u48 (R Z2480 u44 44) 48) u64 64),(R (R u48 (R Z2480 u44 44) 48) u64 64)⟩,⟨Z3675,Z7348,Z3675,Z3675⟩⟩,⟨⟨(R u7 Z719 7),(R Z5019 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1768,Z5537,Z1768,Z1768⟩,⟨(R Z2744 u21 21),Z6864,(R Z2744 u21 21),(R Z2744 u21 21)⟩,⟨Z3877,(R Z7526 u28 28),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z293,Z4383,(R Z7762 u28 28),Z293⟩,⟨(R Z966 u84 84),(R Z5196 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1992 7),(R Z5741 u124 124),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3318,(R Z7031 u44 44),Z3318,Z3318⟩⟩,⟨⟨Z440,(R (R Z4755 u84 84) u96 96),Z440,Z440⟩,⟨(R u120 Z1212 120),(R Z5301 u124 124),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R Z2292 u107 107) u124 124),Z6271,(R (R Z2292 u107 107) u124 124),(R (R Z2292 u107 107) u124 124)⟩,⟨Z3530,Z7222,Z3530,Z3530⟩⟩,⟨⟨Z596,(R Z4942 u90 90),Z596,Z596⟩,⟨Z1556,(R (R (R (R Z5417 u63 63) u90 90) u124 124) u127 127),Z1556,Z1556⟩,⟨(R u121 Z2551 121),Z6773,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3722,Z7406,Z3722,Z3722⟩⟩,⟨⟨Z761,(R Z5052 u124 124),Z761,Z761⟩,⟨Z1818,(R Z5582 u124 124),Z1818,Z1818⟩,⟨(R (R Z2849 u56 56) u63 63),Z6884,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩,⟨(R Z4015 u107 107),Z7581,(R Z4015 u107 107),(R Z4015 u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4062,(R Z7590 u28 28),(R u1 Z6 1)⟩,⟨(R u48 Z774 48),(R (R Z5060 u84 84) u96 96),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R u98 Z1845 98),(R Z5594 u96 96),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u120 Z2855 120),Z6890,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4419 u63 63) u127 127),(R Z7767 u28 28),(R u7 Z304 7)⟩,⟨Z973,(R Z5202 u90 90),Z973,Z973⟩,⟨(R u71 Z2007 71),(R (R (R Z5752 u63 63) u124 124) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3328,Z7048,Z3328,Z3328⟩⟩,⟨⟨Z457,(R Z4771 u96 96),Z457,Z457⟩,⟨(R u57 Z1242 57),(R (R (R Z5312 u63 63) u124 124) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2310,(R Z6387 u44 44),Z2310,Z2310⟩,⟨Z3550,Z7243,Z3550,Z3550⟩⟩,⟨⟨Z618,(R Z4948 u90 90),Z618,Z618⟩,⟨(R Z1579 u63 63),(R Z5431 u96 96),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2584 u34 34) u52 52),Z6780,(R (R Z2584 u34 34) u52 52),(R (R Z2584 u34 34) u52 52)⟩,⟨Z3750,Z7416,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4150 u84 84),(R Z7621 u52 52),(R u1 Z36 1)⟩,⟨(R u1 Z827 1),(R Z5097 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1869,(R (R (R Z5623 u96 96) u107 107) u124 124),Z1869,Z1869⟩,⟨(R u57 Z2938 57),Z6919,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4498,(R Z7825 u52 52),(R u71 Z331 71)⟩,⟨(R u85 (R Z1074 u69 69) 85),Z5225,(R u85 (R Z1074 u69 69) 85),(R u85 (R Z1074 u69 69) 85)⟩,⟨(R u48 Z2048 48),(R Z5803 u107 107),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3378,(R Z7105 u52 52),Z3378,Z3378⟩⟩,⟨⟨Z499,(R (R Z4829 u96 96) u107 107),Z499,Z499⟩,⟨Z1355,(R (R Z5341 u90 90) u96 96),Z1355,Z1355⟩,⟨(R u62 Z2354 62),(R Z6547 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3606,(R Z7276 u52 52),Z3606,Z3606⟩⟩,⟨⟨(R Z649 u69 69),(R Z4979 u96 96),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R Z1680 u34 34),(R Z5471 u124 124),(R Z1680 u34 34),(R Z1680 u34 34)⟩,⟨Z2643,Z6807,Z2643,Z2643⟩,⟨Z3803,(R Z7459 u52 52),Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z155,(R (R Z4251 u63 63) u127 127),(R Z7714 u44 44),Z155⟩,⟨Z878,(R (R Z5139 u84 84) u107 107),Z878,Z878⟩,⟨Z1914,Z5668,Z1914,Z1914⟩,⟨(R u121 Z2963 121),Z6948,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4619 u63 63) u107 107) u127 127),(R (R Z7849 u44 44) u52 52),(R u71 Z363 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5249 u107 107),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u121 Z2115 121),(R (R Z5859 u63 63) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3427,(R Z7161 u52 52),Z3427,Z3427⟩⟩,⟨⟨Z546,(R Z4904 u84 84),Z546,Z546⟩,⟨Z1384,(R Z5369 u90 90),Z1384,Z1384⟩,⟨(R (R Z2449 u107 107) u112 112),Z6720,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3647,Z7301,Z3647,Z3647⟩⟩,⟨⟨(R Z700 u110 110),Z5004,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u98 Z1749 98),(R Z5511 u96 96),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2664,(R Z6839 u28 28),Z2664,Z2664⟩,⟨Z3860,Z7494,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4311 u63 63) u90 90) u127 127),(R Z7749 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z932,(R (R (R Z5171 u63 63) u84 84) u127 127),Z932,Z932⟩,⟨(R u98 Z1951 98),(R (R Z5716 u63 63) u127 127),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6998 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z402 1),Z4734,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1174 71),(R (R Z5276 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2202,Z6149,Z2202,Z2202⟩,⟨Z3488,Z7193,Z3488,Z3488⟩⟩,⟨⟨Z585,Z4926,Z585,Z585⟩,⟨Z1459,(R Z5392 u90 90),Z1459,Z1459⟩,⟨(R u57 Z2518 57),(R Z6746 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3691,(R Z7359 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u71 Z733 71),(R Z5025 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1782,(R (R Z5550 u63 63) u127 127),Z1782,Z1782⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6870 u44 44),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3899,(R Z7548 u44 44),Z3899,Z3899⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4098,(R Z7594 u28 28),(R u1 Z14 1)⟩,⟨Z779,(R Z5068 u84 84),Z779,Z779⟩,⟨Z1849,(R (R Z5599 u96 96) u107 107),Z1849,Z1849⟩,⟨(R Z2877 u127 127),Z6895,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4431 u96 96),(R Z7778 u44 44),(R u7 Z314 7)⟩,⟨(R u85 Z1050 85),Z5208,(R u85 Z1050 85),(R u85 Z1050 85)⟩,⟨(R u71 Z2016 71),(R (R (R Z5760 u63 63) u107 107) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3339,Z7062,Z3339,Z3339⟩⟩,⟨⟨Z466,(R Z4784 u90 90),Z466,Z466⟩,⟨(R u121 Z1274 121),(R Z5317 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2320,Z6415,Z2320,Z2320⟩,⟨Z3566,(R Z7250 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z626,Z4955,Z626,Z626⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5437 u96 96),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u98 Z2602 98),Z6786,(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3759,(R Z7434 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4182 u84 84) u124 124),(R Z7627 u44 44),(R u1 Z41 1)⟩,⟨(R u65 Z847 65),(R (R Z5106 u84 84) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1893,(R Z5638 u96 96),Z1893,Z1893⟩,⟨(R u57 Z2942 57),Z6927,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4518 u107 107),(R Z7830 u52 52),(R u7 Z335 7)⟩,⟨Z1089,Z5230,Z1089,Z1089⟩,⟨(R u120 Z2062 120),(R (R (R Z5813 u63 63) u107 107) u127 127),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3385,(R Z7126 u52 52),Z3385,Z3385⟩⟩,⟨⟨Z514,(R (R (R Z4837 u63 63) u96 96) u127 127),Z514,Z514⟩,⟨(R Z1365 u28 28),(R (R Z5346 u90 90) u96 96),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 (R u48 Z2362 48) 62),(R Z6567 u28 28),(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,⟨Z3612,(R Z7283 u44 44),Z3612,Z3612⟩⟩,⟨⟨Z653,(R Z4985 u96 96),Z653,Z653⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R Z5479 u107 107) u124 124),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2647,Z6813,Z2647,Z2647⟩,⟨Z3821,Z7471,Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z162,(R Z4266 u90 90),(R Z7719 u44 44),Z162⟩,⟨Z887,(R Z5144 u84 84),Z887,Z887⟩,⟨(R Z1922 u69 69),(R (R (R Z5679 u63 63) u107 107) u127 127),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6958,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4689 u63 63) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1139 7),Z5258,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2128 121),(R (R (R Z5871 u63 63) u124 124) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3441,(R Z7167 u44 44),Z3441,Z3441⟩⟩,⟨⟨Z557,(R (R Z4908 u84 84) u96 96),Z557,Z557⟩,⟨Z1388,(R Z5374 u90 90),Z1388,Z1388⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6727 u44 44),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3654,Z7314,Z3654,Z3654⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5010 u124 124),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u98 (R Z1760 u66 66) 98),(R (R (R Z5520 u63 63) u96 96) u127 127),(R u98 (R Z1760 u66 66) 98),(R u98 (R Z1760 u66 66) 98)⟩,⟨(R u120 Z2698 120),(R (R Z6844 u28 28) u44 44),(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3864,(R Z7512 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z268,Z4322,(R Z7754 u28 28),Z268⟩,⟨Z941,(R (R Z5185 u84 84) u124 124),Z941,Z941⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R (R Z5724 u63 63) u107 107) u127 127),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7018 u44 44),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4742 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1187,(R (R (R Z5284 u63 63) u107 107) u127 127),Z1187,Z1187⟩,⟨(R Z2210 u44 44),Z6191,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3501,Z7199,Z3501,Z3501⟩⟩,⟨⟨Z589,Z4931,Z589,Z589⟩,⟨(R u85 Z1484 85),(R Z5403 u90 90),(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨(R u121 Z2538 121),(R Z6754 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3708,Z7378,Z3708,Z3708⟩⟩,⟨⟨(R u71 Z742 71),(R Z5034 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1791,(R (R (R Z5558 u63 63) u107 107) u127 127),Z1791,Z1791⟩,⟨(R u62 Z2789 62),Z6875,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨(R Z3939 u107 107),(R Z7557 u44 44),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4118 u63 63) u127 127),Z7602,(R u1 Z18 1)⟩,⟨(R Z806 u112 112),(R (R (R Z5075 u84 84) u90 90) u96 96),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R u98 Z1856 98),(R (R Z5606 u96 96) u124 124),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u128 (R u120 Z2912 120) 128),(R Z6899 u52 52),(R u128 (R u120 Z2912 120) 128),(R u128 (R u120 Z2912 120) 128)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4462 u96 96) u124 124),(R (R Z7792 u44 44) u52 52),(R u71 Z319 71)⟩,⟨(R u85 Z1056 85),(R Z5213 u107 107),(R u85 Z1056 85),(R u85 Z1056 85)⟩,⟨(R u71 Z2022 71),(R Z5777 u124 124),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3353,Z7077,Z3353,Z3353⟩⟩,⟨⟨Z479,Z4799,Z479,Z479⟩,⟨(R u121 Z1280 121),(R Z5322 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2336,(R Z6493 u28 28),Z2336,Z2336⟩,⟨Z3572,(R Z7254 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z632,Z4961,Z632,Z632⟩,⟨(R Z1605 u127 127),(R Z5455 u107 107),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2629,Z6790,Z2629,Z2629⟩,⟨Z3764,(R Z7444 u28 28),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4199,(R Z7692 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u85 (R u65 Z854 65) 85),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨Z1899,(R (R (R Z5649 u63 63) u96 96) u127 127),Z1899,Z1899⟩,⟨(R u57 Z2946 57),Z6933,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4551 u63 63) u127 127),(R Z7837 u44 44),(R u7 Z339 7)⟩,⟨(R (R Z1098 u21 21) u30 30),(R Z5237 u96 96),(R (R Z1098 u21 21) u30 30),(R (R Z1098 u21 21) u30 30)⟩,⟨(R u120 Z2075 120),(R (R Z5827 u63 63) u127 127),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3412,(R Z7134 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z519,Z4864,Z519,Z519⟩,⟨Z1373,(R Z5353 u90 90),Z1373,Z1373⟩,⟨(R u62 Z2368 62),(R Z6639 u44 44),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3616,(R (R Z7288 u44 44) u52 52),Z3616,Z3616⟩⟩,⟨⟨Z663,(R (R (R Z4990 u63 63) u96 96) u127 127),Z663,Z663⟩,⟨(R u65 Z1703 65),(R (R Z5487 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2652,Z6817,Z2652,Z2652⟩,⟨Z3825,(R Z7477 u52 52),Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z185,(R Z4275 u90 90),(R (R Z7728 u44 44) u52 52),Z185⟩,⟨(R (R (R Z914 u66 66) u84 84) u90 90),(R Z5151 u84 84),(R (R (R Z914 u66 66) u84 84) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨Z1928,(R (R Z5697 u63 63) u127 127),Z1928,Z1928⟩,⟨(R u57 Z3021 57),Z6966,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z386,(R (R Z4707 u63 63) u127 127),Z386,Z386⟩,⟨(R u85 (R u71 Z1158 71) 85),Z5263,(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨(R Z2159 u44 44),Z6031,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3449,Z7177,Z3449,Z3449⟩⟩,⟨⟨Z575,(R Z4915 u84 84),Z575,Z575⟩,⟨Z1392,(R (R Z5380 u90 90) u124 124),Z1392,Z1392⟩,⟨(R (R u48 (R Z2477 u44 44) 48) u64 64),Z6733,(R (R u48 (R Z2477 u44 44) 48) u64 64),(R (R u48 (R Z2477 u44 44) 48) u64 64)⟩,⟨Z3663,Z7325,Z3663,Z3663⟩⟩,⟨⟨(R u7 Z713 7),Z5015,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u98 (R Z1764 u66 66) 98),Z5532,(R u98 (R Z1764 u66 66) 98),(R u98 (R Z1764 u66 66) 98)⟩,⟨Z2722,(R Z6852 u44 44),Z2722,Z2722⟩,⟨Z3874,(R Z7518 u44 44),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z287,Z4347,(R (R Z7759 u28 28) u44 44),Z287⟩,⟨Z958,(R (R (R (R Z5192 u63 63) u84 84) u124 124) u127 127),Z958,Z958⟩,⟨(R u7 Z1986 7),(R Z5730 u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z3191 62),(R Z7025 u52 52),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4749 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1203,(R Z5290 u124 124),Z1203,Z1203⟩,⟨(R (R (R Z2289 u107 107) u112 112) u124 124),Z6239,(R (R (R Z2289 u107 107) u112 112) u124 124),(R (R (R Z2289 u107 107) u112 112) u124 124)⟩,⟨Z3508,Z7216,Z3508,Z3508⟩⟩,⟨⟨Z593,(R (R Z4939 u90 90) u96 96),Z593,Z593⟩,⟨Z1553,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1553,Z1553⟩,⟨(R u121 Z2547 121),Z6761,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3715,Z7400,Z3715,Z3715⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5046 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1815 u107 107),Z5573,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2837,(R Z6880 u44 44),Z2837,Z2837⟩,⟨Z4002,(R Z7563 u44 44),Z4002,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4131 u84 84),Z7615,(R u65 Z31 65)⟩,⟨(R (R Z810 u96 96) u112 112),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨(R u98 Z1860 98),(R Z5612 u96 96),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u128 (R u120 Z2922 120) 128),Z6912,(R u128 (R u120 Z2922 120) 128),(R u128 (R u120 Z2922 120) 128)⟩⟩,⟨⟨(R u71 Z327 71),Z4474,Z7820,(R u71 Z327 71)⟩,⟨(R u85 Z1067 85),(R Z5220 u124 124),(R u85 Z1067 85),(R u85 Z1067 85)⟩,⟨(R u48 Z2032 48),(R (R Z5785 u63 63) u127 127),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3372,Z7090,Z3372,Z3372⟩⟩,⟨⟨(R (R Z492 u66 66) u90 90),Z4815,(R (R Z492 u66 66) u90 90),(R (R Z492 u66 66) u90 90)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5334 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6511,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3591,Z7272,Z3591,Z3591⟩⟩,⟨⟨Z641,Z4968,Z641,Z641⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5463 u63 63) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2635 u52 52),Z6799,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3782,(R (R Z7449 u28 28) u44 44),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4231,(R Z7696 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z869,(R (R (R (R Z5126 u63 63) u84 84) u96 96) u127 127),Z869,Z869⟩,⟨Z1905,Z5657,Z1905,Z1905⟩,⟨(R u121 Z2956 121),Z6940,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4586 u63 63) u127 127),(R Z7843 u44 44),(R u7 Z343 7)⟩,⟨(R u85 Z1103 85),(R Z5243 u96 96),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u57 Z2089 57),(R (R (R Z5837 u63 63) u124 124) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3418,(R Z7154 u44 44),Z3418,Z3418⟩⟩,⟨⟨(R Z541 u107 107),(R (R Z4893 u63 63) u127 127),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1377,(R (R Z5364 u90 90) u107 107),Z1377,Z1377⟩,⟨(R u48 Z2406 48),Z6713,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3627,Z7293,Z3627,Z3627⟩⟩,⟨⟨(R Z678 u30 30),(R Z5000 u124 124),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u98 Z1741 98),(R (R Z5505 u63 63) u127 127),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨Z2660,Z6834,Z2660,Z2660⟩,⟨Z3840,(R (R Z7484 u44 44) u52 52),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),(R Z4291 u90 90),(R Z7738 u28 28),(R (R Z191 u66 66) u84 84)⟩,⟨Z921,(R (R Z5161 u84 84) u107 107),Z921,Z921⟩,⟨(R Z1945 u34 34),(R Z5708 u107 107),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u57 Z3034 57),(R Z6990 u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4729 u63 63) u124 124) u127 127),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u85 (R u71 Z1167 71) 85),(R Z5268 u107 107),(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨(R u98 Z2171 98),Z6067,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3458,Z7182,Z3458,Z3458⟩⟩,⟨⟨Z581,(R Z4921 u90 90),Z581,Z581⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R Z5386 u90 90) u107 107),(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩,⟨Z2507,Z6742,Z2507,Z2507⟩,⟨Z3677,(R Z7349 u44 44),Z3677,Z3677⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5020 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1770,Z5538,Z1770,Z1770⟩,⟨(R Z2745 u21 21),(R Z6865 u44 44),(R Z2745 u21 21),(R Z2745 u21 21)⟩,⟨Z3878,(R (R Z7527 u28 28) u44 44),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4391,(R (R Z7763 u28 28) u44 44),(R (R Z294 u66 66) u69 69)⟩,⟨(R Z967 u84 84),(R Z5197 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1993 7),(R (R Z5742 u63 63) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3319,(R (R Z7032 u44 44) u52 52),Z3319,Z3319⟩⟩,⟨⟨Z446,(R Z4762 u84 84),Z446,Z446⟩,⟨(R u120 Z1224 120),(R (R Z5302 u63 63) u127 127),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R (R Z2293 u107 107) u112 112) u124 124),Z6275,(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R (R Z2293 u107 107) u112 112) u124 124)⟩,⟨Z3531,(R Z7223 u44 44),Z3531,Z3531⟩⟩,⟨⟨Z597,(R (R Z4943 u90 90) u107 107),Z597,Z597⟩,⟨Z1558,Z5420,Z1558,Z1558⟩,⟨Z2560,Z6774,Z2560,Z2560⟩,⟨Z3733,(R Z7407 u44 44),Z3733,Z3733⟩⟩,⟨⟨(R u48 Z768 48),(R (R Z5053 u63 63) u127 127),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨Z1825,(R (R Z5583 u63 63) u127 127),Z1825,Z1825⟩,⟨(R (R Z2850 u56 56) u63 63),Z6885,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩,⟨(R Z4042 u124 124),Z7583,(R Z4042 u124 124),(R Z4042 u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4067,(R Z7591 u28 28),(R u1 Z7 1)⟩,⟨(R u48 Z776 48),(R Z5063 u84 84),(R u48 Z776 48),(R u48 Z776 48)⟩,⟨(R u98 Z1846 98),(R (R Z5596 u96 96) u124 124),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u120 Z2857 120),(R Z6891 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4422 u96 96),(R (R Z7768 u28 28) u52 52),(R u7 Z308 7)⟩,⟨Z976,(R Z5203 u90 90),Z976,Z976⟩,⟨(R u71 Z2010 71),(R Z5755 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3331,(R Z7049 u44 44),Z3331,Z3331⟩⟩,⟨⟨Z459,Z4778,Z459,Z459⟩,⟨(R u57 Z1245 57),(R Z5313 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2316,Z6407,Z2316,Z2316⟩,⟨Z3551,(R Z7244 u44 44),Z3551,Z3551⟩⟩,⟨⟨Z620,(R (R Z4950 u90 90) u124 124),Z620,Z620⟩,⟨Z1590,(R Z5432 u96 96),Z1590,Z1590⟩,⟨(R (R Z2586 u34 34) u52 52),Z6782,(R (R Z2586 u34 34) u52 52),(R (R Z2586 u34 34) u52 52)⟩,⟨Z3756,Z7418,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4151 u84 84),(R Z7623 u44 44),(R u1 Z37 1)⟩,⟨(R u65 Z840 65),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,(R (R (R (R Z5624 u63 63) u96 96) u107 107) u127 127),Z1871,Z1871⟩,⟨(R u57 Z2939 57),(R Z6922 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4506 u124 124),(R Z7827 u44 44),(R u71 Z332 71)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z5226 u107 107),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R Z2053 u56 56),(R (R Z5805 u107 107) u124 124),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3380,(R Z7118 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z500,(R Z4832 u96 96),Z500,Z500⟩,⟨Z1358,(R (R Z5342 u90 90) u96 96),Z1358,Z1358⟩,⟨(R u62 Z2356 62),(R Z6549 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3609,Z7278,Z3609,Z3609⟩⟩,⟨⟨(R Z650 u69 69),(R Z4980 u96 96),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R Z5472 u63 63) u127 127),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2644,(R Z6808 u28 28),Z2644,Z2644⟩,⟨Z3805,Z7468,Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z156,(R Z4255 u90 90),Z7715,Z156⟩,⟨Z879,(R Z5140 u84 84),Z879,Z879⟩,⟨(R Z1919 u69 69),(R Z5670 u124 124),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6950,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z364 71),Z4627,(R Z7850 u44 44),(R u71 Z364 71)⟩,⟨Z1129,Z5250,Z1129,Z1129⟩,⟨(R u121 Z2117 121),(R (R (R Z5862 u63 63) u124 124) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3428,(R Z7163 u44 44),Z3428,Z3428⟩⟩,⟨⟨Z547,(R (R Z4905 u84 84) u90 90),Z547,Z547⟩,⟨Z1385,(R (R Z5371 u90 90) u124 124),Z1385,Z1385⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),(R Z6721 u28 28),(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,⟨Z3649,(R Z7303 u44 44),Z3649,Z3649⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5006,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u98 Z1750 98),(R (R Z5512 u96 96) u107 107),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2665,(R Z6841 u28 28),Z2665,Z2665⟩,⟨Z3861,Z7496,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z247,Z4313,(R (R Z7750 u28 28) u44 44),Z247⟩,⟨Z935,(R (R Z5181 u84 84) u124 124),Z935,Z935⟩,⟨Z1954,(R Z5719 u107 107),Z1954,Z1954⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z6999 u28 28) u52 52),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4735 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1175 71),(R Z5277 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2204,Z6151,Z2204,Z2204⟩,⟨Z3489,Z7195,Z3489,Z3489⟩⟩,⟨⟨Z586,Z4927,Z586,Z586⟩,⟨(R (R Z1469 u21 21) u30 30),(R Z5393 u90 90),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨(R u57 Z2521 57),Z6747,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3694,(R (R Z7360 u28 28) u52 52),Z3694,Z3694⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5027 u107 107) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1787,(R Z5553 u107 107),Z1787,Z1787⟩,⟨(R u62 Z2777 62),Z6871,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨(R Z3903 u84 84),Z7549,(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4099,(R (R Z7595 u28 28) u52 52),(R u1 Z15 1)⟩,⟨Z785,(R Z5069 u84 84),Z785,Z785⟩,⟨Z1852,(R Z5602 u96 96),Z1852,Z1852⟩,⟨(R u128 (R u120 Z2909 120) 128),Z6896,(R u128 (R u120 Z2909 120) 128),(R u128 (R u120 Z2909 120) 128)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4434 u96 96) u107 107),(R Z7780 u52 52),(R u7 Z315 7)⟩,⟨(R u85 Z1051 85),(R Z5209 u96 96),(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨(R u71 Z2018 71),Z5764,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3341,(R Z7064 u44 44),Z3341,Z3341⟩⟩,⟨⟨Z467,(R (R Z4786 u90 90) u96 96),Z467,Z467⟩,⟨(R u121 Z1276 121),(R (R Z5318 u90 90) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2321,Z6431,Z2321,Z2321⟩,⟨Z3568,(R Z7251 u28 28),Z3568,Z3568⟩⟩,⟨⟨Z628,Z4956,Z628,Z628⟩,⟨(R (R Z1602 u96 96) u127 127),(R (R (R Z5442 u63 63) u96 96) u127 127),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R (R Z2608 u118 118) u122 122),Z6787,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3760,Z7437,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4186 u63 63) u84 84) u127 127),(R (R Z7628 u44 44) u52 52),(R u1 Z43 1)⟩,⟨(R u85 (R u65 Z849 65) 85),(R Z5109 u84 84),(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨Z1894,(R Z5639 u96 96),Z1894,Z1894⟩,⟨(R u57 Z2943 57),(R Z6928 u44 44),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4519 u107 107),(R Z7833 u44 44),(R u7 Z336 7)⟩,⟨Z1092,Z5231,Z1092,Z1092⟩,⟨(R u120 Z2068 120),(R (R (R (R Z5816 u63 63) u107 107) u124 124) u127 127),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3386,(R Z7130 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z515,(R (R Z4848 u63 63) u127 127),Z515,Z515⟩,⟨Z1369,(R (R Z5348 u90 90) u96 96),Z1369,Z1369⟩,⟨(R u62 (R u48 Z2364 48) 62),Z6579,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,⟨Z3613,Z7284,Z3613,Z3613⟩⟩,⟨⟨Z654,(R Z4986 u96 96),Z654,Z654⟩,⟨(R u65 Z1698 65),(R (R (R Z5480 u63 63) u107 107) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2648,(R Z6814 u44 44),Z2648,Z2648⟩,⟨Z3822,(R Z7472 u52 52),Z3822,Z3822⟩⟩⟩,⟨⟨⟨Z163,(R Z4270 u90 90),(R Z7723 u44 44),Z163⟩,⟨Z897,(R (R Z5146 u84 84) u124 124),Z897,Z897⟩,⟨(R Z1923 u69 69),Z5683,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6961 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4690 u63 63) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1146 7),(R Z5259 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2131 u107 107),Z5971,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3443,(R Z7170 u52 52),Z3443,Z3443⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4910 u84 84),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1389,(R Z5376 u90 90),Z1389,Z1389⟩,⟨(R u48 Z2458 48),Z6728,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3656,(R Z7316 u44 44),Z3656,Z3656⟩⟩,⟨⟨Z705,(R (R Z5011 u63 63) u127 127),Z705,Z705⟩,⟨(R u98 (R Z1761 u66 66) 98),Z5521,(R u98 (R Z1761 u66 66) 98),(R u98 (R Z1761 u66 66) 98)⟩,⟨(R u120 Z2704 120),(R Z6845 u28 28),(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3866,Z7515,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z269,Z4325,(R (R Z7755 u28 28) u44 44),Z269⟩,⟨Z942,(R (R (R Z5186 u63 63) u84 84) u127 127),Z942,Z942⟩,⟨Z1977,Z5726,Z1977,Z1977⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7019,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4745,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1193,Z5286,Z1193,Z1193⟩,⟨(R Z2212 u44 44),(R Z6195 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3503,(R Z7200 u52 52),Z3503,Z3503⟩⟩,⟨⟨Z590,Z4933,Z590,Z590⟩,⟨(R u85 Z1487 85),(R Z5404 u90 90),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u121 Z2541 121),Z6757,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3710,Z7380,Z3710,Z3710⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5035 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1797,Z5562,Z1797,Z1797⟩,⟨(R u62 Z2790 62),(R Z6876 u52 52),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨(R (R Z3971 u63 63) u127 127),(R Z7559 u52 52),(R (R Z3971 u63 63) u127 127),(R (R Z3971 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4119 u63 63) u127 127),Z7612,(R u65 Z25 65)⟩,⟨(R (R Z807 u96 96) u112 112),(R (R Z5076 u84 84) u90 90),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨(R u98 Z1857 98),(R (R (R Z5607 u63 63) u96 96) u127 127),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u128 (R u120 Z2913 120) 128),Z6900,(R u128 (R u120 Z2913 120) 128),(R u128 (R u120 Z2913 120) 128)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4466 u63 63) u96 96) u127 127),(R Z7794 u52 52),(R u71 Z320 71)⟩,⟨(R u85 Z1058 85),Z5214,(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨(R u71 Z2023 71),(R (R Z5778 u63 63) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3355,(R Z7078 u44 44),Z3355,Z3355⟩⟩,⟨⟨(R (R Z487 u66 66) u90 90),(R Z4800 u96 96),(R (R Z487 u66 66) u90 90),(R (R Z487 u66 66) u90 90)⟩,⟨(R Z1282 u90 90),(R (R (R Z5326 u63 63) u90 90) u127 127),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2339,(R Z6495 u28 28),Z2339,Z2339⟩,⟨Z3575,(R (R Z7255 u28 28) u52 52),Z3575,Z3575⟩⟩,⟨⟨Z635,Z4962,Z635,Z635⟩,⟨Z1614,Z5456,Z1614,Z1614⟩,⟨Z2632,(R Z6791 u52 52),Z2632,Z2632⟩,⟨Z3776,(R Z7446 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4211,(R (R Z7693 u28 28) u44 44),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u85 (R u65 Z856 65) 85),(R (R Z5121 u84 84) u96 96),(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨Z1900,(R (R (R (R Z5652 u63 63) u96 96) u124 124) u127 127),Z1900,Z1900⟩,⟨(R u57 Z2947 57),Z6935,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4566,(R (R Z7838 u44 44) u52 52),(R u7 Z340 7)⟩,⟨(R (R Z1100 u21 21) u30 30),(R (R Z5238 u96 96) u107 107),(R (R Z1100 u21 21) u30 30),(R (R Z1100 u21 21) u30 30)⟩,⟨(R Z2078 u112 112),(R (R Z5831 u63 63) u127 127),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3413,(R (R Z7135 u28 28) u52 52),Z3413,Z3413⟩⟩,⟨⟨Z522,(R Z4866 u124 124),Z522,Z522⟩,⟨Z1374,(R Z5355 u90 90),Z1374,Z1374⟩,⟨Z2401,(R Z6673 u44 44),Z2401,Z2401⟩,⟨Z3618,(R Z7289 u44 44),Z3618,Z3618⟩⟩,⟨⟨(R Z675 u30 30),Z4991,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u65 Z1704 65),Z5495,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2656,(R Z6829 u28 28),Z2656,Z2656⟩,⟨Z3830,(R Z7479 u44 44),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),(R Z4282 u90 90),(R Z7730 u52 52),(R (R Z188 u66 66) u84 84)⟩,⟨(R (R Z915 u66 66) u90 90),(R Z5153 u84 84),(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨Z1933,(R (R Z5701 u63 63) u127 127),Z1933,Z1933⟩,⟨(R u57 Z3022 57),(R Z6969 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z387,(R (R Z4717 u63 63) u127 127),Z387,Z387⟩,⟨(R u71 Z1161 71),Z5264,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2160 u34 34) u44 44),Z6039,(R (R Z2160 u34 34) u44 44),(R (R Z2160 u34 34) u44 44)⟩,⟨Z3452,(R Z7178 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z578,(R Z4917 u84 84),Z578,Z578⟩,⟨Z1393,(R (R (R Z5381 u63 63) u90 90) u127 127),Z1393,Z1393⟩,⟨(R (R u48 Z2478 48) u64 64),Z6735,(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,⟨Z3670,Z7346,Z3670,Z3670⟩⟩,⟨⟨(R u7 Z714 7),Z5016,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1765,(R Z5533 u107 107),Z1765,Z1765⟩,⟨Z2725,Z6853,Z2725,Z2725⟩,⟨Z3875,(R Z7520 u52 52),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z288,(R (R Z4366 u63 63) u127 127),(R Z7760 u28 28),Z288⟩,⟨Z961,(R Z5193 u90 90),Z961,Z961⟩,⟨(R u7 Z1987 7),(R (R Z5731 u63 63) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7028,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4750 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1205 u56 56),(R (R Z5291 u63 63) u127 127),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2290 u107 107) u112 112),Z6251,(R (R Z2290 u107 107) u112 112),(R (R Z2290 u107 107) u112 112)⟩,⟨Z3515,(R Z7217 u28 28),Z3515,Z3515⟩⟩,⟨⟨Z594,(R Z4940 u90 90),Z594,Z594⟩,⟨Z1554,(R (R Z5413 u90 90) u124 124),Z1554,Z1554⟩,⟨(R u121 Z2548 121),(R Z6762 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3716,Z7402,Z3716,Z3716⟩⟩,⟨⟨(R u71 Z751 71),Z5047,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1816 u107 107),(R (R Z5576 u63 63) u127 127),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2838,(R Z6881 u52 52),Z2838,Z2838⟩,⟨Z4010,(R Z7564 u52 52),Z4010,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4142 u84 84),(R Z7616 u52 52),(R u65 Z32 65)⟩,⟨Z811,(R (R Z5089 u84 84) u96 96),Z811,Z811⟩,⟨Z1862,(R Z5613 u96 96),Z1862,Z1862⟩,⟨(R u120 Z2923 120),(R Z6913 u44 44),(R u120 Z2923 120),(R u120 Z2923 120)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4478 u107 107),(R Z7821 u52 52),(R u71 Z328 71)⟩,⟨(R u85 (R Z1070 u69 69) 85),(R (R Z5221 u63 63) u127 127),(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨(R u48 Z2035 48),(R (R (R Z5788 u63 63) u124 124) u127 127),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3373,(R Z7097 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z493,Z4820,Z493,Z493⟩,⟨(R Z1312 u28 28),(R Z5336 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6519 u44 44),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3593,Z7273,Z3593,Z3593⟩⟩,⟨⟨Z644,Z4969,Z644,Z644⟩,⟨Z1659,(R Z5464 u107 107),Z1659,Z1659⟩,⟨(R Z2637 u52 52),Z6800,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3783,(R Z7450 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4237,Z7698,(R u71 (R u65 Z126 65) 71)⟩,⟨Z873,(R Z5134 u84 84),Z873,Z873⟩,⟨Z1908,Z5659,Z1908,Z1908⟩,⟨(R u121 Z2957 121),Z6941,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4587 u63 63) u127 127),(R (R Z7844 u44 44) u52 52),(R u7 Z344 7)⟩,⟨(R u85 Z1105 85),(R (R (R Z5246 u63 63) u96 96) u127 127),(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R u57 Z2095 57),(R Z5855 u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3422,Z7155,Z3422,Z3422⟩⟩,⟨⟨(R Z543 u107 107),(R (R Z4897 u63 63) u127 127),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1378,(R Z5365 u90 90),Z1378,Z1378⟩,⟨(R u48 Z2408 48),Z6715,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3642,(R Z7297 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z680,(R (R Z5001 u63 63) u127 127),Z680,Z680⟩,⟨(R u98 Z1743 98),(R (R (R Z5508 u63 63) u124 124) u127 127),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2661,(R Z6835 u44 44),Z2661,Z2661⟩,⟨Z3854,(R Z7486 u52 52),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z4298 u90 90),(R (R Z7739 u28 28) u52 52),(R Z192 u84 84)⟩,⟨Z922,(R (R (R Z5163 u84 84) u107 107) u124 124),Z922,Z922⟩,⟨(R Z1946 u34 34),Z5709,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u121 Z3059 121),(R Z6994 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4730 u63 63) u124 124) u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u85 (R u71 Z1169 71) 85),Z5269,(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨(R u98 Z2177 98),Z6075,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3469,(R Z7184 u44 44),Z3469,Z3469⟩⟩,⟨⟨Z582,Z4922,Z582,Z582⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z5388 u90 90) u107 107) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨(R u57 Z2509 57),Z6743,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3679,(R Z7355 u28 28),Z3679,Z3679⟩⟩,⟨⟨(R u7 Z722 7),(R Z5021 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1771,(R (R Z5541 u63 63) u127 127),Z1771,Z1771⟩,⟨Z2757,Z6866,Z2757,Z2757⟩,⟨Z3879,(R (R Z7529 u28 28) u52 52),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4399,(R (R (R Z7764 u28 28) u44 44) u52 52),(R (R Z295 u66 66) u69 69)⟩,⟨(R Z968 u84 84),(R Z5198 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1995 7),(R (R Z5746 u63 63) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3321,(R Z7034 u52 52),Z3321,Z3321⟩⟩,⟨⟨Z452,(R (R (R Z4767 u63 63) u84 84) u127 127),Z452,Z452⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5306 u63 63) u127 127),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R (R Z2294 u112 112) u124 124),Z6291,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3534,(R Z7225 u52 52),Z3534,Z3534⟩⟩,⟨⟨Z598,(R Z4944 u90 90),Z598,Z598⟩,⟨Z1559,Z5425,Z1559,Z1559⟩,⟨Z2567,(R Z6775 u44 44),Z2567,Z2567⟩,⟨Z3735,(R Z7409 u52 52),Z3735,Z3735⟩⟩,⟨⟨Z770,(R (R (R Z5056 u63 63) u124 124) u127 127),Z770,Z770⟩,⟨(R (R (R Z1839 u34 34) u44 44) u52 52),(R (R (R Z5586 u63 63) u124 124) u127 127),(R (R (R Z1839 u34 34) u44 44) u52 52),(R (R (R Z1839 u34 34) u44 44) u52 52)⟩,⟨(R Z2851 u63 63),Z6886,(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨(R (R Z4046 u63 63) u127 127),(R Z7584 u44 44),(R (R Z4046 u63 63) u127 127),(R (R Z4046 u63 63) u127 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35464 ok35464)
