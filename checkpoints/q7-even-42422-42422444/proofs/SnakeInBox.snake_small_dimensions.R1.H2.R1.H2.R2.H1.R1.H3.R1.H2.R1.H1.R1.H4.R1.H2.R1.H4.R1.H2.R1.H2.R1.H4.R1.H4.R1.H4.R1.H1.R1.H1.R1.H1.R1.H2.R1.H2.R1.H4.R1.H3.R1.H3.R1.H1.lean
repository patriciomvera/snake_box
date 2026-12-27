import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s28182 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 102263909990428) (lf 155659) (lf 155659)) (node (lf 88255274378863047984037892) (lf 954857684640038940) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217785703672605851654) (lf 8412670160794827784246) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1144045712428351662) (lf 936857583271673926) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 9887580933094851559428) (lf 116557292929076) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 846773498580074636) (lf 1117015860944044060) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1712209) (lf 9150539933640156676168) (lf 1712209) (lf 1712209)) (node (lf 141304358756543) (lf 6272613645666841002010) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 46732801187861) (lf 1144024264971190283) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015777091735) (lf 837764092583641132) (lf 105015777091735) (lf 105015777091735)) (node (lf 1117015867118911640) (lf 1103469879702585366) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 3522857)) (node (node (lf 2214830093) (lf 864774695634239512) (lf 2214830093) (lf 2214830093)) (node (lf 140200551866527) (lf 864793387331960884) (lf 140200551866527) (lf 140200551866527)) (node (lf 195719848542244) (lf 720660611901685786) (lf 195719848542244) (lf 195719848542244)) (lf 3359079))) (node (node (node (lf 1335435) (lf 136347495137291) (lf 1335435) (lf 1335435)) (node (lf 88859811120685952419553286) (lf 139646432870428) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 114912455598217) (lf 8043645209526441345082) (lf 114912455598217) (lf 114912455598217)) (node (lf 2023651) (lf 828743704692031500) (lf 2023651) (lf 2023651))) (node (node (lf 1433745) (lf 864791188308672523) (lf 1433745) (lf 1433745)) (node (lf 11745452199) (lf 1035922479140667432) (lf 11745452199) (lf 11745452199)) (node (lf 14295916739) (lf 8412697198885266473044) (lf 14295916739) (lf 14295916739)) (node (lf 3195139) (lf 6272631663363885400096) (lf 3195139) (lf 3195139))) (node (node (lf 10268893331) (lf 1144034160575987723) (lf 10268893331) (lf 10268893331)) (node (lf 136902151184537) (lf 8412535047308448284716) (lf 136902151184537) (lf 136902151184537)) (node (lf 696349) (lf 16443572408) (lf 696349) (lf 696349)) (lf 3359031)) (node (node (lf 12819112095) (lf 8043618169236979400728) (lf 12819112095) (lf 12819112095)) (node (lf 141300197744825) (lf 981894675969933364) (lf 141300197744825) (lf 141300197744825)) (node (lf 128108608643271) (lf 936836692550746144) (lf 128108608643271) (lf 128108608643271)) (lf 3408249))) (node (node (node (lf 10000375941) (lf 116553870016523) (lf 10000375941) (lf 10000375941)) (node (lf 90067113590792198824411146) (lf 1026922976333217820) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1794251) (lf 9371927876426256826426) (lf 1794251) (lf 1794251)) (node (lf 7986798647) (lf 828750301761896460) (lf 7986798647) (lf 7986798647))) (node (node (lf 3288604689) (lf 954865381221548043) (lf 3288604689) (lf 3288604689)) (node (lf 91880723694654925561987088) (lf 954863182198259752) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1827015) (lf 9371954915616207143002) (lf 1827015) (lf 1827015)) (node (lf 3211535) (lf 1044931881579446308) (lf 3211535) (lf 3211535))) (node (node (lf 101715631349909) (lf 774702701744455704) (lf 101715631349909) (lf 101715631349909)) (node (lf 103916399583387) (lf 8486367059599694495788) (lf 103916399583387) (lf 103916399583387)) (node (lf 140202699612367) (lf 891789701160681484) (lf 140202699612367) (lf 140202699612367)) (lf 3473729)) (node (node (lf 87046200935750735069642768) (lf 9150485864056349065240) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5033730115) (lf 1144034160575987764) (lf 5033730115) (lf 5033730115)) (node (lf 9076843046387410583718) (lf 909818393321357350) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 9060024331))) (node (node (node (lf 7379382255801213173892) (lf 954857684640038923) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1351106279510458404) (lf 1035937872303685660) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5302214727) (lf 9150539929242110165056) (lf 5302214727) (lf 5302214727)) (node (lf 16712130745) (lf 6272613642368306118676) (lf 16712130745) (lf 16712130745))) (node (node (lf 1812111379) (lf 1008911878707740736) (lf 1812111379) (lf 1812111379)) (node (lf 12550824083) (lf 1117002666804314152) (lf 12550824083) (lf 12550824083)) (node (lf 1745049) (lf 134701584023594) (lf 1745049) (lf 1745049)) (node (lf 3326235) (lf 909828291610361904) (lf 3326235) (lf 3326235))) (node (node (lf 85232590957989897410068490) (lf 981868287690604568) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356211759) (lf 9371927868729675431980) (lf 35738356211759) (lf 35738356211759)) (node (lf 1153045214564843680) (lf 936830095480979476) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3342667)) (node (node (lf 11476967587) (lf 3489988636) (lf 11476967587) (lf 11476967587)) (node (lf 13490495683) (lf 7379562420672666271798) (lf 13490495683) (lf 13490495683)) (node (lf 15973564586) (lf 107764488667204) (lf 15973564586) (lf 15973564586)) (lf 954846693215076376)))) (node (node (node (node (lf 548883) (lf 109960491499548) (lf 548883) (lf 548883)) (node (lf 125355869642914) (lf 1035922479140667420) (lf 125355869642914) (lf 125355869642914)) (node (lf 15503794375) (lf 8412697182392592056374) (lf 15503794375) (lf 15503794375)) (node (lf 202317522141232) (lf 936859782294929482) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 11611021453) (lf 119856096297012) (lf 11611021453) (lf 11611021453)) (node (lf 4228259887) (lf 1144039658134208540) (lf 4228259887) (lf 4228259887)) (node (lf 5436416017) (lf 8486484168583169130568) (lf 5436416017) (lf 5436416017)) (node (lf 140203773386943) (lf 6272631660065350516762) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 954846693886673028) (lf 1008922873824018516) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015642742935) (lf 981879282806980652) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245066907) (lf 1103486373048336416) (lf 122610245066907) (lf 122610245066907)) (lf 3260715)) (node (node (lf 2214846491) (lf 1026904284635496472) (lf 2214846491) (lf 2214846491)) (node (lf 9371810785588751483038) (lf 1008908577555300404) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 128108474425541) (lf 891797397742075930) (lf 128108474425541) (lf 128108474425541)) (lf 3162479))) (node (node (node (lf 1597603) (lf 94567328481320) (lf 1597603) (lf 1597603)) (node (lf 127005875364007) (lf 954863182198259740) (lf 127005875364007) (lf 127005875364007)) (node (lf 15638077641) (lf 7822320309438543102010) (lf 15638077641) (lf 15638077641)) (node (lf 1859763) (lf 7453151215494289850380) (lf 1859763) (lf 1859763))) (node (node (lf 1695883) (lf 954863185889493046) (lf 1695883) (lf 1695883)) (node (lf 16040452263) (lf 102258474123304) (lf 16040452263) (lf 16040452263)) (node (lf 1728659) (lf 8412724220483030745172) (lf 1728659) (lf 1728659)) (node (lf 3318163) (lf 828753601639006240) (lf 3318163) (lf 3318163))) (node (node (lf 6715326495144419672198) (lf 1035951068658057312) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1116998273120780440) (lf 7379535393577343860780) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 69825364451359) (lf 134705745363024) (lf 69825364451359) (lf 69825364451359)) (lf 3359035)) (node (node (lf 14966579355) (lf 9371783742546483036184) (lf 14966579355) (lf 14966579355)) (node (lf 106115557171361) (lf 1117002666804314164) (lf 106115557171361) (lf 106115557171361)) (node (lf 131407277777063) (lf 792723703497883684) (lf 131407277777063) (lf 131407277777063)) (lf 3506553))) (node (node (node (lf 13221666949) (lf 123151745089547) (lf 13221666949) (lf 13221666949)) (node (lf 102815948431523) (lf 900825483422728220) (lf 102815948431523) (lf 102815948431523)) (node (lf 13624713357) (lf 9371954898024021098554) (lf 13624713357) (lf 13624713357)) (node (lf 16712130743) (lf 7010501415318493364236) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805715085) (lf 1008908580172857402) (lf 10805715085) (lf 10805715085)) (node (lf 105564995961004) (lf 954865381221548072) (lf 105564995961004) (lf 105564995961004)) (node (lf 1630359) (lf 9372063002007264231514) (lf 1630359) (lf 1630359)) (node (lf 3326223) (lf 828759099599880230) (lf 3326223) (lf 3326223))) (node (node (lf 12416393365) (lf 864774695634042904) (lf 12416393365) (lf 12416393365)) (node (lf 855787295844221098) (lf 8043681230626878980140) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 9371954918371161129118) (lf 127552745177100) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3162439)) (node (node (lf 864779649745617040) (lf 8412670144302153367576) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 13356277955) (lf 1144037459110920244) (lf 13356277955) (lf 13356277955)) (node (lf 136904835899593) (lf 101166479376426) (lf 136904835899593) (lf 136904835899593)) (lf 126452897726475))) (node (node (node (lf 900803498022609028) (lf 1008900883591462956) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1351106279510409228) (lf 1008922871206674460) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449731143) (lf 8486484164185122619456) (lf 7449731143) (lf 7449731143)) (node (lf 2105589) (lf 7453205263087864905748) (lf 2105589) (lf 2105589))) (node (node (lf 12013707411) (lf 1116998269764829248) (lf 12013707411) (lf 12013707411)) (node (lf 169328347856916) (lf 1026937269984591912) (lf 169328347856916) (lf 169328347856916)) (node (lf 2040009) (lf 134703328854084) (lf 2040009) (lf 2040009)) (node (lf 3244321) (lf 909831590682116158) (lf 3244321) (lf 3244321))) (node (node (lf 837756402512576650) (lf 1143997876691861528) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 96114251527134608588390430) (lf 8486529189186280128556) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6778806307) (lf 693636815114158102) (lf 6778806307) (lf 6778806307)) (lf 3342673)) (node (node (lf 12013854883) (lf 109955994943516) (lf 12013854883) (lf 12013854883)) (node (lf 125908377182403) (lf 8412580088802280210486) (lf 125908377182403) (lf 125908377182403)) (node (lf 8523735143) (lf 122058139828318) (lf 8523735143) (lf 8523735143)) (lf 1116976279532273688)))) (node (node (node (node (lf 1138821) (lf 119852807454731) (lf 1138821) (lf 1138821)) (node (lf 125355869642884) (lf 105557411659804) (lf 125355869642884) (lf 125355869642884)) (node (lf 44535120453701) (lf 8412724203990356328502) (lf 44535120453701) (lf 44535120453701)) (node (lf 974899) (lf 130857454076014) (lf 974899) (lf 974899))) (node (node (lf 385041) (lf 125351036878859) (lf 385041) (lf 385041)) (node (lf 7449468971) (lf 819749693805658152) (lf 7449468971) (lf 7449468971)) (node (lf 15101206729) (lf 8486511190180933402696) (lf 15101206729) (lf 15101206729)) (node (lf 1148553160883421374) (lf 828753601236353050) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 116558434312324) (lf 1117009265149542484) (lf 116558434312324) (lf 116558434312324)) (node (lf 9076653869361651925158) (lf 1116987273641361452) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122060489244826) (lf 134702523777060) (lf 122060489244826) (lf 122060489244826)) (lf 3457325)) (node (node (lf 2080595991) (lf 7084369463003828371480) (lf 2080595991) (lf 2080595991)) (node (lf 35738356162593) (lf 900825483422728244) (lf 35738356162593) (lf 35738356162593)) (node (lf 1099005867797004452) (lf 747685508200841248) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3408241))) (node (node (node (lf 2483134469) (lf 102258474024971) (lf 2483134469) (lf 2483134469)) (node (lf 1035927981531652230) (lf 1035927976698888220) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8560226109437932765320) (lf 9150485882748046737466) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 2007269) (lf 8781316788803793485836) (lf 2007269) (lf 2007269))) (node (node (lf 1433759) (lf 1008906378532012043) (lf 1433759) (lf 1433759)) (node (lf 3288719401) (lf 119852807651368) (lf 3288719401) (lf 3288719401)) (node (lf 5704933445) (lf 8486529211176512684116) (lf 5704933445) (lf 5704933445)) (node (lf 3514795) (lf 6272640672762163413028) (lf 3514795) (lf 3514795))) (node (node (lf 88520954929301) (lf 1117015862219309152) (lf 88520954929301) (lf 88520954929301)) (node (lf 1414164371814629418) (lf 8412553061706957799468) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101321435) (lf 693631317556019212) (lf 15101321435) (lf 15101321435)) (lf 3522875)) (node (node (lf 1318945) (lf 8265006119719660945432) (lf 1318945) (lf 1318945)) (node (lf 141300197695649) (lf 1026937269984591924) (lf 141300197695649) (lf 141300197695649)) (node (lf 131407143526567) (lf 936838891574001700) (lf 131407143526567) (lf 131407143526567)) (lf 3416479))) (node (node (node (lf 319495) (lf 136348502523944) (lf 319495) (lf 319495)) (node (lf 12550758563) (lf 1026926274868150300) (lf 12550758563) (lf 12550758563)) (node (lf 13960298636) (lf 8043681241621995257920) (lf 13960298636) (lf 13960298636)) (node (lf 2023655) (lf 1044928581433901068) (lf 2023655) (lf 2023655))) (node (node (lf 11879456905) (lf 1116994971498381370) (lf 11879456905) (lf 11879456905)) (node (lf 1466419) (lf 954868679756480552) (lf 1466419) (lf 1466419)) (node (lf 14161600663) (lf 9372063005305799114848) (lf 14161600663) (lf 14161600663)) (node (lf 3277079) (lf 891813892429758502) (lf 3277079) (lf 3277079))) (node (node (lf 12416393353) (lf 1008889885857382424) (lf 12416393353) (lf 12416393353)) (node (lf 855786745484361882) (lf 8265096202707324796972) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332689952801) (lf 738671711876317204) (lf 53332689952801) (lf 53332689952801)) (lf 3293511)) (node (node (lf 8265006124671624741008) (lf 8412697165899917639704) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 13624729795) (lf 1144040757645852724) (lf 13624729795) (lf 13624729795)) (node (lf 136355080093896) (lf 101166882029616) (lf 136355080093896) (lf 136355080093896)) (lf 83571943735320))) (node (node (node (lf 352267) (lf 1116987273641295883) (lf 352267) (lf 352267)) (node (lf 95119232770189) (lf 1144030862041055260) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966989007) (lf 8486511185782886891584) (lf 14966989007) (lf 14966989007)) (node (lf 2089087) (lf 1044926382947483668) (lf 2089087) (lf 2089087))) (node (node (lf 14161207443) (lf 981894678989979720) (lf 14161207443) (lf 14161207443)) (node (lf 34638307581975) (lf 1117012562409111592) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711950549) (lf 134705073684574) (lf 16711950549) (lf 16711950549)) (node (lf 3211559) (lf 127557308973136) (lf 3211559) (lf 3211559))) (node (node (lf 18143888236565) (lf 7084324427007554584600) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691405471) (lf 864791188308672564) (lf 106115691405471) (lf 106115691405471)) (node (lf 15369789603) (lf 792716006916489238) (lf 15369789603) (lf 15369789603)) (lf 3318163)) (node (node (lf 8338730055520019054755) (lf 125351036780572) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907571875973) (lf 8043681236124437119030) (lf 125907571875973) (lf 125907571875973)) (node (lf 8523735087) (lf 891817188951375934) (lf 8523735087) (lf 8523735087)) (lf 94560953008139)))) (node (node (node (node (lf 1204359) (lf 123154631229468) (lf 1204359) (lf 1204359)) (node (lf 30239724199971) (lf 123151745187868) (lf 30239724199971) (lf 30239724199971)) (node (lf 114912455614601) (lf 9371972910223507357750) (lf 114912455614601) (lf 114912455614601)) (node (lf 2023669) (lf 6051198665889813790732) (lf 2023669) (lf 2023669))) (node (node (lf 81605370723245044590002182) (lf 139646432870411) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702699) (lf 954857684640038952) (lf 11879702699) (lf 11879702699)) (node (lf 1728595) (lf 9371972920119112007752) (lf 1728595) (lf 1728595)) (node (lf 17249018081) (lf 855785094605422618) (lf 17249018081) (lf 17249018081))) (node (node (lf 10256524826167014998022) (lf 1008926172627337306) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 9076653868811560468630) (lf 7379517379178834346028) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 745557) (lf 134705745100848) (lf 745557) (lf 745557)) (lf 3391797)) (node (node (lf 6375596055) (lf 9371765728147973521432) (lf 6375596055) (lf 6375596055)) (node (lf 106115691421881) (lf 1026926274868150324) (lf 106115691421881) (lf 106115691421881)) (node (lf 61029808136231) (lf 855771899257929760) (lf 61029808136231) (lf 61029808136231)) (lf 3539313))) (node (node (node (lf 9463472261) (lf 109960223064104) (lf 9463472261) (lf 9463472261)) (node (lf 162730472685604) (lf 900822184887795740) (lf 162730472685604) (lf 162730472685604)) (node (lf 14698537163) (lf 8486457139288823463994) (lf 14698537163) (lf 14698537163)) (node (lf 8121147495) (lf 828747003226963980) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187857) (lf 864793392096739386) (lf 1187857) (lf 1187857)) (node (lf 4362477613) (lf 136347495333928) (lf 4362477613) (lf 4362477613)) (node (lf 1098995421161226388) (lf 9371981933915436531796) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3195149) (lf 7453250307880231714852) (lf 3195149) (lf 3195149))) (node (node (lf 10805780631) (lf 1144039658134208523) (lf 10805780631) (lf 10805780631)) (node (lf 11584834533905444192282) (lf 7822284272944942678060) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 140202833862815) (lf 765688911594078220) (lf 140202833862815) (lf 140202833862815)) (lf 3350935)) (node (node (lf 53330676293661) (lf 7822320290746845429784) (lf 53330676293661) (lf 53330676293661)) (node (lf 9445602264933595545760) (lf 1008926169741606964) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 131407143297191) (lf 101166210940966) (lf 131407143297191) (lf 131407143297191)) (lf 3441023))) (node (node (node (lf 1368199) (lf 819749693805658123) (lf 1368199) (lf 1368199)) (node (lf 26941055131661) (lf 954873077803057180) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465227) (lf 8043735284817523802176) (lf 5436465227) (lf 5436465227)) (node (lf 25233924214) (lf 6272586620770541846548) (lf 25233924214) (lf 25233924214))) (node (node (lf 14027202705) (lf 954868679756480519) (lf 14027202705) (lf 14027202705)) (node (lf 12550856883) (lf 1116998268757737512) (lf 12550856883) (lf 12550856883)) (node (lf 1108007568218308758) (lf 134700241846294) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3195163) (lf 127555698212902) (lf 3195163) (lf 3195163))) (node (node (lf 32437539397651) (lf 774702701744554008) (lf 32437539397651) (lf 32437539397651)) (node (lf 105565801365676) (lf 8265123224305089069100) (lf 105565801365676) (lf 105565801365676)) (node (lf 15101321377) (lf 855765302188163092) (lf 15101321377) (lf 15101321377)) (lf 3162443)) (node (node (lf 2885984291) (lf 9371954879332323426328) (lf 2885984291) (lf 2885984291)) (node (lf 1613893) (lf 8043618185729653817398) (lf 1613893) (lf 1613893)) (node (lf 16040681643) (lf 909823890879496240) (lf 16040681643) (lf 16040681643)) (lf 83572212269080))) (node (node (node (lf 1400971) (lf 102263909990452) (lf 1400971) (lf 1400971)) (node (lf 846773498580123812) (lf 1117012562409111580) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 16040714443) (lf 8043735289215570313288) (lf 16040714443) (lf 16040714443)) (node (lf 1720444884563509310) (lf 6051225692985136201750) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1220629) (lf 1035937874518523976) (lf 1220629) (lf 1220629)) (node (lf 105015777091763) (lf 1144037459110920232) (lf 105015777091763) (lf 105015777091763)) (node (lf 16711852185) (lf 134705744805900) (lf 16711852185) (lf 16711852185)) (lf 3326247)) (node (node (lf 1946378261) (lf 8412490000317058220056) (lf 1946378261) (lf 1946378261)) (node (lf 140200686117023) (lf 1008906378532012084) (lf 140200686117023) (lf 140200686117023)) (node (lf 1859779) (lf 909809597228335126) (lf 1859779) (lf 1859779)) (lf 3391845)) (node (node (lf 55528357437477) (lf 819749693805658140) (lf 55528357437477) (lf 55528357437477)) (node (lf 125908377182341) (lf 9150485880549023481910) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911023) (lf 936856483760046148) (lf 16040911023) (lf 16040911023)) (lf 9328558108))))) (node (node (node (node (node (lf 286731) (lf 105557411463179) (lf 286731) (lf 286731)) (node (lf 125905692565667) (lf 981879282806915100) (lf 125905692565667) (lf 125905692565667)) (node (lf 12027736546106405347334) (lf 8486457137089800208438) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 7449747505) (lf 999907978054975558) (lf 7449747505) (lf 7449747505))) (node (node (lf 9887652990688889487364) (lf 116553870114827) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1433647) (lf 1144037459110920220) (lf 1433647) (lf 1433647)) (node (lf 53331750412361) (lf 9371900862525073948744) (lf 53331750412361) (lf 53331750412361)) (node (lf 140204310388959) (lf 828750302701420570) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 117108257235091) (lf 981901273039798279) (lf 117108257235091) (lf 117108257235091)) (node (lf 101717107859607) (lf 864785690750517292) (lf 101717107859607) (lf 101717107859607)) (node (lf 1794139) (lf 134705744887830) (lf 1794139) (lf 1794139)) (lf 3162411)) (node (node (lf 1946329101) (lf 954846689523826712) (lf 1946329101) (lf 1946329101)) (node (lf 140200551833775) (lf 900822184887795764) (lf 140200551833775) (lf 140200551833775)) (node (lf 1603336999258325028) (lf 747682209665957914) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3408231))) (node (node (node (lf 1597579) (lf 136348770959388) (lf 1597579) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 837769590141796380) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15638012101) (lf 8265006138411358617658) (lf 15638012101) (lf 15638012101)) (node (lf 2023635) (lf 7010429357724455305228) (lf 2023635) (lf 2023635))) (node (node (lf 1695889) (lf 900819990092513334) (lf 1695889) (lf 1695889)) (node (lf 12819226795) (lf 1116987273641295912) (lf 12819226795) (lf 12819226795)) (node (lf 14295916691) (lf 8486484175180238897236) (lf 14295916691) (lf 14295916691)) (node (lf 3227907) (lf 6493992592248802672672) (lf 3227907) (lf 3227907))) (node (node (lf 12282175639) (lf 1144034161448697946) (lf 12282175639) (lf 12282175639)) (node (lf 105565532897432) (lf 8486322023603420708908) (lf 105565532897432) (lf 105565532897432)) (node (lf 1826911) (lf 134706147819630) (lf 1826911) (lf 1826911)) (lf 3408183)) (node (node (lf 14966595743) (lf 8264979098121896673304) (lf 14966595743) (lf 14966595743)) (node (lf 106115691323553) (lf 1008916274136809524) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108608643239) (lf 999887087334047776) (lf 128108608643239) (lf 128108608643239)) (lf 3424633))) (node (node (node (lf 11074117765) (lf 119852807553035) (lf 11074117765) (lf 11074117765)) (node (lf 10994466657705893576714) (lf 1035930175722176540) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14698504387) (lf 8412724206189379584058) (lf 14698504387) (lf 14698504387)) (node (lf 17114800375) (lf 7010483400919983849484) (lf 17114800375) (lf 17114800375))) (node (node (lf 5436088337) (lf 954865384912748602) (lf 5436088337) (lf 5436088337)) (node (lf 106114751783085) (lf 1008906378532012072) (lf 106114751783085) (lf 106114751783085)) (node (lf 2023647) (lf 9150612001129799385178) (lf 2023647) (lf 2023647)) (node (lf 3244303) (lf 909828290805055524) (lf 3244303) (lf 3244303))) (node (node (lf 10805780629) (lf 83566373601304) (lf 10805780629) (lf 10805780629)) (node (lf 105015911276699) (lf 9150449846254446313516) (lf 105015911276699) (lf 105015911276699)) (node (lf 140202699612319) (lf 909804099670196236) (lf 140202699612319) (lf 140202699612319)) (lf 3506497)) (node (node (lf 87046201075363972919787536) (lf 9371846792941266337816) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5033746499) (lf 1026943867054456884) (lf 5033746499) (lf 5033746499)) (node (lf 9076870067985174806694) (lf 936839991085629478) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 100064618266635))) (node (node (node (lf 900799099506311300) (lf 954857688331354156) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11068262641749675245580) (lf 1117002666804314140) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6375989323) (lf 9371900858127027437632) (lf 6375989323) (lf 6375989323)) (node (lf 17249018089) (lf 828750302298767380) (lf 17249018089) (lf 17249018089))) (node (node (lf 1812127763) (lf 1008911876090232843) (lf 1812127763) (lf 1812127763)) (node (lf 837769598262853778) (lf 1144024264971190312) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1843401) (lf 134701986676784) (lf 1843401) (lf 1843401)) (node (lf 3490077) (lf 127555698294832) (lf 3490077) (lf 3490077))) (node (node (lf 120407194820755) (lf 1026904284635398168) (lf 120407194820755) (lf 120407194820755)) (node (lf 69823350956087) (lf 8412724198492798189612) (lf 69823350956087) (lf 69823350956087)) (node (lf 1859683) (lf 999880490264281108) (lf 1859683) (lf 1859683)) (lf 3178833)) (node (node (lf 12013838499) (lf 100059182333980) (lf 12013838499) (lf 12013838499)) (node (lf 125907571876035) (lf 7822284278442500816950) (lf 125907571876035) (lf 125907571876035)) (node (lf 15168258218) (lf 108864000294982) (lf 15168258218) (lf 15168258218)) (lf 1008889888475185176)))) (node (node (node (node (lf 548899) (lf 116557292929052) (lf 548899) (lf 548899)) (node (lf 1026915284114751620) (lf 1144008871808172060) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15503777987) (lf 8486484158687564480566) (lf 15503777987) (lf 15503777987)) (node (lf 202317522141232) (lf 999913475613114448) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 11610988677) (lf 123154362794036) (lf 11610988677) (lf 11610988677)) (node (lf 7449485359) (lf 1117019159478976540) (lf 7449485359) (lf 7449485359)) (node (lf 12396644407632502259728) (lf 9150566955237920948296) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1153061708850118878) (lf 6493992588950267789338) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 116558434312338) (lf 1008922874092453972) (lf 116558434312338) (lf 116558434312338)) (node (lf 135802505322663) (lf 1008900880973856812) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610245001371) (lf 1103490771094913056) (lf 122610245001371) (lf 122610245001371)) (lf 3309867)) (node (node (lf 2214846487) (lf 1035911484024455192) (lf 2214846487) (lf 2214846487)) (node (lf 9371810785588483047582) (lf 1026922976333217844) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 125909316706469) (lf 909811796251590682) (lf 125909316706469) (lf 125909316706469)) (lf 3285391))) (node (node (node (lf 7158066364012550996100) (lf 9060122664) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 819750800901554310) (lf 981884780365135900) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14027399305) (lf 8043681238323460374586) (lf 14027399305) (lf 14027399305)) (node (lf 1728691) (lf 7674512144379207122956) (lf 1728691) (lf 1728691))) (node (node (lf 1302663) (lf 981884780365135883) (lf 1302663) (lf 1302663)) (node (lf 16040583343) (lf 105557411659816) (lf 16040583343) (lf 16040583343)) (node (lf 14698569923) (lf 8486511196778003169364) (lf 14698569923) (lf 14698569923)) (node (lf 3326211) (lf 855785095008075808) (lf 3326211) (lf 3326211))) (node (node (lf 1253401) (lf 1035951066443415563) (lf 1253401) (lf 1253401)) (node (lf 136352328261784) (lf 7822257251347178405932) (lf 136352328261784) (lf 136352328261784)) (node (lf 12913153249393756454942) (lf 134706148212846) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3391803)) (node (node (lf 12819095703) (lf 7379562404179991855128) (lf 12819095703) (lf 12819095703)) (node (lf 106115557105825) (lf 1144024264971190324) (lf 106115557105825) (lf 106115557105825)) (node (lf 135805324288199) (lf 101166076723236) (lf 135805324288199) (lf 135805324288199)) (lf 3539321))) (node (node (node (lf 13221798021) (lf 125351036780551) (lf 13221798021) (lf 13221798021)) (node (lf 11611234467) (lf 954868679756480540) (lf 11611234467) (lf 11611234467)) (node (lf 14027366541) (lf 8486529196882861523002) (lf 14027366541) (lf 14027366541)) (node (lf 17114783975) (lf 1044925282898968588) (lf 17114783975) (lf 17114783975))) (node (node (lf 11879456909) (lf 1008908580441292858) (lf 11879456909) (lf 11879456909)) (node (lf 97318457409680) (lf 981886979388424232) (lf 97318457409680) (lf 97318457409680)) (node (lf 2023575) (lf 9150612004428334268512) (lf 2023575) (lf 2023575)) (node (lf 3162391) (lf 1044931881713664038) (lf 3162391) (lf 3162391))) (node (node (lf 101715631349897) (lf 900803493189877784) (lf 101715631349897) (lf 101715631349897)) (node (lf 855787295844221082) (lf 8265042159511796252716) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1843297) (lf 675621317093015572) (lf 1843297) (lf 1843297)) (lf 3211591)) (node (node (lf 1008894837821472912) (lf 9150539907251877609496) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13624713411) (lf 1035953265466703924) (lf 13624713411) (lf 13624713411)) (node (lf 1117020816129425608) (lf 891806193835098154) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 83571943637016))) (node (node (node (lf 1138699) (lf 1008900880973791243) (lf 1138699) (lf 1138699)) (node (lf 97318390292645) (lf 1026937269984591900) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449862223) (lf 9150566950839874437184) (lf 7449862223) (lf 7449862223)) (node (lf 2105533) (lf 6493992585651732906004) (lf 2105533) (lf 2105533))) (node (node (lf 14161191059) (lf 1144019867529101376) (lf 14161191059) (lf 14161191059)) (node (lf 169328347742228) (lf 1144030862041055272) (lf 169328347742228) (lf 169328347742228)) (node (lf 1646745) (lf 134703463071814) (lf 1646745) (lf 1646745)) (node (lf 3277089) (lf 127556101013566) (lf 3277089) (lf 3277089))) (node (node (lf 981871590588432522) (lf 774702702281457688) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 96114251522628260181950494) (lf 9150611975841031946284) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15504023779) (lf 720658412878430230) (lf 15504023779) (lf 15504023779)) (lf 3391829)) (node (node (lf 15235080355) (lf 116553870016540) (lf 15235080355) (lf 15235080355)) (node (lf 15369576645) (lf 8486367065097252634678) (lf 15369576645) (lf 15369576645)) (node (lf 7449927759) (lf 15570763912) (lf 7449927759) (lf 7449927759)) (lf 2684583943)))) (node (node (node (node (lf 1204357) (lf 119856096296988) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 109955995041820) (lf 1368103) (lf 1368103)) (node (lf 180325276262468) (lf 9150593966940080570422) (lf 180325276262468) (lf 180325276262468)) (node (lf 811059) (lf 5534689831825006821388) (lf 811059) (lf 811059))) (node (node (lf 647185) (lf 125353654517812) (lf 647185) (lf 647185)) (node (lf 4228243495) (lf 837764092583575592) (lf 4228243495) (lf 4228243495)) (node (lf 14027399313) (lf 9150593976835685220424) (lf 14027399313) (lf 14027399313)) (node (lf 17249067257) (lf 6494019610548032061466) (lf 17249067257) (lf 17249067257))) (node (node (lf 1237015) (lf 1144030862041055243) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 1144008871808237612) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122060489179290) (lf 134705745002532) (lf 122060489179290) (lf 122060489179290)) (lf 3522861)) (node (node (lf 4228112411) (lf 7379517368183718068248) (lf 4228112411) (lf 4228112411)) (node (lf 175926223028272) (lf 954868679756480564) (lf 175926223028272) (lf 175926223028272)) (node (lf 1099004218327990436) (lf 765699906710356000) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3441009))) (node (node (node (lf 4630618117) (lf 102263909990440) (lf 4630618117) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 1116992771199516700) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1486230763019452426) (lf 9371846811632964010042) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 2007253) (lf 6051225687487578062860) (lf 2007253) (lf 2007253))) (node (node (lf 1695903) (lf 1008906381418037302) (lf 1695903) (lf 1695903)) (node (lf 4362477615) (lf 123151745187880) (lf 4362477615) (lf 4362477615)) (node (lf 1531270608053633044) (lf 9150611997831264501844) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3547567) (lf 828753601907441700) (lf 3547567) (lf 3547567))) (node (node (lf 10268893333) (lf 1144037459715145824) (lf 10268893333) (lf 10268893333)) (node (lf 1414164371814629402) (lf 8486340038001930223660) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 140202833862875) (lf 720652915320291340) (lf 140202833862875) (lf 140202833862875)) (lf 3244351)) (node (node (lf 53328528793625) (lf 8412580072309605793816) (lf 53328528793625) (lf 53328528793625)) (node (lf 141300197630113) (lf 1035944469373550644) (lf 141300197630113) (lf 141300197630113)) (node (lf 127008828350631) (lf 127554355789860) (lf 127008828350631) (lf 127008828350631)) (lf 3359103))) (node (node (node (lf 581639) (lf 136348770959400) (lf 581639) (lf 581639)) (node (lf 6862972516324592599178) (lf 1035933474257109020) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13557596300) (lf 8265042170506912530496) (lf 13557596300) (lf 13557596300)) (node (lf 16577781943) (lf 1044931879968833548) (lf 16577781943) (lf 16577781943))) (node (node (lf 14026940553) (lf 1144016568389681163) (lf 14026940553) (lf 14026940553)) (node (lf 3691421747) (lf 981890277923356712) (lf 3691421747) (lf 3691421747)) (node (lf 14966907031) (lf 9371981942711529554020) (lf 14966907031) (lf 14966907031)) (node (lf 3293463) (lf 909828290939273254) (lf 3293463) (lf 3293463))) (node (node (lf 6789122479188201341064) (lf 1026904284635299864) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953559227) (lf 8412670155297269645356) (lf 12953559227) (lf 12953559227)) (node (lf 6510223393) (lf 747678911131074580) (lf 6510223393) (lf 6510223393)) (lf 3342663)) (node (node (lf 1008911880453030032) (lf 9371927857734559154200) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 14161600707) (lf 7084387493895012302902) (lf 14161600707) (lf 14161600707)) (node (lf 136355080077512) (lf 855780695350951984) (lf 136355080077512) (lf 136355080077512)) (lf 83565568262155))) (node (node (node (lf 614411) (lf 1116987274916986924) (lf 614411) (lf 614411)) (node (lf 97318390243469) (lf 1008926169741606940) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040730831) (lf 9150593972437638709312) (lf 16040730831) (lf 16040730831)) (node (lf 69826438225983) (lf 7453250299084138692628) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12013756563) (lf 981894679258415176) (lf 12013756563) (lf 12013756563)) (node (lf 65424633159703) (lf 1144034160575987752) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101239449) (lf 16443572360) (lf 15101239449) (lf 15101239449)) (node (lf 3227943) (lf 127558248497246) (lf 3227943) (lf 3227943))) (node (node (lf 18143888236557) (lf 7379472332187444281368) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200686117051) (lf 900819985864507444) (lf 140200686117051) (lf 140200686117051)) (node (lf 1892579) (lf 101165137199126) (lf 1892579) (lf 1892579)) (lf 3342687)) (node (node (lf 1351717) (lf 136347495235612) (lf 1351717) (lf 1351717)) (node (lf 15369674949) (lf 8265042165009354391606) (lf 15369674949) (lf 15369674949)) (node (lf 13503584176538181550126) (lf 909831587460890686) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 94567328481308)))) (node (node (node (node (lf 1335431) (lf 125351036682251) (lf 1335431) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 125351036878876) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15638012103) (lf 9371981917422762115126) (lf 15638012103) (lf 15638012103)) (node (lf 2007267) (lf 6124985642184786214924) (lf 2007267) (lf 2007267))) (node (node (lf 1187979) (lf 837769590141796363) (lf 1187979) (lf 1187979)) (node (lf 11879702695) (lf 981879282806915112) (lf 11879702695) (lf 11879702695)) (node (lf 6107586627) (lf 9150620998433449492552) (lf 6107586627) (lf 6107586627)) (node (lf 17249018049) (lf 909828290133966874) (lf 17249018049) (lf 17249018049))) (node (node (lf 10256632912558071889926) (lf 1026940568519524363) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 106115288719513) (lf 7822239236948668891180) (lf 106115288719513) (lf 106115288719513)) (node (lf 745501) (lf 134702926594110) (lf 745501) (lf 745501)) (lf 3424565)) (node (node (lf 6375858207) (lf 7084387477402337886232) (lf 6375858207) (lf 6375858207)) (node (lf 106115691421873) (lf 1035933474257109044) (lf 106115691421873) (lf 106115691421873)) (node (lf 13208400242012121219142) (lf 882793497022201888) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3359091))) (node (node (node (lf 10000343173) (lf 109955994943499) (lf 10000343173) (lf 10000343173)) (node (lf 162730942472230) (lf 954865381221548060) (lf 162730942472230) (lf 162730942472230)) (node (lf 1695947) (lf 9371900854828492554298) (lf 1695947) (lf 1695947)) (node (lf 8121147447) (lf 7010456379322219577356) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214731789) (lf 864793387331960843) (lf 2214731789) (lf 2214731789)) (node (lf 3288702993) (lf 139646432870440) (lf 3288702993) (lf 3288702993)) (node (lf 1827027) (lf 8412724223781565628506) (lf 1827027) (lf 1827027)) (node (lf 3244301) (lf 1044928583044513828) (lf 3244301) (lf 3244301))) (node (node (lf 101715094462601) (lf 1117019160485757030) (lf 101715094462601) (lf 101715094462601)) (node (lf 105016045559979) (lf 8043645201829859950636) (lf 105016045559979) (lf 105016045559979)) (node (lf 14967070927) (lf 792710509358350348) (lf 14967070927) (lf 14967070927)) (lf 3375425)) (node (node (lf 53328528744465) (lf 8043681219631762702360) (lf 53328528744465) (lf 53328528744465)) (node (lf 9445602264933595480224) (lf 1026940568519524404) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 135805189808295) (lf 855775197792813094) (lf 135805189808295) (lf 135805189808295)) (lf 3473791))) (node (node (node (lf 1630343) (lf 837764092583575563) (lf 1630343) (lf 1630343)) (node (lf 24741897609229) (lf 981894675969933340) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465223) (lf 8265096213702441074752) (lf 5436465223) (lf 5436465223)) (node (lf 25233924214) (lf 828747003763834900) (lf 25233924214) (lf 25233924214))) (node (node (lf 7674638256168252833928) (lf 954868679756480523) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12282388643) (lf 1144019866924613672) (lf 12282388643) (lf 12282388643)) (node (lf 1843413) (lf 134700912934944) (lf 1843413) (lf 1843413)) (node (lf 3244315) (lf 1071957877524906022) (lf 3244315) (lf 3244315))) (node (node (lf 50031738724379) (lf 83566373699608) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 8412697176895033917484) (lf 1564735) (lf 1564735)) (node (lf 17248821457) (lf 882786899952435220) (lf 17248821457) (lf 17248821457)) (lf 3195211)) (node (node (lf 2886000675) (lf 8486529178191163850776) (lf 2886000675) (lf 2886000675)) (node (lf 55530236715075) (lf 8264979114614571089974) (lf 55530236715075) (lf 55530236715075)) (node (lf 15235375275) (lf 936845488643768368) (lf 15235375275) (lf 15235375275)) (lf 900803497418096664))) (node (node (node (lf 1663115) (lf 105562176487476) (lf 1663115) (lf 1663115)) (node (lf 792728653582860428) (lf 1144034160575987740) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972615) (lf 8265096218100487585864) (lf 14966972615) (lf 14966972615)) (node (lf 141304358953199) (lf 6272631657866327261206) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 29139004497941) (lf 1117002667811340360) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107957927) (lf 1117018059967332392) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711950537) (lf 1103472078591655956) (lf 16711950537) (lf 16711950537)) (lf 3408169)) (node (node (lf 1946378253) (lf 9371720692151699734552) (lf 1946378253) (lf 1946378253)) (node (lf 105015911309487) (lf 1026920777309929524) (lf 105015911309487) (lf 105015911309487)) (node (lf 1859747) (lf 936831194992607254) (lf 1859747) (lf 1859747)) (lf 3424613)) (node (node (lf 55528894308389) (lf 837764092583575580) (lf 55528894308389) (lf 55528894308389)) (node (lf 8412670170696942895236) (lf 9371846809433940754486) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 17114718415) (lf 999906878543347780) (lf 17114718415) (lf 17114718415)) (lf 100059182235655))))) (node (node (node (node (node (lf 548875) (lf 109960223064092) (lf 548875) (lf 548875)) (node (lf 125905692565637) (lf 1008900880973791260) (lf 125905692565637) (lf 125905692565637)) (node (lf 12027736546106338197510) (lf 9371900852629469298742) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 24696963152) (lf 127556637491270) (lf 24696963152) (lf 24696963152))) (node (node (lf 9887652997286160605194) (lf 116557561364532) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 3288719403) (lf 1035953265466703900) (lf 3288719403) (lf 3288719403)) (node (lf 5436465225) (lf 8265123239698251857992) (lf 5436465225) (lf 5436465225)) (node (lf 140204310388927) (lf 7010483408616565243930) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 117108257235077) (lf 981901273039798283) (lf 117108257235077) (lf 117108257235077)) (node (lf 135802102669479) (lf 900814488306352172) (lf 135802102669479) (lf 135802102669479)) (node (lf 6376087579) (lf 134705744920602) (lf 6376087579) (lf 6376087579)) (lf 3195179)) (node (node (lf 10477894764999764770828) (lf 981868287690702872) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 140200551833759) (lf 954865381221548084) (lf 140200551833759) (lf 140200551833759)) (node (lf 1603336999258325028) (lf 765696608175472666) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3424615))) (node (node (node (lf 1335443) (lf 139646432673803) (lf 1335443) (lf 1335443)) (node (lf 100617059360931) (lf 864791188308672540) (lf 100617059360931) (lf 100617059360931)) (node (lf 13490495625) (lf 8412580091001303466042) (lf 13490495625) (lf 13490495625)) (node (lf 2023603) (lf 7231790286609372577804) (lf 2023603) (lf 2023603))) (node (node (lf 1302667) (lf 900819990360948790) (lf 1302667) (lf 1302667)) (node (lf 16040452267) (lf 1144008871808172072) (lf 16040452267) (lf 16040452267)) (node (lf 1794259) (lf 9150566961834990714964) (lf 1794259) (lf 1794259)) (node (lf 3252619) (lf 828752502127362080) (lf 3252619) (lf 3252619))) (node (node (lf 12282159251) (lf 1026943869403299936) (lf 12282159251) (lf 12282159251)) (node (lf 136352328261814) (lf 9371765739143089799212) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825498701915) (lf 134705745215550) (lf 69825498701915) (lf 69825498701915)) (lf 3424567)) (node (node (lf 10671579287) (lf 8412553050711841521688) (lf 10671579287) (lf 10671579287)) (node (lf 141300197744817) (lf 1026930672914726964) (lf 141300197744817) (lf 141300197744817)) (node (lf 135805726957799) (lf 127554087354400) (lf 135805726957799) (lf 135805726957799)) (lf 3449251))) (node (node (node (lf 13221601413) (lf 119856096297000) (lf 13221601413) (lf 13221601413)) (node (lf 10994520702000933650442) (lf 1116994970222805020) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14027415749) (lf 8486511182484352008250) (lf 14027415749) (lf 14027415749)) (node (lf 16712130791) (lf 6272631652368769122316) (lf 16712130791) (lf 16712130791))) (node (node (lf 5436219409) (lf 981886979388424203) (lf 5436219409) (lf 5436219409)) (node (lf 106114751766673) (lf 1026920777309929512) (lf 106114751766673) (lf 106114751766673)) (node (lf 1826967) (lf 9371972930014716657754) (lf 1826967) (lf 1826967)) (node (lf 3260687) (lf 127555698196516) (lf 3260687) (lf 3260687))) (node (node (lf 101715094446217) (lf 819738698689249304) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015911211163) (lf 9371810775139363586092) (lf 105015911211163) (lf 105015911211163)) (node (lf 17114587343) (lf 936825697434468364) (lf 17114587343) (lf 17114587343)) (lf 3522881)) (node (node (lf 123708011454617) (lf 8043735262827291246616) (lf 123708011454617) (lf 123708011454617)) (node (lf 5570617411) (lf 1035951066443415604) (lf 5570617411) (lf 5570617411)) (node (lf 136904835916005) (lf 127554490007590) (lf 136904835916005) (lf 136904835916005)) (lf 105562176487435))) (node (node (node (lf 900803497552822404) (lf 981879282806915083) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1351106279510458380) (lf 1144024264971190300) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449731147) (lf 8265123235300205346880) (lf 7449731147) (lf 7449731147)) (node (lf 16712016057) (lf 7010483405318030360596) (lf 16712016057) (lf 16712016057))) (node (node (lf 10134659219) (lf 1026926274868150283) (lf 10134659219) (lf 10134659219)) (node (lf 29140480991253) (lf 981901273039798312) (lf 29140480991253) (lf 29140480991253)) (node (lf 2040033) (lf 16443179144) (lf 2040033) (lf 2040033)) (node (lf 3178785) (lf 1044943977012838448) (lf 3178785) (lf 3178785))) (node (node (lf 120409073901723) (lf 1035911484024356888) (lf 120409073901723) (lf 120409073901723)) (node (lf 69823216705591) (lf 8486511174787770613804) (lf 69823216705591) (lf 69823216705591)) (node (lf 6913040483) (lf 127553282048020) (lf 6913040483) (lf 6913040483)) (lf 3211601)) (node (node (lf 15235063971) (lf 102258474024988) (lf 15235063971) (lf 15235063971)) (node (lf 14295802051) (lf 8043645207327418089526) (lf 14295802051) (lf 14295802051)) (node (lf 130857051963562) (lf 111063023550538) (lf 130857051963562) (lf 130857051963562)) (lf 1008889885857349643)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116553869918219) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125355399856260) (lf 100059182432284) (lf 125355399856260) (lf 125355399856260)) (node (lf 8486430125394151096454) (lf 9150566945342316298294) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 24696717360) (lf 127557308579920) (lf 24696717360) (lf 24696717360))) (node (node (lf 774698310208405636) (lf 123154631229492) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3154468903) (lf 1144050653250650140) (lf 3154468903) (lf 3154468903)) (node (lf 14027448521) (lf 9371927884122838220872) (lf 14027448521) (lf 14027448521)) (node (lf 1153061708850118846) (lf 828752501724708890) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 954846693886673028) (lf 1026937269984591883) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 135802505322647) (lf 1026915279751774252) (lf 135802505322647) (lf 135802505322647)) (node (lf 120410684874907) (lf 134705744969760) (lf 120410684874907) (lf 120410684874907)) (lf 3391789)) (node (node (lf 4228128799) (lf 1116976278525083672) (lf 4228128799) (lf 4228128799)) (node (lf 9371806279240076607646) (lf 1035930175722176564) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 128108474179749) (lf 936833394015862810) (lf 128108474179749) (lf 128108474179749)) (lf 3309935))) (node (node (node (lf 1089541) (lf 3489988619) (lf 1089541) (lf 1089541)) (node (lf 1035923583015338118) (lf 1008906378532012060) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128107132035209) (lf 8265042167208377647162) (lf 128107132035209) (lf 128107132035209)) (node (lf 1108019663920054450) (lf 8191020978444014092300) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1433735) (lf 981884783653765174) (lf 1433735) (lf 1433735)) (node (lf 1450033) (lf 109955995041832) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 9150593983432754987092) (lf 14698569875) (lf 14698569875)) (node (lf 3449251) (lf 909828290536620064) (lf 3449251) (lf 3449251))) (node (node (lf 18143619768341) (lf 1117015861950873696) (lf 18143619768341) (lf 18143619768341)) (node (lf 1531963) (lf 8043618180232095678508) (lf 1531963) (lf 1531963)) (node (lf 12913288357932668928030) (lf 666609719791747084) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3440955)) (node (node (lf 14966841503) (lf 7822284261949826400280) (lf 14966841503) (lf 14966841503)) (node (lf 106115288670369) (lf 981901273039798324) (lf 106115288670369) (lf 106115288670369)) (node (lf 128108608413863) (lf 855774098281185316) (lf 128108608413863) (lf 128108608413863)) (lf 3187075))) (node (node (node (lf 1105927) (lf 125351036780555) (lf 1105927) (lf 1105927)) (node (lf 12550774955) (lf 981890277923356700) (lf 12550774955) (lf 12550774955)) (node (lf 13960298692) (lf 9371972912422530613306) (lf 13960298692) (lf 13960298692)) (node (lf 2089207) (lf 828753600296828940) (lf 2089207) (lf 2089207))) (node (node (lf 14026940557) (lf 1026922976333217803) (lf 14026940557) (lf 14026940557)) (node (lf 105564995960976) (lf 1008908577555300392) (lf 105564995960976) (lf 105564995960976)) (node (lf 14967005383) (lf 9371972933313251541088) (lf 14967005383) (lf 14967005383)) (node (lf 3211543) (lf 855785095410728998) (lf 3211543) (lf 3211543))) (node (node (lf 10805780617) (lf 954846689523630104) (lf 10805780617) (lf 10805780617)) (node (lf 855787295844155546) (lf 9371846803936382615596) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6510338129) (lf 693635715602530324) (lf 6510338129) (lf 6510338129)) (lf 3227975)) (node (node (lf 1008911880453079192) (lf 9371900836136794882072) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 14161584323) (lf 1117018059967332404) (lf 14161584323) (lf 14161584323)) (node (lf 136355080093924) (lf 909820592344612906) (lf 136355080093924) (lf 136355080093924)) (lf 83564762955787))) (node (node (node (lf 106507) (lf 1026915279751708679) (lf 106507) (lf 106507)) (node (lf 97318390292621) (lf 1035944469373550620) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448523) (lf 9371927879724791709760) (lf 14027448523) (lf 14027448523)) (node (lf 2007229) (lf 1044925283435839508) (lf 2007229) (lf 2007229))) (node (node (lf 10403111059) (lf 1144019866924613643) (lf 10403111059) (lf 10403111059)) (node (lf 1499191) (lf 1008926169741606952) (lf 1499191) (lf 1499191)) (node (lf 2039961) (lf 134703731507274) (lf 2039961) (lf 2039961)) (node (lf 3227941) (lf 127556503666756) (lf 3227941) (lf 3227941))) (node (node (lf 981886983952621706) (lf 6715389545532692463640) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 106115691405495) (lf 9371972904725949218860) (lf 106115691405495) (lf 106115691405495)) (node (lf 1876195) (lf 738672811387944982) (lf 1876195) (lf 1876195)) (lf 3490133)) (node (node (lf 12013887651) (lf 119852807553052) (lf 12013887651) (lf 12013887651)) (node (lf 13490495621) (lf 9371810780636921724982) (lf 13490495621) (lf 13490495621)) (node (lf 7449927727) (lf 130854232850542) (lf 7449927727) (lf 7449927727)) (lf 2684583947)))) (node (node (node (node (lf 1335429) (lf 123154362794012) (lf 1335429) (lf 1335429)) (node (lf 56628003282983) (lf 116553870114844) (lf 56628003282983) (lf 56628003282983)) (node (lf 128106595147973) (lf 9371954895824997842998) (lf 128106595147973) (lf 128106595147973)) (node (lf 679987) (lf 5682263784414951669772) (lf 679987) (lf 679987))) (node (node (lf 385055) (lf 136347495333899) (lf 385055) (lf 385055)) (node (lf 7449468967) (lf 864785690750451752) (lf 7449468967) (lf 7449468967)) (node (lf 15101206673) (lf 9371954905720602493000) (lf 15101206673) (lf 15101206673)) (node (lf 17249067233) (lf 828755800259641370) (lf 17249067233) (lf 17249067233))) (node (node (lf 30238650343447) (lf 1008926169741606919) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076626847213796245654) (lf 6863008545114027376684) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 120410617757850) (lf 134702523793446) (lf 120410617757850) (lf 120410617757850)) (lf 3178801)) (node (node (lf 6375596059) (lf 7822239225953552613400) (lf 6375596059) (lf 6375596059)) (node (lf 175926223028256) (lf 981890277923356724) (lf 175926223028256) (lf 175926223028256)) (node (lf 1099005867796758692) (lf 792721504474628128) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3457393))) (node (node (node (lf 2483200005) (lf 105562176487464) (lf 2483200005) (lf 2483200005)) (node (lf 26940786663461) (lf 1144014369366392860) (lf 26940786663461) (lf 26940786663461)) (node (lf 1486237360290619402) (lf 8043735281518988918842) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 2023543) (lf 6272586616372495335436) (lf 2023543) (lf 2023543))) (node (node (lf 1695919) (lf 1026920777309929483) (lf 1695919) (lf 1695919)) (node (lf 35737416605737) (lf 125351036878888) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295916693) (lf 9371972926716181774420) (lf 14295916693) (lf 14295916693)) (node (lf 3383707) (lf 828755800930730020) (lf 3383707) (lf 3383707))) (node (node (lf 88520954929289) (lf 1144037459110920203) (lf 88520954929289) (lf 88520954929289)) (node (lf 1414164371814563866) (lf 9371783753541599313964) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 17114603743) (lf 738667313829806092) (lf 17114603743) (lf 17114603743)) (lf 3277119)) (node (node (lf 35736342732825) (lf 9150449835259330035736) (lf 35736342732825) (lf 35736342732825)) (node (lf 7121298999747529801888) (lf 1117009263874179124) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 135805726941383) (lf 765703205245239334) (lf 135805726941383) (lf 135805726941383)) (lf 3383707))) (node (node (node (lf 1122439) (lf 94561490010119) (lf 1122439) (lf 1122439)) (node (lf 1417261) (lf 1116998268757737500) (lf 1417261) (lf 1417261)) (node (lf 13960249484) (lf 8486403099391829803072) (lf 13960249484) (lf 13960249484)) (node (lf 2023607) (lf 855785093665898508) (lf 2023607) (lf 2023607))) (node (node (lf 11879587985) (lf 1144016569262653498) (lf 11879587985) (lf 11879587985)) (node (lf 3959857203) (lf 1008911876090232872) (lf 3959857203) (lf 3959857203)) (node (lf 16577716375) (lf 134699570757644) (lf 16577716375) (lf 16577716375)) (node (lf 3326231) (lf 936849888703545382) (lf 3326231) (lf 3326231))) (node (node (lf 1269787) (lf 1116976278524887064) (lf 1269787) (lf 1269787)) (node (lf 12685107373) (lf 8486457131592242069548) (lf 12685107373) (lf 12685107373)) (node (lf 15101321425) (lf 792714907404861460) (lf 15101321425) (lf 15101321425)) (lf 3457353)) (node (node (lf 1335331) (lf 8412724187497681911832) (lf 1335331) (lf 1335331)) (node (lf 15235342531) (lf 7379535399074901999670) (lf 15235342531) (lf 15235342531)) (node (lf 16040878283) (lf 882802293115224112) (lf 16040878283) (lf 16040878283)) (lf 774702701744422923))) (node (node (node (lf 1155211) (lf 100059182432267) (lf 1155211) (lf 1155211)) (node (lf 103915728511117) (lf 1026940568519524380) (lf 103915728511117) (lf 103915728511117)) (node (lf 13893198023) (lf 9371954901322555981888) (lf 13893198023) (lf 13893198023)) (node (lf 1720444884563640414) (lf 855785094202769428) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14161240211) (lf 1008916276754251848) (lf 14161240211) (lf 14161240211)) (node (lf 11437512784544503578662) (lf 1026943867054456872) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711852233) (lf 134706147426414) (lf 16711852233) (lf 16711852233)) (node (lf 3260711) (lf 130857454469230) (lf 3260711) (lf 3260711))) (node (node (lf 2214830107) (lf 7822194189957278826520) (lf 2214830107) (lf 2214830107)) (node (lf 140200686117047) (lf 954863182198259764) (lf 140200686117047) (lf 140200686117047)) (node (lf 15504007363) (lf 882787999464062998) (lf 15504007363) (lf 15504007363)) (lf 3514795)) (node (node (lf 55528894275619) (lf 139646432772124) (lf 55528894275619) (lf 55528894275619)) (node (lf 14295801989) (lf 8412616117599299239990) (lf 14295801989) (lf 14295801989)) (node (lf 17114718439) (lf 936853185225162814) (lf 17114718439) (lf 17114718439)) (lf 9060122652)))) (node (node (node (node (lf 1597575) (lf 125353654517788) (lf 1597575) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 126450682724380) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490512009) (lf 7379562422871689527354) (lf 13490512009) (lf 13490512009)) (node (lf 2007251) (lf 6272559594774731063308) (lf 2007251) (lf 2007251))) (node (node (lf 1187975) (lf 837769595577647158) (lf 1187975) (lf 1187975)) (node (lf 12819243183) (lf 1008900880973791272) (lf 12819243183) (lf 12819243183)) (node (lf 1745107) (lf 9372062992111659581512) (lf 1745107) (lf 1745107)) (node (lf 17248821441) (lf 127555698114586) (lf 17248821441) (lf 17248821441))) (node (node (lf 10256632915856673923078) (lf 1035947767908483083) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 136902151184567) (lf 8043600165833586163756) (lf 136902151184567) (lf 136902151184567)) (node (lf 794709) (lf 134703463465030) (lf 794709) (lf 794709)) (lf 3473717)) (node (node (lf 10805829787) (lf 7379535382582227583000) (lf 10805829787) (lf 10805829787)) (node (lf 106115691389105) (lf 1144019866924613684) (lf 106115691389105) (lf 106115691389105)) (node (lf 13208400242012121219110) (lf 891800696276959264) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3252619))) (node (node (node (lf 11074084997) (lf 116553870016519) (lf 11074084997) (lf 11074084997)) (node (lf 162730942472228) (lf 981886979388424220) (lf 162730942472228) (lf 162730942472228)) (node (lf 14698504387) (lf 8265123232001670463546) (lf 14698504387) (lf 14698504387)) (node (lf 8523800679) (lf 7453178237092054122508) (lf 8523800679) (lf 8523800679))) (node (node (lf 3288473613) (lf 864793392365174842) (lf 3288473613) (lf 3288473613)) (node (lf 4362477609) (lf 837769590141796392) (lf 4362477609) (lf 4362477609)) (node (lf 1728711) (lf 8486511200076538052698) (lf 1728711) (lf 1728711)) (node (lf 3326221) (lf 828759099465662500) (lf 3326221) (lf 3326221))) (node (node (lf 10268893321) (lf 1144050654123114616) (lf 10268893321) (lf 10268893321)) (node (lf 105016045559963) (lf 8265006130714777223212) (lf 105016045559963) (lf 105016045559963)) (node (lf 17114587355) (lf 101164466110476) (lf 17114587355) (lf 17114587355)) (lf 3408193)) (node (node (lf 53330676293657) (lf 8265042148516679974936) (lf 53330676293657) (lf 53330676293657)) (node (lf 9445602264933327044768) (lf 1035947767908483124) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9076870068535266394310) (lf 882796795557085222) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3539327))) (node (node (node (lf 84122371432581) (lf 837764098019508268) (lf 84122371432581) (lf 84122371432581)) (node (lf 26941055082509) (lf 1008916274136809500) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376005711) (lf 8412670166292385923136) (lf 6376005711) (lf 6376005711)) (node (lf 25233924214) (lf 7010456383720266088468) (lf 25233924214) (lf 25233924214))) (node (node (lf 1204243) (lf 954868683447631936) (lf 1204243) (lf 1204243)) (node (lf 12282388627) (lf 954873077803057192) (lf 12282388627) (lf 12282388627)) (node (lf 1745097) (lf 134701181370404) (lf 1745097) (lf 1745097)) (node (lf 3277083) (lf 1044931881982099498) (lf 3277083) (lf 3277083))) (node (node (lf 85231410240267290920763402) (lf 900803493189976088) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356244535) (lf 8486484153190006341676) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101206689) (lf 891794099207192596) (lf 15101206689) (lf 15101206689)) (lf 3244363)) (node (node (lf 3422871587) (lf 9371972893730832941080) (lf 3422871587) (lf 3422871587)) (node (lf 55531042054213) (lf 8412553067204515938358) (lf 55531042054213) (lf 55531042054213)) (node (lf 15973761226) (lf 127555161096240) (lf 15973761226) (lf 15973761226)) (lf 900803497686532120))) (node (node (node (lf 1155085) (lf 105557411659787) (lf 1155085) (lf 1155085)) (node (lf 846773498580123788) (lf 1026943867054456860) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 16040714439) (lf 8412670170690432434248) (lf 16040714439) (lf 16040714439)) (node (lf 141304358887647) (lf 828753600967917590) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 46731190542357) (lf 1144024264971190279) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107957911) (lf 1144039658134208552) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101141145) (lf 134702523645972) (lf 15101141145) (lf 15101141145)) (lf 3424553)) (node (node (lf 18143888187405) (lf 819738698689445912) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200551866551) (lf 1035927976698888244) (lf 140200551866551) (lf 140200551866551)) (node (lf 1876069) (lf 999881589775908886) (lf 1876069) (lf 1876069)) (lf 3457381)) (node (node (lf 55528088969221) (lf 864785690750451740) (lf 55528088969221) (lf 55528088969221)) (node (lf 56630151028807) (lf 8043735279319965663286) (lf 56630151028807) (lf 56630151028807)) (node (lf 17114718383) (lf 127556503273540) (lf 17114718383) (lf 17114718383)) (lf 100064886702108))))) (node (node (node (node (node (lf 286739) (lf 109955994845195) (lf 286739) (lf 286739)) (node (lf 94569074278532) (lf 1026915279751708700) (lf 94569074278532) (lf 94569074278532)) (node (lf 13490512067) (lf 8265123229802647207990) (lf 13490512067) (lf 13490512067)) (node (lf 24696963120) (lf 1071965572093034566) (lf 24696963120) (lf 24696963120))) (node (node (lf 9731940485) (lf 119852807651339) (lf 9731940485) (lf 9731940485)) (node (lf 3288719399) (lf 1117018059967332380) (lf 3288719399) (lf 3288719399)) (node (lf 6510223433) (lf 8412697192288196706376) (lf 6510223433) (lf 6510223433)) (node (lf 140204310257855) (lf 6125057707475405668378) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 83572884127876) (lf 981901276328181844) (lf 83572884127876) (lf 83572884127876)) (node (lf 100617327796375) (lf 954857684640104492) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232909840411) (lf 134702523744288) (lf 52232909840411) (lf 52232909840411)) (lf 3244331)) (node (node (lf 1302559) (lf 1008889885857579032) (lf 1302559) (lf 1302559)) (node (lf 7084410014100092207262) (lf 981886979388424244) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 195719848296484) (lf 101165405634586) (lf 195719848296484) (lf 195719848296484)) (lf 3457383))) (node (node (node (lf 1597587) (lf 94560953106443) (lf 1597587) (lf 1597587)) (node (lf 127005875298467) (lf 900819985864507420) (lf 127005875298467) (lf 127005875298467)) (node (lf 128106595131529) (lf 9371810782835944980538) (lf 128106595131529) (lf 128106595131529)) (node (lf 1859795) (lf 7305577262904345001996) (lf 1859795) (lf 1859795))) (node (node (lf 1433739) (lf 954863182198259723) (lf 1433739) (lf 1433739)) (node (lf 12819226791) (lf 100059182432296) (lf 12819226791) (lf 12819226791)) (node (lf 1728707) (lf 9371927890719907987540) (lf 1728707) (lf 1728707)) (node (lf 3293443) (lf 1044925284241145888) (lf 3293443) (lf 3293443))) (node (node (lf 12282224791) (lf 1026943867054456843) (lf 12282224791) (lf 12282224791)) (node (lf 136351858475160) (lf 7084387488397454164012) (lf 136351858475160) (lf 136351858475160)) (node (lf 69825364451407) (lf 134705745281094) (lf 69825364451407) (lf 69825364451407)) (lf 3522871)) (node (node (lf 12819095707) (lf 9150422813661565763608) (lf 12819095707) (lf 12819095707)) (node (lf 106115557171377) (lf 1035937872303685684) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407277777095) (lf 765702105733611556) (lf 131407277777095) (lf 131407277777095)) (lf 3473785))) (node (node (node (lf 11074183301) (lf 123154362794024) (lf 11074183301) (lf 11074183301)) (node (lf 11745468587) (lf 1144016568389681180) (lf 11745468587) (lf 11745468587)) (node (lf 14027415693) (lf 9150593969139103825978) (lf 14027415693) (lf 14027415693)) (node (lf 2040055) (lf 828752500785184780) (lf 2040055) (lf 2040055))) (node (node (lf 9731940489) (lf 981886982677020730) (lf 9731940489) (lf 9731940489)) (node (lf 864788446912544912) (lf 1144014369366392872) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 2023623) (lf 9150621008329054142554) (lf 2023623) (lf 2023623)) (node (lf 3293455) (lf 828755801064947750) (lf 3293455) (lf 3293455))) (node (node (lf 10268876937) (lf 837753097467166744) (lf 10268876937) (lf 10268876937)) (node (lf 102816351084699) (lf 7822320301741961707564) (lf 102816351084699) (lf 102816351084699)) (node (lf 17114587295) (lf 999876092217769996) (lf 17114587295) (lf 17114587295)) (lf 3547567)) (node (node (lf 123708011454609) (lf 8265096191712208519192) (lf 123708011454609) (lf 123708011454609)) (node (lf 6644359235) (lf 1117015860944044084) (lf 6644359235) (lf 6644359235)) (node (lf 128108608659657) (lf 792727002032767018) (lf 128108608659657) (lf 128108608659657)) (lf 123154362793995))) (node (node (node (lf 900803498022609030) (lf 981879286095626284) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1351104630041640972) (lf 981901273039798300) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6375989319) (lf 8412697187890150195264) (lf 6375989319) (lf 6375989319)) (node (lf 9445854497302812360888) (lf 7305631310497920057364) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10403094675) (lf 1035933476472012864) (lf 10403094675) (lf 10403094675)) (node (lf 169328347856932) (lf 1008922871206674472) (lf 169328347856932) (lf 169328347856932)) (node (lf 1843353) (lf 134702926200894) (lf 1843353) (lf 1843353)) (node (lf 3211553) (lf 1071984266475061296) (lf 3211553) (lf 3211553))) (node (node (lf 120409073868947) (lf 1116976278524985368) (lf 120409073868947) (lf 120409073868947)) (node (lf 96111964126363120197550110) (lf 9371954890327439704108) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6778806339) (lf 1071938084302340116) (lf 6778806339) (lf 6778806339)) (lf 3244369)) (node (node (lf 11476983971) (lf 105557411561500) (lf 11476983971) (lf 11476983971)) (node (lf 15369543875) (lf 8265006136212335362102) (lf 15369543875) (lf 15369543875)) (node (lf 1957999) (lf 114361558433872) (lf 1957999) (lf 1957999)) (lf 1035911486239457304)))) (node (node (node (node (lf 1106053) (lf 116557561364508) (lf 1106053) (lf 1106053)) (node (lf 1026915284114751620) (lf 102258474123292) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1646665) (lf 9371927874227233570870) (lf 1646665) (lf 1646665)) (node (lf 974947) (lf 1071971069651173456) (lf 974947) (lf 974947))) (node (node (lf 253969) (lf 125351036878855) (lf 253969) (lf 253969)) (node (lf 4228243499) (lf 94561490010152) (lf 4228243499) (lf 4228243499)) (node (lf 15101206735) (lf 8412724213885960978504) (lf 15101206735) (lf 15101206735)) (node (lf 1153061708849987774) (lf 7453223280784909303834) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 116558232961156) (lf 1117009263874179083) (lf 116558232961156) (lf 116558232961156)) (node (lf 7010591510958326464662) (lf 1035922479140732972) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122060489244874) (lf 1103512761327796256) (lf 122060489244874) (lf 122060489244874)) (lf 3440941)) (node (node (lf 6375612447) (lf 1143997876691959832) (lf 6375612447) (lf 6375612447)) (node (lf 1581121) (lf 1144016568389681204) (lf 1581121) (lf 1581121)) (node (lf 1099005867797004484) (lf 738678308946083872) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3375473))) (node (node (node (lf 1409392645) (lf 9328558120) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981061849222) (lf 1026920777309929500) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15638012041) (lf 8486403096093294919738) (lf 15638012041) (lf 15638012041)) (node (lf 2040053) (lf 1044916486805815308) (lf 2040053) (lf 2040053))) (node (node (lf 1695879) (lf 1008906381149601846) (lf 1695879) (lf 1695879)) (node (lf 3288719405) (lf 116553870114856) (lf 3288719405) (lf 3288719405)) (node (lf 1744981) (lf 9371954912317672259668) (lf 1744981) (lf 1744981)) (node (lf 3482023) (lf 127555698163744) (lf 3482023) (lf 3482023))) (node (node (lf 153933775577108) (lf 1117015860944044043) (lf 153933775577108) (lf 153933775577108)) (node (lf 34638576050203) (lf 8264979109117012951084) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913288357382577569822) (lf 675616919046504460) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3473723)) (node (node (lf 8191210140627843104918) (lf 8043645190834743672856) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 141300197695665) (lf 1008922871206674484) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407143526599) (lf 909817293809729572) (lf 131407143526599) (lf 131407143526599)) (lf 3219847))) (node (node (node (lf 188423) (lf 125353654517800) (lf 188423) (lf 188423)) (node (lf 12550791339) (lf 1008911876090232860) (lf 12550791339) (lf 12550791339)) (node (lf 114362766885004) (lf 7822320312737077985344) (lf 114362766885004) (lf 114362766885004)) (node (lf 17114783927) (lf 1044926382410612748) (lf 17114783927) (lf 17114783927))) (node (node (lf 10805715081) (lf 1116994970222805003) (lf 10805715081) (lf 10805715081)) (node (lf 105564995944592) (lf 1026922976333217832) (lf 105564995944592) (lf 105564995944592)) (node (lf 14967005335) (lf 9150621011627589025888) (lf 14967005335) (lf 14967005335)) (node (lf 3227927) (lf 882806693175001126) (lf 3227927) (lf 3227927))) (node (node (lf 12416458905) (lf 981868287690506264) (lf 12416458905) (lf 12416458905)) (node (lf 846779546229620890) (lf 8043735273822407524396) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6510338081) (lf 720657313366802452) (lf 6510338081) (lf 6510338081)) (lf 3260743)) (node (node (lf 1008911880453079184) (lf 8265123213309972791320) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15235326147) (lf 1144039658134208564) (lf 15235326147) (lf 15235326147)) (node (lf 1117020816129425608) (lf 936842190108885034) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 83572212072472))) (node (node (node (lf 221195) (lf 1026915279751708683) (lf 221195) (lf 221195)) (node (lf 103915460059301) (lf 1117009263874179100) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027448519) (lf 8412724209487914467392) (lf 14027448519) (lf 14027448519)) (node (lf 17181868220) (lf 828753600833699860) (lf 17181868220) (lf 17181868220))) (node (node (lf 12013723795) (lf 954873081225707592) (lf 12013723795) (lf 12013723795)) (node (lf 30239992635415) (lf 1026940568519524392) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101239497) (lf 134704134160464) (lf 15101239497) (lf 15101239497)) (node (lf 3162407) (lf 127556637884486) (lf 3162407) (lf 3162407))) (node (node (lf 981886983751221386) (lf 6862963498122637312024) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 106115691405487) (lf 837769590141796404) (lf 106115691405487) (lf 106115691405487)) (node (lf 15369789635) (lf 747680010642702358) (lf 15369789635) (lf 15369789635)) (lf 3277151)) (node (node (lf 15235113123) (lf 123151745089564) (lf 15235113123) (lf 15235113123)) (node (lf 125908377215173) (lf 7822320307239519846454) (lf 125908377215173) (lf 125908377215173)) (node (lf 8523735119) (lf 882809989696618558) (lf 8523735119) (lf 8523735119)) (lf 9328459804)))) (node (node (node (node (lf 1597573) (lf 123151744991243) (lf 1597573) (lf 1597573)) (node (lf 56628540153895) (lf 119852807651356) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027399367) (lf 8486529194683838267446) (lf 14027399367) (lf 14027399367)) (node (lf 1666396739890462770) (lf 5903624713299868942348) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 647215) (lf 136348770959412) (lf 647215) (lf 647215)) (node (lf 7449600047) (lf 900814488306286632) (lf 7449600047) (lf 7449600047)) (node (lf 1008921229322158224) (lf 9150611991234194735176) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17249067201) (lf 7453250302382673575962) (lf 17249067201) (lf 17249067201))) (node (node (lf 84022336846697872777953286) (lf 1008926169741606923) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653869361651826838) (lf 7084369473998944649260) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794715) (lf 134705745018918) (lf 794715) (lf 794715)) (lf 3375413)) (node (node (lf 4228112407) (lf 8412535036313332006936) (lf 4228112407) (lf 4228112407)) (node (lf 175926222913568) (lf 1008911876090232884) (lf 175926222913568) (lf 175926222913568)) (node (lf 1892455) (lf 101165808287776) (lf 1892455) (lf 1892455)) (lf 3482023))) (node (node (node (lf 4630683653) (lf 105557411561483) (lf 4630683653) (lf 4630683653)) (node (lf 1333091880732508196) (lf 864793387331960860) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 12175256455500754599946) (lf 8265096210403906191418) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8523817079) (lf 6493947545257412608012) (lf 8523817079) (lf 8523817079))) (node (node (lf 7600842271574581133446) (lf 1116992772475125814) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3288703017) (lf 126450682724392) (lf 3288703017) (lf 3288703017)) (node (lf 14295802005) (lf 9150621005030519259220) (lf 14295802005) (lf 14295802005)) (node (lf 3178765) (lf 7010528450110397169700) (lf 3178765) (lf 3178765))) (node (node (lf 101715631349911) (lf 1117018059967332363) (lf 101715631349911) (lf 101715631349911)) (node (lf 1414162721943142426) (lf 7379562415175108132908) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 140202833862863) (lf 747674513084563468) (lf 140202833862863) (lf 140202833862863)) (lf 3309887)) (node (node (lf 53328528777241) (lf 9371810764144247308312) (lf 53328528777241) (lf 53328528777241)) (node (lf 9445602264933595545776) (lf 1144030862041055284) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 135805726941351) (lf 792724803009511462) (lf 135805726941351) (lf 135805726941351)) (lf 3408255))) (node (node (node (lf 1237127) (lf 94561490010123) (lf 1237127) (lf 1237127)) (node (lf 26941055131685) (lf 1144019866924613660) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 9371846814931498893376) (lf 1695823) (lf 1695823)) (node (lf 2039929) (lf 127555697999884) (lf 2039929) (lf 2039929))) (node (node (lf 14027071633) (lf 900825487650652224) (lf 14027071633) (lf 14027071633)) (node (lf 3959873587) (lf 1026926274868150312) (lf 3959873587) (lf 3959873587)) (node (lf 16577519767) (lf 134700107628564) (lf 16577519767) (lf 16577519767)) (node (lf 3490073) (lf 999900283486847014) (lf 3490073) (lf 3490073))) (node (node (lf 32437673631771) (lf 1143997876691763224) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953559213) (lf 9371900847131911159852) (lf 12953559213) (lf 12953559213)) (node (lf 17248821471) (lf 101165002981396) (lf 17248821471) (lf 17248821471)) (lf 3490121)) (node (node (lf 2617548835) (lf 9150593950447406153752) (lf 2617548835) (lf 2617548835)) (node (lf 8338874188302428700867) (lf 7822257256844736544822) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16040878251) (lf 891809492369981488) (lf 16040878251) (lf 16040878251)) (lf 83571943833624))) (node (node (node (lf 1269899) (lf 102258474123275) (lf 1269899) (lf 1269899)) (node (lf 103915460010125) (lf 1035947767908483100) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972619) (lf 9371972915721065496640) (lf 14966972619) (lf 14966972619)) (node (lf 1720444884563640382) (lf 127555698065428) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 7748434236364146507923) (lf 1026930675263766600) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503578646) (lf 1117015860944044072) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14295834777) (lf 1103463281961631756) (lf 14295834777) (lf 14295834777)) (lf 3309863)) (node (node (lf 15944730714125) (lf 8043555118842196099096) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200686117039) (lf 981884780365135924) (lf 140200686117039) (lf 140200686117039)) (node (lf 15504007331) (lf 891795198718820374) (lf 15504007331) (lf 15504007331)) (lf 3375461)) (node (node (lf 29140078370853) (lf 94561490010140) (lf 29140078370853) (lf 29140078370853)) (node (lf 15369543813) (lf 8486403093894271664182) (lf 15369543813) (lf 15369543813)) (node (lf 16040911055) (lf 909834885995774020) (lf 16040911055) (lf 16040911055)) (lf 3489890315)))) (node (node (node (node (lf 1204363) (lf 126450682527755) (lf 1204363) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 136347495333916) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128106595147913) (lf 7822284280641524072506) (lf 128106595147913) (lf 128106595147913)) (node (lf 2007219) (lf 6493920523659648335884) (lf 2007219) (lf 2007219))) (node (node (lf 1302673) (lf 864791193073483830) (lf 1302673) (lf 1302673)) (node (lf 16040468655) (lf 1026915279751708712) (lf 16040468655) (lf 16040468655)) (node (lf 14698586323) (lf 8265123246295321624660) (lf 14698586323) (lf 14698586323)) (node (lf 1157564758855778496) (lf 7674701303260138422298) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 10256632915856606773254) (lf 1117012563684425818) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 136901614297241) (lf 8264961094718503436332) (lf 136901614297241) (lf 136901614297241)) (node (lf 794653) (lf 134705074077790) (lf 794653) (lf 794653)) (lf 3522869)) (node (node (lf 10805829783) (lf 7822257240352062128152) (lf 10805829783) (lf 10805829783)) (node (lf 106115691389089) (lf 954873077803057204) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407277777123) (lf 909815094786474016) (lf 131407277777123) (lf 131407277777123)) (lf 3375481))) (node (node (node (lf 13221568645) (lf 116557292929064) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 1008908577555300380) (lf 1400875) (lf 1400875)) (node (lf 1663171) (lf 9150566947541339553850) (lf 1663171) (lf 1663171)) (node (lf 8523800631) (lf 6272613637970259607564) (lf 8523800631) (lf 8523800631))) (node (node (lf 5435957261) (lf 900822189115768890) (lf 5435957261) (lf 5435957261)) (node (lf 3288670225) (lf 864791188308672552) (lf 3288670225) (lf 3288670225)) (node (lf 1728663) (lf 9150593986731289870426) (lf 1728663) (lf 1728663)) (node (lf 3162383) (lf 7010555471708161441828) (lf 3162383) (lf 3162383))) (node (node (lf 12416393367) (lf 83565568294936) (lf 12416393367) (lf 12416393367)) (node (lf 103916399648939) (lf 8412580083304722071596) (lf 103916399648939) (lf 103916399648939)) (node (lf 14967070879) (lf 882782501905924108) (lf 14967070879) (lf 14967070879)) (lf 3440961)) (node (node (lf 87045020344130017658339344) (lf 8486403077401597247512) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 4765294659) (lf 1117012562409111604) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394278) (lf 891803994811842598) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 83571943604235))) (node (node (node (lf 684626317392527492) (lf 864785690750451723) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11068262641749675245580) (lf 1026930672914726940) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7449747535) (lf 8486457142587358347328) (lf 7449747535) (lf 7449747535)) (node (lf 3080313) (lf 7453178241490100633620) (lf 3080313) (lf 3080313))) (node (node (lf 1543675923) (lf 981890281211904064) (lf 1543675923) (lf 1543675923)) (node (lf 12550824099) (lf 1008916274136809512) (lf 12550824099) (lf 12550824099)) (node (lf 2040021) (lf 134701315588134) (lf 2040021) (lf 2040021)) (node (lf 3293467) (lf 127555698245674) (lf 3293467) (lf 3293467))) (node (node (lf 85232590831888008332066826) (lf 954846689523728408) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823350956091) (lf 9150566939844758159404) (lf 69823350956091) (lf 69823350956091)) (node (lf 17248821409) (lf 909808497716707348) (lf 17248821409) (lf 17248821409)) (lf 3260747)) (node (node (lf 11208532131) (lf 94560953106460) (lf 11208532131) (lf 11208532131)) (node (lf 55530236715013) (lf 9371783759039157452854) (lf 55530236715013) (lf 55530236715013)) (node (lf 15973761194) (lf 104465953783870) (lf 15973761194) (lf 15973761194)) (lf 954846692946640920))) (node (node (node (lf 80999653353768227677749252) (lf 109960223064116) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 846771849111306380) (lf 1035951066443415580) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040845519) (lf 8486457146985404858440) (lf 16040845519) (lf 16040845519)) (node (lf 141304358887615) (lf 127555698081814) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 46732801155093) (lf 1144024265575612488) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015777091751) (lf 819749693805723692) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711950489) (lf 134705744871444) (lf 16711950489) (lf 16711950489)) (lf 3457321)) (node (node (lf 2214830101) (lf 837753097467363352) (lf 2214830101) (lf 2214830101)) (node (lf 140200551866543) (lf 1144014369366392884) (lf 140200551866543) (lf 140200551866543)) (node (lf 195719848542276) (lf 127553416265750) (lf 195719848542276) (lf 195719848542276)) (lf 3539301)) (node (node (lf 55528894341157) (lf 900814488306286620) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027628456416746422278) (lf 8265096208204882935862) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 140203773452463) (lf 1071964472581406788) (lf 140203773452463) (lf 140203773452463)) (lf 102258473926667))))))
set_option maxRecDepth 524288 in
private def p28182 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d663d687888e8f1eb43ac47458e8e1d12398c7470e611c7e3a3871e8e271d1c38947018e8e1c023abc7750ead1b8e3ba86e28efb1e5c3c347558f2e1d523b9c7970ef9185e3da86168ee31ed43c047398e721dca3b4c7390ed11dbe3b8878c8dd71e2c3b746ab8f161baa350c7af0d41185e3cd8616801b1aac00646a38d460032350c6a1001940361978193051e0d9a7b0c0511ec13dbe071804f1edd40160c49004a017031c01c805e9e7301e479c426f80f209ba2c8c6310b2108ae02c822a84670164119422f80b208ba116c059045908c602c823084a701e41294f0d80f23c32206c05b081904a602b812880c30154030406780aa019a046c0750119163e318858e8b2b18c42ca45938c62164a25cc6330971018e02a80628ccf18bc3334f0180ee3c020b5c07702d505a603b816882df01dc0b74f19807a3c6278dc0d31e35074e01f81d2a0131a54337500785563e6a098c057033e04dc09440e5833e015c09880e4a00b01bc070817102b9400e2bc802aa0031a7c33747118f2e1c427dbc69d1e493cb60d1855903951cde2a48733894a145236ecfb70db91bce3b88736877b1bcc3ce8732876b0ef433583b48ec31ce43b046f7807a3cb2353c00d0d4e1bda7ffc0df025a045a7fec0cb05993fee0fd8f0a9ff30a6c16547058e0a0912210c03f08413fde02a803d00c51b1602a8ff681331b1404c4ff789ce138c0304ff581b23fce23880b69fe33e040414fef94460d8c51b4069827a01a27f6c0710d493fae3cc87470e8a0e5a7f4c6d90e953f9e31b8f8a9fcb3ee40e14fe3878610da110c22101313d861468f609fbf03647ef4fe18e961d6e3d7875a9fbf01e414c80b69fbb016414d80b69fb3064c0378fd89fb7028c05a82ca9fb3038c17886a49faf028c1664f639ec60262364c6c9013119ce339852e9ee7027c05882ca8d7f1afc04c421184220872110cf7304410da633983688e6b1e2c39a4fd5813e02c41664fd384aa0b1a7e8c6cf0db51c2e3b8870a8ea71ce43a94fcf873a0b327c0cf8101313f3602182711f97078410346c18d82026278ac09909163c5435f4fc99f5e0e5a120c32f04813f1e14e83889f8b01c41204fc3846e1bfc3d347198f621c627e0c2b5072d3efe1af83929f7b0e5c3a2865f0e8e1eaa7ddc7b70e571ec43954fb98d9e1ba27dbc78b0e113ed6332832a9f6703541664fb18ed21ce435e4faf8f461cfa7d6c7ab1ea11a9e3b886a68edb1c7437fc7970dfd1ac6358876c9f230b540fb8f909f570af41c947a38f4a1e8a363c6c701313ea67c582e89f4f1c8c3d8872b06651dae3d8876a9f4b0b54174473b85aa0cca394c3930e761ca27d1c2d505cd3e860d3838c9f3f0b5c1b283328f671ed43d98f5a9f3b0b5435ac3330d6a1ca27cdc473016d3e6623f85489eff031c7bf4f5f813e02947af4f9780ae06ac18081289f2b0b547c84f6d84861c1604c8f6d0e091c0e3d687029e5700f47954f938f3a1bca08cc04f02311a9602786a49f230b9c7c7c1eb06653e363da87289f173d6432d47198e320b9a35cc7af0d713e2678187769ef701c402881db1ef6090c7c3c6f11f0b1ebc3824f739ee61bca7c1c0511ef53e0635f87ad0d6d3dfe03a803901191b0e36180989efb026420086c30e9b1e743a64f7b83b608727bcc3c308093c6e01e8f1a9eef01ec23680b69eeb3dd404c4f719ee20262367c79d0d9d3dd63678f738f3a1b0a7b8c6c50b56045a352c0990d861a94367811e8d971eb43654f67809e3d9a377c78b0db90b0637782c09edf064408b405f80aa017a36cc7af0db11d263d687489edb1ebc3604f6b87460e223afc6dd0f161d7a7b4c6e503813d8e7b186c682db01dc0b64f6781c63d9604c86c30d4a1b3c08c40e581ca04a2368c6d10f161bd27b1c21b0d531aa437b42118dee026435486c68413082400a82109ec3076c10d47158582026438a87ad0d7d3d7e020808c80cb01540324795896e0432357c6af0f293d1600b8029040d3c1631b8f048e4f195418d812305b60c4a359c6b30e4d07ae7a2872883d307a40f5862c8d631ac43d44f5d8d6a1eca7adc6370cf13cf679e87289eb31e847abc7b10e311ab63d186ad0e7e0e4a35ac6b50f3e19727aac2ad07253d4e07c82e89ea318dc32e4f4f9e4200aa39dc6b50e753d3631f86789e9706f41ca4f49872a0bdc7a3c73b0e431ed4390471b8e360e54356873e9e8b1ed438b4f4385a60ba27a0c2d3042e0bd279fc6430d191b5e35886d69e7b1ed43cf47258d5a1c9417b4f3b8f4a1c6a79cc2a304a53cde1f9844c9e6b11042264f338c7e0d8c17a426f83c209bc1294f3186e60d2a797c4d3099a03da796c05501a2017a795c055085e0192377c6ef0f5a1c52794c355069d3c9e34b8f2586ae19ba791c74f0b571e2c36845a1881a16842d5862c9e43078c0f2862c9e3f19940a785009e3b033c02a814b00bd074e0678055029a10940304143828614020e6c1d3013e073278dc055085a018a78cc05501a2018a78bc0d5075a0b3278ac7ad0ec53c4e14f86009e2311c424b809f0a913c3e34e866e88430154069842100c13c360f382529e17196c2c08f098f421de63d887789e0f18743374f058cb619dc3cf8f038f6a1eca780c0f502d53bfe31d865c89471284251802a9dfb18441734efb8572183277cc2d706ba0cc277bc2b904c1) (q (ReplayFast.packedGroup 6 0x1d4008807900423c9c71dd04d04fd248e276882291e713b448f48d580ea01e403b8e351d0205f472c48bd84fa029c04d82cc839f15ac316413380220084106411380ea01dc45e88d481cb0394052801f0252044c09f8139026613848668e848227007c0528129099604e4275813309ce131472e80e5022602a4053809b00ea01dc4568813039e246447989230d2e38ec1c68497117a121c74f492385ae237c1ad83650d1e248a46fc63b1d5522f645e8e6502ee390a0e7c0e5102622b431d82d70226029c0528075070e237c1ae81cf05ee22f47d34e858a32203a392c7250f71235646a8e84a19b056c03a80771d0638e40be8e5a9d570bdc32e8ea58d661eaa74cc01f0022043a73ac49708a138ee1ae8e3a9cbb01ec03b87329c77237c1b286971245073e31d82d706ba3d22072c801039e039471d80a9014e01ec03c8e558d2e391e81585e09c772274052801f025213b4468863b022638ec1ad865b0f3e1c8417b82d310f138ee0e780e5014a007c0948e3b1c8e071428f88ca9c8f21e4419801100420ee41ab885d040e07dc7524e3b906601d4008802100ee06c41dc835710f2217410381f71c8e05cc74648d59cba05f471d48bd82e205cc71141cf803e029409f812881cb22f444e801f014a04a405383871d5622f444e80a5014e0e1c04d807500ee03940e7903911aa0d8c74c8e5502ee39d2755c075219a3aac1ae90ce9d5739540b98eaaa19f433403a836311aa40e446581b91c8205dc0998e62a19b01dc7418e9903720d741b188cb207223520f7c2a103ce08b20f6c1ed03de18b2809c47f2025432e0ef822c9fc311841e184051fc210da232c4650786166420250c98b32100a863c29303361b0a862c0bd018234ca861c1a7068a05a2860c63d0ced42fe06a81a1016d068e06a81a3016d42f614c82caa177395c0178e76a17300f403047b38f661e7a784c5871e12196a85bd0ad016e01dc1a750b1a1620ca285ac60721671abc3d350b1834213940e850af81ae0324715415d8322038c0ae50ad80f20a8c05b4f65809e3d92855c6950d1542a61628357011209f2853c28503b2095c12143d188ea0f427bac18b1eea0472167c3451e710b2616780a10591429679d873ea1470db416c8348a14315942c047778b3a1dc43bb411181ce05a2085c1110026042a1e8c3d1081916163098584a13f1abc306509d893e12e284dc35f06694266036807120d5424631b856d0882143c84885dca12f0fcc25c50958caa1362849c655062542462f385230ce941a6169836305ed24763d08658903f247440f492b87e6164a48ec51f125641a448e908f8882410a846c4410a29422e3968f3b1f4942261268f28a10f15b42ee50858882143a841c571005542061f58454a0ff0a8c1c4507d8c6219ba83dd07505d141e61ec857ea0ef15c42b7802aa0eb184432e5073893e143a838c4a50a2141be1aa866ea0db3ebc1ca506b85720992834c51b103d419e12685dea0cb09341a4506385aa0cda830c7a30cb90ce616b836506713e8615183451f411d4602887510e9a1aa436180030439417e03a80c9016d4176171905b8026081a812c1bf204a01fa82cc0470419415e0d180d71fe5415602787871e46047a829c02f009e02ec82887850d961ada828c17d00fd413e144839106cd4136318820ca09715cc2ee453b8a764126252850e8a1314247805047893a3c82822c19705e2045a821c4a50a62143a801c0bf0066020a7b1c16902da03d4287470580de014414981931ec516d621580668b5f15ec80143d58b5e16d431643d387aa0f4c31643b380e20a3c197870487570ecc1d5866ea0833e4c10d503f81b20b3281ec45d0d7d40ee1d3866ea073193434a85350d1d40de0cf83ad026e072281ac517038140ce0688ff09ed31b2c7b450318ada163a7f8c03b1fe140be34b868c874b0e94337502d87160b641a7437186e202da376c29d035a3fd2100c1d904861bb4100502b8c0240a62b985e2a00f0efc1ff41ab8356015c803502783820204812c6b90dcd408e1e683faa03f11fc80f50218ada178a80fc689201d407616a8330884b1094032501b85ce3d5c39e8392a03309dc33750178b2e174280ac3a10cdd404e34486009f733ee408c50118d7e3da2807c2ab0c013ffe2aa84969fe3051402f4fd182323f440af4fe38036081a7ecc32d070d3e7623e83c908193dee1df84009ef3193434547b58322038c08c41e5840e07942f147b18d120aac1c547af8b1a0fea3d6c6bb079f1b3c08c43cd879e0f3431647a58d2a193429a868a8ddb1bb438346f58dea16ac08f479d8cca174218bc65506310c3e1878625062d1e6e071811e8f2f01b47f8421180a20842110c05104411e3631d8f9c8b43016c2d0424180e209023c5c0731fc519ce23586728f130a4c7ec478788c63de23c2c18b1ffd1e061468f7a82bb01bc0ae421b80a2086a041c06d0105090e038824282bf01bc0af416180de0582200c053080101fe036807e886701cc21943ff80a60ffa202c0530809100e0298402843f014410f422380a2088a10ec0510439047e027811e8237013c08d411d809e047208bc04f022d10d60398434810301b4040408580da0212122c071048910de03984368ef71e943c246fd8f4a1bf23bac7a50ef51c363d8870c8d471e7435146ed8f3a1bb235fc7ad0d7d) (ReplayFast.packedGroup 6 0x1546b250d78156027409581d100aa0064007810d1f16433c0968d64a19f015c02a8d7e9f1701546d24e9589da13a43ed466189da3a5400c800f0256198433284df021a43344154e7180aa3782736c05b00aa35742088d5a905701548674661900213a433048018c920c74400466182561a6c74c80550032003c7368e710cc220ac26f810d1f1620fa330c05721be01546bf84111bfa01646e28661003a003c00d90d71d2608341fd8db3096e08d46b28ddd025a0eb46d250d780aa016486b8dc4a1bf016c02a8e049ce3191c3334e6d914604ac02c8019001e191c26f88ef10fe043407f8e7110fe20e4007801b042e23e474988f7041a07ec73645c98b92121c41c501b85a6406a86ec2bd072d435e24390d6a1b7428419082e6a1b30d6c18c50d7915e085c49450d5905603fc41f50d3915e24a410b8846a19f433c6ab805700aa43460968d72a19f01546cb4e9989d23a6237ac6f504453ade00c800f02193a667448e990cca3ada866c0ab013a072a856c05700aa35f46d1812d1ac5428e2768e958fc6137c74a504f8bd219d2821c39320531d143de4ff1846a37727e8cf5705d13e9e47a87db037a235a7c8c0df1ec93e2e07f8d649e9302b404e82cc8faf1fd43eb4f1d80b2015c1be8ebf85b20c6275bc0551c193ac66d582351ba13a861088e9f8016101274cc0551bcd3a5628e87de9d27016c02c856b0b813a3602d80551bc53a2e007801b04193a26057809d092d38ee3368e3a9d0f10bc0334e858bb2176c2de4e7b831a413a73cc287042139960c881931e91398e1aa834a9cc3075c72dc2950439396601c80c700c1109601f84249cab11f420645e58ae61792724c5f70ae616f271fc64f0d1938de0f4822a9c67141c0b0479b83221e6a064c0c9011936b614682228a7710e429d49c98322038c0b8812d1fa124f6063806292630fe40238592923f06f448cd06d0cbd24460e384950ac1242e1a990a291032204485895301fe29aa485c0fb02022722440c989143603f45d847d78f961f7c08087d68feb22043fa80ff1015220607e80fb110123ce02c822d004202da46ac7a10ef215fa468c3530cdd231e325868a918718e432c48b7893a22ce32a862c915b00ec03248a98c9e0dd472c489d834242b244bc44108a520662b5881891130d8c1ca487980f601e48144853855a181a411c7750f2520762b584090b81200634d866681cb0394400851b0a42230c3e788c68fe73b7c72b82591dc503963f984e50fe6039440e891f0f9e008a40ec51b10451fce07287f3103a24c43e78517123d207607287f31262147448848198b8e163a3fcc35b0d191fce26f8e5d0fe6242c28c89188fe7137c43c47d983f2161a0f2c07b00ee144a072c0e50fe61fe43fe87d90f9e22b40ad807b00ea004403c80771d2a38e412d81e51d191fe63f988190ff2146c44488190f9e136c48c47f98c7601ec03a87f908a60f641f9881d03fe3c2240cc8891032008c290890a804701ec03c902100ea008c0088852903301ec03a8023002201e440c902110a5224e7c58fa49113147c43c87cf0a2e204a43cc51d0a2e397448348738bce19da433ce631cb605cc71048638f423d5c7d248339f72070a072c0e51065211607f8fa8906720cc3f9c7f30a422114431485388a6114424883fa908b1f3c28d8866906720cc1ab8075002201e4010820d04fd20ce41983af06ae41f2419c3570fc301d403c827c86431dcc38e41c585a603ec17440e58642214c072889d106618ec43c81f705a63e2c173411386ca3c12072c0e50642095403d801100f2008408983ad1e3a07143f08845112e408410547e180f201dc6c241c58fc2071419347e187520ec41cf83ad014e0084115825500f601d40088079040e222445487e1065e408444988729153147c45947e184aa0044010820700f21f8483e889282270394089807b00f202a40538e5511510e9e3d08f571f45044e03a807900ee0e9c4688113116e211603a807704b6095c71b411387320e9c444815b108a044c46a48d187320e9c444825500220084103889702b623444228113865e044a444c2550022008410380a7045601d403c87fd0fde1fe40fb88970fc20cbc439ce4904b23afa422c2550022008410383a70732029c115809b1d323fc43e788ad108a21cc4444893912607dc0ff884e912720bc0fc889291ab01e446a88f302e605dc73048f391aa01d403c8e1d02e238fa468c07500f239140b98ea0915301ec03c866f0c36178a442c69b0c5e19ba439c07903ee225c3f0832f1b591f8675b8e7b05e23ac2190c4df06411f3e03d807710e50c8619087cf11a11f6629088a88f9f1f3c44287d902021f82442c0fd01f622123e7c7cf0ff203fc40748d180f6234429085190a3a204c821881891a3007c1908011020e029404d880f11a213940e548d186421f8404d801100be353c0db84e51215214e46880e510a6208c0ad88f2916f38d412e8e92912f01d403c80771c663a2412c8e8a90e7127c28a4853916e21cc4298f91112d22de43988b7014e008403b893d0456214c73c81f7112d24f612a80110042081a439c8b710e639941b28e4312793a0603a807904fd39e674382f11cf139961ab807500f2225c7ca81f304fd396634b868e9247167c31648f39cba247a072c0a5003e04a40728e5d11e6146c4914e4386ae))) (q (q (ReplayFast.packedGroup 6 0x358602d80551abb38146adcdfd082238321e2c1430a46015c08783c702920424207805b0cca3c7c25a83c49a9f10446e14d3f9a8a104469f45899baa10446ed414180da013414380bd1b4e1c52084c10f0286016c02a81091ac216246ce81411ab9162602a85891ab605046cd458980aa39b42ae8d4f0b123692736c41100aa0f1c0a08da09b0f01b414380bd0d913586084810f00b601546f18de11b2e10442ae8de68213015408490fd1aad352e8618d8699af015402d8de308ce02bc05687530e72101429685970b3219c43008dec8213050c207805b00aa04246ae8e050a46439a1a1c55b0cdd09de02b80551aea10446bd41098286043c08482770cde156c1a183c780aa39b46b0410980aa006400786330212335a13bc05700aa09dc87e8d4a84ef119c0c78523081e01548908277223619b402a804d001e006c33290e71a5a0f1c103806d01763edc04c832b064a16ac09582ed023909de007801b04ee081a890c40f2242199487f512180aa446e1a18d64a1cf19940a4805b00ae0064007810d096a174486fc65109b140ee12e8082a02f15ac2c74d5f8f4e197a2c4c5230b12016c02b865109b212d487345898cca16221e2c4d90caa0c9a087c10f0032003c80b83c49ab3015c02a818f033235aa6a9c05900aa370c0618d909aa31d141c943c5878a437a3a5c74b1a9b1d6c21943c5828635340878d5f078a152c233840f00aa35846ac844b0aba34b46a780bb1aa6136c3d78d50878b357c20783c49acf3d241d7c3af20750f1602a80af013a0f126afc1431a9a119c087840f00aa359489083f31abe152c2a88f1f1a9d357e02a8d590b1a35442448d529ab301b40398d2d0892357a6a9c05500b2354c0eb83c700ae352c0cc804d0d861b247c987390a5a359c1088223046a0bc46aa911b1ab1359e33880af015a01542cb85e90c02359a890c10f00aa359433290e8a23f1ce4295511d83ae086a88dc39d1e9144662f4859a8d631ac432f51018bd20d8c8604d4d821e44046a644b78aba3a22087c055021e12dc6ab410f80aa043c6ab51178c56189426c51158642161a7c1c28d1f0543ee11f8ef88f671ecc7a84141828243ea889cd8922230d540b443fd850e075c12e879701060ff435d8f93043939e611a8e789b6b016402a8287050a36d26d3c0ad00aa006c12a82531b4e34d412b8d389b4f096412e8da6a213007400786330c620fea883c0ad013a0b2a78ec64f1e390d0e0a491068287050c87e8342a20f136c75b5101896e439a87ec4db021d439e0a48eb6a02f12dc084c1490211050e80b85c90686103c057809d00aa44440a185c90b13103c2e84143a02e44242e4892d0f8e0d0c20780af013a016c02c805700aa013400e800f222643f41ec90e7096e44046f48d73028614041fd86511b2e04ac2c484970b86379c24485e708b643ac6ef8f050d1224ca87ed017081e02bc04e805521fa37842089106a1fb43f41a151138b92103c057809d00aa44468888dfd0822125c7065111881e01548738dea9d7f195475f5017a02e0d0a874c40f0ba5405e02d805521fa378a7b3c61105d1358e3d08f571e850d0e1a18d4d80b601546ae43438686130e27285c886870d0c86f43c5892e35821a1d10900aa358c1e284e7125a1f1c09580591aa6015c6a58cd71aae103c05680ab009a007400783c71d123584736845b09c23c7c1fd84bb0986353c2c4862d0316030c8758f751ece0bbc6ac82ed1a9a359c344834307190f1602a80591aa6015c6a58cd71aae12ec26183c50a6a14c42ac85550aae353c6b0818b0186116c1e390d70cde353403780e30f121a946ac82ed21450f1602a8d57081e24b48798d6121be116c8749111202e1f1c1e28928a22302ac04e8055018603146a78d55075a0742874c05700aa352c055809d032e062c6ac90e91a9d0f1602a8d57078e01646a980571a96335c02682ef078a359c1688922878f015402c8d53015a027414982871ab23f3c6aa43c58d861d342028009078e0f1435282f3221d0bbe2cc82950d861d342028009078e0f1435282f305de443e32c86170f3d44361ec85630b1215fc492510980aa152c243910921e63582885c74f0e9a16ac3618001023144262a590fb090e103c057809d00aa0524883c4971bcd441632f87e8a20715ac2c8510180b201546dc90e71b793fc67f88dc48eaf104c3ab87a8a1ff174c2e8856b0b2543f60a490fb8032003c08350f98aca15fa87bcf5705d54396055809d21c943d60a790cca1e7103c74447af803a003c3d7410f8032003c08750f18b1a3a2a105c58d04e6082a877c8d50cbd425e24e9096a1db18dc33a42c78882177213ac275058d43ae17882931ee943a61cf81d0a1cf052425b8500a1cb053c0e84f5b86be3d6a86bc0ab003205aa851c0ad01560e641c54eb18e321e8274cc1fb1f45218e431865e9d2b0bc47b84e8d9d1a34cc0bb8d809d1b05f40b88d308f2b02ac04e812b03a220aa330c05500da01cc69e84491bc9172674c86612146199474a879509be016c02a8de3081e02b404e805900aa007400784111b7237841fd85c90b1a0b3475847958cca0154055809d0032003c27681d10fc620ac74684110f2a378274ad0d71d29438e38d8fa4a1af13a40558661013a04ac0e890a30cca01547d38d96a147198485184df21ad438602a8deaa1bf) (ReplayFast.packedGroup 6 0x27402a8cd50b130d0c24b43a180de01b403880ab00aa00641d08d311a720d040b443a180de01cc02a852b088e362a17cc6cd023106fe13a805504e61624041814f1b4e03040c5812b0212037c2cf8d3f105606fc2438832837f1efc143814f1b4e03040c5812b01be02ac02a801905f2411417886d30d9e1bcc3748e7b037e0cb40b881691b190be602a8df9006e0efc6b08665029e369c3df812b081e37d417c83a10ba617442b5805519de0274007808d2032164a17cc18b01be015402687c51f7206fc66b82f91b9e37c4360482b80aa09cc13a85891ac2020c0a78da7071e0e44415845b05f237d2415c05504e609d42c480830212053c6d387bf050e03040c5812b10563e4266bc055003205c48618d8c90570af43e0459f84ea1efc02a82730b12020c0a78da70182062c6b0812b0212037c026817d1f7207040df8487071e0e446fc8df5077e086417cc05519de02b4055846908ce383c70590130f6216942cf82f9097618b2139c083029e04ac13a8109081e01541e78da71ac2062c33291071e9243fc12a838f04e634fc01787cb82fa02ec81247bf80b201546a78dbc8d0f02bc056809d0cca40fc24b85d3059619863188fb6879f103c2738e888757015474687ca85e70a1c105c0c11ec90506311862b0631020e02a80571ae6050402a810901f2020c4158275081e39c420884b71bcd0506041810901f220ac09580ab013a0724105838f00aa020c084840f025603e44158ce5096e379c1798dab04ea116c02c8db90abe15646f48d9d033234f41d588d11ba208d40a042f38106042407c840f21c21ebc17984db0f290bce870858d00aa3394105800f00363edc107420b8106042407c882b02564332041c2750212015c02a800f003635cc06f8cd71bce104422d90e11bc20bcc0cc86871ba2020c01780351a7a082c6d540838cc20154207810900ae35cc06f8cd71bce09d422d84111bc20bcc0cc86871ba21efc36686b9079e438402c8db919ca02b404e804d1a821ebc6d581d70d420f0c6f28449075634f405f8fd301053506055809d09b613840e5466180aa09d466b8de7082219846f0468780aa015c6b980591b720a1c06286611ec90bce1e7805504ea335c6f384111bc2438402c8db900b6015c6f48559090e172449682f3115e0c3c1ad87b312661a243438ded062a166431485c312510bce2e4892d00aa37a402b8d7300b236e402d82f105e6377c3d9865912661e8434486870ef237b42cc8929221a170a3dfc3cf00aa09d466b8de708223784870810900ae35cc06f80591b72016c8228ddf1b9637a42ac84870b9224b43d989330d121a1c6f685991252170c314910d062a1dcc45787a705e619621e7c05519ae379c13a845b0212015c6b980df01f2054c6cb87bf0316030c24383cf00aa015c6b9818b00b236e402680190dd21b0c0e08293051a05c46ef8d4b1b91335e02a80571ae601646dc82751c0237841df8e030daa35046cb818b21e6152c2aa8cd71bd1380e20784b700aa042402b8d7301be365c0c581189c03103c057809d1c02125a10cc02f00da037c0c587c901761aec35b86cf0d461afc10c81169c03042402a844b1a7a00bc02b8d7301be15746cb818b0f5a1f226ffc3c3086537f60c58de381be04626e5c19902313676055809d001e07240e58fb70119362612e807e9aef0ae41cb4d41881e12da3e1c6930cdd16ae1af87b2896b121c25a452b8156027400c800f2222023225ac17d1029121606f83ce8907003c7f1427580b6015408480ad013a33ac6f187c31b3a120c2428e01096a02ec0608d411bae0d0c1d78274896b152c02a805b00ae35dc0968ceb096a0d0a242c54b00aa016c02b8d770316037c09681190d9e1ba436a873919d602ac00c80c3038212d40b88d8902d6140c33785571c061174295448380aa016c02b8d770212378c3e18d9d0316037c09681190d9e1ba42078e891c02030c24381c102fa3504061805500b6015c6bb818b01be04b408c85ab00b236fc04e804d001e023412a84831b9609b424384851bae1f1c14380988907030c02a805b00ae35dc0c580df025a046436786e90d9a3e1402c8dbf01560064038828d03b63d947e28483065a07040b481711b111f260be87c89be301c40ed86a0927700bc3e4c0bb01011f0e02d805500ae35dc06f814f00b2016c02a8dbf00ae35dc055809d00323cb40e481cb1c060eb41cf855d0332375c6f88e01050e0314178845d0f121a946c487c31d7e05a2373c0ab013a0ea633783a9039112d602a805b00ae35dc0c580df00b236fc05680ab009a12d40e086e90dce1b3c36c8785208a0bb46f88399070e0cb419e90051b1112d602d805502fa3504055809d00b6015400c800f02e2444c04643c782fa409a1e2c58f021f189c25c4109881e02bc04e8109092e043a177c5010287127425c410f821e016c02a81430377378c6f084111bcd050e0878d61078e04240a18523081e016c02b8055029219941e28501096a369c26c86510c9a37f40dd8e071c02154449485e9126506ee08783c71ac20524332840f0286148c02d80570212140425a84d90ca219346fe83c51b4e356402c805508ce09dc0dd84110aa236f46ff8599125106ee02c8055009a370c707859912521f9c49d87c903760bba6fec0af015a18026d3c05b00aa366c6d084111b39)) (q (ReplayFast.packedGroup 6 0x7a413ac29b045909ce13681bf808a023208cc3bf08b6400c35d874d07fd045601f842700c104260688e86810718e42b288d50cb501362b2910e803b166472d400d80ae01540068083003a01340848cd9037e35aa084c055001a015c00e810921e635ec243817f1029013600e800d04ea103c057809d009a0f6424b8276809b020c00e90f500ae01540068275021235ac6ba804d1af6112c2228d2f1af200bc23083c30f921adc3a38432809b015400680570212121c0268d2f0a5635a40b88814809b12d4084403782fa362200ec01d0aaa157402b8055001a09d40848cd91ad635f46ac8343009a0e8401b8d2e809b119c02b8055089614ac6ba84471ad20efc6bc80e102e2141c21b875f02bd00de02b8055001a007413a80830aba15546be8d5908ce35ac084840f005e02ec0be8d7f00aa015c02c8d6f009a1a1c6b882870d821ae46c4807f1ada0954241401d801a015c02a90cf04ea09dc00e90f11ad9007602b800d00aa103c041827504ee442486786650212139c08c8d7100b235bc11a87d109b64352006c00d006e020c13a8109081e007413981150a0109ce07c8142822b103c02a86651d12356a00ec03709b60bca006c037010604241ec800d003a199408a812d05f10456041801d0cca00341ec803704ea0424139811505f109ce2078083003a43c425b8665001a0f64056805900aa104c6e18db10eaa1e9c78b865f1bb608d442841158cca103c88480df01f2016402a804d1b22368422586871a66365401790c5075214041f9811504e50ea602a80591b220a1c036804d0a960d0c2aa90ad0332119c6c386a50e720bb4178852d1b3219c4851401d801a103c00e80551c1a12dc6d2401d801a0f6401b8109025a007417cc7572209007600e854b0b910bce3eb8108803b042409680370fc61394084812d006e1f8c207801d001e1fa426d83fb05e618d431c8e930fcd0bce01b8109025a1fa400683d90eae1972167cf5d0ce9003601b8109001a0fcc3eb400d821200340968037081e121c3f1801d001e136c1fd409383ae39e2006c40f006e042404180f9001a43347c586650a02425c04942739d16363a049c273010500360498275081e00dc0418109001a157c88486e6801b0154699844900b236442078f8b0cca12042e98f3700190866378821c837f08643374093821209d40418037012606fc1f990cd04e73e2c33290e91f1508661d890e4837f042413a8083006e136c0494119875e0caa08ac1d7050e08d481d83fd0d7604548204093817e00bc03e8481081e442402c8055009a024c0df87af023236446c782190aae359c6d18d95033208d41fe42198ac214c486b87f507550466055809d023106fe2079109012602ac04e8f8b0233157c1d44093881e140433290cd1f1500de13a8109010600dc04981bf08b612042079109029e016402a82191aa6370424380730232359c6db411980aa01640a78d91031604ac06f801902323d9436782891b6a1ba46dd81c102e2430c6c1421989ce09d40848083006e024c0df845b029e04ac06f804d09c213b4006818b0186121c08c87c7125a1b3c8758f650dd20a1c0e1820b8d5a197a006c40f08b6037c02a804d1b3e3e2c03983c30f5e363c01a81d7001a1d8421941bf879e103c884814f00aa36840df8d671bb506fe02a8e0908c201cc02c8dc302560be2049c40f006e44240418d67006e1124207844500b20154049806d1a8a34dc69d84871a921f1c27987af1a6a08d43e04093806e11242228083029e09d408480ab00aa00640498da11b2a34cc22d8f8b018a06fc0cc81911b4605746c041bf805e015402c8d91050e01343cb825d21e2363a049c03708921114095810901be09d402c80550126351469b8d3b08b60bca0aec50b02d5024e0c5812b0212037c04940378106042413a8273037e057401b90f2812705f43d6893a806f04ac0a785890416037c2a58555059e0efc01b818b00aa111c10c809308ce0f1c6a3421980b20154026859f1b6e086469d459f8316037c02c805501820f1c69b859f1a8d0b3e0c5805900aa36f46ea8dfb050e03042338f648417037c207805900aa36446ca82871d1215546d1819908ce3d9422390c482bb09d40df858904e6020c0a7812b0212037c02c8055009a057416784610786082c6de8d9b1baa37bc143818b01823a52105c0df00b201540268037041636446ca8d99050e065c82282f11ee21b3486286a11be2075c6c98fcd1b1d082e01b80df00b20154026818b0416374c6db904505e20a4c3668f710d4237c405d81d71b8e34ec7e68da88417037c02c805505f236ec144820a85f3037c17942cf881e01546cf8dd91be6062c06083911f72070c2a58e8882bb09d40df858904e6020c0a7812b0212037c056805900aa013400d87851b3e37046fb8dd903160efc01b80c105f21b6435c86a11be2075c6e68daf0f7e0b3c1298d8b065a05c40ae47bf84aa09c48288d4284df0cec1374785810609d40a7812b021202b40558055009a11841e187bf0732114c29587c5070e0bb46a686cd0f0a3dbc6c047c5813a003c1aa808c85e7062c179420b8316082a3dfc275010606fc2c48273029e04ac084846101be016402a90f30aaa0d0c6788cdb19be338c2cfc19905e516262cf83a100e6103c057809d00aa111c67685888b3f0e84036840f015e) (ReplayFast.packedGroup 6 0x181a6edc2d31bb53cb60ff8f2ca05f07ec8174f8b83fe3e2a8a3c1ff228d3cb67968b129b2307fc6c88266a297147428b8c78a29307e44ad4feb9fd618328a1d1430725377e85282e89a831a4c3fa847f1a8112362468ddea28f0b4c86d4e37855238da8a2c58f0096081a8a1c6af0e811f162b587c4a2830af43aa513f8c961a3289ec5e706b61fd289dc2b9056e2b4289cc4a71be944de2f49108880f129c20383d6a26b0ae415b8ad2a2670adc3035131894e18b2897c2b70ea944b615e8a9aa2570b44719512985fe0d22893c2bd0c0d449615c8606a2470ae415b8ad4a243129431651138ad6444a88dc1f715e14466154822aa22710241d051118c9a433218bc123062d073e31881cea21f0ae43564c038c7618e4601510d8c7e19da884c2b721893dd615b8f74a20f0adc13046b18d6212ca882c2d30c760bd287fc2b5072539d603a807b013602a473a47db801a1f6a87ec6151f5143d68748348a13f196484f87a6983718dc31d8639183543ce1a5834d00f243a2878c07700f20d32875c49d1be943a616f82e10055439e1b983b8a1cb121c77d50d785720e4a86ac349219f175c31650cd8d2e0dcc3474f538c6e3ea224cc4990c2a3d4a864d0430ced431e0fb82e6a18b42d47a850c38bd218127a9cf53097142fe79082069b23364438750b385b20df41a450b183ee3a22856c2b92147121c3aa508383fe415631b90549d1b1a4c74650559ea23c2c3d086130e3141466c3865ea09f0d6c356432186424282822c1ff03f62a7238dc0fb036a1c6a820c1ff03f62a8a81fd03f197e146c540503f8a2e147c53c503ba06e286428d8bb8a06f145c28f8a16954307ec550502f83fe2a6a816c51713d9409e07c8df8a04b293428b8a4ea03318a41a4501785b222da809cc73200b147c52a50038cba07cc6c34ff9837a25527f3c1f715e93f8e5e38fd38a3e287a1bdc2d906f60d227e4c0c1012537961b18eff1bca1e7c2a78f031e993f1624f8fb98096011c25c4f918c5e0b64324862c9f173cec7444f7583ee09827b8cf710a2e146c5344f71993e147c5334f6f83623582356c6ad0cb53d7616c83509eab0d8c80d4a9583fe07ec54a4f498a42146428e8a729e7f012c1fd4f3781fa263a704c16b1c120d32798c1f715d13cb60fd8aa49e3f192418e83109e2f147451647718ee21e7a19ec663067a1a3a786c5650c723c2a784c2d30c82185a75fc5950b220fdc8414eb186b63d52286c50d0c59073e32a81ce9c0f381c77f4e95837206d44c34e8d8c861a2a745c1ff1d130b4c1734e7986a62212738c35305b20db41a54e6d855a09e272dc4a521291c6e1b1871a9c6707cc1734e0f895a059c2884e0d83f64282705c37d0c9e1a3a704c16b20591f5e3eb868e9c0f0b4c7584e05811609f2701c6510c5938060dc81b513a937ee0ad8a5e9bf3361c32e4d459a8a29426fbc0b3071537d6326862c9aa7354c3964df386ae22126f8c0e7020d37be3498d409bd3003447d48d7801a235a6f2c3631ac1378687f85949bbf124c05b4ddb81fe0ba26ecc62f0d3219ba6eacfc90cb9374e31f83630ced373e34b868a9b9b19442e141eb83d640726e4c35f1ea23cf480e4dc79fce3e926e0c64b0b8536ee6ca8db79aa61ee26dac3eb103136c62f48f049b5f0694076816a9b5b07cc2c94da781ae125a6d1ceb10cbd1c6e38d8f429b431e8c32f4d9f8f42197a6cec10105d5366e2e290169b33121c3024d958c7a413a6c9d0a10c0e08d42ce4d919e760baa6c6cb9106c62dca6c4c10101fe255a6c3d0f70f4135ce0808d729b0700ac1708d81895218b26bec4a9024a42526bdc10101fe25226bcc1251aeb12a407b4d7383723d0c6b7d0a5072d35b600b820c9ad706741dd4d6987d6164a6b3c04b08a9358e6b18efe9ac341b477f4d5b87ee356610285929aa71e8c7a84d4f8bd243026a5c04f1ee9352607f810112a121fe006887e9a8f0f747844d45836e26ca402c00d100923be00688ee9a8706f44a14d418c861a3a69fc5e9022534f631b863b16fd0ece0c983b2806f030401b4d3b8c7a446269cc051218d34de0cc90549a6b00c481d4d3380a237c2698c1951c6522de31988b69a5f11a48644cd7817e020266ac29d217d24f6017905084830a3c1204673833619ca3c3c0530f0d0f1e0a683c6876306a41d8415d83520572139c0cb04e51f2601787c8927703447fc48d586c63d323d8c1ad0f6120ce06a903690570d4c79847ad8d2e1eb213bc5a304ed09be151826e902b00e449e4509835214223fac6931e7d1fa61508f0c8fcf01bc03890628faf18941a447d183fe099a3e3c0f905d51f162e284c10b791f0616c83108f7f07ec2c047af86e61a323d6c3751c7d1e160fc90a08eef0094009820c8ebf193481747578ada16423aac60d2166197a373c62b06291a861cf90b08d0f11fc0d686890a9119d60ed8dac8cc714f4838459f8d2a1a3a2c4c6530ad616f22afc0d10599155e5d28c7d0202297a295c8230c0d12de0eb8293043512d624f8510822306a408844838aee00aa167c637059d104e1c6838b06a60d3a1fec5a71ca90f3e331866e878f033c74343b188ee142c2a443ab8af210fc2ee43a987520eac4fb81fb140d0eae0fb81f914350ea64ef89f103fe27821d0c6510b790be6126827885e7159485085e90eed09de310861b0c4e)))) (q (q (q (ReplayFast.packedGroup 6 0x7ec8ab51e983e63c2a8f3c5f50f593a3606781ca8f8b1f1474651c5a38a00aa0d1c47f03453a9632685470d1d23261b2863b11923a947a851e588fe11dc82551b3835246ca464c2171191478e3468d998bce36627f8cff11b65478615e8a9896832d146a78b409b8b08d46e2505983be41628efc6330cdd2a4e5988b0103f62a4a741c36505ae0cc2286c50d069d0576126834d069218a4079815d0bc539068ef8e831c81035e03c82a501ad477e0be8e40a3bb063406186c88e533be41ae8728a3b71a5c8e6868e9c8339040b88e389d0705dc7414ab995f62ae40ff8aa2979b07dc0fc8bcca3b347645bd81f7164147660fd81f915fd416e82d8106860b08c4116830503d1468e075810683db07b41294f63834e0d147b141e783ce16a411651798cae174a7f2c3c308c21002199c2d7066535c60d481689aab35c46aa4e3580e201bc71a4219851a08621e6c029004e0f3208bc18b22823f9408b5141825a38822dac0d30b69449e2b585c50b21439e0f382a104550846002800b0421410e6a782bd2085255e4ab8c75136e06dc52b495792ae2a0c0da89d892af06f40dc8956a1a70a7c7eb8f129a67108c3ce42199a660862832c2a9046115d62ba840b0b81415632985730b7d41262f38f049fe7110c2874f899a9e3e248504715818a117438a4f719f1a0cca7b5c04b23453b9e29e90488e4b18fc3928f4c834306847b5482980f201d413d88289dcb06646f14dd781a601540d68ff29b5b11841e183fe9b2703b40ae4d5f8332047a499c56d0bbd2426484873c925b07ec86d49298ae6419a492c35d0e752426395873a91eb04047a148c985ae0bd2457c1551f3d202e28f880a9117147405748698c9a016c02b84a50a7a1362423c12d1b49185e16a86168fc73d5c16a84990c2d02be05788468d4f0b5c1ae82f4815f222c057800d11ea21a43f185c7124a07ec2e4892d0d4e17d482a893290d3172449680af0d4e179c31286530c9622bc49981131e0a4424464835b10d223861aa90648fc71724496888b015e016c02c85c11d26158c49281fb1abd1eee2b5805b00b245e2057cdd712521a9c2f386390cb61e9c35780af224e2382057c6a7015e02b449486390c02196c3d3877d0bce1e847ab87e321a616742b289250c621a5c44587bb11a223223ddc6310f751f8e02c805706ea193c78e83191192222c30f87bba3223c9c43446a78d4e375a3bdc5650f6e1ee43dd87790ef61abc6c946a79b5a1a9c49486390cb61e7c39087e312661eb445790d312120bd416b88c906e61d7a484cdad06b61d7a3f1c6390cb61e7c78187a11eae003447a805900ae17a46a7835b22123b941b288af061e0c6c44587e31f4a3e8c07f80f903e607ec484892507de043e08785929dcb21a446483531d97419c12690189b5b1a9c6d68dd78b9224b26d6c8e1125218e432d87a70d5e1bfc00688f5013a02b416682bd1d963dc4492856d1bae08dc2118dac9baf0af402d80551bae16643034ecb80b601647738ee50b323b2a7b8c65700b601542be80830b9a45041ec848108611a9e02d80590ae6373225bc1d70d4e12da179c63d05e500de01780369bfb04b46fe4f498d2e439a69acf491ee10be61aa82f8817b02f469a493d817624f2732c1891cc9442e027910a8f8b19143e24d6f9ade3e928ebc2c5058602da8eac0fb1f49474e01d80608bff192c2ff868c9f3704047d240d781ae3e6a836d06d0cb5474607d8fa8a39f0edc0d1c29f034547361bc8377016d439e1a990e69bbf377c8cf51cb807e01928e4c5df0fd2170a8e3c07500f6114a8e2d1892319470e311862501ed47061af8b829ae304b46b845b78b6e18b28dfc6530b8144c62b882030b21436686c86aca1a3195489845318a6241c26cbcd9721a2355a8dec2d5235d46ee1f98454a33b07dc8ce4d818ca236028dcc07700f20d3a8dbc35f2339468e03d91a2a36b15241d891b3835a0d2a8d8c36306be2c528d7c35f066546b61888317065546ae1ae8b7ea3534624459c4a51165469e39b8512a3170a6414f85dea28b15b42c8918b19af012c2c740338066335a0f1c62903c645128d2c1a501da04a282dc02520b5468e1e5802aa3430a9c11650698c7e41a28cfc35f0729467687f90a51f45466e21e844ca33300346d58838a32f194c8c4862ca3070d7c5ea4daba30636aa8cac2b504bd464e0fb8236a32307dc7d1518f862a03c4316518d8caa36028c5c56d0bc63f2c2c8518985b64622265c4cb097f12fc3165183a30637428c4c2dd0055461e0068838a30b0aa41165183846a36e28c0c65509520b74316517f8a460b3a8bec6550c560c421e6c2e3079945ee60f836517c503ae07480eb0c59074605180b303a145e62e286450b8145de25383d6a2eb0c7c188517385aa0b4c5ed43a7874e3d428b8c2171e650ece0ed83b2a2df0d7c6a7516da1ee1e428b5c35f1e0945a610b8b6ea2cf1a14316437186de0dc28b2c29f0d19458e1b18f04a2c319442df5115a22a0b9a8afc0a1013e0e2a8aec29d0715456e1be9038a2b307fc8abcda30c26357a8aac3630725454e1b99038a05340a433b515189fe0c8a247c495091e02da241c6510c5a15d4241514f87ca12e26afcd5f0b01453615c8efb0aa60e5a7d8cfb109150e8631483a09abf1dcc6af513d8a8a1a2a3bfc77f0ef21d143c88393227a) (ReplayFast.packedGroup 6 0x105c72a45bb8032007c91880b9251602dc2398e2a824303b470a81a11c36006400f92311c62048405c928b016e38ac237847108da389c7168e290a0e11949388672824338c40768e150326068470d805100de02442dd86c30e9a04842648e2724b234bc712840f239634b22ddc0ef01da11ac2348e2d1e5e389a0d0d261034116ce2d985bb0c5916de67b86510c5a16c62d18e2e812302442d8924505ba33dc14b828f1c6238742eb918c8b63024414181a1804a08aa08bcd311c51025e9348d2c812b16c42db40919c360a3470e82931c46045c1a28027003e006400990e9052a38c40128cf70bae024471684a91b06135407b40919c360a3470e82951c62176471482931c46045c1a28e15065a0a1c70f801f0122006466a8e171fbe38ac04b809501ba15442838d31223e1b8208bce1b050e387c918801f050602441498e23003202dc1468e1d052a38c40128cf71e72175c1629181070d024600c8e1b1fbe38ac1468e1d050e387c1498e23052a38c4048828301ba48c467b847f1c5a4a44949838d03420e2417682dd1c2e0e3c1ce85d70aa2463c18681171c254a4e14a8e3108f238a423e8e27078611fc716828d1c3a0a4c711809701ba0cb41a28e150a0e34c43708761086d4a4614a85fb1c613f7e14a8e31246211cc7ef50cf8d0a433a3cec5971c5e10bc3ce4fcf855603447e7510ba2160ffa947c6a90ce94a363b4848aa517030c93d5289883638ba943c07100e649fc70e52858822401a918cd2d013e38bc21792311c414a0e09d8066a50348f4710527f8bb238a293ec0c124f7385c93cc0071a5949169228e22a4ef147c4f2525ba4b6017a93ac42f1c5d49ce36a8753080549c6375874e8deb13247134459800a3874202859703dd0f1e176822a878311641e08432800f0f1c7174003832e013c17880010d861a947c980070445000600080030de91e6e141829b053a386c71181db05e2088c368879a882f105c715526f80aa034405b526d9c2a0cb40b4526b80e20a3c3614fdf850e0a3470f8fdf1c3948a693480c30786014c22c80732466387c0f392290eba1b0c0c581891c26385422c84370a0636ba919c42f246638820f3c283050a0a1c1458e1d1c36079c71852698822389401f840f24cf375c0325265873a3882419c467106638b2931c6031c5549861818e20a4bf11a42014421827a1082922c2ff1c413c6e78d8e2ea15f08d47178e191a5a180c78d8e2a9baf05447104d93846a095c3c0483388c2116c7148e2b00f6375a222c4451c491a860c581891c26364c70a413785561a249224131a4be385c098813701da20cc70a8e1f032a064c7168e23073e1a843d890af0c0638c292fc1891c2a04fc8d24833a34a38540c488331c2d4976033925b8276388292cc599077e11a420249238b4a248a20ac41507f9390687f90a5218d219e720886698ef306463b835d1899309692c8be906ca309292cc36306be2f728d8c4c7097a18b259acb35162e2c9c1b28b44966b46c4592835d1669495e77f8c18a4ab13ac1954f2986aa3ca24e6cd891399494e26b862c92eb25d49298a0101fe27da929c0fb01fa2c1a4bac975128204044b552518d761b3c6fe4ced99d21124676524f92b6257c080893ea49b0cac849524b8c5e0cac67252498c5e0c9469051519eca442c004c00907fd3cde8a886669e533ca40d383489b13362479b8a20a48f078c10452458c52175c209524383e60be2920c35f06c62f6a91fc51d0a3e27aa91ec1510b6948ee0798168a3070d8c8c15239980a30ec1ae8c62a46f2aac54a8ad6a46b2d1c29089fea4670344918c15100cd380e24e8e0286a301ec03c807706a218ac28a4f3d9dfe3cf477c484fa41a213a917c3f3238d469e05480a500f601dc8d3522d86a646e2915c3752071179603d80790bc9377e16a8ddea4531d346d652279cea0fac8e3522580f201dc1be8f5ca44701e403b8fe986a60d323c3c7871fd234c22dec64b0ae616f26c3c1fb1b0e3d42910c029004e0b8a8f9c56b23e5043e1f9810ea43f487c51f851d1475487e28f8c378a4230da90ec027095635c628a8d710a1d486e52b8d4f14a5486662d851f1495485e1aa826d053a0d3c0d380b6a42b29bc28e8a80a427147c28e8a6aa423483c28d85191475483e51e85211869466e8cd8c3d0a3e28f28cdc51b0a2e28fa812d0250a3e146c632424986aa43cc12490f48ab70f942ad919aa1e700ac0b390f2a41b01e403d90209ab30fe46ac520b8ae2080c4954f798a7a3de2814c35f2052467a484c35f1212467a807c479201d38ee2919084932b25f44ca81011289039630f866d004201e40088075237238ec07247198ef216162c287188237037c08d41dd83ae077417352098c6218bc2e98d20a08b2a240fd89f49fcf2acc5e181f916152d8e8228fe716c5481e30982e69e3318c401e820d03c2082433688151e3209f2902c1f9160d480e126890aa403075c10ec2870439020635c8080a3ff065c6f151fd94de03fc50f51fb80f611428fcc653063145868b08dcd0812174a8fbc5730bbd3d260fd83a68edb1db48c94d4186e635046f787f506a61a5c7a451cf868e142486a4f49a39e3d228fac5730bea177a736c35d1df20e4c11f8e6ca3e7439c2e151f181f2218a8f7c5150222143a3fcc3930bce1fe28f6c5e70c0916f62fa85bca3d7)) (q (ReplayFast.packedGroup 6 0xe747d94117812e387c0058e130332024406e9231053e16ec9438f650d4a045c09582f11c2e388c1d180d50391045e04b8e1f053e16ec0058e130332024406e8f650d4a45041788d2d1f9e388a04bc00b1c26066404880dd002649f469680971c624a1c7b280f1825649d40324097a4fa002c70981990482389c0488599215e01a63a8821108090076034801d1c62007c918829f0b76025c9378d2c812f0074718800b1c26064403782411c4e013c048845708f211cc3648e291c561d4c1e1809707fd01a670f927d0016384c0c8809100de013c0c986c11f0a01a470d81211c420bc471182ed01e2055401380130032007c91881171c3a05840348e1b03b600747188091246233dc33f8245065a0e1c1cc866e822f002c7098cf7246205548e1801d1c62387c078812105da01a470d82f11c4604dc716927d03220244037804f03261b2439c86c10db2037408b86710a5e141c93f4117a4620e342ec832d022d04de00f8019004e004c0128689026e360c1c641938016384c0348e1b02420bc471182ed1c3e03c400e8e3102aa090471380270026006400f923108ce11847168e290d1217640b0c38d21d2104a090ce1f01e2090471381211c4605844198d2c82c3387c93e8400824303c493e80691c36002c70987890482389c00c801f2462115c22d86e081e349f400e8e3100d2386c0058e1303220904713809101ba48c415582a51c463874178832f024210040b0846708b6140c7168e2b0bfa15547cc401d80d2386c0058e13032201bc1208e2708d2007470f80f11a59007600e82411c4e01a470d85990016384c14c879b1c3900761208e2700d2386c2cc800b1c26037400c801f2462064c00e80b9251649f409880b71c56387c178847108da388c7108e2d1c520e747ec8786803b0904713846900d2386c2cc800b1c260644037804f01221b1c36486a90ea609d470f90af003909d60058e1300d2386c13a8e2105e2388c1208e2708d20644048806f009e1b1c3b781930b3248c41ce830d071509d612084171c4d064e1208e2708d201a470d85990016384c0c8806f0122037417686a502630904713800b1c26037400c801f246202e494580b71c5611c42368e2d1a6e38a2034c02500d204c493e82751c3d04c60aa8069026200940c9840082630904713800b004a11a471882a9026208ca034c0691c5e168c2d483d50482389c718841788d210060058e1300de064406e80910d490f5617690e70bbd090669682410812004c93343b3a1ce47da180c00b1c26006400f92310dda03647118fdd05e2386a120c02704824a2420642418016384c04880dd0026028c22b847b08ea11bc7168e291c560664039928b1eca04ac94480611a59086e36886748343024406e80250d4a064e176822e82630b746ba41218dbe1bcc38586db1f26076c178824104360ad4806400b8026002c050925b1a5903c693e8599012638643018f1b1c55007674f801c80171bd40788e310326007c00c9231001602dc05c81a11c3603b470a806f0122166423492791c2e06243a88ea081e30c04005860119ee48c407680ef01e2048471181311c520c042cb83d50766389a098c5d50bb204c431643b38326007c00c9231001602dc05c81211c46068470d80ed1c2a024406e8461086a014403781950442026417686ef071a0cb46984301803e0064918800b016e02e40908e230342386c02880ed1c2a01bc07880ef012233dc33886850d1218b471681950baa38a4231850701321bac2974193801603c4077802719ee38bc0c98e27083616820c9c01f003248c400580b70172048471181a11c3601440768e1500de02440c98e310b3242bc2348e1f19aa385c0c48e210d8e0c041ce876f22be0c3633885f28327002c71781211c4603c40778cf71246064c70e860101de03c4867419381da03bc078800b003e006491880b719ee068470d8e2f124619cc05c81211c46014470a806f012208fc098862d03261a2471681950d921d8420b85d51c51064e918841306023882098c685061a104a005c00b00d334b494592811c55002e0908e230016388418081308017115c05181211c46068470d805101da3854037809100261b1c36186c90d521d343b081931c620ecc23a8e270b3201a4005801d215e387c93282cc80d3115c0518401081e01a469643b381da38540d083b31c3510d62628e2c876738a422b806f0122014436487610766141c716847b1bfe389a1d9c4570869064e22b847d08fe11e47138e2d082e38a2090c1a11c3601440768e1500de02440c981210b760ecc22b847d08fe11e43648e271c5a38a43b084178a0e1e2a1d9c12101e203bc67b83b3124638ba1d9c121082e16ec0768e150342386c07780f10ce6014467b84d50c5a175c1d94417824216ec0768e1500de02440c981a11c36014407780f10ce61b243b084170dde037467b8e2d1a5e38a42838d31065e38742eb862d086e0f0c26b8e269a5f385402885d907670ecc70e467399ee19cc716846708c6389c71485d524a519ce67b84d31c4e19cc2308e28882f04842dd80ed1c2a064c0d08e1b00a201bc07880ef0122009c04c84171c5a34bc22d84d31c4d34be09080ed1c2a064c03780910342386c02885bb0132007c00c923108ae1b8605b8e2b01a634b2339c6010baa1a0c316441799ee11742338e2707aa) (ReplayFast.packedGroup 6 0x19ce33980b70a86476a339c5410bf6373a20ac2b70829183e2fa904a8baf178c2ee82a50c0116ee0388f6c8b6f09440f8431386e617d43fa406986260c5415380688433076c10c45b18a4612d21dbc3b70d1d07a60f491848b47147c500454f8ebe177c1ad84128a5f14f4296c4a5210914ae0ff87791eae481c2c045078ac6183c43985de89af064c26ac627211912fe1af8f510f661eac2a784be89a70d7c23e87b2897f1d148cf447b8e4a1edc3de8f570e561d1423d8fa488fb148c2a7907102aa242223dd19f139246ba237c00d1bd23c1447f446d83160702232c0fb01fe292a22cc2d5222909c624f844123de12e20c8c56d0326002c44b804304e206421dcc5a920c90ede34b83b9076e068c34644458d3a234221bc35d06ca315a21ac5e7059d10b62f1844904fd109e2bd8192882f00f403244158bd214ac3c24405849a0d5413f43d58cb60af47e142fd87ea12e20e7c4011772105c20083d505fa18ec60387ad15da18e465e84050c6a1a4432b832b084e424c26781cf0829109e20083d505fa18ec60387ad18ca105c4e78aed057a0b6461e8a73083f06d407d8d6e882f1004308865f0f423d5c5dc82e909c229cc0808c9e882b47ac65d4405880210145764413847e0cc2202c40107aa0bf431d8c070f5a31941ad82bd041510061ea82fd0f490f5631b83d485fb18dc17e83d587aa3302197ceeb1dbe0cbc74e43d58c6e0f545e043fd856e464a1eac6370cbe1e847ab84db194e3d9c0808a7a8793450c30343c784f6176422843b189ba34d2186c48f0ac10c2e2908a4c8603148452d42fd8c7217d465e84db1946148453b42f1804e005c08342a38542299c07d8bac854303f407f8a16824304847298e4b04ae394214cc49108a906760ce8e8c84ef46142ef42758ae615b42e5425b8c5e192434d88011e3e0c4c1db8277097d096616991d0848b179c4994241857a35420afce831f3e090c36e815e84670d8c87f421ba3ee09e42f38852842309342f141e7912e0f940d0c02b0af609440c9c4410bc5064604680cd1e69058690a85210a3e32b209dc02b0946453a09bc0cd011904c6073816a8243048476e825b1d81048612e82591d75047e061903c81e3180423c85e281bb032c13690bc812f10ec825409189d20caa047c5510a5900060008d2c80d307a41164007807e017a000ce2f00d238c40008e27083e0ff400b9266800301a471892331c3e079c9408e2b2516001c70b80011c26062c027845b085e023c095914123963cac7128e1908220244361874d0f3a0072048c0711076387411a8e1b0b5207ba047c0071c2e000470992811c564a2c9198e1f03ce10bc22d818b0122023c8a84091a466387c0f380011c264a04715845b000e385c0c5928b085e0014885808f882238946eb91ca80d348cc70f928124c500060008e2b085a034c92e4001800e385c000818f1c5a134c71392290d4238a2000c0011c3e034493a813d00cd0006000923119ee01a47138e21083e04ec941812900ca028c26882fd002e1682034c0691c4a00fc2138e2102760192034c45b03ce4a2c20883bf1c42014c0038e17000248c409d81291f2e0bb471183ff0e9e1d3439a86c31cf601bc936401d88b610447bd400b8ada164a001c3c90829000667b82411c4e007470a80f301ea0004234846708c2116c7188e2d1c5238ac2ea862d0d0615541d84001a4f6000c0348e31250e000471680970016384c04880dd0026062c7b280f11a5901a60008e2d0006025c0058e1301220374009801f246201a470f808f1c2e062c696926f01a211dc02f8e29025601cc7b2408f8006000471680691c3e002c70981311c36025c04882411c4e166409040698482389c0988e1b0b3200047168003012e002c7098091215e01a40c5927a800704c470d82411c4e002c7098091011e04dc71885990006388c14e82a31c3e387485786031f0638ac37c875308ca49642228e28811f02d40988e1b000238b41208e270016384c06e808f251649f47158e1f06020a7c14c811f1c6238743698599251d04de0988e1b0016384c04880dd05560a947118e1d032e0bc47f641318262007470a80f501e616da098c1310536387c93e800b1c260a9c71181970542387403881a08263007470a80f5004e004c00c801f004a33dc115822d0b62465a08bc54b0915025e00c801f246202e494580b708e238aa000c0250002386c04b82a7078e000470d8097054e002c70981990482389c00e8e1501ea03cc04880dd004a33dc6af86d50ea6045c352807100e6001470e8e29080a165c11985db061618b208bc0250261025e0008e1b004a025c08b927d1c3e0a6c098c1310b2e08b208bce23022e090471380dd0016384c04b8d5f0daa1d4c36780011c36066400e8e1501e6013c04880250d4a49ac0028e1d080a0a842cb90930465045e1208e2701ba002c70980971abe1b543a986cf0002386c0cc804f0122045c352926b08b1045e00e8e1501ea33dc93e8e1f05360c142cb8130812f000470d82ed00160904291801d1c2a03d401290df045d00060058e1300020bc40b08e228003025c70f82411c4e045c7188599026e002c70981990122037409880010d49058604b8e1f0482389c08b8e310b3204dc710839d0abe34b209bc00b1c26037414c829d1c3a388c178821b1abd04860018e231c42))) (q (q (ReplayFast.packedGroup 6 0x139c13d463596de288c0808bd68b572e3c52381011875140e7f783319aa2295c1b28a248547146c5e0427b82220d5427284db0a0609ec19882a10b560a8c4a78519129916ae53c851914dd0a8e90886370cba1e847ab8fa5115e16ac28282a2866309ec28184e509b604441aa83310c6a261428c89828c6b06d431a86470a322e1a323c1b50a361bb45df4635976a1bb45c24331866206d407d8ddf24210cc6198847b020220ec457815b13890cc629089cb1b8e267a13dc50309b6139408883550cd609ec19885210c6a0d6c81c851b194d18d631a89c51396267c0ad873b1b421cb231ac1b501f618d428d8ca48c6b0e5439e873f1eae1e8c83d43318a422edc5da89830c9a14d434781b5061b0d6c48c427b89b6044413d82a1942e146450a427b89ca138c402850309b604441aa866b054229c451d8a6f129a203c32685350d161a3c16a82ab06b6218c186865d0f421eac7ab872b0e8a0b9c1988395072607cc11f81b1025a0ab42b088df04f611cc51480cd070a02da186c35b0556203c31d8a29070a24640d8830c8543152c28c8a79129e28f40e782a11125140e26d84e502220d541ab85030a16136c33586350a4231644d68c63183e03ec32685350d1e0b540ad8fa506b63e3a31ac4db0c69140e1ab83550a0518d65ca85191725140e281850b949a146452545038a4226b45c98c1f18c203ec6e34111a11e0442269c521130511f62908bb688f711ec8fe80fd01f62ed223dc9cb12aa04044c6411186ae0d5432381110caa134c23d847d0a06142c28f84bf1bca288a285c50308fa0d5c1aa864702221954269847b0a16214c28f8a248a0711f41ab83550c8e044432a84d308f6194431a850318e2308c69f8be68c6b11f41ab83550c8e044432a84d308f619444ab45038a061e2c51f4503a2e649042818bdb0e3613844d145038a063e946ef871702ea3dc2281c17f02f2242223ec35706aa191c088865509a611ec31a866308fa2f245418c4918ea30548b9835d1f5205fc6b0447d86ae0d543318d2f06ae0d5428186470cc6044431a865509a611ec23e851f1aa2291a399d1ab171d11f66988d2f0a3e291c51a82d5112624946b089c911bd11ee3318a8d08f62f1c5408c7318261c6c6af447b9fa64014281851f08f611f452244d38c8e0d5c1aa84d30e6526c65c08f9f16e1134e3318cc11362147c0b0851d1476134c52549b18a3e354a4abcbc5171234fc5bc473386aa1ccc61b8a3e8e67044432a83550c8e198c3288cc10e661484540878b94fe28b446489ee8e67044432a864706aa198c3288cc1195a32ac5ff88c915cd14fe0ba839488f7291450f847b1465142e28f8a3682230444220873282230d540aa852d0a4604442858cd10a7e18dc1ab83550cc6255c28f85210f1627646118c5b05aa13848e889b08f170d5c1aa86631b6e1e2a4ecc4a513b2487c25c909707b235bc16780830bce412c622495792ae286451f8a4f13b33d6c7dd91bc92af12944ab8c3d0972425c1ec8a51059e020c2f3904b14a5255e28e8957141e28543b784e11285255e25284d3243e12e484b83d914820b3c04185e72096290a29fccd10cda12941aa852d0a7e48ec31685630a1604441ab866312ae2a0c28e8a710972425c1ec90ef1511255e25285030a3e14845e48caf09c212e484b84c1039a255c4ec83d9199a03ec0418e671fc239a2668c3550c8e198c7018a8d951a147c6684e0386aa0554323835702c213846ba90131fc60d7c39d89090e5a3cec7d2817f1ff22a026ebc23f0bbd35d6623851f1489354e50f8d53144135be6218c6f115e33326afc4e113ad249628f8d5f0c7619743d0872b1ade291c4928a569adf147c7cf8de5146d357e5118a35115e28926acc35d0665354e28f8a0f097e28426a8c35f06ba28d2323c4e90c8d34de290851d14312ebe50a851f175d32a66548c3c8c8f139426f853b0c8e12941aa866d210a423429f923b02d218b4009856d2046225c79a8089092d34c628f8a209a5f147c52b4d2d98c6148452b4cf78a3e2872660ccc114e2147c6574cc18a4214745414af98a3e2be2654c35f243d327e2908aae98ef288428f8bc8987b4864290851d149d30961af9042922339648e585b508a922be6a991bc90e72f0c50d81b917311e7653e85211951198e252866d0cd614f47bc879d0cc5214e31f83650f66197429187a120e21cac457483b907628ec07f89469077040407d899e88f70d7416b847b11a90a3e149828f1d8d20ce3368d5923451e762ea850e8f3705c48cf4663894a14f4331864d0d1e37d40d3923a8f172e245cb8f5b17911e266128c768f0f040c082802a86d3066c1b4476f837a1bb23b0c6331c0510f621e921c82bb0d540ae468981b21a223a8c45b250910062a584008aeb19442ba472580da38d2385c07523f5046620881188deb11dc8da404d8c720132377c69d12210e960238f4e86d30a5c1b4439b87360e92373c6230dcd0a9e15382308ddb467c375cfaf1ea10ede34b83b6868f0d1c70290e88dc31c4413441b383661e5a0f8c22703e11b7e2f4877b1b291b762b1857e8db742d432d46d98ad624aa369c6370cb61eac3a291548da30e0c71f46c98b8a2002352c08307b2230c3d087e30f3d1a860ff90da8d1311cc24b46838de21ae405e467f8296019a2a1c5430a26143c0d386230d21) (ReplayFast.packedGroup 6 0x42321ffc441032617842b9901e87934214313830e859b0034906856d0cde0b340c8433f8f224492187c44103263d8c28942cd83260fdc128833f15b1072600684ab1fe600aa055c5330c4e188428785d50155068650981ff14bd05a6006908d02ce06820a9c62d021b00342d740af8bea24a2055c5332155027615e83c880b70dfc2fe868c80b308fc12240578bea231a00cc441001f421428984ad02d1003600784e50019003e2e4800d801e003426e810d107d003e8c3800d815637a404e800d0156003c451863b100a096443f400f8156027400c800d001e016c02b849d212a148c02c835b06ea1ecc47f4059813a0034055865502a622fc02b801900b6136c057849d212a0164187831905a218a443f81c910d2145c47841c98a46127400680ab11fe10d41d38f491ea607cc47b80f9097234cc2c84019801a04ac477865502a622fc2808019207223fc43f8637012303fc4494019801a003c1ad837511fe1ecc29180910031027605587db09ce027405584e10fb5054e007805900ae0b641b683188157137405540ad846a337a055c4e3013b02bc28e880a8123016c02b8e5a80ab18cc80440198a3223c2007c019001e3ed402a8153015a02741668091001e006441a8057057a0cac0558da510f63552055c00f015602740e440918032003c04887da861b116c1ff4153801a20e40a984e910a1054e00c8657001e0caa00dc7791eae481c3df400f89d6054c006883500b6016402b883910fe003c0fd88f70036194c2b585c3057a179c186835b23f20b6445f835f1aa223fa186c3c91069006e00c8153063e37a4006883910fe003c2e8800d03f623dc0f9883500b2015c02a8dc50b22440c314862111f20c6431c904e801f00640a9887f063e37a40068839001e006c18684c311f2230c31c87a10f4e3d5c3be82e71f46184c16888bf0c8e1d5c10386650b3611bc2ce46658bce2a0a237c00d1e3a23e402c859908de0d6c18b464780aa003c00d820d1b65130e00686531d2647ac47b430d906a00640a9887f063e37a400688390ba20af43298da300b2015c168861121b1054e00684eb02a623ec18680ad013a016402a883909860b347f844c3801a228c186887f05a620e441a800f003607cc1068e890f761c5c47c872122e223fc32186931e6e1722186c665003106c634a913e82a7191c00cc019061a054c0d887de82a713ac0a9430d82a60436271888a803304ac0a98019001e06c408684e30f2906c626e81538362054c00c800f061a23bc45c810c861b20d443f84c31bd2003426d84e11f4e0c3444f88a28363130c6f488350362003418688d711450c3602c8057061a0c3a46bc87f113f3bfc3d587451c0e0e5c0f982ad113d22e6273888a82a7015c02a81531b2e1f6a44fc05900aa466243dc4df1d6d20d646b883509d223a241ac87b1aa6239c66880ad013a016402b8055106a0b344618dab0f421e7c0f98f571e063e8c45c8d5f113e0c3c78e835b1a9e23aa6afce8910f5354e6a98cd121c1354e056809d001e006c2e38835059a0834668805900aa36aa6a8c05b00b215cc2fa8dc09a5f0b1c313908499a3235c2749254886b016c02c84351b99333624f8f00874318a4312862b0b8238dc1d04caf85ae0b545bc4cad8cca3af23e2c5f50f890f161f983c498e315c40ef859096c72d8c7f34c379cae05f4757438d870e373c1c6411d986e0472002d151000a442a62dc06d00e638f2234c4a309710efe1df8468987743448e2446980a611a47be4ad98c5a12ae25684ab00552a8e55182b915b130de234927288f3084423c90669827010c1064bb7855a490a121c1db051a090a281c57b0496177a07bc167095a03da198c5030662291a5dac35306912a367968abb03f207ec58941a38d1a068c34746c380e20a1436140d981b2125a541c24d1265254622881bf08990c860fd83211d310ec6220904a84f70f6424c4111822209ec1d88951207d29c63ab83eb0ba1293e15e841e92a309ec0888950948b1744818416f972a28440ad8b8081eb05bc0b68daf01ea009c059840d09b128560d4816c92a3137c69a43b192a20ec44318a14947f29f428d8cba94770fac8184a338c223f424e4d18318652546088827b20750ec613d8111076240ea48fd189005615ec45b43b184f604441ab83b120491ba68f58ad0876309ec08883b10dd11dbe0dc90dc8dd309ec37484e1022234d2374ca150dd204443358951146628ec3b785171456296c53d865f0caa1e9c48f86af139128ee51989510222145c4a74a338a3e254613d81111466273c28d8950946709ec6a480f901f629a424e84b914660fcc53e4a3384f6285407d82d51b4607ec4f74a1f947203ec4ce4a1582220d5450a46e986aa1ba40888a1584f6466a374c27b02220d5c374902493930d6c8f148df87d6002a374c2d706ba3bfc6b088df0f421eac096818b1bfa1cac3a286cf06660e4c37481711392030481a447d88fa28824ecc51b17b1273660089c58a4228ba4d1cb770a3628324abc2bd1f7d1bae3758394924b36244e68a7101f62eda48cc51914f124264a1851b13090a8e1518a20915f22bc290851914f522be653851b14e1134e269894290a7283c28d8b8686171464185483b8bf2412a407cd9517351e2e526852118b1142e28585210a36316238dc51b17c9191e32b832484f7)) (q (ReplayFast.packedGroup 6 0x31fe2908f1682c712ac0b18514908b18ec169884498a70f9c2c7422d83de08b2627c08908a1307643d81c706ae0eea5d7cd37175d2fde79084cf06312fd61f9858e8b17162c474422d845a0a6c13c4399873240525eac52113e92ede318856d23012ed65c4835f172d09de0f78276975320fc45b41e38c52078c2c843858c9e0e1429c868e89b3127426c4ba5a05e2ac25d1c633093e18b25a5c383016d2b8e0208280955b18ac18384d8810f114428780870955287e13c8c1304f9247e454847f0f5921e60f990268dd7148428c8a748bab3e8c8528fbe8aaf089c8df43b786ea0eda253c3551d950d1e28f8ba28667129c241424986660d1c2ab824901c621e431986eb0a3e11142ea48798dd6148491a9083173d1bae509908313fd156e5cf851917410dbe28c8b48868f01341998b4b0aae038c12487a70d5e156c1a3836f14c2111428f8c90868f09348548353125221e42f385f70bf240ac3038371087e0ab45da83471fd1156e3d386af0f421de42f490a1176e181a1b7c24d06a6187c30d834908f2419c1b786008aaf0ccc5d28bf505a618dc7d48a5f0aae136c48f4333809a2b8c64c424981c609242ad8f510f423d5c1998a49172223d40e28c4f1356147c2798c5286673d443d587450f3e1c8478187a11eae0d8c6e988d522021bac1c985e708d60ccc0c78e071e8644140bf88071f91156e0268a6517560b4c2908a1f19050cce1998ae116090cce4948ba6849301340718bfb17ea229447c8b73210623ec47b8b190492004c04581e6849318cc452833320de3c142ad835b049123e651385b18a422fba199c5e70bd224a45fb43018a3e16c2071c30101c6325c5fc804d193a2ea461888f91916057c38b8aac82bf0d947818f8d1e9a148c0af833291f3145c2d8c4db1925057e0aa84b481c70c04026815f0b6223e416b8a1f06ca1ecc2918b4b0f421cac1998155096a3d5c16b80e30a3605e41748ba0943f18ec5328bab1f52147c07d8c9509e6270a47cc15f009a2fec5b98a271b8e23ec07d84f3132516c60268c9917ea2e941b2878d0f6605542d88c1c82bf2f545c1863b05a63ea447c84f3143d038e1b282d70c762d2c08987b30f421e7c2f885230e561c847418f9f05ee0bd40aa819501c6076c0af4ae3975647ac571415f896a1ecc19985051742420c0af4a5982ea3582298c5e722c10c061808c3117f2013464e83650c7e320452c8c8b18fe1cc42984a598a323202180c04d185a0c046418bef14b22e7c1b2878d02f2371a63dc1011f510c0663d8300899b1cac7cf84cd1d0531fe3de86771a9e179c1d88c9a8a633e7c0aa851d0a62324a63dcc2d18f63d443d0872b190a2fbc7418d3f047e31fc643c5730325321664283651e0a179c69f852107622982642c521144d31ee0268c3b990614845324c2d9852148451c4c1d9bf6321a56cc30115b229625a5c65b1ea218ec5fd4ae18572455256cc5210a3631e24e4c5f70bf202da21bc9c917c2272421b8c1c88eb17dc7248475209527264e4835d23062fea2d0cdaf06310f4e1e985a0955b3a6457046a58aca18e43524a97847e064a1dbc64f06360eda52ec2ad05f116be24e8482834306d46bb404d809a137c0d0893114ba16bc28f8c928b5f147c2d74a5d94c6284c8f589e89263297c48fc51f191d23fe24091ec91f7289c28f8bf291f328e428f8c2c91ef289c28d8bf091e328e428d8c2a91df19ac34643138c960c4a46bc545016d1f6e55681ff152d1a46220860e8bab2e8c8ac8b4a896348843ed43138bea1a420d0c4db009b12c40d0804d06e6488c46b831d0baa31f45cf8add17de07ec16990db062631fa258c4b10bab17540269153034111a6284816b05c24352006c00d08d123ae0068ad88957003425548e9801a30ea473c00d123d0e9600683a4834700340d14787801a1e1a46bc00d1a8119ce0068672876f00341db4347801a0d1a241c00d0905231e0068f76917f00347b5413b801a04ea45cc00d242d09260068248914700348cb489f801a43ca44ec00d20ed224e0068d82911700348ed40d7801a035a43fc00d21e921ee00691d690d300348e64851801a46a21b8c00d06e1123e006848e907f00348c4448d801a123241cc00d21d120d60068ebe9017003444e4809801a42da402c00d19a91eee006905e8ccb003482b45c9801a3fd205bc00d016d00ae006802a8947003425141a1834217243328c7a8b93139425881a183421eec2e441a1834217522e1c1b91aed06862e186930c5e01348378521060248d4509853303420ae46f78e0b06b6406c51347df836a0e5a3edc57922711eee27285c38baa170c2908a488b87013481c838106fe0d6c29a85c30d2a0134705800d0a422024513848f1ede15823cac5332109199628f8a588c8f06d407d90e28bab148428e8a5c8b931474629404d8a5e01322e1c52114c516be5d191eb15bd135e77c8d59099b08fc0aa84d683db13340f6459b8ae64722026c04d060213948a58c7a8a9f17d42a743018a320c02274d1591691013602684b198fa32045cf91eb15b901362cd84e90a32322c0268c890bea14742d7404d896201322d7c7a5190912c62588082809b2e8416a804c8b37146464344e98a3230aa261c3e507ea05a2256c24d20320842237c3f3032110d61fc89310971079e00681e707ea225a1ffc3ff068a) (ReplayFast.packedGroup 6 0x16de2db82a09cd339d42be8e7b22b239a273dca1d1a7e283a73ac9f921062832734c9f913ee0ea47034e67849a24a42fc838a888707cc8ab42df85be110a731c7a10f563d5c39587450f35395611f8e549cbb1ef46e94e3f85b2396a29bc6950a6d2d2e08883588a6f0e1432785ff0d1638fc29b8b4a9cb7238475882f89cab179c8fb48a38ae6228a2e1ca1d161e170c5e24e53815e0e1a6f7ce0705a6458c834915506c6235479985ef03323f246b04c1d9ea21e9c357877d14fb159404190c3082234ea4eac9d5178509ee13d8f0893ab275453e81c51821227e4408e768b6f456418744438af616da1ffc49f0885029600980a483e315dc0f8431d8af237ba166c3410639079604d8c1c810f026c04341638c620b32052c0a502c507260f281c887930ffc1e440cb8196227a02fc01100bd373e34b8dfa8faf19346e7415d849a05743eb4e518c6643aa725c2d305aa2af2724c5f50f4938f62fa81b09c6f14845754e35a3d62b1c4fa8e2315d538c63198fb69c5f18443c88f57218d38b615583ba984f049403449b7984e2e744db91d514ad38ae0808a4894d729ac18c489d844e0c621f4c3f907d222720f8c2db03e1089611280f09c53044c713c0591d0538965c78b8d22022e02711c63b18f5388629e91109c3f034414046e18dc21c72328c6512345003e22082c70422175c23f80b3001d38761aa824d0859224e32888929c3707dc7034e158a42280a6aec9ff163223d4582495188820b1c2eb8e1508e62542551c00b0eae195c21185d08b4316847314a6b83de44a2479c9f50a362bca218cd5d08620132414c24b085904865358aa280bf029403c809b014e02a4479805f00ea0482254c64f22fa12a418c412182423fc44144e198bea24ca37bd00b0dee09f26eac64f063213143474cd19ec2332e7c3824298e70f4472a85e094d70af45354263856e098a5a1c24f016d2a061f38de08bff17f42fd80b686ef1a5c1bb85fe94e318ec16b8eaa94d70adc5a142a594e2002a117c22f054a31c21f7c75700160fbc2e84a5594d6146c2908ae4947f0adc36d4a0199a228fa4dac2bd1ba90e1e34a85f523ee015c0d88247070d19ee2478450826309340984593950e147c665453987ee164a1c3c539070d133e310867b0bb912a625484cf1f2e1a3a4bbc56320f125062b2859c8f2b0f642408f34861f0c3c290851b169d167e21484231e6914ce4bb851b12810c3e5008519140502ae29980ab0f2a0c3c2cf434f98e626d40de8a8082630d3c0d38130936b26d46398a5493af255428f89d69c2f467c814873d0bce1cac87d89329c07148c2f38d2e8b7f15cc2ef87e90b7d0e2e1a4838b034f0d240d3834e8aab0f447ce85dc835f15542ae81af091d35967018954908f211c6b244b5a34a131425a4df7816a37da5d6c62b1759385605080a30c01246648c8ca50a3629ba709d23922f60d7c1b18bd69c0b178c12985dc98e706dc0da8c72929b14744a64e0393ae06e44da4443804e110a700c5a90bbd37ee32685fb2279110e2218d709bdf10fc2f14de9887e40826f2ce750219377e2e58dea9b8715cc1994dc1a3621702199cd81066600aa6dfc5730ec135fe01383fa908f211c6bf42a5a1ce0ee449940f181e2177a129c2a504a536f605080b1039536de6e18dbd082236fa6d9c0d300cd2eb631483d69233148448c4ba9a3420c5244ec89d17511dc63b8865a85430a84290851b175929ae4f6851913d51bae3758ca10a3629aa53fca7f0a3632f26d5c9ef0a362bb26d2c2d9087a20fa3cdd1bd0f363e926d0c1f304cd28b6516851b180d325e64b90509b1348bc087892b0206041444e48bd80f201d445e4d83821e0fcc9058205001935ee5dd851b143535be40a8db89abf07cc7034c9b8b8e326a63dc2d318f535561ae8faa9aa70d746ac81711ac10d1e1a38a129aa308fc7414d4583f63a22097c0fb025d350e2b5876091fb23f494691dc9a8342c456849ad8a422e4a232cd7b08ca26b269bc2171735167e311859e952b2a5491b81f9160531be1448714976b2ed45e448d78a8e235a629ce951a6d2ab60bf8d7692a7254c7008d4518dd18963128aac81c7195c07146df8c7a1b7a047c45d011d20d62b78834903b171c40e44ad86aa12b21c2c695070915be2b78c5298b701bc62d48b98942453a18ec345239d096e18e825a896f014425b489f80ea22e212cc63b04b1047e0c7811e811f063c04741e78f9e079a1a8c351113d21fe878887e92a729444a981bd14f934de6a18a18932f265c07d8a2e9a673bb477784111de133562059176890739742414cd18a2e147c53a4bfd97fa148428c8a2a97fb2ff428d8a28995728bc28d8c088ff31eac3a287a70d5e0ae43fc9124963f27e428f8b1e90130ae47df437f87020dfc4044c9d963614844fc475f8ebe15144344c9b903a44648894c9995320ae45684c9781f24272536ca6d0a3a148453f4a6d9956147c5364c859822147c51745158c7618e460b451382ca1454289862b236514560b285148743187c1d0416f82de26c263fc521146103de17080f697ff31fc5ff851f14512076328881c8f3b484c3ce4ae7990a48fc57342498cae0922234c1a908d132562b58bf48b5f18cc2d74c938c6e19da648c6312011323e81c85350dde21a2644cac71c0e2aea642c5210a3a27ba241c4a50905))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d4045883910fe37dc06541dba2b218ec32d87ab0e8a1e7c3908f03145a27f20bac63b0cb61eac3a2879f1e0605d40ed8b9d05ee2c4c1b882a285ef196c3d386af0f421de4892847d1df6179c2208481058e25dc22641db8c76196c3d587450f3e3c0c17b824d0a42146c0ed915506c60ab428391e905f10bde31d865b0f561d143cf8f030a42146c0ed88d522aa374c29182b90bce34bc58441db97262e54220849f20e62ef42918573101d05d65088a2122aa374c88082b90bce287449489f682df055c0b7915902ea076c592837109a9076e043815702de45640ba81db1ea21e843d58f570e8a0bdc242915702fe07cc52e8396890b0ba423cc2eb06630b440f98e5a85ef146c2908c9d163a39a4220849f0a1e15cc2918b8483b72c5c1b8871a82eb021c8ac8a2513f228d43fe824d1ea2455c18e87ab03e61d14339416f9a7a2dfc506865b0f3e1484781851b16ee15cc5be4157810e123412a816f02ea18ec6b1865b0f421eac7ab872b0e8a076c0e281571aa60acc4d485ab0a3e13cc62442b382fe22220abc63b0cb61e847ab88f5038a1e7c3908d630566055c63189b70a3e13cc63a41578e563d5c0e282d30c760d947418f9f220a0bdc1218157090a1c1a159c99b183e147c2798c2283b7021c31d865b0f561d143cf87211e061e843958e0703e60cc40ed82b3022239b2159ca470ffe26b20edc63b0cb61e7c7818a57146e20ec90d417582de123412a8d9f02ea076c15989d908f2135628d8c0e88f3398c7a842b383b61cac0438331144628d451587b30a0a1cea0edc65f1eae05d43d5874503b60acc7318fa51f3603ec60289990a3e13cc60a42b38ef22f7c2908bd7093e0a3613889771779076e3958f5702ea021c1988a23146a1fec1ca83930f663c1480e8fa301820acc0c785ef03ea16ea0bac08717da2f4c5128dc7020203ec28f8be3132213cc5f3416f891a09540438d3d0cb61e843cf87ab0e563c0c39087450a7e05bc23c88531df235641ae86a705ae39941ca839300a2076c14680c10b7605d451085ef1ba511e622084d7171e458c23c8e2482df2e745c089b102de2cac0aa84d48a7f021c69e865b0f3e3c0c5b88b7f16de0d7c7ad8f050a46179c69789a2891b021c246865b0f421e7c3d58f570e563c0c39087450a7e456459a88091ac622c41ca817f145b282c3f889ada20237ba458cb45164e2d0441dc5731655202659289f9162e1e6c58a453f810e123432d87ab0e8a1e84395879f101220ec0b789ad116235641ae853e935b021c198910f13ed20ee395883b09ae22c65808ae1171d20ee5ce8a111702057c4d6480996e22dfc5b7880915fd1e360ad878c8ce7101472d808b1071130e63486a5184105be0b78b9c871709341c544ad91ea2932246c6370c7622c469e447da2b20a8a21ec49f09863cd2052c57306e212b4220843d1076412c0c9824b005602944e4848d189d021e0438a2d08fa18cc7938e3118ee19cc8f58af88ce715f451a90451c0d11f6516847d1b56323c69a84410ce6183c1ec808314d936ae64780ab1a8b47ac52a4c8f810e38d20aec37302b911f623e8bae8ce71a5c1ab84410cde225c72186190c3602242f182470ce531be34e8dfb191d28b65168c6f010e2d9c8ac852f094d2d9e8ac8b670a3e282a637ca2d010e31dc60ec52f207529fe279897a945b136c51691590afa47ac8ab83a90a422a62516cbaf010e11f48ac89fb01560c3a4fdcb2516ae388c505447d810e11f405582a0916345645924627818a3c52256c08b07da225a23cc5e720950f262f3892886e3110410884ad0c4e0f2210dc24d11c211e4854837081c728b428f88b0810f038c7a887a11eae021c10d903b1a8a19e66d5851f2059129e1a885170a3628121a8cb590a3e280a10dc08701c63d443d386af0f421cac7ab838f06a209541ab903b23d6455c0f98679094e086c11f824d23363e94831817913de22c628b8a2a8cf33d443cf8f030f4e1abc3be85652186353c2f48d951a761534862819b00a622c463744a794fe147c5184351963e044e841903a810f3d443cf8f030f421de431b8441010e044c24f9073177a148c2b18679059e0d6c2f384a720f209c2089c0e31ea21e847ab8bff175e3514573408781c619c48d384411ea21e9c35783510ae6412c0c98bbd0bce127c1678bff0a46044c90f860506a6144c1288481010e27221a8c44101c63d443cf8f030f421de431b867112a2189c2b185790af64214291867906b627ec2bf83d904e2114c25c835300820d425c2cf510f3e3c0c5be91591b2a2c8a4fdcf510f3e3c0c6ca8a6c92df186c5de40e381c63edc30d869d06ae3c1c5de8e311ea21e847ab8bfd0542351452a40e39ea21e847ab80e30ae630744fd851b0a4239a45958b8522b207144b74b85970a38ec5c34e6996ee456464e8e3b16392dde5bb8b751c77127c5de49fb9cea2cac4fd4c1d8d3a0d4c22291df0c3a16dc5dec2c7210a179c8bf49fb93f6420c5074b2b9ea21e8439581131d06179c6eb40e39ea21e843958f571cf639a428d85211c76038c7a19159038a05e47cf896f965613cc4b740e39ea21e7c74680e3177a057c5c640e38afa307427780e29d1b2ecc69f8b849c773d443cf8f0316fa45645918c9d0d4a2c525becb7716ea2df46ca849f1c7539ee34e867106a611148ef861b12a2) (ReplayFast.packedGroup 6 0x31e45d0810114b5071e6c68baa81af0d4c485825105b2035c1a48e7106da195418c8daf094a131484241658412344c0a0c1c71571035e485824f05b248b49018e7106da0d4c0b280d713f211f405b40d781ae15cc3298e7105b2480c1b6825b0cd21a743168daf0282084c81f865f0f4e1bfc81d867907fa129a0e3c667179a410458841659216479c06b85730ca6093c16c8e71013e05943348f010c590596051809f12160b649168e7106da0d4c33786330c6205ac0b2854909c6071c24789990776037422a41658c661bbc69a40d78882129473881650ca60b642b9890b049e48b41b683530a1e18b4334904b23ca035c1dd80dd0b92114206bc0d70f7611424fccf731ad5199e57d8bcd16d5182632b8a80848b0914304421b8ada23a20f5c1eb1f4908462b68d5b0c620d541b8824d20ce08446f4887f1072403c844821b1e52399c78088a28c8b191433349f38ada387400547fda3221ff438e476d856e085c3b690b093b314fc15549b786b6150a4b8c1fb0ba91efe51f8e2f22651dd60fd91070e1e3cec3ba90c70c261efa477c2bd1ea92276859837d11dd1e6e4b8879a8c4718ac311889c8f372b5c15b8b3e8e631d1438f87310f350e865d58fa318650c161aa824d1c110bee8e08b9085530814101802a812b0aa418280950b520bec1d049b1850e08d488e468383ae1a0c11a821c89af135c91b8b9903ee2cfa3edcb531e622ec2307c60f0fb525466638c0d042e2bc22ebc00f12a1175615e85d4871744ac72842f787d615b46da85d705ee421a155c3550c620dc42b68a83049a356c18e887f10720aac8448f2907163c048b349ad8d3a41f24d1c11101b20a0213bc26b041108960f7822504ed266e28f89e880131b2c3a484670012372a05ac0b51fad26660098d7e927f24fc290895e83a307446d342a7854e41943fa459587e616524bbced108ce3b5a333c5c50ccd25c615e82b9153d0d260f791a1069120d6898802b040a20d24acc655107e309c01543f9840a0fe46f0494d85ba35e2458c56d12a11536861854d1b2915c62208d70878b0f142b88bf4878b15bc3c383c490a7127c429488987e63782429c6331f8a42fa407c5e7101315b416347fd8d5e44ca3fdc1df04ed0ffe24f856d17460ffc21a883e8f2b15cc38dc7e91c011c1e5448707179d1c261f383f7107d1c1e0808cb48d570b242e98ec08d4b2bdc28f89f28c1f07ec0fc8b048bff07ec90240db8112036a2f7caa1161d14162828b510a4228122e1cba5205e07e458445b78a3e2532283c50712b207ec4b5425b85b20db41a9825a8b570bc445c45a38ae6102c21f83e507ad150e16c88e0890b193c242413186aa04c229fc2d906fa2382299c93f0a362582283c1ff229104de2208f35112e381400a81368a0b14742d144d78afa2a5226ac9c90bbd130e40a8063007e1152246c8151fee034c22a43ed81160fb414c43ab875600aa242c37d0f8111f64e4809688db10fc015440788823b9c34f43e18bce177a1c3c43f07c215e4203437f894a2ef217bc43b08e6113213dc4a302a5076e0ed83a483cf0eac2ef82510055076e0148d6c820b059c082813703cd05d678281579c061eca043c4d7058e1cc42f38e5c80ab055c02a8175010e076c31d865b1ac6456470380fb03e60a8c13d84a70b6e13cc299427b8f4e1abc3d087790156110417b860f07b243e428f8b64848722e424f82fd02d1076e31d865b22b2381c3d087a703e61de435782a303b6129c26d85b683b7110417b860f07b243e4504408783b605d402a863b02ae196c6b187a101f61cac29780871aa6146c8cd921109e62682043d159010e146c812850b16760e1c26141db82ea015431d81570cb6456470387a10f3e1cac390852f03b6090c8cd8d3506ba1a9c77c86a51b261ab2121c15702ea021c8ac80550c76196c3d0852f03b63d5c3cf854b0d2a0dfc1c3824314864844041856504f5090e31d865b0f3e1c843d0872b1ac60d743538ef914e235843568243025a030438486ab08d90dfe1ac91df0b6d076e04389fd146e409428583870d4a294a0bac0550c76021c32d87ab0e8a055c0ed81750a5e146c81d82a1172a1a54319906f161235dc0da84f313090bde2208f35112e471c24080cd0c0a179c69785430bc215045a1417583b6015431d80870cb61eac3a287a70d5e055c5088175015611041b8860f13ee170c77d87950105076e043805502ae076c31d865b0f421cac17b851b170e2e541ae8a591ab10bde31d865b0f421cac055851f1712135c5cb41db80aa18ec0438a11141e196c3d0872b09ae05d681d816f89b60a8202ac16f22b2055c0ba805522ae07cc0ed82a30a362c72151c355049a10140458089063a01d441c887f034e0dfc2ff843b0bc1076e8ac80ab06e22c7a02ac9f906aa0dc4071805517f905d60b7808702ae05d40ed82a30a36038c5fe8bd9070e1a9460542a38a5e055a0edc08714460a8c0718bfd070e076a151c0ab08822ffc30781db8d4a28c20bac08702de45640ab835913f2148458d8055163d05be0ab852f1345055e043815702de18ec32d87a11eae05d48ac81db1c0e07cc0658a0b13f6071453f8b6683b7021c0ab816f02ea18ec043865b22b21eac3a287a11eae381c6b181f30196076c0e288f50a3e05fc4448b3d12e213cc59c40cb86aa093417c8405063a)) (q (ReplayFast.packedGroup 6 0xcc3818ed0806702f40194081810237f2381c0bf03b639bc01784c11dae1b84040c0810d991b860ed8e6f02321324370470183b639bc6dc844903a610947268ea9027a1f249288e7c8dfb39f437ac1db1cde1bbe6fe86f50d9906960ed8e6f088e1bbc72686bb0d7201b405d86cf0e023a440d284c90df91c0608c87b51cfa04f42da41a583b639bc0d284c50dfb37f473e41a59da2014c0ed8e6f0232000c76b8977031e1b046f182831cfa069446346ef83b639bc22387c91c991b867728e7c8bdb10740a6806683b717b427381da8bdb04dc26e84e10006474c6dc44bd88523b620edc4db021504ce09981da823336e476c812b00063a1a08ac003022a3b3c264842f1e5604247688e591d663b24726825d0231106e8058e4c87a73ec4019419989823b4208fc11f0915000e6dc80d11d921c0476a80031da2180c76d87031db102f605e86ba823f1d9c05ec74d0ea1000e26080bd0005035620d84c7097a0f4a05eced70e023b542a880d480073b5c0018ed10e8e393405e80d59d52033c6dc40bd80da014c3808ed508ba02f405c811f01aa1c0476a845d017a36e40688ec9050a3b1c0cc87670e9a1bba06acedb0f6e3b2406a80530dc21c0476a845d017a02e42f686fd0ece122a37ec0bd0e9a497a370cea900da1c0476a845d017a02e408fc11f0dc1013e2ec8eda80073b5c02780031da636e40688ec905160a1437e8eda80071c0476a845d03321d943ad80031d9203446dc400385163b6476d87011daa000c1e08ece809f013c7268747818e36e20ccc0bd0e023b5405c848a809f1c0476a8ed708ba02f405c806d099239f402781991e291b863b1848a817b3b64370840f0e023b543bf80030b4e3b3c6dc83d101a2031c0678ed31d92393475480bd0d6e1d1c1e0477f8dc23b6c3bf8ed7099239f402781990f3a36e21c6c17d1ed237f204dc09f0142026c41c883f07191ede38086031da91e763808ed508be02e406880c7019e3b247268ea9051601b47c080bc8eff1304370c7011daa02e46dc8ed101a2031c067805308b63b247268ea91db201b405e86b70d721c0c76d828b0d82047c370470381a23b2402987011daa116c0678ea9018e393405e86b70e8e1ae43818dff1da51c0e0688ec9019e3aa40638e4d00da02e42ec8ec7050a1c0c3608eb303163cac09e8e7c8e071c0c85340bd817a1f247598e6f028e3caa380c0d31b711bf62ec8ec68deb1ae43e446ef9b5a176476946e183163b5c2628e7c8d9331c488c468799fe19ba33fc5e70db5198e15a86630c0d19de0fb91b68c8707dc34387aa8b6f0d6c38e87f50d5e179c89945058c820d8c2f490c8899b47ac566433d8eaa08ce2a98fbc82cf07cc89341618c9245d209bc1370bce059c6608d350bd20ec45364137826e0cf43ce805502c2059c6608d3517fe133490f83710a0a39e461e8dd30f7a1d140b38cc1026e2ffc1198ae6899b18fc1b284cc867b04dc5ff8167198218fc69a8631067a16dc0b0869b11a2487c1b28643099b19dc26687b68c87203c69a45b79a6a203c0b38cc1026e2ffc3218365243e16dc69a90ed0a46072670781910ada064c12883f70391190e09b8bff02ce330431f8d350b6e3d3470186768b6f04dc5ff87b9082b1e8c77f433d82ce330409b8bff1a6a30f41b1833d02c24124404433d987a2b9c09b8bff175e059c660836311de410c2db4167975e2b9c09b8bff1a6a0b4c0b3879d125a1a445364167826e2ffc5738d350c6210543378167187a0d5c282876d14da17d440441678c6234d409b8bff15ce1054337838f02ce0584321833c8b6f07cc8938a6c882b2b9c09b8bff1a6a1a5c3498c3d02c2059e15e863b02cd0cf63358b4b0a7a0cf21e7c1910ada064c125909107ee12aa0b3c80f0db504de69a8ae7026e1e7431892270ada0f3c1f38166879f064469a416787ee214209bc13702c247ac5d74137826e18bc3e183cf1002059c6608d3515ce30f415e879d175e07ec2ea921f06e20d2e10482c91d81059e573862f1a6a04dc33786931982221461e9227079e15bc2db8a6d20860d6c6548baf05b20d2c20a8167106a14122dbc6490c5e366c2b5870922410f3e31783cf026f2ebc33f813714da16dc20a8ae68d0f0ad4380823c8cc707dc15a8686882b07dc15a84150f3a198c343c7930dfa08f220ac2b50f0a47ac20a81610efe3302331cd35101e44922dbc137187a0d5c1a98baf243e16dc57382d50a0a29b469a90c70e3a1dcc3c288b10f3916de61e83530cc634d209bc5b7187a0d5c1a98baf026e479c6604137a43e141409b879d0d9205841d381f715cd04de90f85051a6a07fc7d1871d0ee62b9c3ec858107b2158c09b45b78b6e19fe08885048b6f2b9c12a838f06b21a1c3ce82090b6e14745d791eb02c207dc15a8255071e194c29586fb0e7a464c1c9821306b61f0418f810b1a920b2473545b78ca609541c783590d0e19fc2db468784aa0e3c1ac82d90cda34d42b588b28cff2ebc3ce91eb02c2147c15a852b0df61cf48c983930fbe084c1ad89c7063e1f022dbcbaf03ee0b6415a825514d22ebc1c7866d1a6a22cc2b5879d041247ac53784ed039a16dc0de8ea71b1e0424751466786f23a922a4c9eb155e03ec4af450f8d0e1bd42f0447d9516147c23e8cce894b0adc85881f70dc111f626d8521196d0ff6067867e8693) (ReplayFast.packedGroup 6 0x3d5c17382d1061a080c102828f0c62232c10d437789be311c56682cb188a2cbc15b86390cb21e9c37f823c8597137c623865f0f423d5c5c4830d0ad624ac0f9828f0ca60b9c1688ba323350a3e26f8c47061a2f6c31d86590f423d5c1658c450ad60a3c49542cb89be0b2c5c443238ae638ea186c177188e2e242668c428597311c02a8c43188e2f6c2cb8d5f15450a9e27c8136851f07cc7448b88850717a4862423386562ea2118c0bf07a507a623d80551101072e06b832b090904860e581e9131218c4090869709a623441f989430a3609c44c241cb83da2634090865f0f561d144c081cb12b5085e27d81368417477c4198d8283db137c00241d186460a9c10b800283231a4c7c8837d05b212a2090c1ed131a04844c484d307e606446f0820b0462261428b81d08463127c288909d1f8a37c2105c1ed131a04844c4819109a60fcc6f0898f0a460b3c2f3893302fa3f3422a84db1e2107b626f84d283d304844c684e5024226340bbc4df026d055e8ef81368243048428f89428243261c0f48985024202ac4c74121930e07a44c28657024207b44c0817702ae25fa0f6c657024207a44c2869d06ae3edc783896e83d3146426d898282fb225c24f909d02fa4232090c98d1ea21e843bc896b03d204844c541e98ae6134c71d890882ef26344c081771e0a3d442f3879f12523c0c6a7898a83b7035c02a41d3a3163ff20e8c4db130d06461f581911211072e7d590dd06b640e462941c38c6a0baa0e0c04720b506ae66b8590835316345d682a8834b0b642d0419f861e29541508e1b17f9067611881ef1eb9055e1af815722d5066632a91ac831347645538a9103fe2b120c3ca8d15fa2db40fb8bce8233141c08c413981fa03ec5ba40578d2e18c42fa837700ae192c09c417d808237c20bbc35b06c60d7c4be854312fd04e670c81ed0b3504863c2895a811f3f6c047411f8c721dc42ce411b80f201ec2f1411786c6432208ac2c90412037c08b811b023e45640908114826b1e9409b412185720adc555411f8236045c06f82090592047c09a81211d7a05446d4413581be045c08d811f04120b241958ebd02430af48ab8b02823f455c547411b822e135c08d82b9023e2d8c26d91e10a32423c2e1411f8a96135c08d82b9022e013c2e9860f090e14748f084e10656141c77881bd03a23aba08dc0df0eaa135c164811b04662d8a08dc4e309ce174c1958ee2823325e44c481f712c5045e3cd82c9022e0cac77185d3085e374208bc79b0592045c77184eb0ba5045e3cd80df022e135c16481190ba605446ee4119881e197c3d58745072e082c0c687a70d5e1bfc3d0870d0eaa181c2a9845f052e046484c811b00a2223c8c9884a8237030c78a4119818621b44378f14822f1e6c10482c9022b3af492a86aa81bf0484104814105921aac75e832b09fa0b24104812102823af419586ab09ee04da05ec2bd0679023e34b82cb10d24592040c6970f5d013e26e813680733fc40f48e1080671d7c3eb402f89c604da004c4f5000b139409b40039b72000c00481d31d51000e0018ed500123aa40028db9026a045476c400380123aa42ae80091d5200140cf80030272072a002c0051da63b441e18461005e00147698ed11cfa00cc6d6840f078611846dc81db1cde037c02980091d5201cc08c80031bc6046c6e587b523fe061c1768ed71d223b347fb8eb3006a10cc3ae86a303b23b1c4058fa1068a15040b64033800a3b4c1e184610e9500be6a686cc80130024019802e80130024768841d1b71002620780051da60f0c00480331daa1544061846309161d9c3a6830c806712f400481db1cde35bc72687c90d761ae436780330dc23b42019c033000a3b4c0048463031e01cc02980390d8100ce6dc80331cfa013c764813d02123b62027c00305120a141458ecd1d8e3b6c03c81aa806700cc76780091b721bd4726881503b639bc06f80051da6118c08c840f083202047684033806610846dc40338dfa112c72640099dae0024027802f805e00ca027ced70012000c2388ffe805f076c737817d005d00e605d80339ade3932004c4c11da2001476981db1cde103c2628dad02ee39f2002c0051c9a02f475481db1cde05f401781a51b71001605e8ea900123b5c0c784471daa02f475480091dae154422e8117000a3b440618119000634540e1838f00661b843b186d509161ce46dc840f011e00e47bf8e590ce21b1408884ed200100260cc800583b639bc05e8ea9000a3a440b8818900de047c00484471daa01ec08c8003033a0a0c05b81ad1d9a0a5c027828e833b116c02980c30aa64042002c11f0012111c76a87011d9e104422d80bd1d52030c03d8119000606a405b8283098a39f40c58004823f111c76a87011d9e104422d80bd1d52030c76b8551023d00262238ed50e023b3c208845b017a3aa406181db1cde046423b84391dae045c0c785510382122c0b887631d2200246d78e7c82ef3c8c6fe411780661b9205ecdb9029a02f2019c7011d9e1d24365875100663b4205ec41b0e023b3c0ed8e6f1b7205342128ed1017a3b5401780bf0ea2116c20881770e9a3a443b38117033910966dc81d3800617b205ec14d0b6902066e586d50ea6401a017c02f1b7100ce26086e11dad00be0198ed503b639bc0e984251d5204f473e80bf005e0202019ced51d9e))) (q (q (ReplayFast.packedGroup 6 0x1fcc42e433387e20f8c41f86310812171c2b58463066500ce6e7864d111600cc2fe88d68a8333f4337453383be304a1fdc521173d01161fd8045050114768b48b8c8273265409c8a2901fe2832286c0ef1b0114268b69132834720140d145059f4a0812212c2bd14a10dfe7f8884709990d2e8918a9c85933e8c10241718e7605c47d2420b8322082c12dc4e504090746414802a832306444d2856d03a226a44d3825b040a145c1bf89a084b70b244cf908f04b50b260c889a5134e07444d484db093a08147a8879f1e06424428b89a08323269c0c8812084b714644d041d183a2268405582050417147c4a341d18a36251a0cec7e3026d02f63c288232265016e02d8120813b084404e89d880b7016c4e080bd07d606468f584cc817b15b405e81f3125626e409b8519211e26ea05ec4cd0c62016c4e08e071326058c39f81910cde02f44e18637074e267406b89ab08220af41c989b712e502f634b8695135602f44de419180b627040b1870f03221c7c3d588c31ea226fc4e191f5047e044488389728323016c4e08e0713263e8c173899d0c22035c1aa89ab082225ca0b1cf3b0f46045e83a82e680b718bc02d869b0242045c4c9825b133a0b54792897302c615b426681f7218e1c744a587110a36441c54b89ba82c718bc02d869b1e4a25cc08b899304b6267409082d507d607fc350852b05ce26fc3c8871d0ae61c442668163220d045e09084cd022e25cc3b681f721620adc4df871d0ae61c44357826102c708fc1f09132822f37cc02dc9ab0242016c169816313860d8c26682bd1c8225cc1b1863f0a0a045c1c989bf0bce1cf42b989290bbe1cac6a8899c82c7016c02687c5137e0bb40e884cc80b704844d58993041625cc1a58163009a15b43e284cd00b626748c885b72339016e33586491c160df402d8f91032214240ce4163869619ac4d5820b12e6264c3248121084a2674266894b05920fac0b1851b13750d2e4d5820b12e6264c32481210a3a270c212899d05b2133416483eb069626fc2f48662869715b431785c5224e06ac8a28fcb0a1a26ec6ec851713790b260fb82c9057215f41048cad0695109621289c28a3b18bc3e1420b932614744a58693009a15b432487dd0a42082c4dc451d899a270c09089ab0a660fac4b8851d06aa2672299c9c30fba14cc0f985d504222672299d12713e626fc612899c8a3b37644de851f129514461b2910c89ef152c09b44d38ef207ec2c240fd8a9203f407f89e0899b24fc26f84a9927e12144b1896709ba10cc26689691ea21e9c357877d095229f44b244cd8a5e14ca254c9670952257c2b98e3b0a6512a62578519026e423c4b04485890a136c242895f211e14644b04485826e137c09b84a903e6259c09b81210cbe1e847ab8484897b07cc07c810e8953165436c84dd0ba112163e383f309ba0bba23bc56d17e9027634b809c88e318ec51f43b987721b22234c49d0b45027e34e809e88c715dc2ab44618c9e2272225d22f1b05025e2fb809688432404210444788d2285221cc62b0951079631f8e1681eb285407a409f813e0792219c99b15be136c56e852113d110964b989ab0cee2572210c0c311f910667d1861703e6158c49543779ea21e9c35785e91e0a36ec14190c30a3e0dda1e2cbfb07d60f141f58419144e2fe42e88f510ad61e847ab842103e624ac2d84421944e0bac0808bef07e6325c47b441b8c6e10421e2c8a508360f1447c441b97f610645fc83270c6e196c3d08f571326289c07d8e7705d6042c0f98c951545106651388fb0a4213c45f7416b8eee05aa1e1c2fd07850fae4988a5f0a42136c63e4377833611741448626866b04446ec430d810e020420d8bc51be62f1c186805517862de4040888d1dfe1e843958335015e084219ac08700aa2f0c2b68205195e0cd42a78bc8866b081402a8bc31c522de2186cbc7010e0204901830d178a15cc8f3837717910c360438597061a0fac5e1409d86ae0572043c08708362f14348903a810f2f2404e8b790102286404384190409021e20d8bc50ae62e5c28d80871771027621083350bce2e5c04e8ab2866b106c5e28573172e020449485df058e081411f8bb9066a1cac39e8fab15650cd619a815b14311086040835b0a862ed220dc597009e106c5e18177026e0fcc522420b89f2082a20dc41b0ee61e9c0bb88c3178d106e20d90f9026e0f64138903a8837020420cc371207502060408177178d020660e80808823196c3d087a70e1a0f4e357836d9dee0164892408181022f1431c8b0b179217a41e9408181022f0c02a80810cae2f0c1b6811481032c2c20c8bc9082218dc32d87a70dfe002c0f98ab3056e08f202bc5f50c96020402b44198c9615ac09b903b10a624aa208c3f3026d0fae5e283eb179215b41bbca190a360ddc5dc43eb8c623c9c3d685e70c722c2c1e9ca3f15650c365e28657061a0f6450c851b177209c409b43c38c6612742d188a286db2f1c2be903b06da2f148f3857317920dde71d813686db2f0c5e38b631e190c360418bc683030c340ff82b904d206040c182ea83033d5c39e81811aed0c360ff870f0e223cec3a08aad05d50b2e3188f26834b0db40d2428f84a207c210dc56f1069081609b84dd026e0c3426f820503e62222102c4df188e0b2c1868aa306ee2e2426f8c470596311431c86590f42) (ReplayFast.packedGroup 6 0x44c42f810711ca15b420a870f04ce07cc49588db0a42200a089c8a101de01ac08988e5082a1cb4155813282270154077410780da01c408940ef820e03bc0c288db02d2055c27888e282af147c0ab41cd856e09920c2c52102ad041e08381cd10ae055c08381cd030a147c4354185839a055c083806f00da08b43ea81b501f60614371874321ba209a116c4ff02d107360ab810702d201b403882b920d61c443a0851f072e06d412f8271045a0732138c10702d207dc0e6425f909213fc3e9422d857201b4038906b0e221d041cb870f1e7605fc17541cd810213fc0904157820e05a403680710fe2055c40687f7039a1fb40fb825f0e1e3cec17580ff0f9a13fc09b41cd81de200c08387f1056a1fb20abc16909e205a40778803102e041c3f8806d00e213d4403906b0e261e648724107839a055c11681070a36245a083c22d0a3605a434c815704e224140ab81690c5e41bc46288870202041a138c4f102d108b60b481571022146426f880c839b055c28f85171021055e138851f02d2073434980ab045a055c10241cd84e207340b4851f126a1a6411681cd11a605a4317906e84e308b40e68169104a1ffc055869302af0d540ab422d82d208b43fb810704ea203407f827084eb08b43fb810701f21f9c3968f3b0896206c74c87ec845b07340b4851f045a09d4278893484eb02ac186810701560c3407d84f90fc908b6116825b815604da116c1cd0a42244a0e6c0ef04b6073412d851f06e2096c3ff822d02d21cac39e835f1e9609c627687cc84b705a4077825b1006238c29084f111b5096e1b8816904b601bc038909b0e561cf41af816909ca3eac424422d81de01bc03887ff2136200a0e6c51f100505a6410851f0a4205a449741ad8792207a0b4c4db121d054e7748ead07223b820a1c0710e1a41aa09dc1f7106d031e03580b700de01c439280c71b0904ce45d87e710f904966ac8874820707dc42040ef8206139444a8821026621c40368071024a0d4c46787e70e5e1c443e88521126e243c0778da1001504960928f0f0205049631981248267040c7188125921e148441041138fa23e2c3874107a1161f9a081c1771042147c49740ef80da01c43e883f3126d02a62d4918481373be43538d550f0101e6054809b00f2456451040a981523d443d08779026e044c24f81db051903a61ec8270815301e48418f510f4e1eac357874514224534186409b8afa026c12a80a78cae045204dc65f026e01543d685e701361e9c357857d0c0a121c26e804c81374564186407b8afa045203cd1590a3e0c32034c51f0fed0186282830c809301240b4844123dd007e03c807b014e02a472340138c66011c08184b10222004c00f87e100c217d46df8503005603a40a180611b7e004c02384dd00d218cc08184b1024a044400f87e10ae617d4281802b0a1a03cc077904b01d2138432684c10626026c26d81cd06520b44224828110ce07cc85c8d970242368c4aa40efa3ea17d432685bd23e6174a030c4e10026011c319812500d2136c32684dd065203bc8d1806502860fcc6ef401f808e040c319812500d2136c32684dd02221274099806102761384194866f01de394400f82e281df15b413a8106803f007c03484dd1ca2462c2aa80ef222e151c2a2867d24de177c6ef826b07dd04ee790857b105101861568013024a18cc0238103096201a426d864d09ba04442fa91f50bca36fc2b98503047e09ac136802b0a1a03cc07584e1065207340308d9710ce082c4a48729128904ce02384dd09b601a431981250266004c326849d09c2468c25c41338ada09d4094c4e1020f0ca40e68eaf069e01544a94013824a040c03484dd008e1274319801500260b8c6fa8dbf05fa138408341258c663c9a081c11102061a5c0ae4103849a02bc03484db0c9a13740238111093a477c20382a3063a3ee443f8c7309c21a0426c824d1b5e42241a682e1070204a2034c1110d26477a023c03f0c520b6c16e8069008e03d42f180790056138417840f580f611b2023c0690092011c02084db09ba114c22a843b134501a624e82fd007e0b7416d811100d23a0409d40619cb2387c0304069807e18a408d849d097200fc16d82dd07d2083201fc111093a22dc6df857b0ada15e403484db0206137401f80f5237214fc126854318e604cc01581ad1af903d601f84df09ba040c03484db116e36fc32a8111093a18cc25c866f0096101c07a894d1bc900fe26f84e1020636fc32a8111093a18cc740803f0466054a01fc4df09ba1384081806909b622dc6df82ef09be13742b6803f07c5040e27084df00d222dc2bc856d0af636fc32a8111093a18cc26e8103003e004c0928777045a173c032895906320e741cf837e820701a445b856d0af61274081820d0267012c25c410380d21954088849d0c663a0417e815280d322dc2bc856d0af636fc32a8111093a18cc034810309ba138426f8107075e0e6c099822d0621041e2b6810700760f8e2e783f08207044424e86330fc21e1c1f14069820636fc26f8633093a22dc11981250ada15ec32a811100d20c6482c822c80d30e6403441ad822206b412683710a1d06b60d6907f1f8e287a1f8c32b1bd50f8e3f082f1074a2b8c0834233824a0b740128655046649321a7c34f1ac90cbe28f89f080ef18c4384858a80eb01d403c8077065e)) (q (ReplayFast.packedGroup 6 0x36f4332400180021e84089400180820004077800d03e601a4035806d0a7e3d4416c803f122501b600681f3008201ac083838f0546032a035c72b020e01bc035806d024a21da036c06b00021cac07787e71dfe226a035c00d03e601a402080010e5603bc7a8806b0fce234c00988c080d7011c441400d800203bc006806b00823d5c077806d00e201cc43a81ad22ae22d2039c0011dfe03ba038c8831d12229a036c04100023d5c077853f1ea2196c77e889880d70104257816900d6146425780411eae04cc0ab853f1d1222aa006c00d0cb501ae03584af02d20102035c519000201ac07740698a3212bc020800101de05a4034806b9ea22482034c4af00820a8c0b4813280831c34083806d00e20104034814310c2040c441406980021cac38680ef04ca215c3f388c310b6196c40f863b0ae6405c42c4041a0d600047ab80ef022e215a006c72b1eae01bc0388611066e0b9c43b400180020614083838f09b601a404340018e561c34083806d00e21f9c000800d20d6216a006c001030a1cac03581f30082003409d4041830a0004035872b0fce0102035c72b0fce03bc2578f5705d60b9c07c86130c2208b4785813a808307ec418402783e600362b6892a800305ac0c28001001a0fcc104400d830a3d5c083800103e60bac07c816b0e1a01b4038909d001a21948ca8842801b1c3403680710a36099c3f84001830a05ac00083f50016009c220870d00da01c4006402787ea1c34036807108a6010484e800d801a1f44432851b0fe1003648d851b103500060358f57030a072431980010052009c250843f0af20f941eb84c704f500060358f57030a041c0e4816b0e1a1de4036807101da184c0468251018e043c00683d900e60004172858304c501ce035808d04a2003408784a300de01cc06484491cbe0b9474740c780d60234128802b05a601bc03980e7018e3dfc6c586330bb624ac075865503cd031e03582510056039c3c38107071e03bc32b806f00da316c71c85db202e0ca2046c2d30c2601ac0df80c7011a1c94073810d005624ac0a981e6818f01ac037807300e23a5c2f180e702190236035843b0892002c0f381530056039c0468f5f0142031a0f3c1f101dd06fe169861301de01ac08781bf03ce1124006815303e3015445a41e780e601c475c82e51ce506fe03680711c8a0b94000415381de01ac01282df0af607c40f38213103e179c08f40ed82d6041c07781851eae0e3c32b82e901f2043c08a40c980d6094401584490192093c3198341068a03b48ef81bf04b6228c0a9862114d5054e051862d0bba133c30040c9820e01bc0398e9b01920d14139815284b7041c1c780ef0cae0154194881b09e6147c49341c98c560b4417480f911720bf441c416b820e06143d587451eae01ac126831d0ce60d541b881ad049a07cc17382d12112069c0b541ad93e607cc17580f908950616395806b035a096c0e488c106e2061404e890c830b096c0d687ab0e8a220c07784430309096e0d6851902d21484408418581de041c0998e3f00a905a61b881690e56041c037807110ee426c12d88988287050c0c24265a132041a0d6c1ad028701b40a1810684c741ac437425f808e04da0e6c1f31b11041e07781070cbd07263f3888282d31cac3f38168827722443f388cc82671cac0ab813b0fce04ca09dc72b11821f9c0ab41338a322312083c7a10e56041c077813b00aa04cc0e482cb0d2e0d5c44887e702ba23320e4c7a1026603bc02a872b039222d449c825f039a233212fc06f00e20ce20e6c81b0a422434718892706e2145c48d41c982661e7c781806b0392179c0e688751132144404e8876839b15b409987a1039a01ac04e41cd8e561f9c7ab889b0ffe3a2429081f3125623020e4c1330f421cac0e68661039108b622588c0839b01bc038887511322a0c19c887683931e8439587e70392147c54187fe83932a0c10241698a421ffa099c0ef00aa04cc43788590ada05a449581ad90c2061629087f082d31e847ab81f31d12215a099c13301de01543d0872b0e1a01b403887e704ca099c15b81f302d20614220884d10622a8c318856d0b22202481083530a26169404b8057088a07241668736830b246c462856d12560d4c4d6813682d3146428b851b030a15b40b44185919a243449383530d3a477a0b4c92b101904ce07780550f42224443a882d0ada1c3407784710266179c0f985dd125611040abc8830a32221a09dc0ef0f421c34083806d00e204ec0ab9159039a20b20abc1070f4204ec395815701ae05a43fb851f0a420c34718888282d303bc3f391eb1061055e07781db10b61f9c42b413b8f4204ec386806d00e2055c4168169039a215a0b4c169059622620b4c79f1e0603bc0358661061a145c1e7888682af1e8409d872b0fce055c06b872b0fce1c34418816910b607dc099416982d217a440f86530e561f9c03587ff0a42230471883ff040a145c46241698e561f9c41880ef2212216c3ff8521008e23020abc7a70d5e035c46987ad0bce20c489982cb10b504ee39588910fce035c466413380da01c4131410790fa041c42f806d00e2044c3d0870d0276099a083c10701de044c3cf8f0302ae23b4099854306b63c146a781ac8267044c3d0872b0265055e08987a10e56041c29f81328227197c077410790fa2284077806d00e2) (ReplayFast.packedGroup 6 0x15462e41639eae46445c941579f462e4a0a9cad1125a31742cb8c610ba2230c3d08f5705ce07cc3ab414d97260c8460f41479a6e2dc20a1cf5724220c3c150919114a904f61a181ba82770c2c4ab89ec81db0ccc40c40638de603ba025cb29186201341f58c3321062e0a013c63103e6058c3c9870f0cae09542b6807b06da012c03180271f9604ec0d585d100ae17d456a900904de06c2025c1f300f6058c3c9804b1266179c3038605055e0aec24089330bce15b40f981630f720bb40a18a5511e604f41f98bf519260b3c2cb8db50b4e16a4246819b08ba10cc0768db6828715b40c9404b84aa07cc03d81431f963f34025889709b629520a1c13702863f2c7e28678828740842208678827b195c33c856d14aa2fd427785d080c707cc0b187931266179c3028481224a01ec12a864f00c604f41f98a54827b02ac429813680c715b470c87fb241a18c40f986570b1e174420780630156325c09b40639e8a193c338806308aa146c0218207107e3c844f3869706ea0c5c21c413b83e6095411f8fcb1f9a0784025813b0f5a035c129413b84aa098414c834a80f71efc0b185e70e1e01ea013c027090e197c3d386af0c0a179c3d690a3057244bc28f89e6804f15b42a58255004e24ac09b40278a96193c3388517026e214c013400180020dda099c001077d049600091dc822f000425b411380021c52049c001012504360008d38820f00046a5409980020262081c0010d8103be00086c681db0004110407b80f624ca075cc5714ca03ec1748fa505a2396c61940e7960a0e841d38b2881a7011c28040c99b4e0ed2046c43f05ed01be03781b7036a3192037c9af0372273a036c08d194101ae02e802700da01bc035804f14b614840098c7880d701ac20080c901a6237c0f9840109de196c3d08f571f46483a069cc2b05aa196c7d487a101f23d5c17381f3021e0d22064c695018f18c4837406f80ba009c02684e300dd028e8f58678811b148453a4071a3be1baa037c013026d01b60f68c8b123213bc81f402780ba01ac0f6802700da018c645806f00e228ec2e3893308fa07bc03481cb05b20df418b407196be31ac15c85e7067e3d5c386911b05d609a40c18a7880df07b408a406380ba009c037806b00da07b40318071086607dc3df81631c0e179c3878bf104c208fc2304071822a018c0388e070146196c36d84110f42179c5698be50e1a118403dc23f1ee901be0138b4900de2d6c0318a9b1b6a2d7446187a70dfe237c0f9823c80df009c0f6807a80db07b4035806d022a237c0f9806f16be30fc6358fa30e3a1c441e9406f83e602345968fa30e3e1eac59d806300de196a046c1f3011a308420880a38802013a046c1f3226a3e8c38e86af0e220984134823f00fa0914240908080db2d24628806d185501be19e81ce80db01ac0f68c8b009a0ae452d808d0a42107c0f98c791b12016a013c05d00d607b40368c8b009a01bc6158a5b0a4231e4013808d85aa296c173871f0a3e1eac0e7865a80df0134318869711a101b602e806f00d901ce2908ca480df01bc03980a3011a031c0fb8aed0a3e27b2063ce0701c5028e277819e811b2c745018d63020213745a7407381ae1eb42f3806f00e62b2c3df8b2c80e7013c200865b0f423d5c7d1807183e6237a037cb5f15e201bc3d685e701ae1ff461f406f80d2015c23e406d80ba01b45af8af119860adc3ba823f0a561bec8c9806f23ea2542037c775047e242c61f82d5125a479c23e406d80da170c8ab406d95de2d6c0fb87bf1c0e179c3d68c0880d72e84033c4e32075018e89a912d16750176033805d09ba323202ecaf303da332402e8cc523d62f0202ec1ed1992197c3d08f5700ba018c0f98e891781018e02e81ed1992197c3d08f57178229ec29081c5194e36244e9405d83da3324031805d1545018e5e08c0f03da332432f87a11eae07cc7d18c4101ae2bcc0f68cc90cbe1e9c37f81f3047a0af4636405d981e01745e08af313a6194c0f68cc90cbe1e9c37f87a11eae018c0f9823d1f4608e46208213057a0adc63681a516c1018e2b581ed1992197c3d0840f1256378465383d901fe1ac451990fc80bb303c2cb806300ba01aa031cc6d17822bcc15e81ed1992197c3d587450f4e1bfc3d08f5721ba3eac0c6806303e601ae6c48067994e148453d4063846e3e8c0ee829306d60ef4111405d83e607b4664865f0f423d5c5e08fa301ae310201bc487037a3faa016c341067606ba00bc017028e018c00b805d019e3abc06888151cae39dc036893d0d761b3c09e8dfd1cfd005e0168063019e3abc0688ee30146028440a8e571a42019420b88ad002a005c7628e77081a00dc2cb86bb0d061b3c0018dfd045639fc18384d10b6500b603180cf1d5e034477180d31de202e440a8e571dde014c22d806700ca105c45691cb005a3b1473b8eed1a66097461b805b086608c415881b280cf0004031805d0256034c778845b00a6033c75780d11dc602e440a8e57027a051c73f8e770316019c779806d00d6414c49e838f07220bb435b8eeb0d7e1ec41458ef480db3b8c72b825504ba1fcc7e58ec480cf062c2a8838c80c7018c01d8e7700ce205472b813d029a39fc3778eae80d704ac40a81471cae42ec3e58e7680d33034578876d16bd010662e8c630dbe317a01fc95513ae148426d89ca801b)))) (q (q (q (ReplayFast.packedGroup 6 0x320202bc6411f563d1c7a0404586b6066201cc657064a000c01c813480770b9c16888e88033006409b4023861e0a848ac86ea8033003401186570032456c1ac8c9102290066006865700aa006472484e709c6172c0858329113d006634a907d001a008c1ac8045003200ea022d1f5067638f201dc0230d2a02ac006864d0802196c3d08f57007601143fc8e14808b2f942568b94807702ac0118695001a193400487f9169d0066551803b001a008c05581f30a3200640044023808a0e1434a8dfb207214d40888383004632442718537091e02242b084550cf620141e58024808b011402a80ab0dd501160558bfd001a394c55181f30156381c15040398012381c5128beb020218e46fc40198cb61e843d3870d0d5e00647038bfc80330db4583400d801a0b2c00c40338ba2086a00cc0190f5a17f400680570cae0a9486588a906ea48342b6864d0c6231bc02785d10b1e06ac9238bf700ed00660068057241a193431880190cae1a5c01c835306e64334346844710560d342ec803303c60a947e6858d0ba2124c2274039801a00e402b8aa2807718ec31c8c7f180500e600c819f001a00e4318864d208d00e60068057241a15b432b803900762fd425180430ba210a48dd403b801a48346378136807300342b6864d0c62417431640298cbe050c3d040218d1e11fc346400d801a0084915804e8043015400c800d004213bc375401196c6051a006c69700220d5c0ae8019001a1eb402a869700220d5c038400d801a45e401483ad002d00a600883570fc2003432b802911520edc2ac80d2805300348bc8657002e053c19340259e7e0112006c5fb002200a4006869706ae00948ef870b10f602dc1dd80db215202241ba86850bb20f1c2278f3f1e320f32014c6970ccd003634b801106ae0034012c29f1c5900362398697003200441ab800d013e058a006c01102c20d5c00c869701b2125c3f083bb019a00341ad828100aa07cc28a81570cb63d640a6401182c2004402a85150cb61e847ab8025003232ac0148d7b00aa3a2447a84db0fb500a65038a1b216227c2012c011004300640ad401182c245e400c864f11521eb42f3922b00220084012800d0cda00a46d98209097600e433c402986ea247c18d80c8801b22a41ba8697076e00341dd4025a45645e432b8025002e0c6c2d58500804b45e49158657002e0c6c0128065239600ec1774025a2f2247c0b0840d0cae005c18d801124561eb445483750d2e33cc21884bb0a0202541fa883f1ba9005e00b8dea804348ac00883750cae008400a802500521c9c4738500804300440b086570042187c327805f01a2023a02fc3af1bbd00863d683750d2e46146ea4011a4561eb41ba816122f200840089225041e017c344870a80bf01d418d805e82c317d43d28160813f0dd41c2809f1c8602da0b1c05500e1058600c91e702b70154500415796f62eec50d8b8b05ae056c35a415397ba0714520414d9f46381c5ee40198a7a1a5c710864d0d1e0de400c414785920c3209ac1471555044e1e28b7281df332c33a40bd9ba62354235836305a61d1438f86b307260e547448f330182063c0494041a16242947e040058106001462e80af0c62010462f856b2302356c46e850b1b4a120a002cb93000a1ba463040838106317459c8ad1227607e45c9852b0df608f2041cb390082317c2b5800518c2197c3d087a70e1a1abc56891330bce2e4c6eb8f74808301042f48c630bce04d2020c0bd18c2010419a813680832ce40208c1f15a244cc0b18790808302bc05e8c610106318c0208c5d0b2e0b640778b390ada2b4411291330f1e3c0c6a7835b02c22e4c0fb84650a1103be0208c5d11ba027205ec08318c602bc17688d90cbe3c143d3835b0d5e02f419682d901de238459c40ef9b76066c14190c305120aec22e806306cd02f60418c1f18c6010462e8b93074e07cc2cb8aa2810700146308639000a318404186130cbe1e847ab8b93008231742cb8e331545020e08f86db02d602bc32f87a11eae2e4c56882351f4614fc60f4041815e0bb42b28b93017a318432f86391e1a3fec8ac87a70d5e010408f86070c0a03144d88287058101060208c63172602bc05e8c6122b22ce404183d90cbe1e7c3d086390aca179c29f8c1f0f4a067205ec04118c62e4c05780bd0bce1fd41be8c1f05aa24b456840bd8082318c0578ad1017a053429f8b38808315f42cb8671022603bc0208ad0822718f42f490c10ef62b42077c5e901de044c30240ef8bd203bc30381138f221de45c98e0d15a103be22e819b015e18f42f482ed11b20a2406280ef0de61aa41b381530e3a055c17989410f061de45c981ff1c1a044a0abc0af05da26c40ab41538c7a17a42b287730efa42844d8859c821b17a42b282ed0cbe047c6dd82831e1a3c143d389b10efa1abc7c98d3b2186116c062810c815f00240028c6080132f8c5c982d3001202bc62f865702a502be0028c61015e05a20b5d13b167102be0578c63000a31845f1863b0cb61e7c78188dd02d62e4c70381f313e60f3c60f8e1314961e3462c416b97262ce40028c6117c618ec32d87a11eae3502057c00518c22f8c31d865b0f421cac7ab8b9305a605ac1ad91f5047e407460f80af1672431c568416b9c7a04da004c16b001231820b5c16b11be07cc5f18e07172505ae10b8c6102d3) (ReplayFast.packedGroup 6 0x342c6878d01073a34240cb80718ba6103c08e405f805e084c03d82ad0c5e34841d6831b06063434681805f007e133432f87a70dfe08ea02fc66d0cd204b467990330d0d00be03d80210c62186c31780e5005e3dcc7ed805f127649bc14f916080bf017c318862f09d601c202fc62f064e017a017c09f0c6600ba02fc6310cda19a431786330216017a04fc07b058a18c431785d31a420c9c04f84e7092e130c679409f8042186423a40858c6601fe273813680f701ec03f80b50cda22f47ea861b0c66462c937813709c601d203fcfd50c5e0c943188633041234440a084d7031200648ae818706c6346a03dc6190c3e18bc03d829d053646b203dc55f00ea13ac92540758c5e18c4038c5d319e50086318862f0b9a0082018c6310cda19a4319888102161502010c0851a420eb4686839d1a4a0634317807508fa186c334808f04aa0b0c01080b31d4a3c4c0788d2b03de037403d8d1719f2344c0288031017617ac14b87968043021403a808f0586095469083ad1a1a0e74692818d00e2186c30c861f0cd221ec22b802101e2238429d81ef01ba01ec68b8cf91a2601441498031017605b40818d050d7205cc03f408f8c6218bc0b2408580e21864334862f016a3f549248d21065604ac0918d03010a068c686808f053e157c679408f85da18643348d2b0d1a1a2c36882ff0b92235c68b8d2901720a5422f8106810b18bc31892491faa01d406f861b0c32187c869822520ce3f1c8d6407580ea18cc00c865f0f561d143d386af0f421cac30d918b01e2023c06e8cf9016e152c0f78d17055a181c306845f019a021405f8b0f156e07e404f40bf8c66006403a8bd1011e02dc690861b231603c4156824d171a3efc5cd80550636138c4888cf2810b02fc22f82950a56148404286bb0d6e1af47c987590ed217cc24586371a8e07ec73040cd83de345c11f8633003232e45d9908316aa09b4135824d19f2344c61c80bf03ae07ec831901d1d061c1205bc633026d023e03a86330c6232c42908a8480eb186c3198019231603c403a85d91a5607bc68b85991a4e0f442ec8d2b0b32023c693409f80f6344a047c41d19e501ee318827680eb18e430d82ad0cfe1772038c61b023501960a08cfa80bf07a42a0405b803e0272026d16f0e621ef2022c04502ee1394022404b9c0e12f46b1404580be01141f5804b00ca0d1a025c05f008a092432f87a70d5e0fac026804b03b610cc2e991eb175604345d386530ae6016c58291330bce16fa02dcfb71c6218745de855a809701d402f8045049201341f5804b00b629945098a49147204346e4916b1caa298202dc04d0a36016c5d582fb02ea2e8202dc65f0a361eac02d88f100d61cc4628405b87d6455c0f9865f0f4214843d587451eae013402d810d00e200141918c5480b7320c07584f300b501c632f810d1cc630bc1918c28809701d402f80450cbe1eac3a283eb009a012c038852100f62c145a68731166d01ee8ac808f024213cc5cf4075808a0fac02f807515b20dc491a807122b20fea03ac05f07d6013400f84f300ea01c428d807b0093127c12185ab009205f2047d15903422e4203dc4e9174101d6026801f0c66092416c865f0f421de41f5824d21120d541bd8f29199a0dc409885ab05fa12e445183d90dba03c2038c9ff22b2284a032d1eb0865011602f80450cbe1e9c35787a10e1a019403881f3086601668998059220d01c62b6892b173e14845094065886607dc03d404580be01942b6920d0c6201d402281f3125614e43048b4710a20dba022c05f00ea15b40328071011e2d3431b84330cbe1eac3a287a11eae0b9c07382d101ae2cdc1ea8fab04260112047c05f0cbe1e847ab8019071624aa03ac06500e2017c01dc56d1ab6197c3d08f57241a18c40888bb700ea07cc101803a80eb15b46ad920d016d01c602f80650ada483458280751ab602545d5807117220d5c0478bb7013e02de005860903a1027e5db856d1ab648343188203055223a4205809f087e06a204fc40b0b1215d42f3917f0c49023e032805f0ada356c9068aa30ba2080c03b858e80e30e3c02f865f0f561d1417d80cc80cb15b402f806500e2027c31d808f016e032649581f3082102de032808f00be01c404f854b00320ae431d865b0db6427c3d5845f0e8a35dc86b915506c21082047c05f00ca01c404f863b016e006432d87a10f3e1eac3958f03011e03245a680d1a20202f2064c05f00ca01c404f80b70032032431d865b0f561d141c789f3086e03367d5843281930e3c0f984331dfe381c3d581c7048102de26d8070813f15f408984db003101c6032805f00e22fcc04f8b1905720cf204fc05f0afa01c4089809580260062038c05f00ca0e3c2198eff0f421e9c3d58f570d5e1d1486e807121623bec2a9808680e3019421982bd00be3bfc3d5874522aa35542b68071125607cc7038b0500ea2e0a038c05f003230ea032c43300be15f4038856d1dfe019404a8b911c0e358c0f9892b1c56001204ac79f1e061e843958f5700be15b4006808f1c0e07cc6f0892b012a35745a3409580be15b4495800d0f421cac1ab89f3187610b411f8e831859023e5828bab00ea2e0c044ce270a2101d6906809c80e3044c0068be080cb15b42388eff0bce1e8449990870e1a3d5c11f90b1220e07cc49584410ab5017e53185210602)) (q (ReplayFast.packedGroup 6 0x12c00c406f80a200f450b8a4d145607b453c802113da01a631d90610e7e0af4025915500320172031c17714f101460288177207d01460288019008e0144338832d00d6197c3d587450f4e1abc176803d204a129c77d91251aee435c872845f09120a5c0c6836b122a018a028c03d0cae1a7c028806900de01c481284a703022802037c03d0cae1a7c003906e80d3001c50b8a7522b241bc50140518cae014401e869f018d01461a8865f0f561d143d386af007a0144526914d14e5014609b851f0cbe1eac3a28c651aee1384037403d807a07b4028800d0cbe01743d0879f0c6e3d5c034807d010a02245ac9083197604dc1f984990832035c1024089800e111426d807d03da00a4028408580d205bc186407d807a011c03dc13700eb001c7db401b83f6006a038cb0900f22eea036d20d176e15b424e843511cd01a601e80d7007a07b4028800d00ba152c81b865f0f3e3c0c3d386af0a3e04dc8cd854d102612746e38a7701f20f0a032c0fb01fe299a028c91909b640fa01ec03d008a1374032403d80a207b401e80651c6240fa028c00703da00f40288cc316be2efc0ff8c0d00d2017431f82d314f240fc34e88d1187e0d947c4852b08b23e5439183df07b605ec0bc815905ea129410c8d9080d300f40f68051198630345df806916be1a5c16991471d1611f438b864b1f1a17d4346835b06e630fc20991f480d31a5c032835723bd019601e81ed123101460f6803d177e30340288b5f15e201a485884a5056e11f438e807d0ad61c443578f75047e24648dd848107c2182a028c1ed007a198481f403d800e00c4006805d0c6e00f409b8bfd20c2111439687b90112484201ec03109b600f4025903a807b28ac28f8c06806301546048bbb14ea01b46b180fb09c22742017c4dd061d008617680550026294431d8021000a31ec5cc40218c76196c3d08f571732071427089b280270bb432b80130b2e008400c84db09ba172c09440218c76247401082ed00aa2f3c0178a890c763d5c3958e8903e6032c3c48c4d02e241b2017c2ed00aa0084544863b16da0ae432d909f0db61e8424085e70e1a146c02e84410bc2114411f807d20d5004e01082ed00aa18ec32d87a11eae004c0178a8519a6071400c84e113b500be1768e0703e618ec02a865b0f421cac7ab8657005e00648fa823f1df200c40a984e1041500c61518114805f0bb46b1863b00aa196c3d08f5700422a2438381c509c22772009c63b05da015432d87ab0e8a00840098bcf17960e4c1cb835b1c7a21ca009c2ed004201545e78019156a0ad40098b0c80430d8c17680550c76196c78287b30f561d141c98021084a27c2010c5230bce0d8c7d5851b1a5e2bba00ec6371e0a371c1d386ad0be200d412b8200800f007400380850b69001e00e86310c5e02e400380211a5634643018d28800f007433680070c62082401e904d03c2021437b40078062001c017801d004219b40a8842f20160a040474031803a00bc0a88007005e007401086310cda18bc31984171cb20a0423d803100c9001e017801d00a2052c06780712016001c215845480e300bc00e83fd00a318cc00c85e700a2148c03882cf010a2492038c02f003a18c433686690c5e01c403a81450ba61a1a03ac911003901c6017801d0c660544217810b0cd219b43434051816e00bc00e8669247a1582017d209003a10bc690401d8042338c05980210cda18c40498209143e075413e862f003a01ec2cb8075005e33bc66f8603043a33cc67a86f90ba6169c3a9840f01590076059807b0b2e01d401780210c6219b4317809f041209f40388cef19be3394670805119e6174c20780b5017600742048cea803b33bc062845b003a1d3409f814f0d8633640c58cda817733cc2118ce8816b165c317832705da19d437c87530c0633d42d380ac816702cc7e6802f03c2359c82640b38042338c049c62f00ea027c03d8597005e0084318866d19ba33bc66f8603240233cc67a86f90ba6024c2d38753081e0a04056cceb1fca0074676409f80e202b466e409380f6027c03a802119c6165c3018cdd018a18c43178633028200640c38f05059e11740cd809319bd027e0178cee80f718c4317807a80eb18c4317807500f71734679407580e200bc67985a919ea180c67740718042338a02fc4fd026d00c63198149021500be03a842919e50086018861900be008430d802f09921702017c07b005e187c018861900e20c441d6805f024600842cb86310c5e1324262810919e2337c66d8ceb19ce119c02882930ba6103c214840319de1d4c0924071805e017c091803100f6008430d8619073a339426481090b81017e018802f00f6008430c861f062a0e748fc4031805e01ec010861f00be16a42d68031025601c4059810919ca0e7409580210212165c318862f19b2336c67a8ceb19ce062c14b85d3081e108c2148ce919de030c099407180be18c431785d3005e0c2403d83030042017c2d68d1d0b52348c68d82ed071e165c207925f0e9e1cd41b484c51a3d00c60178213055a18bc03881230606048426680b503f600c2038c02100be16b42d4802f05da01ec2cb86310c3e18bc059809f0176336467a8ceb031601c205dc6310c5e02e621785d2816b00fc2668fc30cbd02ce1d683a32125027e010805f0b5a16a401782ed00f6165c318862f1a0e) (ReplayFast.packedGroup 6 0x1e0038dc0814f001c06a40a3800e228a04fc0071125026e00384ca8127001c6e14091800e0e62047c00711d1022600383a4810b001c2224081800e46c203ec007230101c600390d080d7001c4594067800e0d0a032c0070cdd0176003862c80a3139c0148051082e195c193806903e6017432f87a70dfe08f403382b7021625d46ab405180d200a402881f320a2381c09c4051808a0174034806500d600645538abb155e197c3cf8f030f4e1abc03885e710120142038c5110c0a2aa42438353135a0202035c65f0f3e3c0c00c882f154e2aec0358511013a2aa2035c01915762a9c2f385e915062adc41d8aa880cb01a400c802903e6017403282550cbe01ac3d0879f0f5612143958f030e421d140388aa715762aac31d8dd32202026c2f3807395062aa2038c65f0f4201c407f8a331bf101c67038ac080d7017401480650cae01a4194865f0f4e1bfc033c007082e07cc0228deb047a14042c685d1022204f41a185a71bce180c6f6406580d2006401481f300d6001403280671bf2381c07f899080d701a400c865f0f4e1abc3d08f570e1a00a40f9805d06da01ac5ab897b1626376c592406b80d2197c3d0870d0f4e1abc01481f300ba0db43d5874500d62c6c57f905101fe25b2035ce0706c63eac547406989c200a402e8657000e0fcc818856d0ba201a41fc8651089501a61f984db00d100a602e8029241a15b43ab85391256006400583e7107201c4108865f00d60c3a038c0070bae321c16382510956248a035c0070ada24ac00c8539241a04dc222806b0a1634b42eb8c87177a0944255406b8f561d143d386af0ada24ac00c912521ae179c4048bfd06c622ba014c05d0ada24ac09b908f00ba15b4495802900ba195c152805d0ada24ac32f800b241a1d5c29c83e7003201ac00085190f3e3c0c3d58597000204dc5fe851b054222bc33080bd149501ae00385d7190e0b1c12585a5005612ac47580f3211901a60e082ee80cf148450840658c6e18ec5f6405d80aa005e00b805d004228bc26d851f1821017600b8021139900f628c8bb0802f005c031805d00aa003403387a11eae220401e8f431389017626d805500c60174000800d00ce1e847ab851713a9017602a801709b601746b18c8480bb018c24f80f9096a136c006805500ce1e7c78187a70d5e1e847ab87cf002e22e417e806501ee20e44ea805d0b5e147c2a68a8480cf3d4492b4065802e0154031800d1eae0174032879f1ea1019632b8065132e057c02e406582a60642031c4e100fd017660c8a8904b2277202bc5170001014628c8000807f146c000401780aa286c00b85211761005e32b85d309c2195c1938016807b2ec47a18c00806f0ee41d940318ec204da00ecf510f561d143cf8f030f421cac8de8dc90dda3d6c7df916b032a0a44060846b0b7500261af801d1b91000600084e7006d0006000800903da00fa004c057001200c432f8051003201740318e63007a1eac3a286eb22ae008c90881f31c7d018e028803d14ea351402b403d80c60194501805114ce204c32f87ab0e8a006402e803d013a04ec9084065806e00c402b80510a96073c20881f714a9018e018865f00ae014400c805d1cc614844838c35013a2d3c3218a548063014401e878a8013015c028803d006229340048e2317c900c6018805700a22ff40348a5480af0144150404d8afa029a000c037009a0114277805700ca019c0268071006e152c0e78045000201cc53a400180ce01c4026806b008a148403189031b6a0004651405780fa00dc2a58071039e285c0da805680cf01340228067009a011426e8071009a01ac84180851406197c3d587450f423d5c03e80370a96073c533806501220bac174833124210216038804d00d6011429080fb1b0e1374572407d809a01ac038803d172a293407d807d18ce361c569407d807a29345ca80fb009a01c401b854b039e0114039d00311bd01c60268045006e13ec53c804d008a1374039406f85f20d54151824d080a032c1bd8ffc809b01440264057936a2ac2026c2a100ae00f4026801900ba3d443d486d70a4200140da812e809b013448c40638a42328202bc04d081e00dc2a58a1714f2073c32e87a10ed601440328a671bf23ea40f9861509660f641ee8de114e9014626d8036809b139401b4041a3e2043a01bc03d204a40ec026851f00c60104026851f147a12fc020804d0a3e28f416a805d006e29e400c88631b4603e40f9810f014629d201bc04d0a3e013403589ed057a13b401b894e809b0c340268cbb03da028c65f404d861a00f4020820518ca29cc028805d00d6103c0268057139e01bc1ac81370ada477c5fa86930ba101be2768095197d015e01e8c65061a29cc02b8204809b00f46328041040a29cc186804d139e015e5278aec809b00f4632830d14e601041028051009a301c02e8057197e138400c40578d260c7c322405186be398c323865f139e0a9c65f404d86ba014402e8731009a1ef465e8dd30ad6179c2ef81e5047e05fc0f5405180e232fc57682bd00ae406c0b38cbc808307b402880e300fa01bc0288041007a00840428c6500d20c32042ceff0f561d1401e80850ede2e52042c03d00421484034804b015d010603e803d00de31ac5df8cbf03720af43b780411ae61cf45af8ca51eae006c0d68cc280fb01bc28f8aec80e3))) (q (q (ReplayFast.packedGroup 6 0x12c00586090e12028c022802a8097001c5db920d0ae6163402582db107e03d466a404ba41a001c5db803f0ca615cc02e8093008b139c04d86e70c460106048832a800f194c90685730eae40c40d580770e12089c003403f8b52089c1d54037805204dc01ac46900d900a60148069026e0144014c56b1ad2326c0ef881c804f1374034401f800a1baa00ec04f002d002601b80270ada00d40048019202e01a2004c009006a011400e801f004e2a948568adb01ae00a40f98c88803b007426e804700d1007e004854b026e007c01f8001006e18dc32b84dd07e6378484e887913c100fe28b8008806f001400f89f0804f00240138005065d009e0138009003a197c3d08f5724ee3e8c0f98040806b137400e402793c2007e28f8008803b13dc00440138a5a0002004c009003a197c3d08f570026007c18689ef00c2081407d8fa3039a133200fc4db0027002432f87a11eae004c00f8c9f0cbe1e847ab8009003e3e942908ac8803f017c4f04013826e139c056400980120b6400e8657003e004c26e83f3245e3784023865509c2425c6a18233093a3d140444013803a004c4f087ef003200241088037004e277a009c01d0032007c004920d042200dc0f98035002500de2b6920d1546237c3048539051e027a01ac01d0012197c3d08f5703e6009c17581011531007e06b8008803b00240028ab515ea27c400e801f01ae2b3a00fc65f0f423d5c0028f9b09b62ba200ec00513e22bd455a865f0f562b5c00e8acf0e6200fc57e401d800a27c432b81150a360dc4000401395562aec20d8a8e80130024006801f003a004c5538abb155234fc41d8ab68027004c0068e4b006e137401a4037805207cc1738e070e3e3eb45634035801a36d427e8c1b015a3ea2009c0050cae004a00fc009000a195c00e801f0027005c0098ab4803f0d4c4d6401d800a0c340268af480272b1427784fd15d2211425440098026007c00489e113de278c20a801d0f7200644fa80d11f59002601a80130cae0c9402a801d0032002455d8ac7009638da004c005006e2a9c032800915790196002884f013900de12a83631b62019455b803700061e0478285e71e7a01ca032c2d3082a3d4c39f82b280ab004c043804d9586012c09b4035806a004c0268ac313c6148400e8ac0809b18ec0268a8f13c2327c2b680c8809b012c00c804d19321b4c575404d85a6013455289df02023d4a026c2b90da62f5201ac01315562afc4f3804b0a42020a00fcaab157e007c6af8028803f357c46f401d89de01a2009c005158a00140098ad6803709e40e9827e800b007c02a865f0f4200d42be800503e61c641ec8777003a006c01a835505b214fc0ed824d06f6069c182401b8afa00d400f80050cbe1e840f9871907b2006c00ec0a5112e022c106401b80aa00140f9801f0cbe1e847ab8fa3006a011c908400580f200d4032806f00ca007c00c804d008a197c3d0803504aa00141ee852109a61c644fa89e70fd602cc4f24005803e197c3d08005003a006c564401d8032007c32f87a11eae00d412a8fa31d3207d4575883d003901e601a804700a9019601a807504be015202fcfa513c9013626e805f009a137409b84910cbe1e847ab801f05d2184c7d281370ef215fc1ec844d00ca01e404284410a1501e601a865f0f421de47ab801f05d2184c2bf83d9089a0b4487b81f31f4a1eac3a28e5b00cb1104908404d89ba007c8f580ac803f00d432b801f00f2013400081110a5e1a7c032407980aa00d48478078814b092c213401f80aa00d403a830d001a007c32f87a70d5e34c40868cf700ae02941d88d99008901e602382a0809b145c043402389b6423c01140358cbe1e843bc80350b0e0f642c085630f4e1abc0268001058e23fc79a404d806a01e48ab851b13ed00d62be804d00aa003403c8a8d021a035c2f780350fd2321c05a403580f2013402a800d151a04342f7857d006a0c6c2838657015e07ec05c8855016e174c26e85ff0a32167c00040b783fa197c3cf8f030f4e1abc82a85e70c0a181c78290ed05123714062819b08ba402c3cb8e4e815f035c549865f0f423d5c5478fa501f60ea201ac57d009a015403c865f0f421cac7ab879f001a02bc5468637021a035c54985ef016e000c05c8a8f006a3e9205cc079009a01540068a8d021a17bc2b9857d0cbe1e9c3578657046a14c430340b7809a015405780d70fd2003454680790cbe1e7c78187a70d5e47dc3ca8c870bce16e476f80010c0a181c8768eef03b214a414280c508ba014c2dd40af8afa013402a82090cbe1e843bc86570b023b142b185cd01ae02bc38d8002815f01542be865704123b142e6865f0f421de42c085690ac6161c85080790f4e1abc176821301de02bc75a86f10eb602dc2f385d90c0a0f0476140b78cae4582057c65f0f421de485087a70d5e1bfc176821f04460ac40578606806b00d4176800319a2418c80e815501c20d6c08b917d0ace423430b849b000101e603c85e70cbe1e84295870d0ef202dc2c085630bbe0b1c11f8001220e146c4f040b78afa013402a85e70cbe1e84295800d03f22a340868ab7076202d605a800080f3197c3d386af226601e432f87a10a56278429084db155d02d628d83a8816707d400e40ab8166164a01fc0ab007d02ce26d8a870a4232ca057c28b052a08da056c0fd249d) (ReplayFast.packedGroup 5 0x42c44085cd1cee01ec195400389d6002c023807f0cae001c2e7800b000a042c4408e77065601d40694001800a000c0078bcf000e2f2c000865f0f561d143cf8f03001600246ca8db10a460d6c2a1801100ea0c342928012801f002c0038aa30cae48340008bb7055248341c380328007025400540018016001c0048005004e0064000800317962dec5e7837111922e2a001c0270032002c003856d001d000601380190016001c004865700020054906822f20761984551809d064a197c0f980030f5600e428e87451f560d7c3994015800a005c26e803c801b3a247d181c28017195c0038015001a045400c856d001500560038009000a005400d801d161a44dc5e5401d8036001c32b856d0bae002c150401b802a006c004865f0f423d5c002801f004607dc1d4801d002e2c8426e88f50fb500760028007001207dc5b485e901ae2cc46e38f9b01f600742708118804700240038005074e381c01191371642035c5984023982e035c625401f802a006c1c78009000e197c3d386af0efa1bfc3d08f570e1a15b455185d703e600041d380591c0e0b9c309801f1646035c599401f9b6236ec2f48d3b0336149c08f8053042a0d9c39a8099057e08f200ac01b0cbe1e847ab80150012001c32f87a70d5e1e847ab870d003e2a8c0f9805914162c4c6ce8b56803f00145e78707030e0baa00ac0070012001432b84dd00d2174406b8477002a2f3c16a8c4c80171374005401b8012001c32f87a10e1a195c08a87a70d5e2a8c0f980590ada22c4187802f001717445fa4007800e0014005801709c6006a00ec00522122d4a00dc007000a002c00e4011800a2f3c5cc89571715002e00582dd05b218ac2b88007003e136c00582db05b2197c3d08f57000e15cc12f80111c0a110402b4015800a2db48638bce8017002c00d80150ae600c200dc57302360284058824709a9005600581110ae6194c03a811b0ec2006403e80070cae00548d68227011e0fb404585d30046123c33d8455117e006c2b980811d09008e32b81272126018c19540158ae601ac03e8075002a044408d80710ec20e247ea80230496023c1f6808b004a019c22a4023822215cc329805d0036287c13e8533008900561268f290609002e2b98761026e008c003c029006e197c3d08f570ae6195c01a800b002a0fdc6ad8539008607cc22a8481000e0b44847800100120b9c8978519160d001e00380970ca648342b9805d0056139c053803f005a02a4373804123f100b6033920d126600b42cd403f8ae617e41148dcc805712543298573024e134424784d51392093c2cd400b8cae00a401b8007241a03b45db8573007e)) (q (ReplayFast.packedGroup 3 0xc2378136800304dc0018001093e1f3c1b8908d048610f408280488003000409b8003000e002c00481fb01d21162000c0010155002e00086a4801300047f14007800235d2002c0011231000e81f80018006001446f800b241a137400c808d055202740f980010cbe1e847ab8bb70019001600386570ba2000c000800b0eae11dc0f9801900b6197c3d08f5700760032001c0010016001c00280030a2a005c26e80190012003c0108be9183200446e387a10f563ea45ee8f570e8a11e2008c007000a230c60b400f80160014001801709ba01ea004c0050006005c26e865709d607a2001c00b008e001c00286570006) (ReplayFast.packedGroup 0 0x3da000c000908f0009000e26d80018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28182 : (runProg 6 (evenMask 217) (s28182,get4 s28182 0) p28182).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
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
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  intro h4 h28 h30 h46 h52 h56 h64 h78 h84 h90 h102 h107 h108 h117 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u38 := (R u102 Z1924 102)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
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
  have good : Claims4 f s28182 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4068 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z887,(R Z4927 u78 78),Z887,Z887⟩,⟨Z1788,Z5467,Z1788,Z1788⟩,⟨(R Z2876 u120 120),(R Z6864 u4 4),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4274 u90 90),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1128 u118 118),(R Z5040 u78 78),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2030,Z5670,Z2030,Z2030⟩,⟨Z3247,Z7295,Z3247,Z3247⟩⟩,⟨⟨Z459,Z4511,Z459,Z459⟩,⟨Z1373,(R Z5194 u90 90),Z1373,Z1373⟩,⟨(R u108 Z2294 108),Z6174,(R u108 Z2294 108),(R u108 Z2294 108)⟩,Z3515⟩,⟨⟨(R u46 Z667 46),(R Z4786 u90 90),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1595,(R Z5327 u90 90),Z1595,Z1595⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6764 u4 4),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4115 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z942,(R (R Z4951 u78 78) u90 90),Z942,Z942⟩,⟨Z1857,Z5513,Z1857,Z1857⟩,⟨(R u121 Z2955 121),(R Z6891 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4319,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),(R Z5068 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2117 121),Z5762,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3319,Z7399,Z3319,Z3319⟩⟩,⟨⟨(R u107 Z523 107),Z4647,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1439,Z5216,Z1439,Z1439⟩,⟨(R u62 (R u46 Z2367 46) 62),(R (R Z6562 u28 28) u52 52),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3572⟩,⟨⟨(R u71 Z739 71),Z4818,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1639,(R Z5355 u90 90),Z1639,Z1639⟩,⟨Z2642,(R Z6788 u4 4),Z2642,Z2642⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4151 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1044,(R Z4973 u78 78),Z1044,Z1044⟩,⟨(R u117 (R u102 Z1905 102) 117),Z5565,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u57 Z3033 57),(R Z6936 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4383,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1203,(R Z5092 u84 84),Z1203,Z1203⟩,⟨(R u108 (R u107 Z2220 107) 108),Z5822,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3384,(R Z7520 u52 52),Z3384,Z3384⟩⟩,⟨⟨Z584,(R Z4734 u78 78),Z584,Z584⟩,⟨Z1481,Z5242,Z1481,Z1481⟩,⟨Z2441,(R Z6724 u4 4),Z2441,Z2441⟩,Z3617⟩,⟨⟨Z780,Z4847,Z780,Z780⟩,⟨(R u1 Z1666 1),(R Z5396 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2663,(R Z6812 u4 4),Z2663,Z2663⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨Z189,Z4215,Z189,Z189⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4997 u78 78),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),Z5615,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u108 Z3107 108),Z7070,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u1 Z392 1),Z4442,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),(R Z5136 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z5982 u4 4),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3449,(R Z7691 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z625,(R Z4760 u84 84),Z625,Z625⟩,⟨Z1558,Z5291,Z1558,Z1558⟩,⟨(R Z2504 u110 110),(R Z6743 u4 4),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3670⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4905 u78 78) u84 84) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1739 102),Z5431,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z6840 u4 4) u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4076 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4932 u78 78),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u107 Z1799 107),Z5482,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),(R Z6869 u4 4),(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4284 u90 90),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u7 Z1137 7),(R Z5046 u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u56 Z2049 56),Z5682,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3257,Z7308,Z3257,Z3257⟩⟩,⟨⟨(R Z488 u78 78),Z4562,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1384,(R Z5200 u90 90),Z1384,Z1384⟩,⟨Z2334,Z6314,Z2334,Z2334⟩,Z3522⟩,⟨⟨(R u7 Z707 7),(R Z4793 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1603,(R Z5333 u90 90),Z1603,Z1603⟩,⟨Z2589,(R Z6772 u4 4),Z2589,Z2589⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4124 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z961,(R Z4956 u78 78),Z961,Z961⟩,⟨(R u108 Z1861 108),Z5522,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u121 Z2962 121),Z6895,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4332,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1174 71),(R (R Z5074 u84 84) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5768,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3326,(R Z7413 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z540,Z4654,Z540,Z540⟩,⟨(R Z1445 u84 84),Z5223,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2417,(R Z6682 u52 52),Z2417,Z2417⟩,Z3589⟩,⟨⟨(R u71 Z746 71),Z4825,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1644,(R Z5361 u90 90),Z1644,Z1644⟩,⟨Z2646,(R Z6795 u4 4),Z2646,Z2646⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4163 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1054,(R Z4979 u78 78),Z1054,Z1054⟩,⟨(R u102 Z1957 102),Z5571,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z3048 121),Z6950,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4394,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5105 u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z5837,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3390,(R Z7578 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u108 Z588 108),(R Z4738 u78 78),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R Z1495 u125 125),Z5250,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2451,(R (R Z6729 u4 4) u52 52),Z2451,Z2451⟩,Z3642⟩,⟨⟨(R Z805 u78 78),Z4862,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R u65 Z1689 65),(R Z5402 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2706,(R (R Z6819 u4 4) u28 28),Z2706,Z2706⟩,Z3955⟩⟩,⟨⟨⟨(R Z193 u84 84),Z4226,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5014 u78 78),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),Z5627,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3200 126),Z7076,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4462,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5151 u84 84),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z5998 u4 4),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3471,(R Z7735 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R Z646 u78 78),(R Z4767 u84 84),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1578,Z5298,Z1578,Z1578⟩,⟨(R u57 Z2516 57),(R Z6748 u4 4),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3696⟩,⟨⟨(R u65 Z851 65),(R (R Z4909 u78 78) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1746,Z5437,Z1746,Z1746⟩,⟨(R u56 Z2830 56),(R (R Z6845 u4 4) u28 28),(R u56 Z2830 56),(R u56 Z2830 56)⟩,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4091 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4939 u78 78) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1819,Z5488,Z1819,Z1819⟩,⟨(R u57 Z2941 57),(R (R Z6883 u4 4) u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4291 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1145 7),(R Z5058 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u102 Z2067 102),Z5688,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R Z3263 u125 125),(R Z7322 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4584,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1389,(R Z5206 u90 90),Z1389,Z1389⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6362 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3531⟩,⟨⟨(R u7 Z716 7),Z4800,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1614,(R Z5340 u90 90),Z1614,Z1614⟩,⟨(R Z2608 u118 118),(R Z6780 u4 4),(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4135 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z968 u84 84),(R Z4961 u78 78),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1867,Z5530,Z1867,Z1867⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6900,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4343,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u56 Z1189 56),(R (R Z5080 u84 84) u90 90),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u46 Z2141 46),Z5774,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3337,Z7489,Z3337,Z3337⟩⟩,⟨⟨Z573,Z4668,Z573,Z573⟩,⟨(R (R Z1469 u30 30) u61 61),Z5229,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u107 Z2428 107),(R Z6715 u4 4),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3596⟩,⟨⟨Z758,Z4831,Z758,Z758⟩,⟨Z1651,(R Z5376 u90 90),Z1651,Z1651⟩,⟨Z2652,(R Z6801 u4 4),Z2652,Z2652⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4182 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1067 117),(R Z4985 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),Z5590,(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6980 u52 52),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4416,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1235,(R Z5117 u84 84),Z1235,Z1235⟩,⟨(R u107 Z2230 107),Z5852,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3427,(R Z7590 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u108 Z592 108),(R Z4744 u78 78),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R Z1499 u125 125),Z5270,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2463,(R Z6734 u4 4),Z2463,Z2463⟩,Z3649⟩,⟨⟨Z809,Z4877,Z809,Z809⟩,⟨(R u65 Z1698 65),(R Z5411 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z6829 u4 4) u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,(R Z3978 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4247,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1108,(R Z5020 u78 78),Z1108,Z1108⟩,⟨(R u71 Z2012 71),Z5633,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3211,(R Z7105 u52 52),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z428 65),Z4482,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1358,(R Z5170 u84 84),Z1358,Z1358⟩,⟨(R u108 Z2280 108),(R Z6018 u4 4),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3500,(R (R Z7761 u28 28) u52 52),Z3500,Z3500⟩⟩,⟨⟨Z653,Z4771,Z653,Z653⟩,⟨Z1582,(R Z5314 u90 90),Z1582,Z1582⟩,⟨(R u121 Z2542 121),(R Z6753 u4 4),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3756⟩,⟨⟨Z859,(R (R Z4915 u78 78) u84 84),Z859,Z859⟩,⟨Z1754,Z5446,Z1754,Z1754⟩,⟨(R u56 Z2834 56),(R Z6849 u4 4),(R u56 Z2834 56),(R u56 Z2834 56)⟩,(R Z4055 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4096 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z928,(R (R Z4945 u78 78) u90 90),Z928,Z928⟩,⟨Z1851,Z5498,Z1851,Z1851⟩,⟨(R u121 Z2949 121),Z6887,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4311 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1158 71),(R Z5063 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2083,Z5697,Z2083,Z2083⟩,⟨(R u126 Z3302 126),(R Z7353 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z515 u43 43),Z4624,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1393,Z5210,Z1393,Z1393⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z6526 u52 52),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3564⟩,⟨⟨(R u7 Z723 7),Z4812,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1633,(R Z5346 u90 90),Z1633,Z1633⟩,⟨Z2632,(R Z6784 u4 4),Z2632,Z2632⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4142 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z994 u4 4) u28 28) u52 52),(R Z4967 u78 78),(R (R (R Z994 u4 4) u28 28) u52 52),(R (R (R Z994 u4 4) u28 28) u52 52)⟩,⟨(R u102 Z1899 102),Z5546,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u57 Z3020 57),(R Z6922 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z334,Z4370,Z334,Z334⟩,⟨(R u56 Z1197 56),(R (R Z5086 u84 84) u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2187 u110 110),Z5782,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3373,Z7506,Z3373,Z3373⟩⟩,⟨⟨(R u108 Z579 108),Z4691,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R Z1473 u61 61),Z5237,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2437,(R Z6719 u4 4),Z2437,Z2437⟩,Z3613⟩,⟨⟨Z774,Z4839,Z774,Z774⟩,⟨Z1655,(R Z5390 u90 90),Z1655,Z1655⟩,⟨Z2658,(R (R Z6808 u4 4) u28 28),Z2658,Z2658⟩,Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4195,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,(R Z4992 u78 78),Z1079,Z1079⟩,⟨(R u7 Z1981 7),Z5609,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z7056,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),Z4429,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1274 121),(R Z5125 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u107 Z2241 107),(R Z5962 u4 4),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3443,(R (R Z7595 u28 28) u52 52),Z3443,Z3443⟩⟩,⟨⟨Z605,(R Z4751 u84 84),Z605,Z605⟩,⟨(R (R Z1547 u78 78) u90 90),Z5285,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u108 Z2487 108),(R Z6739 u4 4),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3661⟩,⟨⟨(R u1 Z817 1),Z4888,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1712,Z5423,Z1712,Z1712⟩,⟨(R u117 Z2761 117),(R Z6833 u4 4),(R u117 Z2761 117),(R u117 Z2761 117)⟩,(R Z3988 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4260 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1124 u118 118),(R Z5034 u78 78),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2019 71),Z5664,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7174,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z440,Z4494,Z440,Z440⟩,⟨Z1368,(R Z5177 u84 84),Z1368,Z1368⟩,⟨(R u108 Z2284 108),(R Z6094 u52 52),(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3506⟩,⟨⟨(R u46 Z659 46),Z4778,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1589,(R Z5320 u90 90),Z1589,Z1589⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6758 u4 4),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3776⟩,⟨⟨Z877,(R Z4922 u78 78),Z877,Z877⟩,⟨Z1758,Z5452,Z1758,Z1758⟩,⟨(R u117 Z2864 117),(R Z6858 u4 4),(R u117 Z2864 117),(R u117 Z2864 117)⟩,(R (R Z4060 u78 78) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4071 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z897,(R Z4929 u78 78),Z897,Z897⟩,⟨(R Z1790 u43 43),Z5468,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u56 Z2888 56),(R Z6866 u4 4),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4275 u90 90),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1129,(R Z5041 u78 78),Z1129,Z1129⟩,⟨Z2035,Z5671,Z2035,Z2035⟩,⟨Z3254,(R Z7297 u28 28),Z3254,Z3254⟩⟩,⟨⟨Z470,Z4557,Z470,Z470⟩,⟨Z1375,(R Z5195 u90 90),Z1375,Z1375⟩,⟨Z2295,(R Z6226 u52 52),Z2295,Z2295⟩,Z3517⟩,⟨⟨(R u46 Z670 46),(R Z4789 u90 90),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1597,(R Z5328 u90 90),Z1597,Z1597⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6766 u4 4),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4116 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z943,(R Z4952 u78 78),Z943,Z943⟩,⟨(R u108 Z1858 108),Z5514,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u121 Z2956 121),Z6892,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4322,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1169 71),(R Z5071 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2119 121),Z5763,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3321,Z7400,Z3321,Z3321⟩⟩,⟨⟨(R u107 Z529 107),Z4648,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5217,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2401,(R Z6566 u28 28),Z2401,Z2401⟩,Z3574⟩,⟨⟨(R u71 Z740 71),Z4819,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1640,(R Z5356 u90 90),Z1640,Z1640⟩,⟨Z2643,(R Z6790 u4 4),Z2643,Z2643⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4159 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1046 u53 53),(R Z4974 u78 78),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u117 Z1914 117),Z5566,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z3045 121),Z6937,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4384,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1210,(R Z5095 u84 84),Z1210,Z1210⟩,⟨(R u108 (R u107 Z2221 107) 108),Z5826,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3385,(R Z7525 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u108 Z585 108),(R (R Z4735 u78 78) u90 90),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1485,Z5245,Z1485,Z1485⟩,⟨Z2443,(R Z6725 u4 4),Z2443,Z2443⟩,Z3618⟩,⟨⟨Z783,Z4848,Z783,Z783⟩,⟨(R u1 Z1672 1),(R Z5397 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2665,(R Z6813 u4 4),Z2665,Z2665⟩,Z3915⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4216,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1099 u54 54),(R Z5000 u78 78),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u7 Z1992 7),Z5616,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u108 Z3114 108),(R Z7072 u28 28),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u1 Z398 1),Z4443,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1282 u90 90),(R Z5137 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z5986 u4 4),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3456,(R (R Z7695 u28 28) u52 52),Z3456,Z3456⟩⟩,⟨⟨Z638,(R Z4762 u84 84),Z638,Z638⟩,⟨Z1560,Z5292,Z1560,Z1560⟩,⟨Z2507,(R Z6745 u4 4),Z2507,Z2507⟩,Z3689⟩,⟨⟨(R u65 Z845 65),(R (R Z4906 u78 78) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1741,Z5433,Z1741,Z1741⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R Z6841 u4 4) u28 28),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4082 u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z913 u84 84),(R Z4936 u78 78),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u107 Z1805 107),Z5483,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),(R Z6875 u4 4),(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4286 u90 90),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u7 Z1139 7),(R Z5049 u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2052 u38 38),Z5685,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R Z3258 u125 125),Z7309,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4564,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1385,(R Z5201 u90 90),Z1385,Z1385⟩,⟨Z2336,Z6322,Z2336,Z2336⟩,Z3524⟩,⟨⟨(R u7 Z710 7),(R Z4794 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1604,(R Z5334 u90 90),Z1604,Z1604⟩,⟨Z2596,(R Z6773 u4 4),Z2596,Z2596⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4126 u84 84) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z964 u84 84),(R Z4958 u78 78),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u108 Z1862 108),Z5524,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u121 Z2963 121),Z6896,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4339,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1175 71),(R (R Z5075 u84 84) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2126 121),Z5769,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3327,(R Z7444 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z546,Z4655,Z546,Z546⟩,⟨(R (R Z1446 u84 84) u90 90),Z5225,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2423 u43 43),(R Z6710 u52 52),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3591⟩,⟨⟨(R u71 Z748 71),Z4826,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1646,(R Z5362 u90 90),Z1646,Z1646⟩,⟨Z2647,(R (R Z6796 u4 4) u28 28),Z2647,Z2647⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4165 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u117 Z1056 117),(R Z4981 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u102 Z1963 102),Z5572,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u121 Z3055 121),(R Z6957 u52 52),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4396,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5107 u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u108 (R u107 Z2225 107) 108),Z5841,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3422,(R Z7586 u52 52),Z3422,Z3422⟩⟩,⟨⟨Z589,(R Z4739 u78 78),Z589,Z589⟩,⟨(R Z1496 u125 125),Z5251,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2454,(R Z6731 u4 4),Z2454,Z2454⟩,Z3644⟩,⟨⟨(R Z806 u78 78),Z4866,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u65 Z1692 65),(R Z5403 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2713 u120 120),(R Z6822 u4 4),(R Z2713 u120 120),(R Z2713 u120 120)⟩,(R Z3974 u78 78)⟩⟩,⟨⟨⟨Z194,Z4227,Z194,Z194⟩,⟨Z1103,(R Z5015 u78 78),Z1103,Z1103⟩,⟨(R u7 Z1997 7),Z5630,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3203 126),Z7084,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4466,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5156 u84 84),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u107 Z2277 107) 108),(R Z6002 u4 4),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3472,(R (R Z7739 u28 28) u52 52),Z3472,Z3472⟩⟩,⟨⟨(R Z647 u78 78),(R Z4768 u90 90),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1579,Z5301,Z1579,Z1579⟩,⟨(R u121 Z2535 121),(R Z6749 u4 4),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3708⟩,⟨⟨(R u65 Z853 65),(R (R Z4911 u78 78) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u102 Z1750 102),Z5438,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u56 Z2831 56),(R (R (R Z6846 u4 4) u28 28) u52 52),(R u56 Z2831 56),(R u56 Z2831 56)⟩,(R (R Z4049 u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4092 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z917,(R (R Z4940 u78 78) u90 90),Z917,Z917⟩,⟨(R (R (R Z1844 u4 4) u44 44) u52 52),Z5492,(R (R (R Z1844 u4 4) u44 44) u52 52),(R (R (R Z1844 u4 4) u44 44) u52 52)⟩,⟨(R u57 Z2946 57),Z6884,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4292 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1146 7),(R Z5059 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u102 Z2069 102),Z5691,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u126 Z3291 126),Z7332,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z493,Z4587,Z493,Z493⟩,⟨Z1390,(R Z5207 u90 90),Z1390,Z1390⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6394 u52 52),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3534⟩,⟨⟨(R u7 Z719 7),Z4801,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5342 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2611 u118 118),(R Z6781 u4 4),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4136 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z969,(R Z4964 u78 78),Z969,Z969⟩,⟨(R (R Z1894 u38 38) u53 53),Z5531,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6918,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4344,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u56 Z1191 56),(R (R Z5081 u84 84) u90 90),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R (R Z2160 u44 44) u58 58),Z5777,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3339,(R Z7491 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u108 Z576 108),Z4670,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5230,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2430,(R Z6716 u4 4),Z2430,Z2430⟩,Z3609⟩,⟨⟨Z765,Z4832,Z765,Z765⟩,⟨Z1652,(R Z5377 u90 90),Z1652,Z1652⟩,⟨Z2655,(R (R Z6804 u4 4) u52 52),Z2655,Z2655⟩,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4184 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1070,(R Z4986 u78 78),Z1070,Z1070⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z5591,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R u121 Z3059 121),(R Z6990 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4419,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1239 57),(R Z5119 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2233 107),Z5856,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3428,(R Z7591 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z593,(R Z4745 u78 78),Z593,Z593⟩,⟨(R u126 Z1530 126),Z5271,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u46 Z2469 46),(R Z6735 u4 4),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3651⟩,⟨⟨(R Z810 u78 78),Z4882,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u65 Z1700 65),Z5418,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6830 u4 4),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,(R Z3979 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4248,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1114,(R Z5029 u78 78),Z1114,Z1114⟩,⟨(R u71 Z2013 71),Z5636,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3231,Z7112,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z430 65),Z4484,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1361,(R Z5171 u84 84),Z1361,Z1361⟩,⟨(R u108 Z2281 108),(R (R Z6022 u4 4) u52 52),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3501,(R (R Z7766 u28 28) u52 52),Z3501,Z3501⟩⟩,⟨⟨Z654,Z4772,Z654,Z654⟩,⟨Z1583,(R Z5315 u90 90),Z1583,Z1583⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6754 u4 4) u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3757⟩,⟨⟨Z864,(R (R Z4919 u78 78) u84 84),Z864,Z864⟩,⟨(R u102 Z1755 102),Z5447,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R Z2851 u53 53),(R Z6850 u4 4),(R Z2851 u53 53),(R Z2851 u53 53)⟩,(R Z4056 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4099 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z938,(R (R Z4946 u78 78) u90 90),Z938,Z938⟩,⟨(R u108 Z1852 108),Z5502,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u121 Z2951 121),Z6888,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4315,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1161 71),(R Z5065 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2100 57),Z5700,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3303 126),(R Z7356 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z517 u43 43),Z4627,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1426,Z5212,Z1426,Z1426⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z6534 u28 28),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3566⟩,⟨⟨(R u7 Z725 7),Z4813,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1634,(R Z5347 u90 90),Z1634,Z1634⟩,⟨(R Z2634 u52 52),(R Z6785 u4 4),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4143 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z995 u4 4) u28 28) u52 52),(R Z4969 u78 78),(R (R (R Z995 u4 4) u28 28) u52 52),(R (R (R Z995 u4 4) u28 28) u52 52)⟩,⟨(R u117 (R u102 Z1900 102) 117),Z5550,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u57 Z3022 57),Z6923,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4371,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u56 Z1198 56),(R (R Z5087 u84 84) u90 90),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z5817,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3375,(R Z7510 u52 52),Z3375,Z3375⟩⟩,⟨⟨Z580,Z4702,Z580,Z580⟩,⟨Z1475,Z5239,Z1475,Z1475⟩,⟨(R u107 Z2438 107),(R Z6720 u4 4),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3614⟩,⟨⟨Z776,Z4841,Z776,Z776⟩,⟨Z1656,(R Z5391 u90 90),Z1656,Z1656⟩,⟨Z2659,(R Z6809 u4 4),Z2659,Z2659⟩,Z3884⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4199,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1082,(R Z4994 u78 78),Z1082,Z1082⟩,⟨(R u7 Z1984 7),Z5610,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7058 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z386,Z4431,Z386,Z386⟩,⟨(R u121 Z1276 121),(R Z5126 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z5970 u4 4),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3445,(R Z7596 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z609,(R (R Z4752 u84 84) u90 90),Z609,Z609⟩,⟨Z1553,Z5286,Z1553,Z1553⟩,⟨(R u108 Z2497 108),(R Z6740 u4 4),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3663⟩,⟨⟨(R u1 Z823 1),Z4889,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1715,Z5424,Z1715,Z1715⟩,⟨(R u117 Z2764 117),(R Z6834 u4 4),(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z4002⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4262 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1125 u118 118),(R Z5035 u78 78),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2021 71),Z5665,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3242,Z7203,Z3242,Z3242⟩⟩,⟨⟨Z452,Z4506,Z452,Z452⟩,⟨Z1369,(R Z5181 u84 84),Z1369,Z1369⟩,⟨(R u108 Z2285 108),Z6114,(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3509⟩,⟨⟨(R u46 Z661 46),Z4783,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1590,(R Z5321 u90 90),Z1590,Z1590⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6759 u4 4),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3778⟩,⟨⟨Z879,(R Z4923 u78 78),Z879,Z879⟩,⟨Z1762,Z5453,Z1762,Z1762⟩,⟨(R u117 Z2865 117),(R Z6860 u4 4),(R u117 Z2865 117),(R u117 Z2865 117)⟩,(R Z4061 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4074 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z909,(R Z4930 u78 78),Z909,Z909⟩,⟨(R Z1791 u43 43),Z5472,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R Z6867 u4 4) u52 52),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4276 u90 90),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u7 Z1132 7),(R Z5042 u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u56 Z2036 56),Z5680,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3255,Z7298,Z3255,Z3255⟩⟩,⟨⟨Z481,Z4559,Z481,Z481⟩,⟨Z1376,(R Z5196 u90 90),Z1376,Z1376⟩,⟨(R u46 Z2299 46),(R Z6286 u52 52),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3519⟩,⟨⟨(R Z673 u30 30),(R Z4791 u90 90),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1598,(R Z5330 u90 90),Z1598,Z1598⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6767 u4 4),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4119 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z954,(R Z4953 u78 78),Z954,Z954⟩,⟨(R u108 Z1859 108),Z5515,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 Z2957 121),Z6893,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4324,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1171 71),(R Z5072 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5766,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3322,(R Z7401 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u107 Z535 107),Z4650,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5221,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2404,(R Z6594 u52 52),Z2404,Z2404⟩,Z3575⟩,⟨⟨(R u71 Z742 71),Z4820,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1641,(R Z5357 u90 90),Z1641,Z1641⟩,⟨Z2644,(R (R Z6791 u4 4) u52 52),Z2644,Z2644⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4160 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1049 u53 53),(R Z4977 u78 78),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u102 Z1951 102),Z5567,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u121 Z3046 121),Z6947,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4391,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1222,(R Z5096 u84 84),Z1222,Z1222⟩,⟨(R u108 (R u107 Z2222 107) 108),Z5827,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3386,(R (R Z7529 u28 28) u52 52),Z3386,Z3386⟩⟩,⟨⟨Z586,(R Z4736 u78 78),Z586,Z586⟩,⟨Z1487,Z5246,Z1487,Z1487⟩,⟨(R u107 Z2444 107),(R Z6726 u4 4),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3619⟩,⟨⟨Z803,Z4860,Z803,Z803⟩,⟨(R u1 Z1674 1),(R Z5398 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2694,(R (R Z6816 u4 4) u52 52),Z2694,Z2694⟩,Z3923⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4223,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5001 u78 78),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),Z5625,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u108 Z3117 108),Z7073,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u65 Z415 65),Z4447,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1296,(R Z5149 u84 84),Z1296,Z1296⟩,⟨(R u108 (R u107 Z2274 107) 108),(R (R Z5990 u4 4) u28 28),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3469,(R Z7716 u52 52),Z3469,Z3469⟩⟩,⟨⟨Z641,(R Z4763 u84 84),Z641,Z641⟩,⟨Z1566,Z5293,Z1566,Z1566⟩,⟨(R u57 Z2509 57),(R (R Z6746 u4 4) u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3690⟩,⟨⟨(R u65 Z847 65),(R (R Z4907 u78 78) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1743 102),Z5435,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R (R u117 Z2771 117) u125 125),(R (R Z6842 u4 4) u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4083 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4937 u78 78) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1814,Z5486,Z1814,Z1814⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R Z6876 u4 4) u52 52),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4288 u90 90),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u7 Z1141 7),(R Z5056 u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u102 Z2057 102),Z5686,(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R Z3259 u125 125),(R Z7310 u28 28),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R Z490 u90 90),Z4567,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1386,(R Z5202 u90 90),Z1386,Z1386⟩,⟨Z2339,(R Z6342 u52 52),Z2339,Z2339⟩,Z3528⟩,⟨⟨(R u7 Z713 7),(R Z4797 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1605,(R Z5335 u90 90),Z1605,Z1605⟩,⟨Z2602,(R Z6774 u4 4),Z2602,Z2602⟩,Z3824⟩⟩,⟨⟨⟨Z35,(R (R Z4127 u84 84) u90 90),Z35,Z35⟩,⟨(R Z966 u84 84),(R Z4959 u78 78),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1863,Z5525,Z1863,Z1863⟩,⟨(R (R u121 Z2964 121) u125 125),Z6898,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z328 71),Z4340,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1182,(R (R Z5076 u84 84) u90 90),Z1182,Z1182⟩,⟨(R u121 Z2128 121),Z5772,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3333,(R Z7447 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z547,Z4666,Z547,Z547⟩,⟨Z1447,Z5227,Z1447,Z1447⟩,⟨(R Z2426 u43 43),(R Z6713 u4 4),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3593⟩,⟨⟨(R u71 Z751 71),Z4828,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1649,(R Z5374 u90 90),Z1649,Z1649⟩,⟨Z2649,(R Z6797 u4 4),Z2649,Z2649⟩,Z3866⟩⟩,⟨⟨⟨Z88,(R Z4167 u84 84),Z88,Z88⟩,⟨(R u117 Z1058 117),(R Z4983 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),Z5576,(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z6961 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4399,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5108 u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u107 Z2226 107),Z5842,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3424,(R Z7588 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u108 Z590 108),(R Z4741 u78 78),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R Z1497 u125 125),Z5257,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u46 Z2456 46),(R Z6732 u4 4),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3645⟩,⟨⟨(R Z807 u78 78),Z4867,(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R u65 Z1694 65),(R Z5406 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6823 u4 4),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,(R Z3975 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4229,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1105,(R Z5016 u78 78),Z1105,Z1105⟩,⟨(R u71 Z2007 71),Z5631,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3206 126),(R Z7093 u52 52),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4467,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1341,(R Z5165 u84 84),Z1341,Z1341⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z6006 u4 4),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3491,(R (R Z7746 u28 28) u52 52),Z3491,Z3491⟩⟩,⟨⟨(R Z649 u78 78),Z4769,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1580,Z5302,Z1580,Z1580⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6750 u4 4),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3713⟩,⟨⟨(R u65 Z854 65),(R (R Z4913 u78 78) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1751 102),Z5442,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u56 Z2832 56),(R (R Z6847 u4 4) u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩,(R (R Z4051 u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4094 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z924,(R (R Z4942 u78 78) u90 90),Z924,Z924⟩,⟨Z1847,Z5493,Z1847,Z1847⟩,⟨(R u57 Z2947 57),Z6885,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4307 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1148 7),(R Z5060 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u102 Z2071 102),Z5692,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u126 Z3293 126),(R Z7333 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z499,Z4621,Z499,Z499⟩,⟨Z1391,Z5208,Z1391,Z1391⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6410 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3545⟩,⟨⟨(R u7 Z720 7),Z4803,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5344 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2612 u118 118),(R Z6782 u4 4),(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4138 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z971,(R Z4965 u78 78),Z971,Z971⟩,⟨(R (R Z1895 u38 38) u53 53),Z5543,(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨Z3018,Z6920,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z332 71),Z4347,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1193,(R (R Z5082 u84 84) u90 90),Z1193,Z1193⟩,⟨(R u108 Z2166 108),Z5778,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3341,(R Z7502 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z577,Z4671,Z577,Z577⟩,⟨(R (R Z1471 u30 30) u61 61),Z5234,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u107 Z2433 107),(R Z6717 u4 4),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3610⟩,⟨⟨Z770,Z4836,Z770,Z770⟩,⟨Z1653,(R Z5380 u90 90),Z1653,Z1653⟩,⟨Z2656,(R Z6806 u4 4),Z2656,Z2656⟩,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4189 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1076,(R Z4989 u78 78),Z1076,Z1076⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),Z5593,(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6992 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4420,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1242 57),(R Z5120 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2234 107),(R Z5954 u4 4),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3430,(R Z7592 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z599,(R Z4749 u78 78),Z599,Z599⟩,⟨(R u126 Z1535 126),Z5272,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u108 Z2485 108),(R Z6737 u4 4),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3656⟩,⟨⟨Z811,Z4883,Z811,Z811⟩,⟨(R u65 Z1701 65),Z5419,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u117 Z2757 117),(R Z6831 u4 4),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3983⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4255 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1116,(R Z5030 u78 78),Z1116,Z1116⟩,⟨(R u71 Z2016 71),Z5637,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7128 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4486,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1363 u28 28),(R Z5172 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2282 108),(R Z6026 u4 4),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3503,(R (R Z7768 u28 28) u52 52),Z3503,Z3503⟩⟩,⟨⟨(R u46 Z656 46),Z4774,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1586,(R Z5317 u90 90),Z1586,Z1586⟩,⟨(R u121 Z2547 121),(R Z6756 u4 4),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3763⟩,⟨⟨Z873,(R (R Z4920 u78 78) u84 84),Z873,Z873⟩,⟨(R u102 Z1756 102),Z5448,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u117 Z2862 117),(R Z6851 u4 4),(R u117 Z2862 117),(R u117 Z2862 117)⟩,(R (R Z4058 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4100 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z940,(R (R Z4947 u78 78) u90 90),Z940,Z940⟩,⟨(R u108 Z1853 108),Z5509,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u121 Z2952 121),Z6889,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4316,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1163 71),(R Z5066 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5707,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3306 126),(R (R Z7360 u28 28) u52 52),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z518 u43 43),Z4631,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1427,Z5214,Z1427,Z1427⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z6542 u28 28),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3568⟩,⟨⟨(R u71 Z733 71),Z4814,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1637,(R Z5351 u90 90),Z1637,Z1637⟩,⟨(R Z2635 u52 52),(R Z6786 u4 4),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4149 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z996 u4 4) u28 28) u52 52),(R Z4971 u78 78),(R (R (R Z996 u4 4) u28 28) u52 52),(R (R (R Z996 u4 4) u28 28) u52 52)⟩,⟨(R u102 Z1902 102),Z5559,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u57 Z3029 57),Z6926,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4372,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u56 Z1200 56),(R Z5088 u84 84),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z5818,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3380,(R Z7512 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u108 Z581 108),Z4732,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1476,Z5240,Z1476,Z1476⟩,⟨(R u107 Z2439 107),(R (R Z6721 u4 4) u28 28),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3615⟩,⟨⟨Z777,Z4842,Z777,Z777⟩,⟨Z1657,(R Z5392 u90 90),Z1657,Z1657⟩,⟨Z2660,(R Z6810 u4 4),Z2660,Z2660⟩,Z3886⟩⟩,⟨⟨⟨Z178,Z4200,Z178,Z178⟩,⟨Z1088,(R Z4995 u78 78),Z1088,Z1088⟩,⟨(R u7 Z1986 7),Z5611,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7059,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z387,Z4432,Z387,Z387⟩,⟨(R u121 Z1277 121),(R Z5128 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z5974 u4 4),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3446,(R Z7641 u52 52),Z3446,Z3446⟩⟩,⟨⟨Z620,(R Z4756 u84 84),Z620,Z620⟩,⟨Z1554,Z5287,Z1554,Z1554⟩,⟨(R u108 Z2498 108),(R Z6741 u4 4),(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3665⟩,⟨⟨(R u1 Z825 1),Z4893,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1726,Z5425,Z1726,Z1726⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R Z6837 u4 4) u52 52),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z4004⟩⟩,⟨⟨⟨Z247,(R Z4263 u90 90),Z247,Z247⟩,⟨(R Z1126 u118 118),(R Z5036 u78 78),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2022 71),Z5666,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3245,(R Z7217 u28 28),Z3245,Z3245⟩⟩,⟨⟨Z453,Z4509,Z453,Z453⟩,⟨Z1370,(R Z5182 u84 84),Z1370,Z1370⟩,⟨(R u108 Z2286 108),(R Z6130 u28 28),(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3510⟩,⟨⟨Z663,(R Z4784 u90 90),Z663,Z663⟩,⟨Z1592,(R Z5322 u90 90),Z1592,Z1592⟩,⟨Z2560,(R Z6761 u4 4),Z2560,Z2560⟩,Z3780⟩,⟨⟨Z880,(R Z4924 u78 78),Z880,Z880⟩,⟨Z1771,Z5465,Z1771,Z1771⟩,⟨(R u117 Z2866 117),(R (R Z6861 u4 4) u52 52),(R u117 Z2866 117),(R u117 Z2866 117)⟩,(R Z4064 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4075 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4931 u78 78),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u107 Z1793 107),Z5481,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R Z6868 u4 4),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4283 u90 90),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u7 Z1135 7),(R Z5045 u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u56 Z2047 56),Z5681,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3256,Z7307,Z3256,Z3256⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4560,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1381,(R Z5198 u90 90),Z1381,Z1381⟩,⟨Z2310,(R Z6310 u28 28),Z2310,Z2310⟩,Z3521⟩,⟨⟨Z705,(R Z4792 u90 90),Z705,Z705⟩,⟨Z1600,(R Z5332 u90 90),Z1600,Z1600⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z6769 u4 4) u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4123 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z958,(R Z4954 u78 78),Z958,Z958⟩,⟨Z1860,Z5520,Z1860,Z1860⟩,⟨(R u121 Z2961 121),Z6894,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4331,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1172 71),(R (R Z5073 u84 84) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5767,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3325,(R Z7409 u52 52),Z3325,Z3325⟩⟩,⟨⟨(R u107 Z538 107),Z4651,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5222,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2415,(R Z6646 u52 52),Z2415,Z2415⟩,Z3579⟩,⟨⟨(R u71 Z745 71),Z4824,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1643,(R Z5358 u90 90),Z1643,Z1643⟩,⟨Z2645,(R Z6794 u4 4),Z2645,Z2645⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4162 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u117 Z1053 117),(R Z4978 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u102 Z1954 102),Z5570,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6949 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4392,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1229 u84 84),(R Z5101 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z5830,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3388,(R Z7568 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u108 Z587 108),(R Z4737 u78 78),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1490,Z5248,Z1490,Z1490⟩,⟨(R u107 Z2446 107),(R Z6728 u4 4),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3620⟩,⟨⟨Z804,Z4861,Z804,Z804⟩,⟨(R u1 Z1675 1),(R Z5401 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2695,(R Z6818 u4 4),Z2695,Z2695⟩,Z3947⟩⟩,⟨⟨⟨(R Z192 u84 84),Z4224,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5013 u78 78),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),Z5626,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3119,Z7075,Z3119,Z3119⟩⟩,⟨⟨(R u65 Z418 65),Z4450,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5150 u84 84),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u107 Z2275 107) 108),(R Z5994 u4 4),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3470,(R Z7732 u52 52),Z3470,Z3470⟩⟩,⟨⟨Z644,(R Z4766 u84 84),Z644,Z644⟩,⟨Z1574,Z5297,Z1574,Z1574⟩,⟨(R u57 Z2515 57),(R Z6747 u4 4),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3691⟩,⟨⟨(R u65 Z849 65),(R (R Z4908 u78 78) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1744 102),Z5436,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2825,(R (R Z6843 u4 4) u28 28),Z2825,Z2825⟩,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4084 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z915 u90 90),(R (R Z4938 u78 78) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1818,Z5487,Z1818,Z1818⟩,⟨(R u57 Z2939 57),(R Z6877 u4 4),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4289 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1143 7),(R (R Z5057 u84 84) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u102 Z2058 102),Z5687,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R Z3260 u125 125),Z7314,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4583,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1388,(R Z5203 u90 90),Z1388,Z1388⟩,⟨(R (R Z2342 u110 110) u125 125),Z6346,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3530⟩,⟨⟨(R u7 Z714 7),(R Z4798 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1606,(R Z5339 u90 90),Z1606,Z1606⟩,⟨(R Z2607 u118 118),(R Z6779 u4 4),(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4128 u84 84) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z967 u84 84),(R Z4960 u78 78),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u108 Z1864 108),Z5527,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6899 u52 52),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4342,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u56 Z1186 56),(R (R Z5078 u84 84) u90 90),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z2136,Z5773,Z2136,Z2136⟩,⟨Z3335,(R (R Z7451 u28 28) u52 52),Z3335,Z3335⟩⟩,⟨⟨(R (R (R Z572 u4 4) u28 28) u44 44),Z4667,(R (R (R Z572 u4 4) u28 28) u44 44),(R (R (R Z572 u4 4) u28 28) u44 44)⟩,⟨Z1461,Z5228,Z1461,Z1461⟩,⟨(R Z2427 u43 43),(R Z6714 u4 4),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3594⟩,⟨⟨Z754,Z4830,Z754,Z754⟩,⟨Z1650,(R Z5375 u90 90),Z1650,Z1650⟩,⟨Z2651,(R Z6800 u4 4),Z2651,Z2651⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4168 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u117 Z1064 117),(R Z4984 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R u102 Z1972 102) u110 110),Z5588,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u121 Z3057 121),(R Z6969 u52 52),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4415,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5109 u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u107 Z2228 107),Z5845,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3425,(R Z7589 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u108 Z591 108),(R Z4743 u78 78),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R Z1498 u125 125),Z5269,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u46 Z2458 46),(R Z6733 u4 4),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3647⟩,⟨⟨(R Z808 u78 78),Z4876,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u65 Z1695 65),(R Z5407 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2716 u84 84),(R Z6824 u4 4),(R Z2716 u84 84),(R Z2716 u84 84)⟩,(R Z3976 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4231,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1107,(R Z5019 u78 78),Z1107,Z1107⟩,⟨(R u71 Z2010 71),Z5632,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126),(R Z7097 u28 28),(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4474,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1355,(R Z5166 u84 84),Z1355,Z1355⟩,⟨(R u108 Z2279 108),(R Z6010 u4 4),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3498,(R (R Z7752 u28 28) u52 52),Z3498,Z3498⟩⟩,⟨⟨(R Z650 u78 78),Z4770,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1581,(R Z5313 u90 90),Z1581,Z1581⟩,⟨(R u121 Z2541 121),(R Z6751 u4 4),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3754⟩,⟨⟨(R u65 Z856 65),(R (R Z4914 u78 78) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1752,Z5444,Z1752,Z1752⟩,⟨(R u56 Z2833 56),(R Z6848 u4 4),(R u56 Z2833 56),(R u56 Z2833 56)⟩,(R (R Z4052 u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4095 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z926,(R (R Z4944 u78 78) u90 90),Z926,Z926⟩,⟨(R u108 Z1849 108),Z5494,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6886,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4308 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1149 7),(R Z5061 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2081 u120 120),Z5696,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3294 126),Z7337,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z514,Z4623,Z514,Z514⟩,⟨Z1392,Z5209,Z1392,Z1392⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6442 u52 52),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3563⟩,⟨⟨(R u7 Z722 7),Z4807,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5345 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2613,(R (R Z6783 u4 4) u28 28),Z2613,Z2613⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4139 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z4966 u78 78),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z1897 u53 53),Z5544,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z3019 57),Z6921,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4364,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u56 Z1195 56),(R (R Z5083 u84 84) u90 90),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u108 Z2177 108),Z5781,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3372,Z7503,Z3372,Z3372⟩⟩,⟨⟨Z578,Z4687,Z578,Z578⟩,⟨(R (R Z1472 u30 30) u61 61),Z5235,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2435,(R Z6718 u4 4),Z2435,Z2435⟩,Z3611⟩,⟨⟨Z771,Z4837,Z771,Z771⟩,⟨Z1654,(R Z5381 u90 90),Z1654,Z1654⟩,⟨Z2657,(R Z6807 u4 4),Z2657,Z2657⟩,Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4191 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1077,(R Z4990 u78 78),Z1077,Z1077⟩,⟨Z1977,Z5597,Z1977,Z1977⟩,⟨Z3071,(R (R Z6999 u28 28) u52 52),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z369 71),Z4422,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1248 57),(R Z5121 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2235 107),(R Z5958 u4 4),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3437,(R Z7594 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z602,(R Z4750 u78 78),Z602,Z602⟩,⟨(R u126 Z1541 126),Z5276,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u108 Z2486 108),(R (R Z6738 u4 4) u28 28),(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3658⟩,⟨⟨(R u1 Z814 1),Z4887,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1706,Z5421,Z1706,Z1706⟩,⟨(R u117 Z2758 117),(R Z6832 u4 4),(R u117 Z2758 117),(R u117 Z2758 117)⟩,(R Z3986 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4259 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1119,(R Z5031 u78 78),Z1119,Z1119⟩,⟨(R u71 Z2018 71),Z5642,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7135 u28 28) u52 52),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z436,Z4490,Z436,Z436⟩,⟨(R Z1364 u28 28),(R Z5176 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2283 108),Z6030,(R u108 Z2283 108),(R u108 Z2283 108)⟩,Z3505⟩,⟨⟨Z657,Z4776,Z657,Z657⟩,⟨Z1588,(R Z5319 u90 90),Z1588,Z1588⟩,⟨(R u121 Z2548 121),(R Z6757 u4 4),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3775⟩,⟨⟨Z875,(R (R Z4921 u78 78) u90 90),Z875,Z875⟩,⟨(R u102 Z1757 102),Z5449,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u117 Z2863 117),(R Z6857 u4 4),(R u117 Z2863 117),(R u117 Z2863 117)⟩,(R (R Z4059 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4103 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z941,(R (R Z4950 u78 78) u90 90),Z941,Z941⟩,⟨Z1854,Z5511,Z1854,Z1854⟩,⟨(R u121 Z2953 121),Z6890,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4318,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1165 71),(R Z5067 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2115 121),Z5761,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3315 u120 120),Z7365,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R Z519 u43 43),Z4644,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1430,Z5215,Z1430,Z1430⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z6558 u28 28),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3570⟩,⟨⟨(R u71 Z736 71),Z4816,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1638,(R Z5353 u90 90),Z1638,Z1638⟩,⟨Z2640,(R Z6787 u4 4),Z2640,Z2640⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4150 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,(R Z4972 u78 78),Z1023,Z1023⟩,⟨(R u117 (R u102 Z1903 102) 117),Z5564,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u57 Z3031 57),Z6934,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4374,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u56 Z1201 56),(R Z5089 u84 84),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z5821,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3382,Z7513,Z3382,Z3382⟩⟩,⟨⟨(R u108 Z582 108),(R (R Z4733 u78 78) u84 84),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1478,Z5241,Z1478,Z1478⟩,⟨(R u107 Z2440 107),(R Z6723 u4 4),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3616⟩,⟨⟨Z779,Z4844,Z779,Z779⟩,⟨(R u1 Z1663 1),(R Z5395 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2661,(R Z6811 u4 4),Z2661,Z2661⟩,Z3895⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4203,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1097 u30 30),(R Z4996 u78 78),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1987 7),Z5612,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z7062,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4440,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),(R Z5131 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z5978 u4 4),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3447,(R (R Z7650 u28 28) u52 52),Z3447,Z3447⟩⟩,⟨⟨Z621,(R Z4758 u84 84),Z621,Z621⟩,⟨Z1557,Z5290,Z1557,Z1557⟩,⟨(R u108 Z2499 108),(R Z6742 u4 4),(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3666⟩,⟨⟨(R u65 Z840 65),(R (R Z4904 u78 78) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1728,Z5430,Z1728,Z1728⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R Z6839 u4 4) u28 28),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,Z4010⟩⟩,⟨⟨⟨Z268,(R Z4266 u90 90),Z268,Z268⟩,⟨(R Z1127 u118 118),(R Z5037 u78 78),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2023 71),Z5667,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3246,(R (R Z7255 u28 28) u52 52),Z3246,Z3246⟩⟩,⟨⟨Z456,Z4510,Z456,Z456⟩,⟨Z1372,(R Z5193 u90 90),Z1372,Z1372⟩,⟨(R u108 Z2287 108),(R Z6162 u52 52),(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3512⟩,⟨⟨(R u46 Z665 46),(R Z4785 u90 90),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1594,(R Z5326 u90 90),Z1594,Z1594⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z6762 u4 4) u52 52),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3783⟩,⟨⟨Z882,(R Z4925 u78 78),Z882,Z882⟩,⟨(R Z1787 u43 43),Z5466,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2869,(R Z6862 u4 4),Z2869,Z2869⟩,(R Z4067 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28182 ok28182)
