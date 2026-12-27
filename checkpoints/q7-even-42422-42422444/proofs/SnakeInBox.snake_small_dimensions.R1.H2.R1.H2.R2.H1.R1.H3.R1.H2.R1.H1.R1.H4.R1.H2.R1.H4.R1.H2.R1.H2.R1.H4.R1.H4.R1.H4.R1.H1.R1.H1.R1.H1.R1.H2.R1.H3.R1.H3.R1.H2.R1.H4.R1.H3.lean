import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s37177 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490125) (lf 7674755370644922777670) (lf 90117)) (node (lf 6778363941) (lf 83567179005976) (lf 6778363941) (lf 6778363941)) (node (lf 5436416071) (lf 1026943867054456896) (lf 5436416071) (lf 5436416071)) (node (lf 131407143526599) (lf 7305649318299359805448) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 684626317392527492) (lf 9060220939) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 103915460059301) (lf 9150611964845915668504) (lf 103915460059301) (lf 103915460059301)) (node (lf 5302214727) (lf 8486511200076538052698) (lf 5302214727) (lf 5302214727)) (node (lf 15973613744) (lf 7453160222693544607756) (lf 15973613744) (lf 15973613744))) (node (node (lf 11879456905) (lf 94562295316491) (lf 11879456905) (lf 11879456905)) (node (lf 105015777091751) (lf 1144050653250650152) (lf 105015777091751) (lf 105015777091751)) (node (lf 1827015) (lf 1103486372243030036) (lf 1827015) (lf 1827015)) (node (lf 69826438225983) (lf 8191246162823429537812) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 85232590957989897410068490) (lf 954873081225707592) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1144019321196298414) (lf 9150593966940080570422) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 15101305051) (lf 1103496270666399806) (lf 15101305051) (lf 15101305051)) (node (lf 3277089) (lf 7305703376888051138596) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1138823) (lf 3490139) (lf 1138823) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 8264961083723387158552) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027399305) (lf 9371864833728054919240) (lf 14027399305) (lf 14027399305)) (node (lf 8121016361) (lf 7305676339897124077576) (lf 8121016361) (lf 8121016361))) (node (node (lf 5167751181) (lf 83572212367384) (lf 5167751181) (lf 5167751181)) (node (lf 7449485359) (lf 1026920777309929512) (lf 7449485359) (lf 7449485359)) (node (lf 1712209) (lf 9372063008604333998182) (lf 1712209) (lf 1712209)) (node (lf 2007219) (lf 828753600296828940) (lf 2007219) (lf 2007219))) (node (node (lf 12013756563) (lf 981884783653765174) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 8486421102795223040044) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1745049) (lf 1103503964563554326) (lf 1745049) (lf 1745049)) (node (lf 17249067257) (lf 7674593214670058078230) (lf 17249067257) (lf 17249067257))) (node (node (lf 253979) (lf 954875276826345483) (lf 253979) (lf 253979)) (node (lf 14161600707) (lf 8043681238323460374586) (lf 14161600707) (lf 14161600707)) (node (lf 123710025195727) (lf 5534653800828964536328) (lf 123710025195727) (lf 123710025195727)) (node (lf 3506477) (lf 882806693175001126) (lf 3506477) (lf 3506477)))) (node (node (node (lf 2483134469) (lf 3342697) (lf 2483134469) (lf 2483134469)) (node (lf 26940786647049) (lf 981868287690801176) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388921925) (lf 8486529204579442917448) (lf 44535388921925) (lf 44535388921925)) (node (lf 130857051963562) (lf 7231979435594699227144) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 647199) (lf 1035911486239457304) (lf 647199) (lf 647199)) (node (lf 16040583343) (lf 139646432968744) (lf 16040583343) (lf 16040583343)) (node (lf 15101206733) (lf 1103503963624030216) (lf 15101206733) (lf 15101206733)) (node (lf 8523800631) (lf 828744804740546580) (lf 8523800631) (lf 8523800631))) (node (node (lf 84022336846697872777953286) (lf 1035930175722176523) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103916399648939) (lf 8264979114614571089974) (lf 103916399648939) (lf 103916399648939)) (node (lf 16711753881) (lf 1103496268921569316) (lf 16711753881) (lf 16711753881)) (node (lf 3227913) (lf 7305793441184017317910) (lf 3227913) (lf 3227913))) (node (node (lf 999903581552459926) (lf 1144030862041055243) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 117111747289283) (lf 8486484160886587736122) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101321437) (lf 7010429355525432049672) (lf 15101321437) (lf 15101321437)) (node (lf 3424567) (lf 7453376411968333201450) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1105927) (lf 3506553) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 9150503878454858579992) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 9150611993433217990732) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114718439) (lf 5534689831825006821388) (lf 17114718439) (lf 17114718439))) (node (node (lf 1695919) (lf 116557561364520) (lf 1695919) (lf 1695919)) (node (lf 12550824099) (lf 1035944469373550632) (lf 12550824099) (lf 12550824099)) (node (lf 14698569923) (lf 882782501033508876) (lf 14698569923) (lf 14698569923)) (node (lf 1153058410315284664) (lf 7231862348601457147924) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1677910037) (lf 123154362794048) (lf 1677910037) (lf 1677910037)) (node (lf 69823350956087) (lf 8486403093894271664182) (lf 69823350956087) (lf 69823350956087)) (node (lf 999920078253867210) (lf 1103512761998884906) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3227927) (lf 7305676349792728727578) (lf 3227927) (lf 3227927))) (node (node (lf 11208532131) (lf 1144037459110920203) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172895966150788) (lf 1144024264971190336) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1859747) (lf 6051225685288554807304) (lf 1859747) (lf 1859747)) (node (lf 3522881) (lf 909834889216999492) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 155659) (lf 3260753) (lf 8781650087062056714310) (lf 155659)) (node (lf 94569074278532) (lf 1008889885857480728) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535120437257) (lf 1035953265466703936) (lf 44535120437257) (lf 44535120437257)) (node (lf 135805726941351) (lf 6494001586253917896712) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 900803498022609030) (lf 83571943735320) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 97318390243469) (lf 819749693805658152) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731143) (lf 9371972930014716657754) (lf 7449731143) (lf 7449731143)) (node (lf 974931) (lf 6272586616372495335436) (lf 974931) (lf 974931))) (node (node (lf 1204243) (lf 1026915282369413164) (lf 1204243) (lf 1204243)) (node (lf 135802102669479) (lf 9371783753541599313964) (lf 135802102669479) (lf 135802102669479)) (node (lf 1630359) (lf 1103496267847827476) (lf 1630359) (lf 1630359)) (node (lf 14093884496544365527102) (lf 7305604289999667413014) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 837756402512576650) (lf 1026930675263766600) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 9371806279240076607646) (lf 9371981917422762115126) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15101305037) (lf 909834885123358788) (lf 15101305037) (lf 15101305037)) (node (lf 3211559) (lf 909828290805055524) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1204363) (lf 3244383) (lf 1204363) (lf 1204363)) (node (lf 127005875364007) (lf 7379535382582227583000) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175202411205714526218) (lf 8486457146985404858440) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 6778593321) (lf 828759097586614280) (lf 6778593321) (lf 6778593321))) (node (node (lf 112711552868493) (lf 918817895927611416) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228243495) (lf 102258876825640) (lf 4228243495) (lf 4228243495)) (node (lf 53331750363153) (lf 1103464381204840456) (lf 53331750363153) (lf 53331750363153)) (node (lf 1859795) (lf 7305703363693911605260) (lf 1859795) (lf 1859795))) (node (node (lf 204821) (lf 1035927979182309430) (lf 204821) (lf 204821)) (node (lf 136351858475160) (lf 8486457131592242069548) (lf 136351858475160) (lf 136351858475160)) (node (lf 2040009) (lf 1103489671180615706) (lf 2040009) (lf 2040009)) (node (lf 17249018081) (lf 7674611229068567592982) (lf 17249018081) (lf 17249018081))) (node (node (lf 2080595991) (lf 1026932871938015243) (lf 2080595991) (lf 2080595991)) (node (lf 8338874188302428700867) (lf 9150485882748046737466) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101321375) (lf 6493884492663606050824) (lf 15101321375) (lf 15101321375)) (node (lf 3244337) (lf 999900283486847014) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630814725) (lf 3285391) (lf 4630814725) (lf 4630814725)) (node (lf 1400875) (lf 1116976278525181976) (lf 1400875) (lf 1400875)) (node (lf 59928551710733) (lf 9371981927318366765128) (lf 59928551710733) (lf 59928551710733)) (node (lf 1957999) (lf 8191210127429340741640) (lf 1957999) (lf 1957999))) (node (node (lf 1187975) (lf 94567328481320) (lf 1187975) (lf 1187975)) (node (lf 11215841098488869093392) (lf 1026930672914726952) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14027399313) (lf 1103464381473275916) (lf 14027399313) (lf 14027399313)) (node (lf 2040055) (lf 8781325800401094754324) (lf 2040055) (lf 2040055))) (node (node (lf 87421443301523) (lf 1144016568389681163) (lf 87421443301523) (lf 87421443301523)) (node (lf 105015911211163) (lf 900819985864589366) (lf 105015911211163) (lf 105015911211163)) (node (lf 104576584825608357357961290) (lf 134702523793446) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3178765) (lf 7453376400973216923670) (lf 3178765) (lf 3178765))) (node (node (lf 204817) (lf 1035947767908483083) (lf 204817) (lf 204817)) (node (lf 125907840344261) (lf 9371954898024021098554) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101305041) (lf 7674512142180183867400) (lf 15101305041) (lf 15101305041)) (node (lf 3440955) (lf 891813893100847152) (lf 3440955) (lf 3440955)))) (node (node (node (lf 581639) (lf 3375485) (lf 581639) (lf 581639)) (node (lf 24741897609229) (lf 8412670144302153367576) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724033677) (lf 8265123246295321624660) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718383) (lf 6272559594774731063308) (lf 17114718383) (lf 17114718383))) (node (node (lf 139277) (lf 123154362794024) (lf 139277) (lf 139277)) (node (lf 20669939732) (lf 1035947767908483112) (lf 20669939732) (lf 20669939732)) (node (lf 1531274456545771588) (lf 1103496267310956556) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 1007725) (lf 828753600833699860) (lf 1007725) (lf 1007725))) (node (node (lf 84122774184073) (lf 125353654517824) (lf 84122774184073) (lf 84122774184073)) (node (lf 69823216705583) (lf 9150503894947532996662) (lf 69823216705583) (lf 69823216705583)) (node (lf 999919527894007962) (lf 1103490772168654896) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195163) (lf 8191210137324945391642) (lf 3195163) (lf 3195163))) (node (node (lf 11476983971) (lf 1117018059967332363) (lf 11476983971) (lf 11476983971)) (node (lf 12027736542807803314182) (lf 1035940071326974016) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 59930162274341) (lf 828747002958528520) (lf 59930162274341) (lf 59930162274341)) (node (lf 3211591) (lf 909835988728627270) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548883) (lf 3391829) (lf 548883) (lf 548883)) (node (lf 1026915284114751620) (lf 1143997876691861528) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490512069) (lf 1144040757645852736) (lf 13490512069) (lf 13490512069)) (node (lf 1108016365720846502) (lf 7305658325498614562824) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 352267) (lf 774702701744422923) (lf 352267) (lf 352267)) (node (lf 792728653582860428) (lf 1008900880973791272) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966989007) (lf 9150612004428334268512) (lf 14966989007) (lf 14966989007)) (node (lf 1007667) (lf 7305604284502109274124) (lf 1007667) (lf 1007667))) (node (node (lf 5570224147) (lf 837769590141796363) (lf 5570224147) (lf 5570224147)) (node (lf 105015642742935) (lf 1116987273641459756) (lf 105015642742935) (lf 105015642742935)) (node (lf 16577716423) (lf 1103472078725873686) (lf 16577716423) (lf 16577716423)) (node (lf 140204310388959) (lf 8781343815899115896854) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 221205) (lf 1117002666804314119) (lf 221205) (lf 221205)) (node (lf 4765294659) (lf 954865381221597242) (lf 4765294659) (lf 4765294659)) (node (lf 69825498701903) (lf 1103512763743715396) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326247) (lf 7453376408669798318116) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597587) (lf 3408225) (lf 1597587) (lf 1597587)) (node (lf 1035927981531652230) (lf 8264979098121896673304) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13893214411) (lf 8412697192288196706376) (lf 13893214411) (lf 13893214411)) (node (lf 16040878283) (lf 7453277314084833198088) (lf 16040878283) (lf 16040878283))) (node (node (lf 7527046280383705464964) (lf 981868290710913048) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702695) (lf 1144016568389681192) (lf 11879702695) (lf 11879702695)) (node (lf 12396644407632502259728) (lf 1103475376321282056) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2040053) (lf 7305766414088694906892) (lf 2040053) (lf 2040053))) (node (node (lf 117108257235077) (lf 102263910039610) (lf 117108257235077) (lf 117108257235077)) (node (lf 1531963) (lf 8412724198492798189612) (lf 1531963) (lf 1531963)) (node (lf 16711950549) (lf 1103475378200330276) (lf 16711950549) (lf 16711950549)) (node (lf 3252619) (lf 7674638250666331865110) (lf 3252619) (lf 3252619))) (node (node (lf 6375596055) (lf 981901273039798283) (lf 6375596055) (lf 6375596055)) (node (lf 55530505183301) (lf 9150503897146556252218) (lf 55530505183301) (lf 55530505183301)) (node (lf 14967070879) (lf 7305541231908302716936) (lf 14967070879) (lf 14967070879)) (node (lf 3375413) (lf 7674737338654227218470) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221568645) (lf 3359091) (lf 13221568645) (lf 13221568645)) (node (lf 11745468587) (lf 8043681219631762702360) (lf 11745468587) (lf 11745468587)) (node (lf 59928551661581) (lf 9150539935839179931724) (lf 59928551661581) (lf 59928551661581)) (node (lf 1648378493358686254) (lf 8191237149027105013768) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1302667) (lf 9060220968) (lf 1302667) (lf 1302667)) (node (lf 97318457409680) (lf 954875276826345512) (lf 97318457409680) (lf 97318457409680)) (node (lf 6107603027) (lf 1103472078054785036) (lf 6107603027) (lf 6107603027)) (node (lf 17114783927) (lf 828747003763834900) (lf 17114783927) (lf 17114783927))) (node (node (lf 10671562903) (lf 112155286831115) (lf 10671562903) (lf 10671562903)) (node (lf 855787295844155546) (lf 1026920777310011446) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 104576584825607806998102042) (lf 1103490771497566246) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3162383) (lf 7674755344256643710998) (lf 3162383) (lf 3162383))) (node (node (lf 794689) (lf 1026943869403299936) (lf 794689) (lf 794689)) (node (lf 125908377247941) (lf 9372062984415078187066) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504023779) (lf 6272568599774962565128) (lf 15504023779) (lf 15504023779)) (node (lf 3211583) (lf 7674737344151785357360) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1630343) (lf 3473789) (lf 1630343) (lf 1630343)) (node (lf 11068262641749675245580) (lf 8265123213309972791320) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 990906280989769868) (lf 8486511196778003169364) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 17114718383) (lf 7231790286609372577804) (lf 17114718383) (lf 17114718383))) (node (node (lf 3288473609) (lf 126452897726504) (lf 3288473609) (lf 3288473609)) (node (lf 34638307581975) (lf 1035951066443415592) (lf 34638307581975) (lf 34638307581975)) (node (lf 14295916741) (lf 1071933685383413772) (lf 14295916741) (lf 14295916741)) (node (lf 2105589) (lf 855785094202769428) (lf 2105589) (lf 2105589))) (node (node (lf 10268893321) (lf 136347495432199) (lf 10268893321) (lf 10268893321)) (node (lf 105015911309487) (lf 8486457137089800208438) (lf 105015911309487) (lf 105015911309487)) (node (lf 6241869901) (lf 134703329247300) (lf 6241869901) (lf 6241869901)) (node (lf 3326235) (lf 8781541976481743814682) (lf 3326235) (lf 3326235))) (node (node (lf 15235113123) (lf 1117019160485757030) (lf 15235113123) (lf 15235113123)) (node (lf 15503794375) (lf 1026937269984591936) (lf 15503794375) (lf 15503794375)) (node (lf 134155788370084) (lf 7453178234893030866952) (lf 134155788370084) (lf 134155788370084)) (node (lf 3342663) (lf 1071971072872398928) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 1138821) (lf 1138821)) (node (lf 56628540153895) (lf 6863008534118911098904) (lf 56628540153895) (lf 56628540153895)) (node (lf 13490512009) (lf 8265060189303468556360) (lf 13490512009) (lf 13490512009)) (node (lf 8121016421) (lf 8781397851398063046664) (lf 8121016421) (lf 8121016421))) (node (node (lf 1400971) (lf 837753102903230488) (lf 1400971) (lf 1400971)) (node (lf 1433647) (lf 100059853537320) (lf 1433647) (lf 1433647)) (node (lf 16040714443) (lf 9372063005305799114848) (lf 16040714443) (lf 16040714443)) (node (lf 13651140118577370775602) (lf 828752500785184780) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 14161191059) (lf 900819990092513334) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 8486403088396713525292) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568218308758) (lf 1103486372377247766) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1153061708850118846) (lf 7674584207470803320854) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 172045) (lf 1144024265575612488) (lf 172045) (lf 172045)) (node (lf 13624713411) (lf 1035930175722225722) (lf 13624713411) (lf 13624713411)) (node (lf 12913153249393756454942) (lf 1103496271471706186) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3309867) (lf 828755801064947750) (lf 3309867) (lf 3309867)))) (node (node (node (lf 872488965) (lf 3457381) (lf 872488965) (lf 872488965)) (node (lf 2751782949) (lf 9371783742546483036184) (lf 2751782949) (lf 2751782949)) (node (lf 14698537163) (lf 8412724213885960978504) (lf 14698537163) (lf 14698537163)) (node (lf 15973761226) (lf 891813890416492552) (lf 15973761226) (lf 15973761226))) (node (node (lf 385041) (lf 1008889885857349643) (lf 385041) (lf 385041)) (node (lf 12819226795) (lf 123151745286184) (lf 12819226795) (lf 12819226795)) (node (lf 14027448521) (lf 1103489669972656136) (lf 14027448521) (lf 14027448521)) (node (lf 8523817079) (lf 7674737324360576057356) (lf 8523817079) (lf 8523817079))) (node (node (lf 954846693886673028) (lf 981886979388424203) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11585104751532957843482) (lf 9372062976718496792620) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16711852185) (lf 1103486373316771876) (lf 16711852185) (lf 16711852185)) (node (lf 3547567) (lf 936849887629803542) (lf 3547567) (lf 3547567))) (node (node (lf 14966579355) (lf 1035944471588290644) (lf 14966579355) (lf 14966579355)) (node (lf 97926681079912863791333380) (lf 8486457139288823463994) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843297) (lf 5682263782215928414216) (lf 1843297) (lf 1843297)) (node (lf 3506485) (lf 8781650069469870669862) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11074183301) (lf 3375481) (lf 11074183301) (lf 11074183301)) (node (lf 11745452195) (lf 9150485864056349065240) (lf 11745452195) (lf 11745452195)) (node (lf 100344827939107644646129676) (lf 8412724216084984234060) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1958119) (lf 8191246156226359771144) (lf 1958119) (lf 1958119))) (node (node (lf 1433735) (lf 109960491499560) (lf 1433735) (lf 1433735)) (node (lf 3959873587) (lf 1117004865827602472) (lf 3959873587) (lf 3959873587)) (node (lf 14295916691) (lf 101164466003980) (lf 14295916691) (lf 14295916691)) (node (lf 2039929) (lf 7453178241490100633620) (lf 2039929) (lf 2039929))) (node (node (lf 12282159251) (lf 116557561364544) (lf 12282159251) (lf 12282159251)) (node (lf 12685099180) (lf 7527172402059630149686) (lf 12685099180) (lf 12685099180)) (node (lf 121510733373595) (lf 101166479269930) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293455) (lf 6493992588950267789338) (lf 3293455) (lf 3293455))) (node (node (lf 1335331) (lf 1035951066443415563) (lf 1335331) (lf 1335331)) (node (lf 8412670172896167502018) (lf 1008916274136809536) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892579) (lf 7453160220494521352200) (lf 1892579) (lf 1892579)) (node (lf 3350935) (lf 909831590682116158) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79791760533807327459983364) (lf 3383707) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11068532859376786243596) (lf 8486511163792654336024) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5436465227) (lf 9371972926716181774420) (lf 5436465227) (lf 5436465227)) (node (lf 16040730801) (lf 8191020978444014092300) (lf 16040730801) (lf 16040730801))) (node (node (lf 5436219409) (lf 139646432772107) (lf 5436219409) (lf 5436219409)) (node (lf 11437512780695877238806) (lf 1117018059967332392) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9003002017000365523092) (lf 738671711003901972) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007229) (lf 1071957876316946452) (lf 2007229) (lf 2007229))) (node (node (lf 12416393353) (lf 139646432968715) (lf 12416393353) (lf 12416393353)) (node (lf 140200551866527) (lf 8412697182392592056374) (lf 140200551866527) (lf 140200551866527)) (node (lf 794717) (lf 134705074077790) (lf 794717) (lf 794717)) (node (lf 3490077) (lf 6494019616045590200356) (lf 3490077) (lf 3490077))) (node (node (lf 6778298403) (lf 1144040758518464614) (lf 6778298403) (lf 6778298403)) (node (lf 1646665) (lf 1008926169741606976) (lf 1646665) (lf 1646665)) (node (lf 7449927751) (lf 6493992579054663139336) (lf 7449927751) (lf 7449927751)) (node (lf 3293515) (lf 7453376426261984362564) (lf 3293515) (lf 3293515)))))) (node (node (node (node (node (lf 155653) (lf 3178833) (lf 8191264204709729747014) (lf 155653)) (node (lf 88255274378863047984037892) (lf 900803493189976088) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120453641) (lf 1035951066443415616) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407143526567) (lf 7453223270889304653832) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7379382255801213173892) (lf 112159246352395) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 95119232770189) (lf 9371972893730832941080) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989323) (lf 9150593986731289870426) (lf 6375989323) (lf 6375989323)) (node (lf 140753461969072) (lf 7674521151578461880332) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 14026940553) (lf 900814492802809900) (lf 14026940553) (lf 14026940553)) (node (lf 105015777091735) (lf 8412535047308448284716) (lf 105015777091735) (lf 105015777091735)) (node (lf 2023647) (lf 1103489670777962516) (lf 2023647) (lf 2023647)) (node (lf 14093884496544902529118) (lf 8781541973183208931348) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 120407194820755) (lf 954873077803057163) (lf 120407194820755) (lf 120407194820755)) (node (lf 1144019321196298398) (lf 8486529194683838267446) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 14832853205) (lf 1103503967247908926) (lf 14832853205) (lf 14832853205)) (node (lf 3326241) (lf 7453277329477995986980) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1204359) (lf 3539291) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952419553286) (lf 9150404799263056248856) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 936859236700815496) (lf 8043735289215570313288) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 6912811049) (lf 7453250292487068925960) (lf 6912811049) (lf 6912811049))) (node (node (lf 81000834017446539126980612) (lf 900803497418096664) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3154468903) (lf 1035927976698888232) (lf 3154468903) (lf 3154468903)) (node (lf 53331750412365) (lf 134703328747588) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023651) (lf 7010510422517748121612) (lf 2023651) (lf 2023651))) (node (node (lf 14161240211) (lf 1008906378532012043) (lf 14161240211) (lf 14161240211)) (node (lf 136901614297241) (lf 9150503889449974857772) (lf 136901614297241) (lf 136901614297241)) (node (lf 1843401) (lf 1103512760656707606) (lf 1843401) (lf 1843401)) (node (lf 2105599) (lf 8781397859094644441110) (lf 2105599) (lf 2105599))) (node (node (lf 253975) (lf 981896874993221643) (lf 253975) (lf 253975)) (node (lf 15235342531) (lf 8265042167208377647162) (lf 15235342531) (lf 15235342531)) (node (lf 140202833862875) (lf 5682227753418909384712) (lf 140202833862875) (lf 140202833862875)) (node (lf 3522861) (lf 891813892429758502) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4630618117) (lf 3162479) (lf 4630618117) (lf 4630618117)) (node (lf 3288670245) (lf 1008889885857677336) (lf 3288670245) (lf 3288670245)) (node (lf 59928820162635) (lf 9150611991234194735176) (lf 59928820162635) (lf 59928820162635)) (node (lf 7315693645) (lf 7305766411889671651336) (lf 7315693645) (lf 7315693645))) (node (node (lf 647215) (lf 1116976279532273688) (lf 647215) (lf 647215)) (node (lf 1450033) (lf 918844280247222312) (lf 1450033) (lf 1450033)) (node (lf 123709085556881) (lf 1103512759717183496) (lf 123709085556881) (lf 123709085556881)) (node (lf 7986798647) (lf 7231799298206673846292) (lf 7986798647) (lf 7986798647))) (node (node (lf 10256524826167014998022) (lf 1035930178205564986) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 103916399583387) (lf 8412553067204515938358) (lf 103916399583387) (lf 103916399583387)) (node (lf 1117015867118911640) (lf 1103503965503078436) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 3260681) (lf 7453367393773962166294) (lf 3260681) (lf 3260681))) (node (node (lf 253977) (lf 1008926169741606923) (lf 253977) (lf 253977)) (node (lf 125907840311491) (lf 8412724206189379584058) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025212113) (lf 7231790284410349322248) (lf 123710025212113) (lf 123710025212113)) (node (lf 3522871) (lf 7674737340853250474026) (lf 3522871) (lf 3522871)))) (node (node (node (lf 73735) (lf 3539321) (lf 73735) (lf 73735)) (node (lf 26941055131685) (lf 9371864807339775852568) (lf 26941055131685) (lf 26941055131685)) (node (lf 121509793849541) (lf 9371972922318135263308) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040911055) (lf 5682263784414951669772) (lf 16040911055) (lf 16040911055))) (node (node (lf 7600842271574581133446) (lf 119852807553035) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12550824083) (lf 1117009263874179112) (lf 12550824083) (lf 12550824083)) (node (lf 14698569875) (lf 1103490769752735756) (lf 14698569875) (lf 14698569875)) (node (lf 1040507) (lf 7305649324896429572116) (lf 1040507) (lf 1040507))) (node (node (lf 13745439023113) (lf 123151745286155) (lf 13745439023113) (lf 13745439023113)) (node (lf 69823350956063) (lf 9150485880549023481910) (lf 69823350956063) (lf 69823350956063)) (node (lf 999920078253867162) (lf 134702523875376) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3277079) (lf 7305703371390492999706) (lf 3277079) (lf 3277079))) (node (node (lf 11476967587) (lf 1035953267681312868) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172896167501956) (lf 954875276826345536) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1876069) (lf 6125012661583527231496) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 936856486981271620) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286731) (lf 3293521) (lf 8191291228506517274698) (lf 286731)) (node (lf 125355869642914) (lf 1026904284635398168) (lf 125355869642914) (lf 125355869642914)) (node (lf 4899512329) (lf 1117018059967332416) (lf 4899512329) (lf 4899512329)) (node (lf 131407143297191) (lf 828753600028393480) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1138699) (lf 83565568262155) (lf 1138699) (lf 1138699)) (node (lf 103915728511117) (lf 94562295316520) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449862223) (lf 9371981937213971415130) (lf 7449862223) (lf 7449862223)) (node (lf 974899) (lf 828747003226963980) (lf 974899) (lf 974899))) (node (node (lf 1543675923) (lf 1035922479140667403) (lf 1543675923) (lf 1543675923)) (node (lf 105015642841255) (lf 900814488306450476) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023575) (lf 1103503964429336596) (lf 2023575) (lf 2023575)) (node (lf 141304358953199) (lf 7453178242589612261398) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 981871590588432522) (lf 1026930672914726923) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 4362592305) (lf 9372062982216054931510) (lf 4362592305) (lf 4362592305)) (node (lf 14832804045) (lf 1103496271069052996) (lf 14832804045) (lf 14832804045)) (node (lf 3227943) (lf 7305766427282834440228) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335435) (lf 3277151) (lf 1335435) (lf 1335435)) (node (lf 819750800901554310) (lf 7527109335172172431384) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12175256455500821782538) (lf 9150539933640156676168) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 8120770601) (lf 7010555456314998652936) (lf 8120770601) (lf 8120770601))) (node (node (lf 112711552835717) (lf 954846692946640920) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449468967) (lf 954865381221548072) (lf 7449468967) (lf 7449468967)) (node (lf 101553310987325458780586000) (lf 1103466580228128776) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859763) (lf 855785093665898508) (lf 1859763) (lf 1859763))) (node (node (lf 5704458261) (lf 1116992772475125814) (lf 5704458261) (lf 5704458261)) (node (lf 136351858475160) (lf 9150539918246993887276) (lf 136351858475160) (lf 136351858475160)) (node (lf 1646745) (lf 1103490770692259866) (lf 1646745) (lf 1646745)) (node (lf 2105569) (lf 8781415873493153955862) (lf 2105569) (lf 2105569))) (node (node (lf 4228112411) (lf 1035940071326973963) (lf 4228112411) (lf 4228112411)) (node (lf 1613893) (lf 9371846811632964010042) (lf 1613893) (lf 1613893)) (node (lf 140202833862863) (lf 828739306377019400) (lf 140202833862863) (lf 140202833862863)) (node (lf 3260721) (lf 1071957877524906022) (lf 3260721) (lf 3260721)))) (node (node (node (lf 9463472261) (lf 3309935) (lf 9463472261) (lf 9463472261)) (node (lf 90067113590792198824411146) (lf 1143997876692058136) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 51132727140421) (lf 9372062992111659581512) (lf 51132727140421) (lf 51132727140421)) (node (lf 69826438291535) (lf 7305793433487435923464) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1302673) (lf 100059182333963) (lf 1302673) (lf 1302673)) (node (lf 11215908654132681310224) (lf 1035937872303685672) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 15101206673) (lf 675616918174089228) (lf 15101206673) (lf 15101206673)) (node (lf 16712130743) (lf 6051225691885624573972) (lf 16712130743) (lf 16712130743))) (node (node (lf 100615582834835) (lf 1144016569262653498) (lf 100615582834835) (lf 100615582834835)) (node (lf 102816351084699) (lf 954863182198341686) (lf 102816351084699) (lf 102816351084699)) (node (lf 104576584825608357357961242) (lf 101166210834470) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3195149) (lf 7674737329858134196246) (lf 3195149) (lf 3195149))) (node (node (lf 532505) (lf 1117012562409111563) (lf 532505) (lf 532505)) (node (lf 112713432342661) (lf 9150611983537613340730) (lf 112713432342661) (lf 112713432342661)) (node (lf 17248821457) (lf 8191020976244990836744) (lf 17248821457) (lf 17248821457)) (node (lf 3506491) (lf 7305766433879904206896) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1122439) (lf 3391869) (lf 1122439) (lf 1122439)) (node (lf 59926403964941) (lf 8486457120597125791768) (lf 59926403964941) (lf 59926403964941)) (node (lf 121510062301325) (lf 9150566961834990714964) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114718439) (lf 6493920523659648335884) (lf 17114718439) (lf 17114718439))) (node (node (lf 3288473613) (lf 123151745089547) (lf 3288473613) (lf 3288473613)) (node (lf 169328146415636) (lf 1117012562409111592) (lf 169328146415636) (lf 169328146415636)) (node (lf 1531274456545771540) (lf 1103503963892465676) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 1007709) (lf 7305658332095684329492) (lf 1007709) (lf 1007709))) (node (node (lf 101715094462613) (lf 126452897726528) (lf 101715094462613) (lf 101715094462613)) (node (lf 96111964126363120197550110) (lf 8043735279319965663286) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1810525) (lf 891809491497566256) (lf 1810525) (lf 1810525)) (node (lf 3244315) (lf 7305793443383040573466) (lf 3244315) (lf 3244315))) (node (node (lf 12013854883) (lf 1117018061242564708) (lf 12013854883) (lf 12013854883)) (node (lf 12027736546106405347334) (lf 1117004865827602496) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 13134568224772871192612) (lf 7010456377123196321800) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3227975) (lf 936857586492899398) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548899) (lf 3424597) (lf 548899) (lf 548899)) (node (lf 125355869642884) (lf 7379472332187444281368) (lf 125355869642884) (lf 125355869642884)) (node (lf 110514274869385) (lf 1144050653250650176) (lf 110514274869385) (lf 110514274869385)) (node (lf 1108012517094375590) (lf 7453232278088559411208) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 614411) (lf 774702708119928856) (lf 614411) (lf 614411)) (node (lf 846773498580123788) (lf 1116987273641295912) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 16040730831) (lf 9371972933313251541088) (lf 16040730831) (lf 16040730831)) (node (lf 811091) (lf 6125057699778824273932) (lf 811091) (lf 811091))) (node (node (lf 10134659219) (lf 837769595577647158) (lf 10134659219) (lf 10134659219)) (node (lf 135802505322663) (lf 7527172396562072010796) (lf 135802505322663) (lf 135802505322663)) (node (lf 14966907031) (lf 1103473178237517846) (lf 14966907031) (lf 14966907031)) (node (lf 140204310388927) (lf 6493992586751244533782) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 221197) (lf 1117002667811340360) (lf 221197) (lf 221197)) (node (lf 5033730115) (lf 981886979388473402) (lf 5033730115) (lf 5033730115)) (node (lf 69825498701855) (lf 1103492972668338246) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162411) (lf 7674737337554715590692) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597603) (lf 3490145) (lf 1597603) (lf 1597603)) (node (lf 8486322024707295297670) (lf 8412553050711841521688) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410282221763) (lf 8486484168583169130568) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040878251) (lf 7674638242969750470664) (lf 16040878251) (lf 16040878251))) (node (node (lf 918828891648401546) (lf 981868287690473483) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12819243183) (lf 109955995140136) (lf 12819243183) (lf 12819243183)) (node (lf 12396644407632368042000) (lf 1103478674856214536) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2007269) (lf 7674701295563557027852) (lf 2007269) (lf 2007269))) (node (node (lf 83572884127876) (lf 900822189384204346) (lf 83572884127876) (lf 83572884127876)) (node (lf 34638576050203) (lf 9150593961442522431532) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101239449) (lf 1103478676735262756) (lf 15101239449) (lf 15101239449)) (node (lf 3260675) (lf 8781442895090918227990) (lf 3260675) (lf 3260675))) (node (node (lf 6375858207) (lf 1008922874092453972) (lf 6375858207) (lf 6375858207)) (node (lf 55531042054213) (lf 9371864826031473524794) (lf 55531042054213) (lf 55531042054213)) (node (lf 17114587343) (lf 7453115184498247565320) (lf 17114587343) (lf 17114587343)) (node (lf 3391797) (lf 8191246172719034187814) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10000375941) (lf 3424627) (lf 10000375941) (lf 10000375941)) (node (lf 102815948431523) (lf 8265042148516679974936) (lf 102815948431523) (lf 102815948431523)) (node (lf 100344827939109294114947140) (lf 9371900864724097204300) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1648386740299874350) (lf 8781532959386884407304) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1433739) (lf 4295294987) (lf 1433739) (lf 1433739)) (node (lf 1466419) (lf 1008918473160097832) (lf 1466419) (lf 1466419)) (node (lf 1745107) (lf 747674512212148236) (lf 1745107) (lf 1745107)) (node (lf 2023655) (lf 7010456383720266088468) (lf 2023655) (lf 2023655))) (node (node (lf 12282175639) (lf 116553870213127) (lf 12282175639) (lf 12282175639)) (node (lf 846779546229620890) (lf 1035927976698970166) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122610379350227) (lf 1103512761730449446) (lf 122610379350227) (lf 122610379350227)) (node (lf 3211535) (lf 8191264178321450680342) (lf 3211535) (lf 3211535))) (node (node (lf 6510092313) (lf 1026943867054456843) (lf 6510092313) (lf 6510092313)) (node (lf 117111747289221) (lf 918844280247222336) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876195) (lf 828744803935240200) (lf 1876195) (lf 1876195)) (node (lf 3244351) (lf 8781541988576371720240) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1122313) (lf 3506557) (lf 1122313) (lf 1122313)) (node (lf 11068532859376786292772) (lf 9150566928849641881624) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 990904631520952460) (lf 9150593983432754987092) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 140203773452495) (lf 7305577262904345001996) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5435957257) (lf 126453166161960) (lf 5435957257) (lf 5435957257)) (node (lf 65425170161687) (lf 1117015860944044072) (lf 65425170161687) (lf 65425170161687)) (node (lf 14295916693) (lf 1103464382010146836) (lf 14295916693) (lf 14295916693)) (node (lf 2105565) (lf 891813891221798932) (lf 2105565) (lf 2105565))) (node (node (lf 12416393367) (lf 136348502523968) (lf 12416393367) (lf 12416393367)) (node (lf 105015911309471) (lf 9150539923744552026166) (lf 105015911309471) (lf 105015911309471)) (node (lf 761947) (lf 134703463465030) (lf 761947) (lf 761947)) (node (lf 3375389) (lf 6494001601647080685604) (lf 3375389) (lf 3375389))) (node (node (lf 8338730055520019054755) (lf 1117019159478976523) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15503777987) (lf 1035944469373550656) (lf 15503777987) (lf 15503777987)) (node (lf 1099004218327990436) (lf 7674539163777948139528) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3195211) (lf 7453376422963449479230) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 1204357) (lf 1204357)) (node (lf 56628540203047) (lf 819738699360550936) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027399365) (lf 8412634141893413404744) (lf 14027399365) (lf 14027399365)) (node (lf 6913040457) (lf 6494019600652427411464) (lf 6913040457) (lf 6913040457))) (node (node (lf 1663115) (lf 83567178874887) (lf 1663115) (lf 1663115)) (node (lf 3288719403) (lf 900819985864507432) (lf 3288719403) (lf 3288719403)) (node (lf 14966972615) (lf 9150621013826612281444) (lf 14966972615) (lf 14966972615)) (node (lf 2023669) (lf 7453223273088327909388) (lf 2023669) (lf 2023669))) (node (node (lf 10403111059) (lf 918834384642424843) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925142) (lf 9150485875051465343020) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843413) (lf 1103489670912180246) (lf 1843413) (lf 1843413)) (node (lf 1153061708849987774) (lf 8781388851895389683734) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 761877) (lf 1144024264971190283) (lf 761877) (lf 761877)) (node (lf 14161584323) (lf 1116994970222854202) (lf 14161584323) (lf 14161584323)) (node (lf 12913288357932668928030) (lf 1103503968455868496) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3391789) (lf 828759099599880230) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1409359877) (lf 3506533) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663433) (lf 900803493190172696) (lf 26940786663433) (lf 26940786663433)) (node (lf 14698504387) (lf 8486511190180933402696) (lf 14698504387) (lf 14698504387)) (node (lf 15973761194) (lf 909828288926007304) (lf 15973761194) (lf 15973761194))) (node (node (lf 647185) (lf 1008889888743620632) (lf 647185) (lf 647185)) (node (lf 16040452267) (lf 125351036977192) (lf 16040452267) (lf 16040452267)) (node (lf 15101206735) (lf 1103490769484300296) (lf 15101206735) (lf 15101206735)) (node (lf 8121147495) (lf 8781541968785162420236) (lf 8121147495) (lf 8121147495))) (node (node (lf 116558232961156) (lf 1008908580441292858) (lf 116558232961156) (lf 116558232961156)) (node (lf 11585104749883086422042) (lf 837769590544482358) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 16711950537) (lf 1103489671851704356) (lf 16711950537) (lf 16711950537)) (node (lf 3383707) (lf 1071957876451164182) (lf 3383707) (lf 3383707))) (node (node (lf 12819095703) (lf 1035944469373550603) (lf 12819095703) (lf 12819095703)) (node (lf 97926681115943860034904068) (lf 9150539925943575281722) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 6510338141) (lf 6124985639985762959368) (lf 6510338141) (lf 6510338141)) (node (lf 3522869) (lf 7305703380186586021930) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13221666949) (lf 3408249) (lf 13221666949) (lf 13221666949)) (node (lf 12550791339) (lf 9371846792941266337816) (lf 12550791339) (lf 12550791339)) (node (lf 100344827939109294114897932) (lf 8486511192379956658252) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2089199) (lf 8781541966586139164680) (lf 2089199) (lf 2089199))) (node (node (lf 1695879) (lf 112155286634507) (lf 1695879) (lf 1695879)) (node (lf 12550856883) (lf 1144026463994478632) (lf 12550856883) (lf 12550856883)) (node (lf 1794259) (lf 1103486371706159116) (lf 1794259) (lf 1794259)) (node (lf 25233924214) (lf 7674539170375017906196) (lf 25233924214) (lf 25233924214))) (node (node (lf 12282224791) (lf 119852807749643) (lf 12282224791) (lf 12282224791)) (node (lf 1564735) (lf 7822320307239519846454) (lf 1564735) (lf 1564735)) (node (lf 122610245066955) (lf 1103489672254357546) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326223) (lf 7305649328194964455450) (lf 3326223) (lf 3326223))) (node (node (lf 2617548835) (lf 1117015861950873696) (lf 2617548835) (lf 2617548835)) (node (lf 7822338331541218279556) (lf 1026930672914726976) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15504007363) (lf 7674521149379438624776) (lf 15504007363) (lf 15504007363)) (node (lf 3375425) (lf 936853188446388286) (lf 3375425) (lf 3375425)))) (node (node (node (lf 79791760605864921497911300) (lf 3408255) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318390292645) (lf 9150593950447406153752) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465223) (lf 9371981933915436531796) (lf 5436465223) (lf 5436465223)) (node (lf 17248690353) (lf 8781316788803793485836) (lf 17248690353) (lf 17248690353))) (node (node (lf 9731940489) (lf 139647305891880) (lf 9731940489) (lf 9731940489)) (node (lf 105015777091763) (lf 1144039658134208552) (lf 105015777091763) (lf 105015777091763)) (node (lf 1827027) (lf 1103473178103300116) (lf 1827027) (lf 1827027)) (node (lf 1810621) (lf 7305793440084505690132) (lf 1810621) (lf 1810621))) (node (node (lf 828746454143238280) (lf 139647305891904) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 140200551833775) (lf 8486484158687564480566) (lf 140200551833775) (lf 140200551833775)) (node (lf 6241820749) (lf 134706147819630) (lf 6241820749) (lf 6241820749)) (node (lf 3522845) (lf 7453250307880231714852) (lf 3522845) (lf 3522845))) (node (node (lf 3020234789) (lf 1144050653250650123) (lf 3020234789) (lf 3020234789)) (node (lf 44535120453701) (lf 1026940568519524416) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927719) (lf 828752500516749320) (lf 7449927719) (lf 7449927719)) (node (lf 3342667) (lf 7674737355146901635140) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 286725) (lf 3211601) (lf 8781560015069509140550) (lf 286725)) (node (lf 125905692565667) (lf 918817891967893528) (lf 125905692565667) (lf 125905692565667)) (node (lf 4899528713) (lf 1117015860944044096) (lf 4899528713) (lf 4899528713)) (node (lf 127008828350631) (lf 7674584199774221926408) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 900799099506311300) (lf 116557292929035) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 103915460059277) (lf 9150620972045170425880) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449731147) (lf 9371954915616207143002) (lf 7449731147) (lf 7449731147)) (node (lf 17181573296) (lf 8781325796003048243212) (lf 17181573296) (lf 17181573296))) (node (node (lf 14027202705) (lf 954857684640038923) (lf 14027202705) (lf 14027202705)) (node (lf 135802505339063) (lf 9150404810258172526636) (lf 135802505339063) (lf 135802505339063)) (node (lf 1826967) (lf 882786899080019988) (lf 1826967) (lf 1826967)) (node (lf 14093884496544902529086) (lf 7674755343157132083220) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 120409073901723) (lf 981894679258415176) (lf 120409073901723) (lf 120409073901723)) (node (lf 1144019321196232862) (lf 9150611981338590085174) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 14832853197) (lf 1103490773510832196) (lf 14832853197) (lf 14832853197)) (node (lf 3195173) (lf 882806693040783396) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335431) (lf 3162463) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 9371765728147973521432) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 8265096218100487585864) (lf 1663051) (lf 1663051)) (node (lf 8121000009) (lf 7674611221371986198536) (lf 8121000009) (lf 8121000009))) (node (node (lf 95117487743109) (lf 900803493189845003) (lf 95117487743109) (lf 95117487743109)) (node (lf 4228243499) (lf 1116992771199516712) (lf 4228243499) (lf 4228243499)) (node (lf 53331750412361) (lf 1103458883646619656) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023635) (lf 7305658327697637818380) (lf 2023635) (lf 2023635))) (node (node (lf 7748434236364146507923) (lf 1026920777309929483) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416630936) (lf 8265096202707324796972) (lf 12416630936) (lf 12416630936)) (node (lf 2040033) (lf 1103472078994309146) (lf 2040033) (lf 2040033)) (node (lf 17249067233) (lf 7305676347593705472022) (lf 17249067233) (lf 17249067233))) (node (node (lf 516127) (lf 1008918473160097803) (lf 516127) (lf 516127)) (node (lf 14161633475) (lf 8412616119798322495546) (lf 14161633475) (lf 14161633475)) (node (lf 15101321423) (lf 6124949611188743929864) (lf 15101321423) (lf 15101321423)) (node (lf 3178801) (lf 909828290939273254) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483200005) (lf 3211631) (lf 2483200005) (lf 2483200005)) (node (lf 2751766537) (lf 1026904284635594776) (lf 2751766537) (lf 2751766537)) (node (lf 44535388921869) (lf 9371972920119112007752) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315693613) (lf 7453340364479616499720) (lf 7315693613) (lf 7315693613))) (node (node (lf 81605370723245044590002182) (lf 1116976278524854283) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 35737416605737) (lf 954873077803057192) (lf 35737416605737) (lf 35737416605737)) (node (lf 14027432081) (lf 1103463281961631756) (lf 14027432081) (lf 14027432081)) (node (lf 17114800375) (lf 7305586274501646270484) (lf 17114800375) (lf 17114800375))) (node (node (lf 10256632915856673923078) (lf 1116994970222805003) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 105015911276715) (lf 8486340043499488362550) (lf 105015911276715) (lf 105015911276715)) (node (lf 1794139) (lf 1103512761596231716) (lf 1794139) (lf 1794139)) (node (lf 3293449) (lf 7674728322658879438870) (lf 3293449) (lf 3293449))) (node (node (lf 532511) (lf 1008926172627337306) (lf 532511) (lf 532511)) (node (lf 125908377182403) (lf 8486511182484352008250) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101321425) (lf 7305577260705321746440) (lf 15101321425) (lf 15101321425)) (node (lf 3359035) (lf 8781541985277836836906) (lf 3359035) (lf 3359035)))) (node (node (node (lf 188423) (lf 3187075) (lf 188423) (lf 188423)) (node (lf 26941055131661) (lf 8043735262827291246616) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713566560397) (lf 9371981929517390020684) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911023) (lf 6051198665889813790732) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187857) (lf 119856096297000) (lf 1187857) (lf 1187857)) (node (lf 837769598262853778) (lf 1144030862041055272) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1744981) (lf 891789700288266252) (lf 1744981) (lf 1744981)) (node (lf 1007707) (lf 8781388850795878055956) (lf 1007707) (lf 1007707))) (node (node (lf 1677910025) (lf 123154631229504) (lf 1677910025) (lf 1677910025)) (node (lf 34638576148527) (lf 9371846809433940754486) (lf 34638576148527) (lf 34638576148527)) (node (lf 999920078253801626) (lf 1103486374122078256) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293463) (lf 855785094605422618) (lf 3293463) (lf 3293463))) (node (node (lf 12013838499) (lf 1035953265466703883) (lf 12013838499) (lf 12013838499)) (node (lf 12027628456416746422278) (lf 1008918473160097856) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 7315693605) (lf 6272586614173472079880) (lf 7315693605) (lf 7315693605)) (node (lf 3195205) (lf 999906881764573252) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548875) (lf 3342673) (lf 548875) (lf 548875)) (node (lf 1026915284114751620) (lf 1035911484024356888) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436416009) (lf 1144039658134208576) (lf 5436416009) (lf 5436416009)) (node (lf 135805189808295) (lf 7010510420318724866056) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 106507) (lf 83572212170776) (lf 106507) (lf 106507)) (node (lf 103915460010125) (lf 918828887084204072) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448523) (lf 9372063002007264231514) (lf 14027448523) (lf 14027448523)) (node (lf 1007715) (lf 7010456379322219577356) (lf 1007715) (lf 1007715))) (node (node (lf 5570207763) (lf 1035922481624170540) (lf 5570207763) (lf 5570207763)) (node (lf 105015642841239) (lf 954857684640202796) (lf 105015642841239) (lf 105015642841239)) (node (lf 14967005383) (lf 1103512760522489876) (lf 14967005383) (lf 14967005383)) (node (lf 141304358887647) (lf 7674539171474529533974) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 981886983952621706) (lf 1035937874518523976) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 175926223028272) (lf 900822184887844922) (lf 175926223028272) (lf 175926223028272)) (node (lf 1826911) (lf 1103503967650562116) (lf 1826911) (lf 1826911)) (node (lf 3260711) (lf 7305793448880598712356) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597579) (lf 3318163) (lf 1597579) (lf 1597579)) (node (lf 1035923583015338118) (lf 7822257240352062128152) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12175256455500754599946) (lf 9371900862525073948744) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1621351947657871400) (lf 7231916385199915925512) (lf 1621351947657871400) (lf 1621351947657871400))) (node (node (lf 774698310208405636) (lf 954846689523597323) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449600047) (lf 1008908577555300392) (lf 7449600047) (lf 7449600047)) (node (lf 12396576851988690042896) (lf 1103472077786349576) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1728691) (lf 891813890684928012) (lf 1728691) (lf 1728691))) (node (node (lf 5704458261) (lf 1144014370239397942) (lf 5704458261) (lf 5704458261)) (node (lf 136351858475160) (lf 9371900847131911159852) (lf 136351858475160) (lf 136351858475160)) (node (lf 2039961) (lf 1103496268250480666) (lf 2039961) (lf 2039961)) (node (lf 3187075) (lf 7305703369191469744150) (lf 3187075) (lf 3187075))) (node (node (lf 6375596059) (lf 1117004865827602443) (lf 6375596059) (lf 6375596059)) (node (lf 46734412128323) (lf 7822338323837052616762) (lf 46734412128323) (lf 46734412128323)) (node (lf 14967070927) (lf 7010393326728413020168) (lf 14967070927) (lf 14967070927)) (node (lf 3309873) (lf 7305766428382346068006) (lf 3309873) (lf 3309873)))) (node (node (node (lf 10000343173) (lf 3342703) (lf 10000343173) (lf 10000343173)) (node (lf 10994466657705893576714) (lf 7527172385566955733016) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 59928820162629) (lf 8265096220299510841420) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826438291503) (lf 7453367386077380771848) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1433745) (lf 100064886702120) (lf 1433745) (lf 1433745)) (node (lf 11879702701) (lf 1117002666804314152) (lf 11879702701) (lf 11879702701)) (node (lf 8265082710607389065360) (lf 1103466580496564236) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17114783975) (lf 6125012668180596998164) (lf 17114783975) (lf 17114783975))) (node (node (lf 10268893331) (lf 109960223064128) (lf 10268893331) (lf 10268893331)) (node (lf 855787295844221098) (lf 981884780365217846) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 104576584825608357357895706) (lf 1103489671985922086) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3244301) (lf 8191246163922941165590) (lf 3244301) (lf 3244301))) (node (node (lf 794649) (lf 1117012563684425818) (lf 794649) (lf 794649)) (node (lf 125908377215173) (lf 9371972912422530613306) (lf 125908377215173) (lf 125908377215173)) (node (lf 1153045214564942032) (lf 5682272789415183171592) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3522875) (lf 7305793455477668479024) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1237127) (lf 3416479) (lf 1237127) (lf 1237127)) (node (lf 26941055082509) (lf 9150539907251877609496) (lf 26941055082509) (lf 26941055082509)) (node (lf 990906280989769924) (lf 9371927890719907987540) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16040911023) (lf 828743704692031500) (lf 16040911023) (lf 16040911023))) (node (node (lf 5435957261) (lf 125351036780555) (lf 5435957261) (lf 5435957261)) (node (lf 20669825044) (lf 1144034160575987752) (lf 20669825044) (lf 20669825044)) (node (lf 12544200348022960848916) (lf 999876091345354764) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 893021) (lf 7231916391796985692180) (lf 893021) (lf 893021))) (node (node (lf 10268893333) (lf 126450682822667) (lf 10268893333) (lf 10268893333)) (node (lf 96114251527134608588390430) (lf 8265096208204882935862) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6510321755) (lf 1103503966308384816) (lf 6510321755) (lf 6510321755)) (node (lf 3277083) (lf 7453376403172240179226) (lf 3277083) (lf 3277083))) (node (node (lf 15235080355) (lf 1144039658134208523) (lf 15235080355) (lf 15235080355)) (node (lf 12027736546106338197510) (lf 981901273039798336) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 125909316706469) (lf 7231817306008113594376) (lf 125909316706469) (lf 125909316706469)) (node (lf 3260743) (lf 999907981276201030) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490133) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 8412490000317058220056) (lf 1368103) (lf 1368103)) (node (lf 14027399367) (lf 7822338331533634011208) (lf 14027399367) (lf 14027399367)) (node (lf 1108016365720617126) (lf 7674593206973476683784) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1155211) (lf 819738698689216523) (lf 1155211) (lf 1155211)) (node (lf 846771849111306380) (lf 1144008871808172072) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13893198023) (lf 9150621011627589025888) (lf 13893198023) (lf 13893198023)) (node (lf 811059) (lf 6272631652368769122316) (lf 811059) (lf 811059))) (node (node (lf 10403094675) (lf 100059853537291) (lf 10403094675) (lf 10403094675)) (node (lf 135802505322647) (lf 8265042159511796252716) (lf 135802505322647) (lf 135802505322647)) (node (lf 16577716375) (lf 1103475377260806166) (lf 16577716375) (lf 16577716375)) (node (lf 140203773386943) (lf 7305649325995941199894) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 761883) (lf 1117002668079775816) (lf 761883) (lf 761883)) (node (lf 5033746499) (lf 1008908577555349562) (lf 5033746499) (lf 5033746499)) (node (lf 69825364451407) (lf 1103496271203270726) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195179) (lf 8781541981979301953572) (lf 3195179) (lf 3195179)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786663461) (lf 8486340027006813945880) (lf 26940786663461) (lf 26940786663461)) (node (lf 13758980291) (lf 9150566955237920948296) (lf 13758980291) (lf 13758980291)) (node (lf 16040681643) (lf 855785093397463048) (lf 16040681643) (lf 16040681643))) (node (node (lf 918828891447050372) (lf 1008889885857349639) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16040468655) (lf 116553870213160) (lf 16040468655) (lf 16040468655)) (node (lf 123709085573325) (lf 134702523547656) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007253) (lf 7305793435686459179020) (lf 2007253) (lf 2007253))) (node (node (lf 954846693886673028) (lf 918836583665713163) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11585104751532957909034) (lf 9150611975841031946284) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16711852233) (lf 134702523777060) (lf 16711852233) (lf 16711852233)) (node (lf 3318163) (lf 855785094336987158) (lf 3318163) (lf 3318163))) (node (node (lf 10671579287) (lf 1026937272333533268) (lf 10671579287) (lf 10671579287)) (node (lf 55531042086981) (lf 8265096210403906191418) (lf 55531042086981) (lf 55531042086981)) (node (lf 17114587295) (lf 7674476113383164837896) (lf 17114587295) (lf 17114587295)) (node (lf 3424565) (lf 8781541983078813581350) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074117765) (lf 3506547) (lf 11074117765) (lf 11074117765)) (node (lf 11611234467) (lf 8412616101106624823320) (lf 11611234467) (lf 11611234467)) (node (lf 100344237589254090412032012) (lf 8265123241897275113548) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13503584176538181550126) (lf 7453376393276635529224) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1695883) (lf 9328656424) (lf 1695883) (lf 1695883)) (node (lf 450611) (lf 1026932871938015272) (lf 450611) (lf 450611)) (node (lf 14698586323) (lf 765688910721662988) (lf 14698586323) (lf 14698586323)) (node (lf 16577781943) (lf 7231817312605183361044) (lf 16577781943) (lf 16577781943))) (node (node (lf 100615985488019) (lf 116557292929088) (lf 100615985488019) (lf 100615985488019)) (node (lf 855786745484361882) (lf 1116992771199598646) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610379350219) (lf 1103478677137915946) (lf 122610379350219) (lf 122610379350219)) (node (lf 3244303) (lf 8781559988681230073878) (lf 3244303) (lf 3244303))) (node (node (lf 6510092305) (lf 1035951066443415559) (lf 6510092305) (lf 6510092305)) (node (lf 125907840311429) (lf 954873077803057216) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789635) (lf 7231799291609604079624) (lf 15369789635) (lf 15369789635)) (node (lf 3277119) (lf 882809992917844030) (lf 3277119) (lf 3277119)))) (node (node (node (lf 40134926082057) (lf 3539325) (lf 40134926082057) (lf 40134926082057)) (node (lf 11068532859376786292748) (lf 9371927857734559154200) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 990906280989720716) (lf 9371954912317672259668) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 17248936145) (lf 7453151215494289850380) (lf 17248936145) (lf 17248936145))) (node (node (lf 401425) (lf 136348502523944) (lf 401425) (lf 401425)) (node (lf 11437512784544503578662) (lf 1144037459110920232) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14832804037) (lf 1103466581033435156) (lf 14832804037) (lf 14832804037)) (node (lf 2105533) (lf 936849887495585812) (lf 2105533) (lf 2105533))) (node (node (lf 10268876937) (lf 136347495432203) (lf 10268876937) (lf 10268876937)) (node (lf 140200551866551) (lf 9371900852629469298742) (lf 140200551866551) (lf 140200551866551)) (node (lf 6510321749) (lf 134703731900490) (lf 6510321749) (lf 6510321749)) (node (lf 3391773) (lf 828753601907441700) (lf 3391773) (lf 3391773))) (node (node (lf 1351717) (lf 1117019160754192486) (lf 1351717) (lf 1351717)) (node (lf 15503843527) (lf 1117009263874179136) (lf 15503843527) (lf 15503843527)) (node (lf 134155788124324) (lf 6125057697579801018376) (lf 134155788124324) (lf 134155788124324)) (node (lf 3244363) (lf 7674737351848366751806) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1335429) (lf 3440987) (lf 1335429) (lf 1335429)) (node (lf 88858040197222780681601030) (lf 7379517368183718068248) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912455598217) (lf 8486421118188385828936) (lf 114912455598217) (lf 114912455598217)) (node (lf 6913040425) (lf 828755799051681800) (lf 6913040425) (lf 6913040425))) (node (node (lf 1155085) (lf 83571943931928) (lf 1155085) (lf 1155085)) (node (lf 3288719399) (lf 918834384642424872) (lf 3288719399) (lf 3288719399)) (node (lf 16040714439) (lf 9371981942711529554020) (lf 16040714439) (lf 16040714439)) (node (lf 2007267) (lf 8781388846397831544844) (lf 2007267) (lf 2007267))) (node (node (lf 12013723795) (lf 954863182198259723) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 9371846803936382615596) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1745097) (lf 1103492969447112726) (lf 1745097) (lf 1745097)) (node (lf 1153061708313116862) (lf 6494001593950499291158) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 1279072873453092876) (lf 1144024265844047944) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 15235326147) (lf 1144016568389730362) (lf 15235326147) (lf 15235326147)) (node (lf 12913288357382577569822) (lf 1103512764549021776) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3440941) (lf 7305703377987562766374) (lf 3440941) (lf 3440941)))) (node (node (node (lf 2483101701) (lf 3539301) (lf 2483101701) (lf 2483101701)) (node (lf 3288670247) (lf 918817891968090136) (lf 3288670247) (lf 3288670247)) (node (lf 8043708269824413548682) (lf 9150593976835685220424) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15973564586) (lf 936849886690279432) (lf 15973564586) (lf 15973564586))) (node (node (lf 385035) (lf 1026904286984699928) (lf 385035) (lf 385035)) (node (lf 12819226791) (lf 126450682822696) (lf 12819226791) (lf 12819226791)) (node (lf 14027432137) (lf 1103492968507588616) (lf 14027432137) (lf 14027432137)) (node (lf 8121147447) (lf 5682272796012252938260) (lf 8121147447) (lf 8121147447))) (node (node (lf 116558434312324) (lf 1026922976333217803) (lf 116558434312324) (lf 116558434312324)) (node (lf 105016045559979) (lf 7379535399074901999670) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101141145) (lf 1103490771363348516) (lf 15101141145) (lf 15101141145)) (node (lf 3178761) (lf 7305766419586253045782) (lf 3178761) (lf 3178761))) (node (node (lf 14966579351) (lf 1117009263874179083) (lf 14966579351) (lf 14966579351)) (node (lf 112713432342723) (lf 9371900854828492554298) (lf 112713432342723) (lf 112713432342723)) (node (lf 6510338129) (lf 6493920521460625080328) (lf 6510338129) (lf 6510338129)) (node (lf 3359031) (lf 891813892698193962) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221798021) (lf 3424633) (lf 13221798021) (lf 13221798021)) (node (lf 12550758563) (lf 7822338305145354944536) (lf 12550758563) (lf 12550758563)) (node (lf 114912724082885) (lf 9150593979034708475980) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958095) (lf 7674755336560062316552) (lf 1958095) (lf 1958095))) (node (node (lf 1433759) (lf 116557292929064) (lf 1433759) (lf 1433759)) (node (lf 12282388643) (lf 1008922871206674472) (lf 12282388643) (lf 12282388643)) (node (lf 1728707) (lf 855760903269236748) (lf 1728707) (lf 1728707)) (node (lf 16712130745) (lf 6125057704176870785044) (lf 16712130745) (lf 16712130745))) (node (node (lf 6715326495144419672198) (lf 119856096297024) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35738356244535) (lf 8265042165009354391606) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610245001371) (lf 1103490771766001706) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162391) (lf 828753601236353050) (lf 3162391) (lf 3162391))) (node (node (lf 2885984291) (lf 1117015860944044043) (lf 2885984291) (lf 2885984291)) (node (lf 8412634141899923931268) (lf 1035937872303685696) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504007331) (lf 8191029983444245594120) (lf 15504007331) (lf 15504007331)) (node (lf 3408193) (lf 999903583229689918) (lf 3408193) (lf 3408193)))) (node (node (node (lf 79791760605869319544422404) (lf 3441023) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 103915728511147) (lf 9371954879332323426328) (lf 103915728511147) (lf 103915728511147)) (node (lf 6376005711) (lf 9372062998708729348180) (lf 6376005711) (lf 6376005711)) (node (lf 17181819088) (lf 5682272791614206427148) (lf 17181819088) (lf 17181819088))) (node (node (lf 11879456909) (lf 819749693805658123) (lf 11879456909) (lf 11879456909)) (node (lf 101717107957927) (lf 1117019159478976552) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728711) (lf 1103475377126588436) (lf 1728711) (lf 1728711)) (node (lf 140753864720572) (lf 7453376399873705295892) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 1269787) (lf 918844284206678088) (lf 1269787) (lf 1269787)) (node (lf 140200551833759) (lf 8412724203990356328502) (lf 140200551833759) (lf 140200551833759)) (node (lf 761941) (lf 1103489673596534846) (lf 761941) (lf 761941)) (node (lf 3178785) (lf 828759099465662500) (lf 3178785) (lf 3178785))) (node (node (lf 55528357437477) (lf 1144050654123114616) (lf 55528357437477) (lf 55528357437477)) (node (lf 4899528773) (lf 1117012562409111616) (lf 4899528773) (lf 4899528773)) (node (lf 6912794663) (lf 7010501413119470108680) (lf 6912794663) (lf 6912794663)) (node (lf 3391821) (lf 8191246189211708604484) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 548869) (lf 3244369) (lf 8781587036667273412678) (lf 548869)) (node (lf 125905692565637) (lf 954846689523728408) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436416069) (lf 1144037459110920256) (lf 5436416069) (lf 5436416069)) (node (lf 135805726941383) (lf 6272640657369000624136) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 900803497552822404) (lf 126452897726475) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 103915728511141) (lf 9372062965723380514840) (lf 103915728511141) (lf 103915728511141)) (node (lf 6375989319) (lf 9150612001129799385178) (lf 6375989319) (lf 6375989319)) (node (lf 1007735) (lf 6125012663782550487052) (lf 1007735) (lf 1007735))) (node (node (lf 936845489248239752) (lf 1008900880973791243) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 101717107859607) (lf 9150422824656682041388) (lf 101717107859607) (lf 101717107859607)) (node (lf 2023623) (lf 1103492969312894996) (lf 2023623) (lf 2023623)) (node (lf 14093884496544902398014) (lf 7010456384819777716246) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 120409073868947) (lf 1008916276754251848) (lf 120409073868947) (lf 120409073868947)) (node (lf 1144019320927797406) (lf 9371972910223507357750) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15101305045) (lf 891820486613844036) (lf 15101305045) (lf 15101305045)) (node (lf 3162407) (lf 891813892295540772) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597575) (lf 3211615) (lf 1597575) (lf 1597575)) (node (lf 127005875298467) (lf 837753097870065688) (lf 127005875298467) (lf 127005875298467)) (node (lf 99739700883462732043010058) (lf 8412670170690432434248) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8120999977) (lf 8191120055436793167880) (lf 8120999977) (lf 8120999977))) (node (node (lf 112709673787525) (lf 900803497686532120) (lf 112709673787525) (lf 112709673787525)) (node (lf 7449468971) (lf 1144014369366392872) (lf 7449468971) (lf 7449468971)) (node (lf 53331750395977) (lf 1103463281693196296) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023603) (lf 828755799320117260) (lf 2023603) (lf 2023603))) (node (node (lf 1220629) (lf 1035927976698888203) (lf 1220629) (lf 1220629)) (node (lf 16644513974) (lf 8412670155297269645356) (lf 16644513974) (lf 16644513974)) (node (lf 1843353) (lf 134702523695130) (lf 1843353) (lf 1843353)) (node (lf 2105593) (lf 7453250300183650320406) (lf 2105593) (lf 2105593))) (node (node (lf 778271) (lf 1026932874287022156) (lf 778271) (lf 778271)) (node (lf 15235375299) (lf 8486403096093294919738) (lf 15235375299) (lf 15235375299)) (node (lf 17114603743) (lf 6272523563778688778248) (lf 17114603743) (lf 17114603743)) (node (lf 3211569) (lf 936849888703545382) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630683653) (lf 3244399) (lf 4630683653) (lf 4630683653)) (node (lf 3288670217) (lf 1035911484024553496) (lf 3288670217) (lf 3288670217)) (node (lf 42336231399437) (lf 9150620998433449492552) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315497005) (lf 7674701293364533772296) (lf 7315497005) (lf 7315497005))) (node (node (lf 1187979) (lf 1143997877296545816) (lf 1187979) (lf 1187979)) (node (lf 91880723694654925561987088) (lf 1008916274136809512) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 15101206729) (lf 666609718919331852) (lf 15101206729) (lf 15101206729)) (node (lf 16712130791) (lf 7674521155976508391444) (lf 16712130791) (lf 16712130791))) (node (node (lf 10256632915856606773254) (lf 1116994971498381370) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015911276699) (lf 9150422830154240180278) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909840411) (lf 1103478676869480486) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326217) (lf 8781532967083465801750) (lf 3326217) (lf 3326217))) (node (node (lf 794655) (lf 1026940568519524363) (lf 794655) (lf 794655)) (node (lf 117111747322053) (lf 9150593969139103825978) (lf 117111747322053) (lf 117111747322053)) (node (lf 141302345490641) (lf 7453151213295266594824) (lf 141302345490641) (lf 141302345490641)) (node (lf 3391803) (lf 855785096081817648) (lf 3391803) (lf 3391803)))) (node (node (node (lf 319495) (lf 3219847) (lf 319495) (lf 319495)) (node (lf 59926672416811) (lf 8265096191712208519192) (lf 59926672416811) (lf 59926672416811)) (node (lf 121510062301381) (lf 9372062994310682837068) (lf 121510062301381) (lf 121510062301381)) (node (lf 17114718415) (lf 6124985642184786214924) (lf 17114718415) (lf 17114718415))) (node (node (lf 1140957193) (lf 123151745089543) (lf 1140957193) (lf 1140957193)) (node (lf 20669939748) (lf 1008926169741606952) (lf 20669939748) (lf 20669939748)) (node (lf 46734814781461) (lf 1103492968776024076) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007675) (lf 6494001592850987663380) (lf 1007675) (lf 1007675))) (node (node (lf 1677893641) (lf 125351036977163) (lf 1677893641) (lf 1677893641)) (node (lf 69823216705591) (lf 8412634131997808754742) (lf 69823216705591) (lf 69823216705591)) (node (lf 990912328639266970) (lf 1103489672657010736) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326231) (lf 882806692369694746) (lf 3326231) (lf 3326231))) (node (node (lf 15235063971) (lf 1035953267949748324) (lf 15235063971) (lf 15235063971)) (node (lf 98531217785703672605851654) (lf 1026932871938015296) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6778560549) (lf 6493947543058389352456) (lf 6778560549) (lf 6778560549)) (node (lf 3162439) (lf 1071964475802632260) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 286739) (lf 3375445) (lf 286739) (lf 286739)) (node (lf 125355399856260) (lf 1116976278524985368) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912455614661) (lf 1117019159478976576) (lf 114912455614661) (lf 114912455614661)) (node (lf 1108016365720846534) (lf 7231871349203642138632) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 221195) (lf 774702707851493400) (lf 221195) (lf 221195)) (node (lf 846773498580123812) (lf 954857684640038952) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14027448519) (lf 8486529217773582450784) (lf 14027448519) (lf 14027448519)) (node (lf 1007699) (lf 7231817308207136849932) (lf 1007699) (lf 1007699))) (node (node (lf 1812127763) (lf 1116987273641295883) (lf 1812127763) (lf 1812127763)) (node (lf 100617327796375) (lf 1026915279751872556) (lf 100617327796375) (lf 100617327796375)) (node (lf 14161600663) (lf 1103466581167652886) (lf 14161600663) (lf 14161600663)) (node (lf 141304358887615) (lf 8191048005539336503318) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 981886983751221386) (lf 1035937872303685643) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1597507) (lf 918836583665762362) (lf 1597507) (lf 1597507)) (node (lf 69825498701915) (lf 999906877670932548) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309863) (lf 7674728330355460833316) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335443) (lf 3342687) (lf 1335443) (lf 1335443)) (node (lf 1035927981061849222) (lf 8043618169236979400728) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410416455883) (lf 8265123239698251857992) (lf 120410416455883) (lf 120410416455883)) (node (lf 1621361843262521384) (lf 7305703361494888349704) (lf 1621361843262521384) (lf 1621361843262521384))) (node (node (lf 918813498284261508) (lf 954846693215076376) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11879702699) (lf 1116994970222805032) (lf 11879702699) (lf 11879702699)) (node (lf 12396644407632502292496) (lf 1103473177297993736) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1108019663920054450) (lf 999900281742016524) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 696341) (lf 102258876825611) (lf 696341) (lf 696341)) (node (lf 16644513944) (lf 9150566939844758159404) (lf 16644513944) (lf 16644513944)) (node (lf 15101239497) (lf 1103473179177041956) (lf 15101239497) (lf 15101239497)) (node (lf 3195139) (lf 7453277321781414592534) (lf 3195139) (lf 3195139))) (node (node (lf 4228112407) (lf 1117004867103031372) (lf 4228112407) (lf 4228112407)) (node (lf 46734412161093) (lf 8265060181606887161914) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587355) (lf 7231754255613330292744) (lf 17114587355) (lf 17114587355)) (node (lf 3326257) (lf 7305793449980110340134) (lf 3326257) (lf 3326257)))) (node (node (node (lf 11074084997) (lf 3482023) (lf 11074084997) (lf 11074084997)) (node (lf 10994520702000933650442) (lf 7822320290746845429784) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 44535388872717) (lf 8412670172889455689804) (lf 44535388872717) (lf 44535388872717)) (node (lf 1648386740300070958) (lf 7674728314962298044424) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 1695889) (lf 102263909990440) (lf 1695889) (lf 1695889)) (node (lf 11879686289) (lf 1144024264971190312) (lf 11879686289) (lf 11879686289)) (node (lf 1728595) (lf 693631316683603980) (lf 1728595) (lf 1728595)) (node (lf 2089207) (lf 6272586620770541846548) (lf 2089207) (lf 2089207))) (node (node (lf 100615985504407) (lf 109960491499584) (lf 100615985504407) (lf 100615985504407)) (node (lf 855787295844221082) (lf 1008906378532094006) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 104576584816600607743361050) (lf 882796794684669990) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3326221) (lf 8781541974282720559126) (lf 3326221) (lf 3326221))) (node (node (lf 532497) (lf 1144034160575987723) (lf 532497) (lf 532497)) (node (lf 125907571875973) (lf 9371981919621785370682) (lf 125907571875973) (lf 125907571875973)) (node (lf 6913040483) (lf 6124994647185017716744) (lf 6913040483) (lf 6913040483)) (node (lf 3162431) (lf 7453376415266868084784) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1368199) (lf 3441021) (lf 1368199) (lf 1368199)) (node (lf 59926672416781) (lf 9371900836136794882072) (lf 59926672416781) (lf 59926672416781)) (node (lf 936861435992506508) (lf 8412724220483030745172) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17114718415) (lf 7010429357724455305228) (lf 17114718415) (lf 17114718415))) (node (node (lf 139273) (lf 125353654517800) (lf 139273) (lf 139273)) (node (lf 1499191) (lf 1026943867054456872) (lf 1499191) (lf 1499191)) (node (lf 1531274456545656852) (lf 1103512759985618956) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 208915397443676) (lf 7305703368091958116372) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 101715094462601) (lf 126453166161984) (lf 101715094462601) (lf 101715094462601)) (node (lf 96114251522628260181950494) (lf 8412670160794827784246) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6241869909) (lf 134702926594110) (lf 6241869909) (lf 6241869909)) (node (lf 3293467) (lf 7674737332057157451802) (lf 3293467) (lf 3293467))) (node (node (lf 12013887651) (lf 1144039659006836836) (lf 12013887651) (lf 12013887651)) (node (lf 127007486189767) (lf 1008922871206674496) (lf 127007486189767) (lf 127007486189767)) (node (lf 134155788370116) (lf 7305604282303086018568) (lf 134155788370116) (lf 134155788370116)) (node (lf 3293511) (lf 1071965575314260038) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1106053) (lf 3539285) (lf 1106053) (lf 1106053)) (node (lf 56628003282983) (lf 9150359763266782461976) (lf 56628003282983) (lf 56628003282983)) (node (lf 114912455614601) (lf 8043699260418551283784) (lf 114912455614601) (lf 114912455614601)) (node (lf 9076870067985174806694) (lf 8191102041038283653128) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1269899) (lf 837753097467133963) (lf 1269899) (lf 1269899)) (node (lf 846773498580074636) (lf 837769590141796392) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14966972619) (lf 9371981940512506298464) (lf 14966972619) (lf 14966972619)) (node (lf 679987) (lf 6493992581253686394892) (lf 679987) (lf 679987))) (node (node (lf 12013707411) (lf 100064886784054) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 8412616112101741101100) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16577519767) (lf 134702523662358) (lf 16577519767) (lf 16577519767)) (node (lf 1153061708850118878) (lf 7453223278585886048278) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 1812111373) (lf 1144024264971190279) (lf 1812111373) (lf 1812111373)) (node (lf 13356277955) (lf 1026922976333267002) (lf 13356277955) (lf 13356277955)) (node (lf 69825364451359) (lf 1103512763877933126) (lf 69825364451359) (lf 69825364451359)) (node (lf 3244331) (lf 8781587017975575740452) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1089541) (lf 3424613) (lf 1089541) (lf 1089541)) (node (lf 22542605918217) (lf 9150422813661565763608) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698520779) (lf 9371927884122838220872) (lf 14698520779) (lf 14698520779)) (node (lf 15235375275) (lf 882806691161735176) (lf 15235375275) (lf 15235375275))) (node (node (lf 253969) (lf 1008889888475185176) (lf 253969) (lf 253969)) (node (lf 11745452199) (lf 119852807749672) (lf 11745452199) (lf 11745452199)) (node (lf 14027448525) (lf 1103486371437723656) (lf 14027448525) (lf 14027448525)) (node (lf 2023543) (lf 7453376395475658784780) (lf 2023543) (lf 2023543))) (node (node (lf 116558434312338) (lf 954865384912748602) (lf 116558434312338) (lf 116558434312338)) (node (lf 11585104751532957909018) (lf 9371972904725949218860) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14295834777) (lf 101166076616740) (lf 14295834777) (lf 14295834777)) (node (lf 3350935) (lf 882806692101259286) (lf 3350935) (lf 3350935))) (node (node (lf 12819095707) (lf 1026937269984591883) (lf 12819095707) (lf 12819095707)) (node (lf 97926090784102505085681668) (lf 8412670162993851039802) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9371954918371161129118) (lf 8190984947447971807240) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3473717) (lf 8781587019075087368230) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13221601413) (lf 3252619) (lf 13221601413) (lf 13221601413)) (node (lf 12550774955) (lf 8486403077401597247512) (lf 12550774955) (lf 12550774955)) (node (lf 100344827939109294114947084) (lf 9150566957436944203852) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13503584176538181550126) (lf 7674737322161552801800) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1302663) (lf 109960223064104) (lf 1302663) (lf 1302663)) (node (lf 483379) (lf 1035940071326973992) (lf 483379) (lf 483379)) (node (lf 14295916739) (lf 134702523580428) (lf 14295916739) (lf 14295916739)) (node (lf 2023607) (lf 7305604288900155785236) (lf 2023607) (lf 2023607))) (node (node (lf 10671546515) (lf 116553870213131) (lf 10671546515) (lf 10671546515)) (node (lf 12685107373) (lf 1144014369366474806) (lf 12685107373) (lf 12685107373)) (node (lf 122610379350171) (lf 134702523826218) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260687) (lf 8781587010278994346006) (lf 3260687) (lf 3260687))) (node (node (lf 10625756967207314849808) (lf 1035951068658057312) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 125908377182341) (lf 981894675969933376) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789603) (lf 7305586267904576503816) (lf 15369789603) (lf 15369789603)) (node (lf 3309887) (lf 891817192172601406) (lf 3309887) (lf 3309887)))) (node (node (node (lf 79790579942186610048679940) (lf 3359103) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11068532857727317475340) (lf 8412724187497681911832) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1695823) (lf 9150611997831264501844) (lf 1695823) (lf 1695823)) (node (lf 17248936113) (lf 7674512144379207122956) (lf 17248936113) (lf 17248936113))) (node (node (lf 663569) (lf 136348770959400) (lf 663569) (lf 663569)) (node (lf 11437512784544503578646) (lf 1035953265466703912) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14295802005) (lf 1103472078591655956) (lf 14295802005) (lf 14295802005)) (node (lf 2007261) (lf 999900282278887444) (lf 2007261) (lf 2007261))) (node (node (lf 12416393365) (lf 136348770959424) (lf 12416393365) (lf 12416393365)) (node (lf 140200551866543) (lf 8265123229802647207990) (lf 140200551866543) (lf 140200551866543)) (node (lf 6510321741) (lf 134704134553680) (lf 6510321741) (lf 6510321741)) (node (lf 3440925) (lf 7453232293481722200100) (lf 3440925) (lf 3440925))) (node (node (lf 2751766563) (lf 1144040757645852683) (lf 2751766563) (lf 2751766563)) (node (lf 8486430125394151096454) (lf 1144030862041055296) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892455) (lf 6272631650169745866760) (lf 1892455) (lf 1892455)) (node (lf 3260747) (lf 8781541996272953114686) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1597573) (lf 3473755) (lf 1597573) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 7822239225953552613400) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490495625) (lf 9150503904843137646664) (lf 13490495625) (lf 13490495625)) (node (lf 8121016393) (lf 7231889363602151653384) (lf 8121016393) (lf 8121016393))) (node (node (lf 3020038157) (lf 83567178874891) (lf 3020038157) (lf 3020038157)) (node (lf 4228259887) (lf 1008906378532012072) (lf 4228259887) (lf 4228259887)) (node (lf 16040845519) (lf 9372063007504822370404) (lf 16040845519) (lf 16040845519)) (node (lf 2007251) (lf 6494001588452941152268) (lf 2007251) (lf 2007251))) (node (node (lf 14161207443) (lf 981884780365135883) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 8412634126500250615852) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2040021) (lf 1103496267982045206) (lf 2040021) (lf 2040021)) (node (lf 1148553160883421374) (lf 828753600967917590) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1302559) (lf 954875280248963148) (lf 1302559) (lf 1302559)) (node (lf 13624729795) (lf 7822320309438543102010) (lf 13624729795) (lf 13624729795)) (node (lf 15101321435) (lf 5460866824533992112136) (lf 15101321435) (lf 15101321435)) (node (lf 3457325) (lf 855785095410728998) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630585349) (lf 3309929) (lf 4630585349) (lf 4630585349)) (node (lf 2751782921) (lf 954846689523925016) (lf 2751782921) (lf 2751782921)) (node (lf 1679437) (lf 9371954905720602493000) (lf 1679437) (lf 1679437)) (node (lf 15168258218) (lf 999900281473581064) (lf 15168258218) (lf 15168258218))) (node (node (lf 385055) (lf 1026904284635267083) (lf 385055) (lf 385055)) (node (lf 16040452263) (lf 136347495432232) (lf 16040452263) (lf 16040452263)) (node (lf 114912724066449) (lf 1103496267042521096) (lf 114912724066449) (lf 114912724066449)) (node (lf 8523800679) (lf 6493929535256949604372) (lf 8523800679) (lf 8523800679))) (node (node (lf 1237015) (lf 1026922978950807610) (lf 1237015) (lf 1237015)) (node (lf 105016045559963) (lf 7822257256844736544822) (lf 105016045559963) (lf 105016045559963)) (node (lf 16711950489) (lf 1103492970386636836) (lf 16711950489) (lf 16711950489)) (node (lf 3211529) (lf 8191210135125922136086) (lf 3211529) (lf 3211529))) (node (node (lf 14966841503) (lf 1117009265149542484) (lf 14966841503) (lf 14966841503)) (node (lf 125907571876035) (lf 8265123232001670463546) (lf 125907571876035) (lf 125907571876035)) (node (lf 1585320401457348688) (lf 828743704423596040) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3408183) (lf 7305766430581369323562) (lf 3408183) (lf 3408183)))) (node (node (node (lf 7231862348606289805445) (lf 3449251) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 6862972516324592599178) (lf 8412634115505134338072) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121510062301387) (lf 9371954907919625748556) (lf 121510062301387) (lf 121510062301387)) (node (lf 1958063) (lf 8191264170624869285896) (lf 1958063) (lf 1958063))) (node (node (lf 1695903) (lf 116553870016523) (lf 1695903) (lf 1695903)) (node (lf 12282388627) (lf 1026937269984591912) (lf 12282388627) (lf 12282388627)) (node (lf 1728659) (lf 1103489670241091596) (lf 1728659) (lf 1728659)) (node (lf 17249018041) (lf 6493992585651732906004) (lf 17249018041) (lf 17249018041))) (node (node (lf 1253401) (lf 123151745286151) (lf 1253401) (lf 1253401)) (node (lf 69823350956091) (lf 8412616117599299239990) (lf 69823350956091) (lf 69823350956091)) (node (lf 120410684874907) (lf 1103503965905731626) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211543) (lf 7305658335394219212826) (lf 3211543) (lf 3211543))) (node (node (lf 2886000675) (lf 1117015862219309152) (lf 2886000675) (lf 2886000675)) (node (lf 8412670170696942895236) (lf 1117002666804314176) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1859779) (lf 8781325793804024987656) (lf 1859779) (lf 1859779)) (node (lf 3440961) (lf 891820490707484740) (lf 3440961) (lf 3440961)))) (node (node (node (lf 79791760605869320014209030) (lf 3539327) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 97318390292621) (lf 8486529178191163850776) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449747535) (lf 8412724223781565628506) (lf 7449747535) (lf 7449747535)) (node (lf 17181819056) (lf 7305586270103599759372) (lf 17181819056) (lf 17181819056))) (node (node (lf 14026940557) (lf 837764092583575563) (lf 14026940557) (lf 14026940557)) (node (lf 101717107957911) (lf 1144040757645852712) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728663) (lf 134702523645972) (lf 1728663) (lf 1728663)) (node (lf 2089087) (lf 7674737328758622568468) (lf 2089087) (lf 2089087))) (node (node (lf 6107389979) (lf 918844284475113544) (lf 6107389979) (lf 6107389979)) (node (lf 860289795624386718) (lf 8486511180285328752694) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 761933) (lf 1103490773108179006) (lf 761933) (lf 761933)) (node (lf 3244321) (lf 7010555471708161441828) (lf 3244321) (lf 3244321))) (node (node (lf 6778331173) (lf 774702701744554008) (lf 6778331173) (lf 6778331173)) (node (lf 40136939708425) (lf 1144034160575987776) (lf 40136939708425) (lf 40136939708425)) (node (lf 61029808136231) (lf 7231862342004387381256) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457357) (lf 8781541999571487998020) (lf 3457357) (lf 3457357)))))))
set_option maxRecDepth 524288 in
private def p37177 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28a0b4c3331226252c1b08930810305a4040475580c60314031875510ae1d848978140a2d7127428c51698122431289fd0b10e791d46062913f0ea1459e3b487e8a2cb0b041c2508d80b642328b1c3950859430e86180c4a1330a8c84c5161820a45728afc7e90fe7219c3f9515d81320abc071515b80c603143a888650e7a01ec0028212a2b30b3c07147eb818a1d443aa886510ae1cf43f58079000e0f923f3c7e710ca200c258515780de0ac40715155881212aa8a9c4c10d0945360d5808f2299454606780e105a1453e178878ea29b043c8a5c2f12189452601c80a28eb303143ac882d109619528a3c7410f2d44ae07884812255450e23c8063072a450a8a2c0632287100c1f3514181e2121c2fe912aa26f44dc062513f90ca200c256513d81fa1a1289dc06308060faa89cc4c501c544de3aa874100f51d6e3ad80c4a26b1c042ce51338e020dba0a1c06302ca050a898c0cb01ba0b42897c2ef045540ce2de9032a25b1d04403512b848e1014398c0630e6144a639a83eaa24f1d4406242138426087a54bc35f152d44960318237007a01da891c7410f5144860b280ef04760a743c7511f80c600fc2058078a23b0e2c165511b8b7a12c2850c7010ca91e3e03190d1105a1e3c10e800f000a4282868c0630e8a1d9486850c3a186088a88cc06302ca05123eac8490fa91df6062877d03ad445e866876a8f3320b43cc47f18fb21fc23c3c7870189445602a82832227078c10447538ea60312819c0c5096240cc3a85111856a19f2887c0fd05a142f60f090bca21b1d043a6424b8666092a847c06f211d42a60db90a8a2170244125510986be0e32883c87b0f8f21b43e35105a19a1dfa3a7c80d0fb21d3a881c0fd05120b42851c09501fa0a248515101856208aa87fc6ef10b621b4435508f8562423a40dc86d103543f68668796a1f70b0c87cc6490cfd217642f885ca1ef1d64062481190da20423edc2d705d11f161c687db0f8943d62608682a1e70b5c17350f188361a12877c2d906ce0cda43bc87910ee4202876c49301c543ae24f85b68e6f03ec39b50e983c20822873c06d03760c0c0ae50e385ae438a855c24d0f2b031485587948f2721943c9478b90ae1e2a3a0c8570e81437e033823b21bd43960328142a18b019486250e385ce41c419b50e190f21f123d3c7950f4e0b2286fc03b00ed1d2e433874aa047425c164473b8d321bbc81188508e0f1cec38350d58e764202864c8670f29430e864878aa183019c86a47878ea221943a44737812a430239ac7f1018a1cdc3ad472d8f0e1e3c39687350e7a1fbc86150dd8eaa0312398c0c50ea21d5439687310e7a1fac861d0c300f5436e06283e70eaa436642b87eaa1af1eb416450d583be087a869c39507d9434603b800302811e9e43387a6a19f026c24680e2a197432c06250c7a18e0312866c8570ec1432e3b090c990ae1d52863c75720920502862c0c50eaa1cc43b081468f5b1cd43d650c3800e0f9a3aec8650eb9430602580aca14f019485350bf80ca00f40778165212b01dc06290950e7942f615e806f060208aa3b6c8490ed942ee15c8384a13b42743c350b98352050285bc2bd063942d64328786a16701ac040476990ce1da2858c8650fcd42be06287550e621fac1f250ad818a1da4855c8670ea542a615983848efb42543be50a7821e429606287550e621d840a150a380aa02b23b1c76310921e32850c14100ee427e3ae909d90ca1cf284dc7350f1d084e3c780c50e6a1d62105c20b003a084a0c6c097031942660ef821ca12f03143d2909590ca1d42849c0cb019a0e22848c06f057a423e0f0822a810f01ac043508d89ee04e2845c06f057a07841165089819603341c25087803e42160198208a05f014481748698e0a1cee43b873b070721a43774381870603741c047c38e46198438c47398e721f0a838d0710f89420e0f581ed0d5d420635c9074a0ff216c3d9c86d0f6541f6161838ca0f7079c01a47db8e761f6a83cc6c10e0d1ef643c87bca0ef16fc408886d106141d63718706a0e721dc838c8790f61410e17487b58dde410c3da506f894219f2836c5850df9204e42f8812a0d71b1438c5069904220d43e55067901e206643c881890a7152c34c881d10be214a832c85f0f69418e15c825ea0c3161421b846ca0bf1c84370505d8d820d8417a505b803600c41ed505983ca078c1a9428183c60a0412f50578a261434092505580d604040405053822e04ca2e3c39f0b8d4146099802f041d413e1ab83528f9f21943e7504d80e21b4c1fb504b8fda41264248762926f02641a98936a08f035406d8034a08b1bbc41b904390be21ba0f3c1e503ce1aba820c67d0d0a0ad481fc49f01c540f62c48470a07711e4257482590ca209281cc58908e940de5888357173540d60358101010940ce43288028b8f026c24a843c8b87171c2e186fca053026c1cc9028a063123c038840f072e0fda817c06b02061074042502d80d6123c20b83f6a05701ac081841d010540a622e848d0879409e377838d10d621b43ee50258a921bbc40c902390f221a2810c1e904bd407e377879f109e21c280ec5890df9154637285950aa21214381501b8c16403280cc56d0a95405e42c901590f221da809c1230315404635e86da89b3135c26c8034a01f1b9c16c835d066940360f482b70465) (ReplayFast.packedGroup 6 0x48fe14f838b06d548f6359820ea47700fc0788247081601ea91cc5d90c7148de14f838b21ee1f5c1b5523581d648ce22380430ec148c601f83ff07ce48be89f8078a45b012c057522b8046062a914c5ad09b61582913c1b502360622912c1af05e20502911c4db0b02167c2b0522181da010c22780a2a1af435c3b2519984c646628a0c2a303be0ccc1789140a017108404447b78bc21eda800d00b08fa121c800500ba01611ec801521f8c02181c357521d81220a941998794a43716242365219880a17f403e9217a13a087a90ad19707b5484e24783f6a2834504127521183b64494907d09d0439483620c8082a41711f441a520980da06ec071520785660b42902c6cf0e4a169c38d513580b244d2901c66f0e2d48060b790e7003642ca8ffc5d30bdd47f632d863ca38b0a8c0ef809100ce471282ac16f20a947ee33d86fca3f3038426651f7837e0dfa8fac58b0df947ce1c382db06a547c615981bf10ad40fe0df903ea3df176431f51ed87220f928f5c65d01c547a602e83daa32306ec0369190a3cf465c1ef4315843e004c1f3430d862a0c3435751e5853a17ec328503f858240fa8f1c5d30c7d3fa62848fe8a3c30b5c19a51dfa1e641c419a51dd883e021a8edc2e70f6647663ee838ca3af123c26651d5872e0f6a8e9c8350eb61cf43f8807b000e0f928e8c6f50d09441688290e4a39f1e443f883e88f4f03d43d351cda33e093a8e5c715070d471687b909b0f3247128e4c2e3026546d68da837ea38f09943d351c5843a093c177919ea3871eb416551c183ce08428dfc07b237b427484c51bb8e8201ea8dcc49d072e0fda8aac1a922a946de3588328a28345043cb51b585821c5a8d9c5fd23630e441f351af8d9e1c5a8d6c11302b946ae0d4810f21c946a62638684a34f127407151a5897a1a128d1c71505820e1a3d3c29b0f4d411682285eaa17342643b190b8a3431d7485c519f86620dfa8cec0ff08d202c28cdc39707bd466614d81dd0f4f1e9c1265197873a0e6c357517980ee427c85c470f85821c3c1c351638e4a1b3c2d38716a2ab1cf43ae90e4a29b1ef43d85149809a42ca229c453100221ba8a2c78d2092051a8a0c78b213144d6089816b026544be0b290b8a25703fc05651278dae0c823e8d0c90fa1448636b8318863f43340a34317862e1a9c18f511d821e051a3aac06f0ea9428624590a0a23706b48534761811a1d82109c0670425430e03390c28e0f1b8c38350ef812644aa871c29d22811cb6034872ca17f068c85f424b8122092a86ac0f322a9434e23e911aa0f30a7c88e50518126458a80cc48b226924de154914c90f3120c86948758dc64352439c097126d21c602c905090db068c8bc486b80e244ba0a1c1a30285219e0d1912090cb11ec8a2485f811a4522427c6e721c5213637390ee90971b8c83c407b80c601ea03bc06300ed01f6031807c80f3018c03c407f80c601fa2a6c6e50a9915263728548843b019c10e40a3811a028a126c09104990606047818087d301a41f443e780d20f9a214c09308510f9603483e487db01a41f643eb80d20faa110c067044108960338224843f019c10f422380ce088a0a3c065028d05160328144828301940a044278126109a215c0930855093e048824e885b024c21647038dc61c0a19ac6e70669153e372854e8a971b942a548498dca406219dc6e706750ce63738338866f1b9c19b47058dc61c12384c6e30e11020603680808f83217c3e0483790be20da421c86d10d51ff643687fc8f3721b43cd477590da1dd241ac865224d1f8e43288428fc31f8c3f047cd8fc61f323ddc7e30f751e8e3f187a28ef71f8c3bd4833906a20ca410c8351041205641a8814900320d44004779906a1de23ffc84f0ffd20e642788388e6721e439947d98fb22132420c7d9108120be3ec882e901b1f64406482d905a212a41fc82d107d20ae424882a8f0321243c0472f90ce1cba3f2c8670fc91e1643387848ddf21d4377486f90e61bba435c86b0ddd215643886ee90a321bc377469990aa1a62399c8510d31005639980148e5f1cbc00a5195866606ac152836aa133019c84c50b9821e019485c519381f6012c859510180de4402831c09920c5417e358905ea0a70164829428181320a0221ec09b087902d604a80b48163025405845f18d6617c280dc06f203508ae037822a846701bc119422f80de08ba116c06f045908c6037823084bf026412f5021813240821fbc07107ed0576036815c810701ac041408980d60222057c095015d02b604a80ac8167025405945ef8d6617ba2fac6b30be917ce35985f289f31ad427c408580d60212370c6b10dc1404e04b90128317025c0c54189812e06220c7c097031d40d60279034a01b01bc8065191858243b28c7cdc7032e36ca3dbc5df00691e7e3db884f0f3d463611d911ca1bf03c486f518b853e03d41c582c6a31308d41645187900612ba8c2c5b72307136c2b351818cb61c76391871ca2ff43443ebc82d0fad1fee3ec87faa0ab013c82a4081809a02028bec4bd08d945ee2498470a2f3042c0b08140a2ef00c41f05175812e06e442b517382f241528b8c03307c1436e0f0820e8eaf100486d40c5818a1d5c424882b0b311e563ca824ea0570144815516f80d6013c042516d8eae0312897c105091e038a42bc1050f0f124407147618f0e)) (q (ReplayFast.packedGroup 6 0x248604a8099012e3a240cc8ece922f3d94489892112f624b41af891692f70d741b3897a924324847b2835b0de61b3c282871aa493120492452ff8ba21aba97ec295003200ac10752ef813602648fe4f6581a2034c1bf802902ba0254976816b25de025c7b252ed812a025c746d2ed1d192486489802901a205740b6817325fe00a4068815d02da4bd4490495d8d7a4bf2490c91312421af416c813f01a6034404a837f12ba0d7417b92ed066e1f1c3df52fba5f60bda97fc17f012a025c74581991da14bf617b86db25f71ce443152f985ae410a97bc58f0a954bd604d809723054bce01c8079221a217a489d2eb12254a169428850a5e311542744e8d9da6066474652ed8322064c73752eb805203440b9815c922724c448980d101a60dfc04a92ed25d64bbe0c98eaaa5db025c7b292eb83a20d741b0893b240a252a974c2b703d208b2973c40b048a179c56452e5a23e4b8e84f8140a5c30ac496c52df95be2b441d88ac4a5bb07bc0f886aea5b7024414d90f6a5b3078411652d789020e541f6915f08594b5624283950bfe0fb2969c5ff07d54b46049848310694b3e15481b321b94b360db834903114b2e35f8704a5930abc13d92c783c6097a4d3c04f010521de43b885893134aec071809706a525f64c4897d0766269a4c4c3b5075e2622962c445088239c287fd0ff202148be91783e4a58711ec2019245a48a0faa960c50107461c5c30083f6a57f016409c52bd8c1608ca95dc0990572038a95cd0291ce94ade085810f1cc5429603290a4a28f451c88552b383be442a952c05d00694a6e0ee826922151c963928716a52f12242fc83e6a52b0384067822d003a02124a0c4951281432e0d190cb02894a360db834905720dfa940c34920c549ae2ba85bf106220441fe84eea4bb146c29183da816303f405849f7a0ca1f7a4f9c3672022405c83a49e5902621f24ecc5870df9272636589bb8e4e1b8209ec115031104de09e801b026d09d613a89f324ba14944ec49ab85720e1a4c7c2bb050125061cf83f687c71dec0ce43d987b2007c1f1490b8e4e1bf2443c0ff01611ff61cc83da88af0b543dd82e688ab2054437427584ea216c9404275903611544f2888713ee023c04984570dda190c4d5827524d6161494689d884eb1f1c22b845513ca191448589410dda206c13a80930ffa272494b92951376263c37e812f1a0d4a5622b845513ca1f1c322890b12821ad437e898f8e5649744ec47fd910e27dc0478093249e4a2c4dd92a513b1115e44389f70dc6210c22b85731391115e94a89d90ffa11544f2857f0afa115c4d589bb20c20f1c312898ea52b15e444389f70dc6210a22ac45513b21cac940885b103611544ec926b0d661bf413a928110b61f1c40d845513b24a544d592b324d6216480a888713ee1ae4371808f01262504421890b098217342c687030a9a19244e4843725354ace93585730afa272495989baa56b135427c433986be0ce294ac57f2502216c94a881b08aa276493586b325454a563e3888713ee1b8c4a0929510851156940885b103609d43fe845513761dd42ba808f011a49c2944c6490e05115644389f7011e024c04692b525124a2c4e4858309f20eac1e683d1131e26ac2538454a56b15ac2b68577139226ac959c4d525630f4427c52ad82a64aa636b8518a5071b5c18d496d85aa0d8417b439b8d5217c42f7805d07360f6a13ad28304ea15f44dd4275910e27dc35c86db250615fc4d592a91392135435a856b0dda0234048885b10b21e6c3e39015255a1bf44a0890b04ea10dc4b652af87a217ca4b6d283255227242b5888713ee1ae42b0858d20ea0e2c4b652ada50615e439589d8a55710dc91152a98ae64a0a953c7c920ca1f6a952c6b525471cac37e52a184ae413a94fc58d0ac54a5e3219296a53b204c3e4529b8c8a279494cc5d30c714a5e21b89aaa52b191c48552938b0a10dc2b052918baa17ba947c6f50cf94a364e4928b8b1e1532944c08f0126133c26a854f13914a1e40e9285902613aa941c127011e0234940885b0eea0672940c88713ee49fe35c86daa4fb217427586890db5221e3918886a4f3175c2ea8034a4eb13542b0515989b6158a4a0c08f01220d5c4a04887a4ba27642d38886924f0b348ac48878cb6221c40e885d124e1c5a936c3570df9221e0478093110e133c93689c90ae6153a936c4db110d493e2b7924e910f49d44dd925d13b2169c9358887011615f493689c90ac649e425d84cb0d9e1c6c38b81b724f719a40715279a4ba276493585a70b99249e36886c5124e40444f952778cb61c5a93ad25d0a362762939c85d2021115e049808d094213044d5857f08ad49c6097819ca4df1b3c38d526da4ba27640478093249e146c4dd526b811e024c2b585810b0e272492789baa4d343843b952678d3a18ea932c2570c75498e410854ca4c31bbc34386daa4bf095c1a6525d83a225b292dc65b0cf9496632d87189283250492bc2d70675495687f86daa4a71f2442e86daa4a3124426580e2a49f13442a7524d80ce1fbc86c909b21ba002c10f524b8126121441a4f698036082279fc5850acd3c3e02b80ae86df0ccc1b74f079e0e06a479f4f079e1e3c1c0d88f689e1f06bc0d581b31e1d3cfe0d681ab1e7d49261ca8405248f0f9c922d13f00f5490e03288792096051a920c75d0e91) (q (ReplayFast.packedGroup 6 0xff471b53f990b64fde3d993189e033bfc038806b081a37124dcc9b900e201ac6e28f01081a3bfa9e7c07124d73b5c0c98e729e0322f44dc80711e0217144f1c96113b6187c4f149b9880a26e46e5c52512c126e6035806f1b76372c45e89b90a4e276c2fe89e38c4a275c4e8d3db13a126e603589e30b8a26e24f1c06b13c626e69db8dc8917b01ac2dc84a5117a25849358dc91b96278c035806f1b76372c0388dc507f2009c00b85210a060ff42fe8dc307be4e144dc49f18fda436482490dd001243924f1c3f901b60324266843f00d6150c2c592b109a613e422e8dc700d601bc6dd80711b8a4f3c2fe89e313e149ae2dc88bd00e201ac9358ffd1c714fd6324807100de17e49ea89f10c5623c29f9c3fd1c9d394e1fe8e52a79743641f6526ba79605dc1fc806b117a12940378e0b004e005c1fe85fd1c6e13dc1ef93db137349ac4dc53e98ba217c24f1c61f0c4a278a9e9c177065d3ff60bb93ca91eb492c39e48c18552453a45ec8f527d2230403883f912c201b4205840527a605dc7fe8f410a0605949c288bc918323d49f4840508160fe44b0807100da4f4c0bb8f4102ca230c30f88c091eb101447a53f18f660bb29e7c3950902036c06b85f70c2a16dc2a293cf07d923d61fc896100e201bc0368027002e3bac762840b047e3bec47a88f127b60f7c2908165117b230c31288bc91eb187c47a53ef80e201bc77586490bf64f5447853ed834639829f4c07127d24fae2028ef2a7d30fe44b0807127d2150c27b840b080a3f7a9f4c52127c94f9e1438208a7cb008c00b813a894b01c40358401094a4f8e2068e38a7c33ef41328fc89d2306640c88e90a7bf1d740a053dd8d661bf2958c4d30b164ac29edc6d327094f5e35c8702a7ab1b4c2ec86169cb310dc31c44a5881a1292254c2f10552432a252c40100d601c472c93d7094a12a49ea815f02ee3714035807100da375c0d1810b00de384406c80d7214a0aac15182a91cb638847218715070a0d249ecc1911bdd4f5e03580710126023c72a8def0aba48aa9eac3f912c201c4200806b0a8601b46eb84a7080e392c9e98dc502c2230c454862507a222f29e9c17709ee150a30ac6cd0c294f460e8896aa79f457c21353cd86be42029e5c023002e04ca9e4c395084d429e0d490a6a457035c91553c790b64f163d982e6a78707fc87953c185e2431a9dfd3bb277b367c0c98db8a77706640c88da2a77301c403584011c714ede038806b080237129ced05f2739491e0098005248d4ed6038806d00d610046eb53b38e4e4cba9d8c43f07c14ebe03893af0806102477d53af80e201ac6e283fb1b854e96036806b27494eb62b68706a7571cf485883e4a75304b427751db85aa476a918c39124614e9e89182c8a74b4e8c6df806d00d6374e0b08dd2a74705940b38ec0a28b451411253a19bb605846e4539f8046005c09c4fb981b6032483684cc9f674e7c7d985f91f714e7e2fe85fb20114e7606c80d700de01b418b86cb063a0b6c1c2539b86c2212c9ccc38d0fc221fa9cbc9871146074c4a6539582ca059c763461580e201bc330861492c314b44b081cb03a222da4b0c961039a22729c9c23d1bf14e4609487daa71f09ec168535182524d426decdbd047e3b9a9c6cecf0fb5417e362905ea71708ec11b8f7ca713084c9c3c01307d94e16038806f27071744309492d8df224b29c0c7430fda100c1f2800700f14dfe31a86370c1d48fe0d2923ea6fb427c0a2537b853a084a396c72d043d4de60ed93778556087a8ddd1bb100d4dd602580fb0105477602891dca08f411c1fb5373893a0fda901c72324054dc62ec860ea6df11949b6c39908794dae3688718a6d30a8407590dca6cf420c11553658a8e0602899c1b3055a44ca88ec1a922394d8e03281b121ed4d8626e83a70d5d4d7e2ae85c6a6bb0a8c112535b835e051a9acc585085e48a29abc0fb01094d563ec8650a62b4c54328535387ae01642f94a69825204bc5345351825e22aa429c5730dca0b640bf8852a69f19843668716a69b134c9a5c6d70d5d4d260268086a6031a243459300a68f136c2b089410a31139e34984e70bd5263e2e991e3131e18e29a2c43708e54d0e2e885eea683200441d47fd8be217bc02e87fca67f174c128863a88b721543ff845aa67b0efc1e78034a2ef006c8bb533b8c8a07f41628278a673015c05a51ef813602648f753379c163e841ff8fa2a66b1744999c3f10c25485e90b807aa66315e492a532f8d921b823e1c6cd0f854cb6069932b805608aa983c589260d4ca610082ea8d331a64993c81509d14c9632c867e9da33b440c98e6ca60b16049825323a20a075a990c2e9263f1eec43186daa63b025400c80990056083c14a531b812a0264149531985aa0ba298bc4850eb14c5641690f6a627064c7325311a62223bc30c88f2a623188431389e687c70f8c377530f8f6a43ca986c85b0f6643ca985c92106664bb2984c1fb040223ba983c09b012a130423853058136025c2d18564924324840c98921012a02640c88e68a4fb15d44378851102a49f2981c4d109d53a2604d80970b063a22457c129025e22ba980c4eb1ecb0ba4767c7bb102d3a2626a856692f700640158208922f00e403b49139eca245c489802901a20574296897a9d0f025404b8ecd03323a1a4bdc92b06ba25da496d23d0529) (ReplayFast.packedGroup 6 0x68c0af888f021603240308023002e0fec23d84a51ffa0e2c72081911bda4b3470f8091033222dc9d7843f015d3ff607a81a326453ee6035802303224b346f9467b851a3d04447867b279d37166e286549ec301bc03593b71c1d19ee1fc80db019201ac7fd867b1ec21bec2e48fb9099a48ac23593ba9ec301ac7fd91fb1ec2035c035802305160d5c0c493ba9ff70ff465c4ff981b603240138017099a14cc1ed4e9f83323a7a46ec12f11b93f2e03593ba9f5f11846d74f6b853a3d7e07a90a49eb701ac7a08f5b277238f27adc28d00d63d6c7a093fa9eb7223c0358f411d4a06646d54f41880a0a3279ec1a31e13042c8724eef83624392752c0c9002e11a40574e21881610347fd44a58b721292146c28d1c42223c0b380ef01ae0324038806f00da008c00b819903223bbc7d88f4b1d723dbc0d180ad031209841988ea5214609fc7c98fc3224a076c15191469d4b008c06b8189066201b40388f4b00de3ec47e88ea521be08ec8a7873d1fea1e4c96692b31f853bbe2068e209d6b16142384ea580e2008c14e82a905463f2c9668fba91eb036406b833f06fd1dfe06b80c90046005ca0180ac851b035c038806d00460a340d181a1034a3c2479e88c7051a068c710888f1eb601b403883f901b60324266840b1e8211a40cc8e7e851b388444783f901b6035c064807100461dfc266828d1d4a23d47778eb50b0a062c7484eb582ce03bc01d807100c21bf48fd8675081608fc03b873d03323aa475d8eb5053a11749258eb69ddf01c40cc8ce291eb036c06483f9099a01c4234846108d623d4695c40b1b0923d60b380ef007601c403086fd0cea34ac155840b047e3fe447a80769d4b036c06483f9099a3884038888f00de0664752846908163eba146c28d111e01c40378eef03323a92777c28d1c42223c11f816701de00ec038806d00ee1cf43ae81991cfe042c0a1428d81b603241fc877f099a3884447846908c20a32695c40b1ffd1dfe06480171a563bbc3bf4f018b923c023bfce21111e059c077803b0efe1d0403b81991ebd3d8606c80c905a13d7e038806f047e3a92695c5b91c42223c0b380ef01b2035c06480710046075c0cc8d2b1d2206247ad8357067e3ac41c582d11d513d6e06b802300e2223c7108d2b1d22062c2c0819900e2338c7804d2b8322035c0648023002e02bc2c4846908c20a346959223031534ae0388d2b1e010a360648017015a06440b380ef0076035c038806f00da01840118285051a0d5c0c48f6d1eb63d847b58f5f1e120e4c892810b1b921cfa710c06b00e2223c0cc8e211b6112962de84a49c4301ac038806d1bae068c085816121ca1d943d680c9002e02b4130939f1ffa38829cfc06b00e201b46eb81a302160584872875f219201bc70880d700460a8c0ef910b066206249ec4ffd8192005c056826100de01c40358e111ca609fc7008e2f046a0a7407a82c89ca7032400b82830159372604881df0e5d371637f8386918f0cfc0c448bd8d5213e2447c07100d622f444788c71b923ff46e2806f00da01ac24383fd1b86383c6ea817703624fac7168679273e394c28f93f4a7d717f411e829d01ea49341f6800d00264dea9f2c58b09a613e27fec8c7111e01c403593fb1c713726463888f00e201ac6e48e391c6e0fec71e4dc9911e231c7fe8dc8a79f01c40358efb1c96101c72b53b787f638529d7cdb507f636ba719ce2d07f638ca6e2cffd1b893c062e586fc9df710049f9497d87f225f26e4c06b275e372277ac3fd1ba93bbe26080ae918f102c4634eeb85e2219a762c6d30a3137a613680a2918f01c444784051fbe3ff477d48a98b3220bc3b3488f911e22a4202806b07f2009c00b83db09ee036c06493b71b92497426648a99bd2008c00b93fd115222f44478405118d371e3f98428918f01ac21f848701ae01bc03080231b9236ec22e8dc7072a17f443c87e90fe6109c2a28547031636e2454c401111f01c444788a91e0122de3ad880d095d22c6417859891534ffc6f4488f9bd20fe445893ff0b9201c4035899f0b961bf406b80c900da009c01180171b8a3b140b284c1015e0f6c7398533279e22a40c480a106ae223a458c3f900e237a445e858d01b6032403684cd08ce11749ff8ec51dfa06c42418eeb09e21584290807100da3b140358dc50b1a14640b286cf116222dc2c788c69dd701c406d80c9099a4ffc2348e7300da119c013801707be3bac36e9385268e48ac9e74eeb80d601c46e2808d00da3b140378eeb00c2150c0af940b1dde19e4781823f27dd37a60388ef51bd2503a779c7bb05d937a677983f91dea22f4202806b004e005c1ed845d1c7610fc1ca806b00de382c24380d700c2008c2fe88790fd21fcc21385450a8e062c6f44ef580d601c427b93eb1b7d3bce038806b27ca13dc6df8ef308063bd29f2c06b28224f942028e3ca7cb5044035840327ca36faa08c071281f4f94779540d8d5a1a9c28c507fa0fe0ba2a05c0f104760a74a04c835214a1cf40018076a80f077c10950c185464302908c237242150161778386a8070d5c0c45401888e109a981c0410ec126d611a937a933f009c00b86b50d660f7a4bec97d133e0ec44da49b98ade4c0a45ec8bd280226e298fd31f0fb54ffe27b93fea803146c9f253ff82ee4e7a9fec4f702ee04d24f1c69705d122f645e89e2a7f7)))) (q (q (ReplayFast.packedGroup 6 0x511e315861f15ed51160e881cb14ed4fc69f886daa887037c1c354418d1241d2a1fc6cf0d5d4eee39093baa87b009c4c9494d804e2532a1dc1b7070950e60818084a86f1ac439486fca86b0cbc69a54338d820d843825431a0e24782a17c6e725f150b640a883aa8570e9c1cc85eea85307c40f185f0a84f0f249a15425836a046c0c554238db6216c3d98811276d50862968136a83f1154276541d8d8e183aa0dd06505d950663d882e6a7e34fc442d5417806a0b8ca0ac4df0d5d504e3548518a8231aa40ac8124a81f137c092540b80ba083a40ed0651039242e358890aa807007c10753ff8e5617329fed25720e243ca43bc8770db54fe69fc9010a0ff41fc8084ef987aa081c2f94ef79de23be43808ef6a7f71f249fad06505d14fce8329318a7df04bc17452538d72494a865c06521954ee635193b8a7d70d7c42753d9839a29129e8c41f02f54f3e09793c189de3b3c1764981804e26029ddc6c50e354ee62e89346a76f278c27543e3825e0f8a9dac6e30d724952960c507258127ce36089f2a43308fc90c521d835648729c0c0f327014da60469368a75f03e416552cf80ce4b3a961c0f32585490e0d8924286df0a941b74de9808237a277dc4051df54d960d69364a68b16149a2534d8d6a4d32969c48925a54a2e2b6928aa3531cac8d4424b854a092a869c0f721a541e607a9078a73f120482850198366406243cc06910f144560f591149c3711e470d4df9837237e2252c1b909494af615f92bca6ef0d84425535d837e468a436c06510d9217e073885ea69f1c8c9a7535780964d5a835c72120d5408615b9020a64715fc4d252b38bfe1cb28ddd1bb21a54a06047809124ad491e24f82bb01c538c67188e0304763e0a718c235046e38c2916c6e30dca273a915c6a70699462e0f0822aa29f26844d285311359451e1588230a22f00bc00d820e8fd71fac000800d245d445617e822ea20b07841174ffd906a3fee00683e48443491c1104ff98d56184a7e5c5d30be13ee60b288c09f5f03c43964f6ba13e01e27b0c26323151cb6923872c9ebf127c0df87150b6d3d6e0ef935c9e8316bc8ac4ef580b204ea752c6d50ba2183a729c12f184d39461da83b31585393e0b8842126e938ce07d922c841b078c1064e2d89aa158a715c1b90279386e1c98441084d37e624b855d0b6d372608d90e69b8f177c21a86389b6b007c0994daf8da6183a6d4c1bb070d26d612b828e92fb0ac4116488fa22e0602442c0570159220e86c83e48e770b5439d428d8bfe4dda013c28d080a009c447806d00d62214035802700da0a34441806b00da3a9477a488583323682441d3b51bb522062c584f88cf715bc26884e8804f009c7ad832f004e147c9a8888e81b71c0c80b86da80c3076c4da4027851a223c7a08061004e10040cc815f021601bc03580db1d4a36cc6d28093090219ec7198da88cf70fe47fc806b00de3a946d280710cf213042fe93d527a2275a06dc15f021601bc0358e5d1c2a12041ca81a321ca1d9c3f885fd07d9009e03083f9004e005c06d852107b5172632c93d481b70fe403080db111e11940cc8f41051a01ac2008db4894b15740c540db88ba3fe2030cf411eb6223c14683f901b60324035867b094a01842e484cd08c20ff46d7477f8d3e1a6c28c45c982be1dfc2e4810b0b8a14cc441888512fa22043598f00910b01ac2308885090e06646db488580d6221447ac1991b512216085806f00d606646d288851b6d22060648017015e2202441c1a300de01ac7078e2d1ca20a7407a84872149220606d8027087a1be44be8fcb0ba623d42af830505f61aba2e4c3fd02160fe406d80c900d638b472081a301ea0e2c88281d70b7206647d784cc80c30a347a084a50efe19ec0af888f021601bc03580610b92220424083951106383c7168e41053a068c07a93c09107011c085806f00d601840d188831c56382491282f105521d7c863872f1b9203a40ed8e1b1b5244546fc4883821601bc03588831c1a0a7c4634883821638ca440c06b110517261468f41094a1dfc0af888f021601bc0358061004a17247098e4d03460e440238ffd0e5e37240ed8e231c06220494081911be1220614181991b6517261468f41111e036406b80c900c2005c24083950b922204057843f1c9e0dfc1778dc70ebe21b2727c0c9002e0d5c0564e3383463daa463c1a31ebd220606b8023118e3f2a2e5c2090be517261468f41094a1dfc33d815f111e0fe406d80c900d622042e484cd08e6161491593ba8b9317242e585331c661bf26d7c1991b5d38ce03586b3197211cc4be48818902042c037806b110217147808cc1195e32cc442c1b11ed5220624083f901b60324266846b01b2035c037806b07fa3fec7078e2d0dfa17f40d180f5047a0a74391940521851dfe440809300d61dfc230888387fa39323bfc77f07f2036c064806b099a220c2998f01110a0ebc65c4881811a01ac1fe8dae8eff023c046809101ae01ac011877f1b46369c1a181888eff023c04980c900d6005c3bf80af08c237c2252c28d1e823d84035867b1c66068c0af888f021601842528e4f0722011c7dc88811ffa372439781991c4a076c9d78e531c093ee6035838b1c8e01ac72780470722068c7b0810b00c23ff46e48fb91c493ff63af90e4894b0a347a08f6100d619ec719829d01ea) (ReplayFast.packedGroup 6 0x34c16854f1863253c419755ab8c56187c57f55a9aae64d2e26d934aab4f46142b255a5855e0ad431d55a38ba64fa432c92c90c755686157825ea10b4d0c84293e8aa1f032ca8755778ba617c4abb959f80ba17baa8ac6ab03ca5452acec1b5023605727b4c02f1ed1566e1cc8034ab332b7410c8c70ab2f4394acac0091069564e10c8acea003120c8005591874a10f2ac7c31902e60c82ac6c2bd045925b6360896cab172f441ae8b8aa0e741cc87955898ba64a6431f81e32af5561e219846cab0b51bc8a6896caadb196494c52fb8d724bec93f555f8daa55cc357555daaba55b2558c35f16792aa66248621159d2a665538ab106ba2b0254bcaa9152e2a629c5d55f1bf64e2c7ba558397ea0d7c5dd5581863a047c35753e388024f8aabfc4fb0a06079aabec6d7282955ee31f95798cbe097aabbc5d30c7e444c2f854e5a9ca4952ab9c2dd2ae5554e03780d92aa5467602b919caaeb0bfc357556b8a1613fc357555faad6557aab9c2df006955c624884cc95530d841b38aa8aadf0afc11655118d72544206dc6b901b513a634484e8aadb2e6c1b38b54aad7090411a8e0aaad34cf4ab3c6d709be0b7c35751279ebe16dc0de9126aacb4ab42a1556386be0cd2ab0c35d1471557e7cd938b1c511fae03487eaaabb0d841af8b46aab7056c954487d8f8221f2aa7c11702321abaa82d5050dc11376aa78f9b047e38a21d4c4dd075150c6879835f2861556616b82d51681275e474862113ad555e468862112d5546ea8d9432aaab086482e521d83be4872aa9c06d01ae0e1418b55518b52056c28c554f847a091c705554d8e261abaaa5c6d30c215526539857114c1551e06680cb070d5516197831c931312ec2658988aa870acc1c3554186ea1f0aa9fc361071945f61da917caa7b169c9a7553b864a1b82a84d509070545f61d98c1e89870ed4261437786ee19a438c44c38766305a25ac4c3096a038a1e3c3c722f954e61e084f8aa6f1a5c2a5551f8c8a547a3c1c80d0f0554d607b875090ef1ae443b551f8402214441bc83720ca0bb417381270d2a547c27c553382be0cb2a98c38705820af49ea552f8e4619849a7867f23e219f2a96c7230e3154ae391936aaa5318643138af0aa4f0ed41d98c18952b080454a427384020b1413955258e4e1b1ca91c3230dc154863448848aa3f0eac2f5551da6ee546e839946ea8370804a0d82768adb15d42b68c22a34f01c48d3551980a604e2a8bc2bf26cd54562f7951380ba0822a88c6db202e1c12a87c0df0999543626e943eaa17137435755099032152a83bd0770cf5541e2c6835b277554162a083249ecb04b47b289b8aa074cf42f7508580ba42141ed49ab86a626ac1a75501858a4e6aa7bc5d129ed53fe33384b90cf94cce3699332a9fb0afc11554fb85aa410aa7cc5d10be553de1f88daea9eb152c2c6871aa9e716349a754f182a6449aa77c01d00660f6a97fc6b325fd53b660a85771849498693087bb05ce1a443459254a5ef134497b54eb858a0e32a74cc8309a231ca451c0271145539e170834ca9cb1ae435e86bb1711538e1a7835101320b82a70c09701320d42170c2e105c600d2930c86324c1537e1a686330d5d537683982e8a9b71ae499054d98d660b842eb86aea7334e6438254d783f60b9aa0dd41b0f39535616d8375069d534e16d8375069953460fd946e9dcb1b94772547b8e4251ea9fad3f50d0e1a4499054cd8c8a5332a67c20103fe2a42a66c20108ad532e10081ff1525532607e80aca98f15e42b98c82a8870384a2154c5894e16faa61c6251565530636a8386a97f1aac1a654bd85b64d32a58d065106e0baca5885ea953b189c54e53f5a4aa214434593f4a9771ae435d8c64a973175c10285f0a96f148452454b583f62bbaa59c129148952c61d5812709f152be16d8371069952b62bf857918b916ee1b0901110b216ec80a884aa957160c26a805d00b213e2a54c361204d529e1629026a94b1ac416d86cb0d5d528e2b9857918d15286324949f85861a0aa4ec2db06a9476e1b091daa64f1914421483ba64e20ea545c20103fe2a2aa4dc82d0fdd49f6097927ca93301741ef54978c422b9a772c4d125e13b8e09693009dbb3b7477285ff1dc5525622f867ca9271a9c355860ea3e7062c8f98350a9233d94277548f907e1fba54ac1ff152952362bd88548e670b543618732a9173094a44c62b15b9521e1ad907ca90b15e463854838af22fba888d1110d094bfe36b92fea78f4f1c808548189821732a3fc4bd0cf951f6260867ca8f71b1438b534188b24d042f55479825e15f4980547780aa02d2a3ac64928e70b0c3405471840251be16a82e69de73bcc377546da7d24f543408ea5211d0e9e019801f074d51ae393867ca8d304141685467898e19f222bc4570ddd519680f82768b970284437880108b10e9e1d383990b95518e2be85790afe3132a30c055015d517e2bf8c50907b20ec41e87bb102a516c17553b78dde21bc3dd8815276d5176147829300aa02bc07f8684a8b71a5c2765459891a1264341545789c6061c2b154558f721eec40a86ef0d1e13b2a29c3750da21c6a4f1c9e309d9508e097930088ab11542775301a602508aa28c12f2509513e1a286aea3e7062c8f9522ba4561c6aa26c2db06e60d32a25d04f069a06dc0c553c785aa4f1aa24c6d30d5d)) (q (ReplayFast.packedGroup 6 0x469625e86fb0dea0f2423a85f52146469230bc5d10c2d22f62c583d1117a4abab72c57f10855b8e2bc857d17695b8601884e11e7e59442b056df86ae09fc1598353036e038ab6ec5730af22efab6dc57919095b662bc857317f1094e1ab96d704a6539ab6bc035030e538ab6ac5d30062095c171926523c6413c24c818708795b4e04c809b23c55b4612b8357136a0a5407e80aead9f175c10292aead9b16bc8d756bf84fe1cda886d10d10bd533e205840d080a362cb5f8d94943f1ad40978a1ea96b1bdc8c2809701c52cc6a6794b516615b2e0cc8cdead93066466b56c783323322b62c6b3009e083c0f1820b0df24d5c81a8292ad8704bc53656c1a27e589ab5fc05d2d5d5af60978c24ad771cf403b56b981520a5ab5bc46507c15ad62348f0eabf303ccafc56b38d621ad4901c12f185516ce2d99202ad6304bc63956af8d661ad48cd56ad81be1bc42489040ad57080454049138d421be47ea8912ad53105c9ab509781f2425ab42c5d90c7551ae32d872128d65a1433f56a7a10a451c33f56a58afa410a8efc2d723bd185eb238616ad473cfcb50ce2b0ac15a7e185822aad3b1984366969b87e2183a45dc8bb2d3323a4af755dbabb600d2b4bc6cf0b6a1c6aad9c1b92b655a56366866b0c215a4e1f0852f07b95a46031806500d2375ab47c06301e20a6c8b6568d85620c1c11886d32d1713fc9b3565dacb60904b2e568989aa58eab43c6b50b061bf2b42d47b23e241aab41c58103155a0637d8292acff0154443567d86ce0b6419a567b84ae0d441a686ab0242129431f55bb8bb256eab3cc46100a6221a08cc1150232158a90dc4c1243559de32c92389d1706647454c119fae17f47cf4b998bfa58fa5a9cc1117320d9c5a952b389124acab3ac0e700f559ce0d280f70eb5581636182192c0954862c790151032548438156718afa210ab37c19103323332747c19103323a3a766cecd1ccd59b600f80849d9b064c7664e8b83223a2ab35c1ff03f62c0a995d32b01c5596e01e965aacd3091c03f5667807a01e2afbc23b2bed5996118822d0612420a336c5d32cc9096633682590c755996ad28856acc74b7412f5661892e4db2b2fc5450315597689182c68efb0a7c3be565b848201dab2cc23f2caf17f43965655807201e2b27c01b2c9d594e16c8336aca306e40c44db99d7a05946dc53afa0e20cda84bc2a1212e4ebab27c03107b945067378e611cc6399c8a08e68ac9b0584736564b85360b2a805c1032015592602785ef041d591e0f482b7045559160268138ac87041420b8084ac8317ec9bc8791108218b2b1fd24d07ce58f600680130425301eb1e8c07039a292ab1ec1d1039629f2a4dd49b0ca10be6032806705f158ee21b8f3ea1d316042d18562a10b0afc1184b1f8b063d02546cb1f15192c8623c84ac963f421459186210c4e18ac5908b1f16260fc436985d1268643a49f45085951a147c2949084a1d30f3c8748612a10b2c4c31186291642421458f514da29a51bab1cc497087958de2ec8610a8b3516432e8638ac6b10ec2b05633a1c20cdab18c05d2b3558be03984dcab0b1b04ac24faf853a3ebab16c3930092005289bc063226d58ae0d88f088f0f040c03581bf0f0d58a604c82b701c5589e240839507c9589612f81f10c71588e08d84a4ac4306c40a3561f81fe123423080af003e10f275fc16702ca3afab0ec5d30c75586e32d867eac33196c31d4e2d8b0638b2b0bc0f100f558563a18078ac23176493254db8aea4c029fbd3f710f5274616b94da913b227436489d0ac1f1b244b9489d8046005c36c960f2c2222744a686d70a3a0ca49d2c1392749584e1ae9608ac23583c295894cac1f0744474560d825e4c62b05c2d52bcd582616b8336ac0f05f442649db879a17ba4e8c8e9287a14ac0e688c2930f15f427748e991d227444ed80270a52261ab02c2d906ba0bd24ebc65b253127464eb862713a1580e038806f00da1b54ae396018d560c8292fc35724bd57fe9328257297d57f61e69342abf7182cab7538188f64e029d7c2a1275d0dbe0d5836e9e7b058479e50018b1a40021bbc72306ed0f1e2c583c6a94715f4a5149b586ae26d26f4c0eb1bd1374e2c08dd2a1430ab485044a980ce12a298bc093262d431e03290c6a46f069491b511b811e446a4f8c06513e157e6204803f00f157de3c6874300ee001410f522f82ca4e04201904902860044001922eabeb023c85355f3809e41eaaf8c04d010557bea9787c2abdb04bc3ed55eb80b60f6aaf4c2d72bcf04a4990527b8cce49ea2d5c5ab240557962c7884aabc7014404355e1812a026c23955df812e026c2b355dd82b20c72aedd5732af90c1618286aeabb31a943538124abaf17541e285eeabab17d42f885d507b53b962b78ee4aba71aac351831aaba3182435755cf89a213b250cc35f143157360df8384ab9706e407154eda9da15d42bd8c18ab93123426655c78daa184aac5d58b182557162eb85f0aa171b5ca8555c38cbe569434153a38c422f726e9c59f22b136fe9d18dd31b7d570616b95aeab7f149c19755bd878a135c27c55bb8cb218eaadcc68b20e956de12491e0a82b1b4ca0a55b5a042552a7eac09701320d4a481c35b29d5224e7ea8fe50e023f9a03ac893119201d4481559b8136566aad9c1bf069d56c637a867eab5f0d7c19b55ad818e) (q (ReplayFast.packedGroup 6 0xb6c7ea49098bfa396a467c943119e188c294893291e7026404b82db209d23be74381911d99232604a8099125627d447b83270d86086446482d52dde0d5c1ad829505ea07d48a648c981a603441bf802b046624ac4bb894713ea0d746084871a7c23ab2413ce9124d51fe606980d106fd1b3606980d127061b341c347d18d4e3fe2213c095013239a473282631cd50dbe73285e71ce1027e04f836f018e0064042854121650dbe4f5809911ee084630e95bb13e905a60bc90b2813f026404b81690422027c1ba949c813f08440b4809f11de1fe4b7585f90bfa1bfc17780d3012a006404c802b012e417c116820f1bea381c6f18da51c32077413484271c1a0dbc3e8824a884f1bfc18187151b9e109c70b47f981a6006404c802b012e279c4a1896f045a23cc10781ff21e637846fb8df50f660ccc11e91d88423027c06980d104221fe44fc8943070a25bc1af80d3003200ac11688f3041e383411c8dfc8ff3084404f88ef0bfa1fe430e80d301a200ac1c2822d11f6233cb798e0c8ff3034c068802b13de24fc1c2896906be08b4706421182d2027c47780d300320264015809705b6413c10887f90bfa209c4849309045a37d2413c8ef0bfa00640158211013e1874069802b045a23241008df48ff300640158099012e0b6c827821101a6031c4f3890d040208b447982d10fef4e4c6fa4169813e23bc97781690bfa27e449480d301a2025404b838712de0d846d681931bd505a6069802b0466034404c80971c0e378c29d86ab070e38341aa8168884f025c6f181a90136384c1ca8481005a00642a3859d1052209c86c87f307ca109c1fc83fd087e0f74707453b8136026431f409f81a603449b8809f29821fe43fb853b027e504c309809f26e24abc4dd93710ff21fdc4f589fd139a23dc31489952d26277c2c78e3e8ff3026c04b96e926e2027c3fc80d501a6034401080c70136025c8c294b50df6154c36980d301a221c43558fd5070921c6069802b0c265a7c35747f98136025c2c085670d4a1aa430992af2d261cac37089eb11ee18a44ca453b8bee23bc29d85050fee3a242a2809b1bb20e5424080951b4200b400c809709b60fb479f87e907c21fcca008dd48fef4dc447780d501a200b400c85b710f2146c29185c507be3bec4ca453b813e4dc404d8099012e14ec6f28e231ba2389c2a387f88a7714ec9b8809f01a21fdca98809b060638ea3fbd371013e23bc3fb87f981a254c404d80970daa0c0c18895c70d5215a44dd89cc8fef0e5424085f701a6034404b83ed0fde426c1c382ef06223d6c6f185471c2d14ee477853b1bb91fd627b83de8a77026c6ec8395012e373424385470bee10b424393cb0fe9027e9b885f711de01a404d8095011600b400c8099012e5bc449d894b25d6390429d8f0710e237346d08dd11bba37642a382a5090e0e543ab8ddb013e109c21f84471baa106c1ee409f854a0ccc3fc87f70ff61e643b6875b26ca027c007824a8eaf01a4076875692ff43641f3453b9c82035401680d1018e026c04a80190132025c43c8e891b6e368c6d38e230a7646142c28529099a0f84b7a8e248a77026404d8e23012a369c01680190a760f7c2e2897f1c3d368e43c8e890bee026c04a802d0032025c15283331b4637c46e0853b07be17146f6897f88de3bec4bf4dc1812e026c6f88395090221e403480d501a2031c04591850b0a14a426683ed1be61fc4b394db790f23a2406a802d01a20084063809b0032025c6db91850df6161429494e3099a0f8477d89329b6f3a2404d802d0032026404b853b0b020f7c2b385c50d5a3bec1aa893290f3035406885250b6d21c649d8e41035e17dc034809b012a022c04c88711cbe36dc7138481054a21e486c80e921b921e604d8e5f072a12041f648718bee026c01680190132025c24388791be2388c19982a510e20fb41f5839107f239346d9c51f07bd21c604b809b1be2043c04c8e23012a36cc3f487ed2192412494d8eef1c06463c0af887090f317dc04a809710f21fa43b48de71b82368c199810f26c9379e43c87ed1056412424381af0132025c6f2810f0a8e4474b7383670b3937062fb887921b2121c0d780690116025c1528dc121ba03ac0768de71be64cb433c93d49c8317dc04d80971c8a37ac7208dc11c91390604d8e45012a36b401680192dee14ec29883df0b8a3bec720846f12ff111c4bf56f78136391404a8dad01aa00b406880c70032025c8c285b70b0a3a2429484cd07c2391cb7acefb088a25fa6e0c54725ad252e36389ba92771b1c4dd8097013252741918dc112965bcc49f88cf113224c431489330a76074c49d56f3803200ac1078099012e0d7c4b496f311a9252e00c802b041e026404b89ef129623ecb79c1ff2de5370604a8dad005200640cc81331b815bc6b788097013252744a389eb003200acb7a56f1864e4dc44fe89eb0032026401580972de252744a396f591ee083c0ff8dfd2de737841998df6ade324ac4bb83611c695bbe04c809706ae0d42b76d0e12c115b9e04c80971bca389c8b3c87922ce4d92477d1ef11dd4dc6366866126e14abe06980d106020e1a477d6e72dd623bc30e861b0a522362477c0d3003200ac95788eeadd727ac30e88f6ad2700b400c84c7260e5a4c21156e989b615a2b73c8f301a6006401592af845a384411c820f1c01) (ReplayFast.packedGroup 6 0x154e35886af294a0b74abd44f58e4e19f432e91110d0a372c47288f309ea06e428f80e3124e03f42928df90b6e3ad449544f58a4a14b4393867d22221a141d585c10cb21924161858d11ca13d436490eb1ebe06f428f88ef0aa6233c490870311f630940e98bd4919f233c490cc3f03a62f82467c6bf0d8230a46198b610cf60c8416d881717ba233c5d348fb90f6204433d8c2f0ada4ea22a9ca57149e296c52886bf0e06279433d44f58e4e19f449088f30e4e19f432e86851b961ac427a85850aa60f6436485b11f96174c35789272a2917063938685127624c4393867d22221a1432c85010b8224ec49f8405080223ec0df81b91c8e37cc28f88ef1c2a17f415482f1223a1d943b3909b0fe23d6c1128e25002618d41f684811cb923ee393867d0cb214042e08401080a1a1449d88f30cba44446e588e50d62147c071892711de03f470a85fd0a4a23ec2db805d0a8a3f2c96b83d9086e397249fc5050a02170420284011bb524ee28085c11df61c9c34285010b8224cc1fe84011fc524ce0808179011123ee47d8fcb2afe082247dc3d907be0e6481e8eb50b6d23ce00c802d2da636ca2e0c7270d0a170447d88f312630404486c051010923ce0bc88f291f7040404448f39fbe101c7f545c18e4e19f432e91110d0a084432c88e511e6395c2038e4b0b82149407b85b70372147c6f788ef1c2223ec23c8e5526de24322e0c72711ca1a1433e91110cba196472b8dcb0b8224842ae81b9124e410407e851f08e224aeabb83d89243460c21b86310a3e23de3fe83d88b8303dc27a85c111ee23bc72a8e1108f223ec2c2855707b237bc7e590a3121b064c6d848fb8b6e3d7c0de81b91c86375c49b8dee91e71c9c33e865d22221a1432c88e50d62388420680ef11e61bf427a85c111de3ec411f88fb0b6e3d7c0cf81bd1fea3ee47a548fb8b0a155c1ec8f6f1f96428c0c98eb891ef118c2aa966091e71034710851f0df61c9c34288f307b223ec1ef839d073211c431f828511ed23ee02d80571dfe066475c48f787b20f7c1cc94c908e123ce39386b11f960174479868527ce3f2a479d57f1f9523be9708fcb11de08cc00e803307bd23be35886cb0dc208b488a801d23cd239639392ef0cb651aca3d867d0b8a2582470c12f28b6410a46cc4d32891233e3f0910884235b4c10848cd8136026404b835106aa1bec3568566915f04bcb5248a789a2226609584ea84230264add8210911b04a49fa48738b160f44af048698d7221a23abc2d71ec9084698880218042084209ac6bf2511027e391947e80eb0354068809b012e569a010c021005a00a400c802b00ea14a482340758a5a147c36389bb0eae00640148135115e248445380c70106034401080d3013602540458097064a0bbc03a82d111e61424280934f070a3c1c46680ef013e398473a8e791cde4adc0b284830a6b0a94863409f81a603441c28097180e064c769809f0a6a0d7c44c4075864a00640148135115e248445380c70106008404d8095013200ac04b80750412083cb40918309fa4bfc16982fd111a4ef4213c23f048e3b9a03ac019018e020c04a80990522233403a8873084d233604a80972779223644688e11eca2392453c3f1004121ce13482651dbd1d5e29282108e6b08ac3084211842223da366c0390c5e59d442087468a6b01cc0b38db8813f22840148019012e04cc0948db88043027c04a80290032026401580970d9a008436588cd047e0914453873526361c9c48582950dc2083c19181330eae14d44578ecc8a6b233411f80210d96229c39a931b0e4e1b841918019005204cc122890b0056026404a8295041e1d5c743890d2706233c04b8e890a6a209c0bf840513091d5e00c8029026615ac069809b012a022c0158097045a0bf418383010bee3a949a18679075613d4457887312424c2c7318ed91da63b6c76b8ebd09020e540d782a50ead21ce9e088728e6b233401080c701a60b44122824700c6026c04a808b003202640158097041224ac7be8f831eb23e0474b8f79045a0c1c1808481072a101407385f71e263dfc1f381a9054a1cd2453c8cd048a091c01086cb01a6031c00c80990056025c37a86e10646236445382d1041224ac7ac8f7906020ccc7bf48a78d961bd43708323048e08fc4778287114e00640148133012a025c45081291d9a0c1c75f48ef803200a40998245012a025c45388a102524c4c76548a7803200a40998095012e209c20281cb0a52229a46cc8d911e624c40e5889891b3034c015892b23de08b246acf010d09233601086cb13760c8c44681cb11a9008606980d12766008446a88cd11de23641c388fb06c24bb246cd3b3004223bc04a80970d8a1c84a8288d9080a209a477c1770649008611f93b30042034406a80c701a64cac04a8097064a05dc477492b81a6031c00c802b05a20824464c23f048e09147b946cd813e23dc1228247047e034c0638019013200ac04b892b128e1b34a4e88f305a208247b983011ef91b3604f88f7047e0914495894701aa034c0688021018e0064015932b064e58bc7ba82d1041e232436696ee925723dc04f8245048e24ac4bb90f30f621ecc87087dd126624ecb0493eb06b648144fe493b86660e32499d43127fa27f40bf9305139924ae4ef81d112ed084604c96d3042227aa494d0d92c4d027eb69809e921b))))) (q (q (q (ReplayFast.packedGroup 6 0xa435086f10d3e41040de81b902491d3e3a784ac86331a6c35086b106320cbc0a7832093eb00ec67b499f825e2b1239ac2cf07f227ac5a08735133e362c6ca8405121a32fa4cfc9eb16821cd44fa83f90d3a1a6c35086f90cf2183c4cf8d85080a32e4499900b26ae05c4500831c933f1a7439a869b0cf2183c4f58b4113ea0fe435986f90d621ad4167899f07b240bc25b8469098227f41978a01142602648ae814f07f21a6c35086b10d6a1a7c19091f12ac9284e35986f90d6a0a54496949894034ba4970829493fb35cc2028cb493eb1ac41938d731ae235dc202902f19691cd65a083f90d3a1a6c35882cd13ea19e450083271ae25abc818801d0e6927d64fe8b4113d60fe437b86b30df21bc435a867d197e362ca6783d913f227d2500cb4107f2336c166821110d619e44fe807116820fe434e869b0df20b3c1308a011972356cb57903102a60174af78a130c212806166821110d6067c17789fd168227ac1fc82cd02b62e9c5008b7502892d0620586b107fa2d041938d7313fa32d25a0c3fd13d60fe434e869b0d421be45a08d951976402c33c88c92d8a4d5c0b8860f063a4ba414a4b4185de08444f582cd13fa32fc33c886b19de356c0a78b409ab71ac41978cb499df1a7413f863a99b727ac4fc9357051209fc1668d5b1a7632e46c58091048a19e46c882a70a1214045008d8d091642fa496c033003e24b2500c6b30d3a1a6c37886b10d6a347c68d85010cf240c41ec96af13f21c5c30884c1003a017402d8543045628046794ba78d62057c0b2832f1a2d2dd6824874313fa27ac1fc8261174e2dd414489f91a7600f412280ef00ed2e9e82487430ebe1d2c35986b10d6a039c01c885f00ee15fc314862b048a4f3c63b4b7581a201c4359869d0d361be435886b5059e098466f8ce920620f64b5786792bde1844260805d0a86284e50982949683057c0cf89fd16ea05145a0840b19492dd62058ca89683010c1d589fd07f21acc35886b504c21d7c3a58ab116260ebc1d88c770c564b7a589c0e901452ac63b2882d0ebe1d2c37b8261087e11d423980a310be19e44a080b90176330c50cc5f70ca1284eb2382ef033e057c500852723ae10fc50c96af00b6329c6628a1319e5286666f8cb91a36284e42f924102892806280812702f60c040cc8cd1194a33bc6648ceb19b6091424582ad0e0223e485f49fd859a0fe44f582cf0df24d5cb62829513fa24cc6bb49fd810a007c00c80890d3a1a6c33c886b24260544308964713df021400d804d26ae1a6c350893306364b34b378cfe93d7101c1fc89eb26ae27bc4fc840d197127e602b96ae93df10042068cba93d71bc4250867d07f21bdc35986f90d6a27bc1ec89eb13eb11c431a829493df0fe42068cb9126635c24f5c6f70d661ad41ec805d08e20e641ef49e78d6a057c09b832f02ce33fa4efc2a70ca524ee36388f58cb258da477d0a513e221e600883e48e071c0c11f82391bf51c0e7ba82451c15170e82781b70699008639386b10042147c38186fd0b861b24370852d10f219fc477893b13be232447a49e59432286a47ac137084e23d411f82471d3d23d647a823d033236924efc6b100421c0c2e1852d12d12736a8a820a927703fc235957090f3239401087030e4e1ac42e186c90dfa14b428284fb0dc212446e58679020a55c42c2845f10f216dcb3b863923e20374467893a93771abc1a2863e92ef1344943854892df0d7c1b08b408e0714b438180210b8a25a649f8943839a072c55c493f94120744500493b8d560c84192492b8b6e01d407148ef8e4e1b8432f865909f6233e35896648e07008439386c90dc21ac438188ef0cfe197c32c88ce91df1ac408282b105a209f4add88cf89f65992381c0210e4e1b2437088c90b8a12446e588e50e0619e408295710a5a141446791310b6e457421b863c919f09f431d863d064a1aac04d91f1064123260bc900a8e071c9c36486e10e061fde29683248e071c9c36486e10cfe19643fb80210b8a1bec28f84911b96239419184fb0a0a1c0c266950f119e461431887fd1191233e37d87270d6237e446788ef064249b4490c12103111c0e32c865f0922131438180972b951c0e38184912c76449c35582db050218fc81491ff1193109c53486290c3a295c0e58bdc884f36f4213823d1b751fde39386c90dc2147c0bb81368e071c0c46487f691f7040caf848f386c22ac244ccb75177a0d745fb484995162aea381c243048a08e470445c18c8e09da2b6d5a50cbe19fa2a9c6e30dce2eaa010c525004113d63218b1280bf1b2ca9140218b821634296851f0042239402f8c3f039a296a02fc7270cfa1964324805f09ea294c61d8c2f0d7e13442b7870310f6204444c44f58e4e19f432c86490ada073452b8a510d7e1344381887b1022206c27581911091017e61281cd149d008636c80210b82147c27a906129da16c439386850d921b84499850509f614b48ff867d0cb219748888dcb11ca1ac4071892701fa599447983250416154c37d91830c6210ecad4805f024e24ac47d8bd516162acc5e9892117b524ae5278a131406293452a892183f60ed49e048fb91f6074ca768c25158e30e40fd9527278123ee0e98b148aa71c9c35886fd0aaa04dc2a9805f0d56177c2f08125006923ce6fc85571216233c19288efac02154a467c33f2111) (ReplayFast.packedGroup 6 0xb341308319024e04ec00b805b11ba039c97996550afe1cf45ba92cd0326336c6944b7581ce02340318ccd1b022dd40d281931a5a18d42528d9d1b360ab42458834999b15fc07380630cf2333466dc6b30d621ad412285e715f24c0456f4ccd811a35f46c881a5055a064c41a8d29091645d46c648dd8d661ac435a8cdf048a179c56f947915f10c6639a86f9029207d414a8063002a0c646848cc50cf2039cb2a8d0d0e7a02340c98cf5259a34040d282ad106a492c2458d07094a342a18cc7350d623334b6483270e9a1be446e86790d3a1a6c20a860f14020c640db966e91bb19e439a86f9029207d414a80990d3a1a6c35a82cf059a21ac3078a0119b612e48ae824511b9336e34e869b0c1e0122666c19919d1267e358899e96eb362c2238d9894271ac41978cd6933f0cbc6b8492d8d6250d23a6c6b30d6a5acc7298627133d056e02b86b30d6a2dd20a4c0ef0e6a1d340a480150d661ad41668261142635046c5910304f601740ad8ce9125a4ec49794a138e9a005435a8a1319b6333466f81991dea340a666c6b300ba083c01286b504f624b41f0843f002a09840ad8ef525e6331401d80790e8e203467381911999339e86984ad19d611dc0dc885e99b71ad469d8cd1033233dc5d3c05b0275284e3a686b30d6a0a2469d805714262dd61cc96b694271d341448d3b00ae2dd400a86b5059a34fc5098079007604ec67b4a1388f21cf43a390b1101a434c2568d43087e14045098d3d228617dc2fe822d1a5d1d360a4803f0e9a0a246a0840916ea01e43a08747100e2e9c50f8d3e974f0a246a0827f002a1ad416687f1101a434c6a18497174e336c055813b094a33dc0c88d24974f15745d38d2499b710f42e38033071e34f4add822d08f60f9c2fe8d2e96eb1ac45ba4ba78d6a064467b8b2180a604ea3a6c149007e0eac00a86f70d6a11d43a68ce919a2102413d815b125a01e43a3880d21a633ac933849f143e339c21e855d199a064477a8cc4943f1104590474d802a098439a803f0d62287c6a092210e9a1d0403c8b7582be50d250fc03f0d6a056c03c873f03321d2c77a92211a11056e35a815f02ce4afc4f5414982921cd433c869d0d360b3450f86110c1e01bc247815b10bd2bdeb6489ea95c31c04610415b833e2b8488181e1211e48f4177815b006e01645d380790e7a1d740a28d1b223e1cf43ae81452d8e33ca570c19f1a76499cb2382ef02b634440b28145213e447a50fc6790d3a287c974863a80931acc3588049188e2b2c3138c40943f19e434e87350292287c13d863a943f1acc35a8d451a5e34ec2fd823f15ee2b2c57084bd076a2b5a0a4c7350cf21acc34e869b0d6a0b340a483d9081e183c509822d2816351469e8d2f055608fc9594a138d661ad400e917093fb0aac11f915a90bf1acc37c82cf124e457404a92fc82931cd4130843f097a11a4509827b19a200e442f874d0e822dd200ac6b102924f4c0a486b5002a057c09b4015802a052408986b3222e34d408a8d2701de345c08491551aa105260118029005e1a6c35086b10d3e0b3c1668149065e27ac4fe8cdb024a345c6a980e3036e0c6c6b7822b143e0bc46a44d5393fa00543588149065e27ac35991171a6a27d46bb80f30062006c35a8d5307be357e9738d7099b71ac40a4832f13d6046c5a0c1911a4d27f600a814902ce27aa4fac6b1065e1cd412281670d66282c50185e7083635c20a4c01500e61acc88b81090d62057c4fe819f029205ec19382ef13ea33dc688803b028203bc82487430e6a336a4fac2cd005e27f4350869f029204940db869b0d620054039817b064e0c8411685f705de06e40af8109007a27d433c873516821cf407796669683067c3ae87e30282348c68c90a11a4127d601789fd0d421a7c0a48125036e1a6c358801500e605ec193832105de06e40cf815f02121bdc37886b501de17345a0956507f227d403c92e31a3d2d06afd867c93eb27f4350869f0292049400a81b9059e0fe44fa49fd829a1a7c16680230052249c5a0869b0de20b3c4fe916b0cf9354e00a803d08ee01cc018801b0d661bc435a83f91aa601e43a3880d095a10fc1f084229aa7127433e4d518e6a599a5a0c02300521a6c34f886b10ae053428c49eb8d620cbc67f498b825e281a1d6c1ff15e507de35883271ae617f46a44015859e006c67780150036052e2958084809301242fd85fd1b2d01266a985f91aa10056167801b19de057c3599117021200bc1668cad1b420bbc0a58ca913d632fc33c8cc3034605043b2909b002a01241168caf0bf608e49bc40498d3a1a6cb4d401582120b3c00d8cef1b42052c654815f05de27ac65f873503460504824867900ca1acc88b8cad00621a7434d86b10d6a0f7c65c80490bce310c6138ac9131607dc31080152c5a31041d68cbd0c1e306c2308ab1956232924f5c9eb059e357c5a04da18d620c9c65a4d5f803633bc0bb8cb49683128416789fd194e006c677815f1982434c40390cd168133be8598d5a968304240c88b411a4e046c7778d1696831ac4197832705de052c4368179195127d63599117168200f44fa4b4181e61acc88b801b04c22d0466d873d0e8e1e4c40690d31a860664675827f015e357c21f81dd095a030c1264cdb82ce01e25bac6b100f201ec0af824528692d060798cf71a1609148dd49fd8046)) (q (ReplayFast.packedGroup 6 0x32b62fd823d053a32ac005821f26aa1e42655c29d00ce4c524fec5fb194a27f2654ce61194f144c73c4ca58002002c90b4c9f812611e48ad4c0d96a639b25ccc2411cc92e5e15085f9080211eca4d83ea970f43641f54b7582e639b25a9c1a11cc62d0e0b9959c96834d7473d4af78472399482a8e6c95630224512c16f1cd9284e2ff839109120fb2500c1dd04c6442c4fad2a72c1127bea7589f729ad27ae63c9301193d279e7458ed093cb2d4c5e7835d171123765c38c0d06ba2f3242fc78516a20d9c5cb478586c20d7c5a1474d96a60d841af8b448a6b141c29a45118a1a144484147358e5e5584525472f93ca28922e1d55d2b1514d627e86ae896714a4256c52b065d0f861ab85c284ff00548984203825e2fd20f9c12f14dd056e28b86ae829355cc941413b8e465a5a040c0811e0a111c73b4081889e110473a40498666093a022c03303da17c41f040158276005435a804505de36840a486b1008a0bbc1938cff00925b22025d0cd1e79012602282ef02763684167804b02b5011609d8261009201bc02280810406356c6d08cbf1952057c07b81a303e605ec65383010332042c4368cb7194a1d7c13f8289219232c465681dd0632092c23b847d1956217c0dc8cc083e700540f980490df2280402286f102d5080e024804502761bc416782cd02b60074116816b8cb219f20adc14b19dd020609d82cf0102080a022c04902761a7434d86f9059a19e402285090c1e28041188e4f060e32d2022c735009204ec34d86a1059e0b34022841502b612b467796431b4205ac18d44ad8d36105435086b1003a08ac18d832f02f205ae0bb874d194d056e037848f10be1054167815b22de42f4256816a82b701bc247885f082a04ec37c82cf059a056c00e822b060212b402589ef052912b620a8037033e04ec1678d5b195205ec0af8527028a014c02d8ab123ad056eb218da1060232d2022c679009201bc09d869d0d361a8437c869f059e0b3430792e114024ba41168231012a00740ec8cef008a0c6c8f88518808b05e40bb8ca919765a446568cb1194e0114048810b10da1d7c3978391072a32e40ad8cbc83e71ad4590416b8d66436a024c13b009232bc0b58d48809301240f9813b0407356c0fbc1531b4107ce02482cf010302040b8816b23262bda0b5c6b103e50126024813b0d6205ac19781f7194a06640bb8ca683ef1ac4024816b03e705e419741d5803e0fda0b5c13b002a1a6c35086b5063a368466b819919fe05260ba9644809304ec34d86a1009205ac18e81491b4105ae350869d051209fc0f9809502761a6c37886b1059a0cbc193815f064205ac0ea867d10d606dcb5481f683ab04ec144816b0d620cbc0af807104fe005433c849d10be06dc0ea81f7995232c465582392171075603880950dee012c9ab8413006a0e7c2368e3282d732b40a4c41926ad012639a828904fe04ec358804902920cbc0b5823902f232b20b5c67902f232a46588cbf1976068c15180f708f62e620a4c69b0d3a184c350831d03ee34d411c8aa280931cd4144827f02761bc433e804908424d5a024c1490d361a7430986b1195a32a46588cc31976076c11c81a3012212242ff80492c822af457e8213098e0754a94414985460aac6b0413b81de05ac358832704060c0c18082ef065e057c09d827f0292005439a96670e7a1d7485a84ad242202fc11b9099028a3452256c6b51a2621b45908cfa840712b40b586b1065e05cc2598d19054a0694077814903ba0244350869b064e0c84037815f027600f413087352cce091439e873f226e1e4c3c284770496080c42f8d0f0bce06e468d8d2102b6120c68e44b381de0524358816b064e0cbc177815f03461cd49be9666895b1ac40b58327065e05cc0bb82ef02be04ec13f8149007a345467e886d01de41243a1873500f10c66048853482d704ec00a86b502d62c8467f416b82d601cc093817b00da0c6437b816b0a7a057c09d827f02921bc46ab81dd01de12cc6bb85cd037a217c24f849b1af635cc25684030e7a599a259c6b30d6a13041ec8d5e82d71ad400a813b2a3227ac0a48b41063216e437b86f1059e27d46bb85cd037205ac01385a510bd05ae0b380ef0d661ad4b338747101a12cc21f816b14d10c6609d8149002a1ac435a80ef063254644f581670a8627d41fc8d772cce23743a3875d101a279c8698d7893cf141479e8d1691bb00f4401873d01de1ac435a854307f201e486981651af2141468b43198292091418c44ad854e09843c9824c8633057c0778149027609fc6ab81dd007a0b3c13080770e7e1d1c3c2880d040605ac21f85e71ae2056c2348d751aee11e425683f9080627e46b9416b9e1e179c6b8413b829200f439a831901e6279c03c873d0eba04ec66b8a130d620c9c0b582ef198a05cc4368cc882d71ac419382ef142605ac66d8cc882770c6407987350292279c25086f903ea0a5413092f3088a33344f3873504c2237418c80f3029200f403c873f0e96488439e875d002a1ac435a832705de06645ba813b02d6016c68d8cdb834605125bac9e70e6a098418c80f325e611140a484a10df207d414a86f116ea341a666c6f11aea2dd631a867c91bb1ad446e49e78d62279a46ec137033227aa18cc1490d621ad418c815f065e35dc09b89f513d50c6639a86f9029207d414a80150d6a) (q (ReplayFast.packedGroup 6 0x1dc30581d91cd21cf43a08e73054a349c3c984871cf206e40248e629baf367c077819f1bae399401e8d7700ed375e3aa8e7b1b3e03bc7378dcd1ce610146e5807f1cf21cf40dc875d1bab44bc7314dc18eaa39ec6cf80ef1cde067c06e8e6b053e0e2c12388f905de470c86848f99b3e091c737838b053e03bc8c58e65007a59741318e692036403473985f70c6a492473a47559b3e03bc737819f01ba37043aa8e63037239e438088f91cd6091c6e7907905de1ea48c587412cb6399247ccd9f01de1d5473181b91cf2122c6e08e6f033e037406b80d100c6331447c82451cca39b40f0918b1b964b84177830905fa39cc30286af02463454738911f25ca565439e48f99cf2122c47c82ef211e399485f8dd1ac8e024473448f99cde39e4380848b0c9203bc0cf90d1105a42842fb871d25c223e485f8e649b9f03bc1c5824722fe0db26e6c0dd0c164b626e5c0ef033e101424387eb245e0ab414f8e771cf636f633c8e6a8eab37040cf8d9f011e36f473985f9091210143988755048a07847324dbd827e05f40e08cc50a22043c6e080dd1b3e1d5423f84851cee39d46de839f033e037406b82111b3e33148c582ef25ca39c402e90312b3655cc302957c8eab043c047819f01ba1d526e0c0dd1b3e02e415382ad054239a47378e6b03d206ec0db8e611cc605946dc8dbd9cca00f412291791b770bbc1154db9a11e0dcc9644db780c60aac2fd8213106a0014b5d4cb580e2084407192bb057a0acc7348e67196a39aa6d9c2ab047e11dc24d848f092a195473c8e771cea10340798c9f0b2612c2423c0f3226d08de1538e7b053639ac4238236870b0e142fb9084870b02e46d98e6b211e0e147324db3853636c2673c2111b5a39bc6d98ce71cd136b614f82ad1b5936ce14d82a71b5b39ac73d81050926455a18cc2ef00e601a423d80f306321cf43a090b1216a36cc0b98e610442399c18092e91cde36b47344221880a08fc2fe82208633100c079815f2cd201fcb338e6b047e399473381e1211e0c1c18c8e609b6711ec6cf85f7227536c6b238e68863303cc1588401042201bc0af847b05de0c0418482fd045a39bc2fb81af246239c418c8e652cce1cf4858875d10ca00440a04319835e331468a805d0412042413d83191cd136b60d78d269a2339846ba810105620bbc11685f71a2242cc042815f07f245cc9e88421083239c473b8e73072211ec1f38da78fda41240a24d118daa39846ba8037009e01441b78e6d060239bc46481791ce239dc20380f700ca040404484191ce611ec1c88d110fd243643f28d27077239a49bf80809b4b34041228e651cda368e183908e885311e41c9842899d72e5c735810119d6014448693d1216533ae738839119d5368620b966d205936761fc840b07ee0e5c7384d9b9cf611fc07c85f7053214247308065035e366473382b71cd24b6c41686550e0232ba6ccc1af00ca0bc46c890dd218a1e2c00782249b23002400591449b1717dc1fc83f11ce601a48944d8185320ac41598e671cde077c17882250ec644726bdccb11cf535d60d181a5194f39841888e6e908f02443058e7300d2039406780cb019a031c6538d9f020634fc73b8e6b08f60a6c13182432046069c4238e78994f182c73980e5007a1014122807b0e7a1d1465387ad1cd60a6c13182c8994f041473b8ca708f611fc739860b1cf5329e0828e77007a17dc65392c31ce5329e07280630122182c73d82a7217e20d473081a7194d2d060828e7708f611f46538e72846f04046cf81051cee039406682371cce35d45a0822c9aef427c88c4d7581ca04046cf81051cee08dc73380cd1aee39cc6ba822c9aef04046cf81051cee03949174d7581ca04046cf81051cee08dc6838e669683331423d847d1ce6144473c4237812205940d182a3046e484485f88c105de11f423f8e6f168239e26b0c15f02ca05747304d5f8536098c8cf910a9aaf0af4662802f0242355c357957d0da608ca6abc02f057a180c66d82329aa70b0c2508419020d354623e90329a8b105473b4a0180d61e243c690c92092051487282f1021e4adc737809722de06dc95d8e6501c639a41598a011cd5350e007821e9a83201c40190cd2b2d34fe035810101c534be20185c51ced34b60d2829f106934a673183310311349e04882a521b9348614e82a31cd645847344d199cda0c1c7334d15a32e4a92689ce6d060e3982688c3e7252e17dc2fe8e7b1cce55bc00e90b29a1f03e41fd8d0e908f068c4234d0f900e287a686c9331cd9342e1fd8e7100a20fe4684ccbf010d0e16122803d24910a4673b847b00d207a40f08291005604048ab8e77003a02141fc82b11cd2024403782950dea0d5c82094ff1cf20e148698e6f101a0a94b394d07998a07b40f585348f0f121c3c38e789a0303cc03d462d8c5a0f9a67ece750c6a39a267dc0f9096133d6131918899e70c1c7364cef89120faa675c5f91ce20dbc1fe92970c5b523c3164ce9a3163992673d64719b70c047364ccd8122501a664ce6919874a3473148478a0a3982009c10300260fe48b74013855612242ff823d0026211c3284b87970e201a009c5ff091243643c583e700260a3265fc1791cd932b607a81a719591e1e240847b1cea39dc04d8786997b11747384cb58bf608f486087910fb24794658c489091639cc657c5011cf1) (ReplayFast.packedGroup 6 0x399c154821b042e39bc6db850d028933f61118e730092399c0cf84111ce208fc4fe803f1cf644dc500c091083b024c67e42238092399c1118e61037639bc154819f036a398c04782131cee03dc0de8e7900ce10746cf84031aa110761118e61140205c420e4cbf87f647b2500c2131cee088c73081b51cc6023c0cf80491cce019c07b81bb1cde0aa40de8e7907f235423f3c3f9083e46cc738441d81960222111c2131cee03dc23d80491cce019c0cf80cb245e367c1118e6f036e398c047841d0fce57d486e90d907d60fe465f47e7883a084c73b82231cde06fc73c85bd08f603dc0248e67053a39ac50083f90fce0faa500c2131cee11ec07b922f1a1a367a20ec0490bfa399a111c2131cee11ec07b80491cce0aa42fe8d988427088c73582131b3e108468642238426367c0248e67033e08f414e80f514020fe420b841d1ce639c42fe83912c7e473c1114a018092399c14e823d0426367c0cf80df019640bc044808522de39c41b7815f003e39940ed85f515920ff47398171205a39842fb8a01043d32fe0af8088919323247364227a092050a109c0ef044e0124733823f033e084c73985fd080a58fc0aac2a91cde36dc0aa850da13e01fa109c0491cce08fc2868e79044e067c65f8e750126084c6db8e6f259e1e2c6dc8dc18a1239826dcc2a905e2087400790c49b6f06ec6d3c1651cc1084e65f8e7501260124733823f0a1a39e4113819f01ae03446628db71cf6369c88f912500ee39c47328037000a0e5c81886d309fa17dc30086af04264dec17082a31cd64b247344da78092399c033819f0e7a369c9684cbf882a32fa6d3c29d1b7927f611f82ab13f932fe1cf80491cce08fc06f8941209a17dc65f8e71007e102c03d873d216a43047348ceb8bb218d43084cbf92821174a87851b0bb223da113c0491cce08fc05d8cb11cf6143473c8487090639cc73a822707f21f3e32c8940844f32c473d80bb0a1a39e42438e73044e1cf42418e75073e01ec01b803f082a39c422e925d2a1d14360248e67033e06f40df8e611f7239ba111c0c30092399c2fe8487044639e40de81bf1cc20bc47374227a16a1d7406180491cce089c2fb90c1043e39a4007850d02863982286c1bd1cf2120c118c6351ce9089e3ae80bb0092399c0cf82311cde089c73c81bd1f723982118c1bb036e398495b8142844f120c73a81ed882a25020aac19f037606dc0f68e60829f0a84165414b81e2596a0a2c1bb036e37547304049809205146cf8cf30295051602480dd198a05146eb8e7b1cda0c1c11886092d1505160a2804901de018c0de8e79037639bc0a7819f01ba01dc3a287410f5a0554115964703c239a47328f611a4e39ac245847d1cf605a633c8e7682ab33cc02441458092037406b80d1198a00f401f8e651ce20784116822b0daa0c3c0aa8d14809301240a28e7b029e032c2868e730bf2089c0b4450d8296051406e8d07045a344436a86051cd639b473d82a105de053c0cf8cc506020bf473786af071641e43d287cf06da1c042868e7882d3052c17781451cf639840b48d111cd603d46e0817999b639ba0b4c1451cf6053c065801d03c242cc0428179084233ac73b41459cc2053c06580dd02d208b40a295fb0bee39cc113862d82ca367a113c15f1cc242cc044804f00a20fe4b268e7106de23241c88e7708f618b20b4c0cb003a32fc024ce611b3e053c077816502d239ec0a281e11cca00f403b873d0eba01240cf8da683db4adc87241699b3e0594077819f1962372c0b48001000600f48638e6505420a9c0248e6b1b7239a20b4c165029e372c077819f02d201dc00492e282d3375c031814f033e03bc6e59179212a398c15681b71cdd052e06e822b019600740a590b2829f032c06e81691cc207b40a7822704560074512ca252165089e0b48d1283db05a473080cb01ba057c0f68d9f21660074679822a83db05a473080dd1cda376c183918a82d307b40b48d9f02ca053a0f6c0cb01ba08ac00e81e103da057c8598ddb1b3d07b606e822b03d607b4662853501ba08ac00e80cb029e02141fc96471cd202440f08e65046217dc0cf8e73044e090c73586791cee03dc23d83eb11de1fb415290491cde369e87281b7256d089e06e822b03da36bc11841699b4e032c113813f1a2239ac1218e6d1cca013c0b44da781960374116801d197f32fc859414f9b3e03741228e651cda462c18383011bb9051606e822d2bf639cc11582ef0bee067c0658145029e367c2028de11cf2121c6798e611b4e0faa6f0c1bd037e37760248e60829f42cc8ee804f29f20dbc505414581ba08ac0a78e6105de08b42fb819f028a1d9c82487f10e8632fc6cf840500fa001c1f44ddb848a39926ecc82b0fd9375e7368cb10c9203746eb8e6702ca3984183822b046207b42848dae9baf08fc155819f02ca398407789fd080a37362848e729b970bbc06e822b03da08c43248d071b5d37060cf82ad091227c486580910eab003473483ed0bee4ba2024cd9f01de39bc0cf80dd01ae034466287551cf6370402482451cca39b40f0918b25c2373418482fd05de17dc3018e730d5e10146e58e790372398c95b912f25ca1d9c8248e710fe21d0c68a807909c6001c43283e71cee120495c40499b821d5473d8d9f01de39bc0cf80dd00c6375c177908f1cca00f4842822b2c8e)))) (q (q (ReplayFast.packedGroup 6 0x398c3b8810909021944033808f035a430c8b682ef0eda0e2419893648e2700a401180490726038c072814d1cde378473380670236398c047811f023a1dc466286ff0e261c543578e79035a18c473a848316a7151c8b6882b0b392ba601483931bc21fee28a8e6688570c0c73643938726033c0a68e6f1bc2399c08d811f01ee376473b8491091a15a42158e6301ee39dc2468e75092239e42a3848f1cf64f5473380f71cee123c73985ff15d110ae11f8d9f240239b21c9c14d1cde0e4c736830316a50e4e23b8de11cce019c08d8e63011e1dc487b875b105a1fec6f58e7b0726125421543938236398c047877108ee378473380670eb61fec6f583928ca3141473c43939cea39ec23b808f0ee2019c3ad87fb21ee20b494c83930a8e39e424d842b9ce617fc328439388ee00c400d842d08560e541c9843f1ce639c420883dc9bd711dc24e849f093239cc73c8e750a8e41423d5c7890a2f43241274515809208f411f8e6b1a7e367a0a6c14d0a2e376408d8e631bc2399c08e811f1bd6019c66285150d5e18cc6f74517829a376408d8e63011e1dc40d58de11cce019c08e811f1bd61d6c3fd87ab0eda04246628e791be239d42a39365066639a431986af085a0e5428b8e729be3398c03386351bdf48747344deb998a37ac73c8487090639cc73a8ded8c62056a6f5ccc50a2639cc6f584811ce937ae31885150d5d1eae0a68dd90236398c0d58de11cce019c047811f023a1dc4018916d1bd639e43d5847b0a2639ca3d5c031023a047c0a6811b1cc606ac04787711bc2399c0338dd922da00a4011804908ee038c6f58e790f5639dc42b81031cd646346cf4deb998a11f42438e73243e35149b94dd9804600a402480e501ee038c2498e76829b046c7318de11cce008c01480491cf6053407280f701c639dc2478491091a39cc73c8e750a8e4b546ec9018829b39ec08d8e63035637847338067011e1dc46f390dd21b205342848e7314264b4c73883f92bc610146cf4de7823a046c24584891cf2415c7394de199e63782306c6050c1a1aba606ccc5116239ec24485f7011e101460687309bcb39dc08281031cd6367c0b284052cd1378e017822c8ee31dc46f1817905be331415682a51cf639a4319957c9bc71dc414c8de1805e08aa6eed3651ce9375e2018d0b1b3d37269218e609163180cae847719cce0a8c73482a91cde37241a480310052008c00d82e1055639ec0178cc50c661dc473c84df282e145409247719cce0a8c73482ab1cf618d473a82a91cde37241a48e630662008c6908e77018602fc08485bd0a8e4d9445887709b93399c0248299055239bc1518e69055639ec66286332ace0dfa690c2ab1cf601242498d209b531c5c35186388fd30a6423e858d009233146e4830321ce398c084811d09be14242858e730d5e100c6d48e750a8e589c3f487ed0ed220ac9b2859d06621bfc1c44da986060a646d4863128f60cb26eac1b316a60c0c7374dcf834e35426d9c5fb055608fc10f8791101a1f646d9447f88fe12242428e771ce639d404d886a9b971bfc0d182ef018e39ac024807302ca041c73683011cde36b46e74865835e1d0403280f71a4e39a439e90b1027e0024008883505520a7c7338e6b1b96367c97485f70c1621947394dcb83d23444b234d77835e059467e8d771b7303dc6dbc40d00f133f60d7806501ee00040038003007a05047328767219a4b843f885f710ca39cc3058e7b182f11fc15690dc956308ecb0b49a79ce617e4739839108f60fe4333c3e70a1b436440390d2895339c4739839108f601a404d83f901ee012424b84a91cf6143403581011a7e455c8ae82b31cce39a473785ff034a25fc693450d8942108a254c4970942012415a8d3f08451076255843f0446171a1d0c49d00920ad41088d3e84730a7407a81a303b6087c84d85011cf211f49b18ccd0839088e2a2859884370b040358049020208441c3866701c5084e15a90ec837b27c41f2415580920a641508d3f1cd5054611c823d1cca40d473540bda1363d6a024c151037a367c05e83f9042639dc065804902be020c02884071ce101260de8d9f017a0fe4065804915623982024c2131cee11f405e83f901ee088c73980491cce086c0db8e6f05520bc40aa85f7128239d404990ca843706f46cf80bd07f20124733821b053a3434735421b9cc6084c73b847d01ee57d20dec0bd0426103473b40bd842639dc05e847d02a339e411181458a0239ca05ec2131cee03dc0cf814502a2367c0de8e6f037606dc0df8e61256e39e405e90e50ece085e40690d2817b02f41098e7701ee088c73980491cce067c065815f2c9a10644d389331cca018473541bd842639dc07b8145017a01247338067033e0aa40aa8e61037a354473c41558092399c1098e7701ee0aa46cc40bd842639dc07b80491cce023c05e8e63036a06dc7308d991cdd05461098e7701ee01247338151011e00040048e63036a06dc7308e6f02ca3dac9124151842639dc07b81450092399c0cf823f02aa456a0a2c5f7044639cc0a28d9f0832088c73982131cee012473380df01960fdc4a0801f072e0e8473a846f0106024c962815f02a239842548e6f036e06fc73185691cf2151c60b41458bee088c73982131cee01247338067033e037c0a28cfd07ee25041cb8e7501264b143a841458092) (q (ReplayFast.packedGroup 6 0x140be8083057e376473081a9011e01943b8916d20921c4c88e4083abb2524c30786a9024900160a68e610eb2092c733876d1b3e08fc01880290046006c0a68e61000a0bc47378771010617dc316876d1b3e1dbc177804909be39ac1bf82e110d639dc07b8ccd1cd24a34a0744df81061e2430086070ee218b42fb876d1b3e0534730800505e239bc3b782ef0062006c0118029005e012466284de8f131dc407a862d010617dc3b68d9f04763334734814d1cc200141788e6f05de39ec655808f19851dbe15982b91cd639a407a823b1999092e3b68d9f0c5a0014177814d1cc2019401791012c8e08ac7358e69057a03d41238e6f035e092c96d835d0f5a592a3b6c08307e2006c68447638206140473b847d1cf118b6041800505de053473080310036008c014802f009233146588e7b257a181c3008e6705e239bc16084dfa82e0dfa1b5c60b1af50c7e0a68e61004600a4024836a810700c404183f7063e35121b5d1f1020a39bc8ab82f11ccd0c7e65780f70062020c1fb814d1cc206c423e831f0832367a18fc03101060fdc1fc814d1cc21dc4084831f21ca429482480012c290c7e0a68da681070014177814d1cc21dc4084801b005e0384067847709361254247849d046639e473a8e771cf6399c0d8809301ee42940af831f010618b218fc3f9083227f46cf4005829a39843b88109000a11dc24d8495091e39e473a8e770362024c07b90c4800b006c002836b1cee0c7ca1c8d9e863f0c7c7358031000a137c1fb814d1cc204242808e790362051c824816501ea17dc0a68e610ee23314afb8e670c1a182c0908e7b1cc6122cafa431f86d639dc011802900920c7c08282131af50dae65780f7006200141fb85f709be05347308771021233140d8847d218a023c6c88e631cce0484306400586d641243a184191b3e001473387631cd610443b5d23b1ce11d8e0178049063e0ac43b540058832367c1b590490e861d9484d83f90ee21d8c0028e6b01760c7a002c3f90ee208fc002807a8ec708ec5588005800a08721b5c14d1cc20dac3acc1b1195d0dae0a68e610212051a18fc14d1cc201943b8810900620dac15882b3055e399c7378e69035e024418f90dd01ee39dc20a83f70bee4d6c32bc7631eb50dae0a68e610ee2042401180290092038c4358d3f01ca39dc6cf816503460504863904900021d0c6db424b812205347308771021200a40178049035e092c735836b1cce0ac432b8d3f1b3e05943ac90c70ed711fc73d860b04591d661588713805e36ea32bc24b1cd60dac73382b1029a39840d7809100ca1dc40178477093612748b690f71cf239ec3ea882d22661c0417786570bee08ca1b5c14d1cc20bc40ef81af0ee2042418f8797049d092e1258e63024604840178cc506d6399c3068513029a3984084935b0eca1f5c91f436b829a39840d787710212077c178831f0f2e1f4c885836b058a42643c6904926b5092e0a6835b049205f41258e67047a4502146c49b092a39e42a38e74849702443b8814d1cc206bc032824902fa0a348b6904925b620b4017824b1cf628640a68e61035e145e3b88109005e4314289c2ef045d092e15f860b04950a360a6802f051a4af41c9c2df281d0a3673d848b1cf218ec3559056849708cc177911c82b71dbc3eb87990ed61e2c0ef82f1049608741629194829b1dc40848cc50236047408f8e63011e05340ad828d1cf60ad416082bb057e39ac7378e691cce03d41998067072639cc2898e791bda39d49b2848321590e4e0a6828d1cf60afc7338393057639a40ef87710036033415a8e6b0a2e17f410f4517847628946cf4393829a0a3473d82bf1cce046c73182c11cde0aec734833303be1dc43d5428d829a0e4c73582af056239a473385170f120a342fb90c115ee08fc6cf428d8a2e1e240a683931cd60ac473380670236398c1578e6903be056c04787711bce1d4c3898e73051a2bdc38ec0ef1b3d1c4e0a683931cd60ac4733811b1cc60acc73782af1cd20ccc08e83550c92415c38e8e790e0217ec5e745178236398c0a683931cd60acc73782af1cd20ccc1588e6703be1dc428b4393823e04740178cc50726399c3898e730c1a056411747138726399c07a87131b3e091c736811b1cc6047408f8771005e0c1c606822e8e270534066801b14490e4e11e80f50a0a39e42458392802703d42ff80611cca2e5c0098e768727056c033811b1cc6023c3b890dd21b243dc84d85091ce617fc9c3828c82b7046c73181ad0ca105363898e7b1bce046c73181a11bc2399c3898e7b0bf6378473387710052008c024839301c603943ac8e73029a39d4574811f023a33146668e690c6e056a3acc7131cf62ba4014802300920e4c07180e51bc2399c08d8e63011e1dc42ff8489034249349c4414d8e2639ec014802300920e4c07180e51bc2399c033811b1cc6023c3b88485029a1bfc3b68e730bfe06843ac476d829a1bfc3898e7b090a00a401180490726038c0728de11cce019c08d8e63011e04743b890571cf206b45a9414d8e2639ec2428029004601241c980e301ca05347378de11cce019c08d8e63011e04743b881090eda39cc0ac9057071239e419881ad215a4d923b6c7131cf6378473385ff0ed91c4e024814d1cde1c4c0ac83868edb2ba4014802300920e4c07180e5029a39bc6f08e670236) (ReplayFast.packedGroup 6 0xa4024821b1cf202dc0418e7b1402127c07180bd1cee45d40818e6b1b3e059446340bd816e020c73d8a01043639e412581791cce0014739814d1cc201943b881090036068c91790a521ba367c0af90d90b39020e10d8e79016e092c0098e63000a39cc0a68e610ee2042400d8023005201240418e6b22ea39dc0d1922f1b3e34fc0808497216639d40af80932149020e0028e7302f2399c2ff821b1cf202dc125814d1cc21dc411e81a3010502de0bc8e67000a39cc0a68e610ee20c4c05b83931cf617fc6cc8e6f05660ae47358e69047a2e5c8608e770f221fc496a8a131cea40a473840b781c205e4733821b1cf20014739814d1cc2042405b80f701ea39dc735831f056a0abc0a38e7b1cd21d942ff80bc872705e4733814d1cc21dc408482c1057639bc73481af05e245a2189c1791cce086c73c80131cc6053473087710212157473a809306260e4c73d82c11cde06bc8a543938026398c10d8e790aba39d42a281791cce001473985ff25ad0c4e070821b1cf205347308109016e03dc07a8e771cd60c7c0a3875f0fe60e4a0bcc17906260adc73480910ee20ac473580f5029a398403282bd1cde06bc86e90cd0212006c852814302be367c6c580868727004c73180051ce615142ae939f1ce90c4e0bc82b11cd603d40a68e61057a39bc0d782b71cd2024428b4179843639e40098e63024604840a68e610ee204240178cc5049605e473d88b1140208cc17790c5035e355c737417986260014739814d1cc2042401783931b3e100c6f185f707d61fb4824822b05de4d6c0bc4393800a39cc0a6802f045634445cb8e6a8627086c73c824b029a39840118029009239dc24880e30346040c6cf8165043639e40098e63000a39cc0a68e610ee2042485287eb01260ffc73a8e710aba40a2125c0230052012407280f701c6124473b421b805e086c733824b057a36ec10d8e6704960af40a68e610362001473980131cc6048c0908771021200bc66296210ece1fc41c990c50122024c0068e691cea0fb42fb82330c6e0c4c3574393805e0e4a125c21b1cce00bc125851301ea39ac1588393872617dc11645139cde144c0028e7302120534730824b2c421d9c3f890cd0436399c0d880131cc604840328771005e4314693800d1cd20fb415b85f7250608ca289c0051ce604240a68e61049658843b387f1219a086c73381b100ca1dc428990c51a4e1d52289c0131cc6048c66280f51cd60ac4b3285f70725092e10d8e6705de0534002858d0026398c091802f1d8a08ba10dc14d1cc2086c17886571cdd086e1258e6b000a39cc10d8e7b0bfe144c0a68e6103621dc408483931b22431232bc24b1cd60014739821b1cf617fc289858d0026398c0a68e610ee2042400d8023005201241778e6d251a0e1c734947b0122195c07280f701de038c73b8d9f0972021232bc1b12a664292289c14d1cc2042415782b31cd239bc17886572c41086e500824b1cd60ad46ec814d1cc206c43b88109214a43140b282ef05e2367c10d8e6e8497053473081b1000a39cc03287710212006c07a824b1b3e144c73d8a01214a1d6c0af87f10b3b1f9c043451381ea053473081b1000a39cc3b884df8bfe08f4041424b81ea053473081b1000a39cc3b8823b02b717f4041d24d2c7a0fb2009c083002639ec0a68e61011e00147398771004600a402482b51bb2056c0718d3f020a367c73b816508f6429a0adc0131cf6053473081a9011e001473980650ee211dc24c84930eb639d473b87f1072a375c1f240839cd603d40a68e6103521dc4047806509be1d4c86480831cce092c1788e6f05de056c2898e690106399c0ef877100924732289c14d1cc201240098e7b1cd6056c12582ef0106399c1788e6f234639e407a81a90ee2023c03284df0eb620bc3a987690212144c37f859d0a8e08c2289c049071218d41988ddc89bf053473080831cce092c1788e6f05de39ac0ad80131cf600147398049090e472c73c424b9cd6056c0418e67000a39cc0a68e6109be39bc125878710ce367a125ce6b01ea092a26fc15b01ea020c733814d1cc224dc0028e73029a39840118029009211dc23d80e31cee040c7758d9e82b703d40098e7b0106399c0a68e610352001473987710212012416082bb1cde39a4178833302b6092c0c0848708f6151473c8e770ce2171487540138106399c0a68e610352023c0028e730ee217fc24485130e2639ac07a801309be367c178876f1cdd1c4e28980051ce6020c73385ff029a39841578d811cd1144e0028e730106399c2ff814d1cc2042401180290092144c38980e501ee0e4c0718e7705e212442468e6f1cf239d48cf91668e27053473080831cce137c1788e6f000a39cc24481a90ee2023c03290f7105a144c2ff80491b89137e00284df1ce5144e0028e730912020c73385ff029a39840d4808f0ee2042417790c507270014739814d1cc2042401180290092039407b80e31cee12442468e79248639d2041c02f01060e4c07a897d1cd50e4e0be8083072600bc289824a87270014739814d005e122473d82bf072608ca041c02f01060af4316ccdb0455137e244824b829a398404781a902121dc4862408382fa0014739814d1cc2008c014804901060afc6ec824b08ee11ec0718e771bca0414081873d1cd6367c3ae912f02ca0bbc47c424b829a))) (q (ReplayFast.packedGroup 6 0x844035804902de39dc249902f01c639c415f82bb07fa0e447338e69047a473c860416f843e02142fb80671ce6054473d821100d6012423d840102de0afc071849907da39d4403839512fd087e04285f700ce39cc0a88e7b042201ac0028cc5019a04040818e6b1cee11ec200821f1cce182411282431cca39b4027918b03c20bf401a88b11a2a0e3c1d28e7107ce39d486c8d0e844b02140808e6b020639dc0338e73080211ec2fb82251cc2144c11c4225820239ac0818e7700ce39cc200847b010a17dc1128239970e33ea112c08502a239ec10f8e670c06040c73b81011cd603942fb80671ce633142dc85bd1cf2089414d829f1cd239bcb238f5f06164d2a112c1a3080211ec0348225216220d400683e6844b068c200847b0f4a0b2c0e989f107d5087e0338e73020639dc200847b020239ac07280cf019a02142fb82110a2a0a741128314810b019c7398211010a399c2fe821f019a033c0728101020614547358e77062a0a7423d8401044b144c9f6963e843f019c73980851cce17f40a88e7b042201ac024816f1cd6020c15a85171cee038c73a847b0802127c1ca86671cf105be733806702a239ec108806b009205bc0718493072639da0b7c23d00ce39cc2fe81511cf60aec1608e691cde0dbc860408580ce39cc0a88e7b042201ac02482bf210a4ba4ab792d91aea39a400e8e6502de038c042849307f20a440a88e7b092639dc24f8e7901ee02440338e7300d2354414d91511cd505be04880671ce601a40728101020639ac73b829b04c6090c23d902280cf054473d821f00ce399c683956e80cf054473d83a11cd608940818e7700ce3994121823910161eb483c8e6f100e1e2c10f80cd01ea12740248cc5053a076c67a821d1cd20bbc6a986332a8e0dfc1fb83452a19019e10f81511cf60e847358225020639dc06680f5009e4b647338067053a08f411c880b0f5a05bc73081a3083225040438e7502be11e46a04239843e054473d83a11cd608940818e7701ea1274164841907ed087e0a88e7b074239ac11281031cee03d4108806b000a17dc3058e67053a08f411c87a90f5e1e2c406821f03b2076c732804f006a0b261cb839f1ce239d42038a1e8473110c73481511cf60e84735860b1cce08f414e85f7044a040c73b80f502de0b247308261095208e473244a9809e444a221c1511cf60e84735860b1cce08f414e85f7044a03d4860878b0f5205bc73081a30ec63332112c1511cf60e84735849d042201ac02480e305320afc15d82c11cce39a4737823d03be08942fb821f06df1e2c3d49078844b054473d82c11cde069415d8e6901220e8473582bf1cce08f4033829901ea089473b90790f521e943c58835213211f41788ca882a305442fc8e730bf6399c2fb836f019a0c7a1b7c1510bee17e473985fb1cce1064042929503a908960818da082a305444648e7682ab0a8486e415182a239cc5cb8e6b1a1a05447398b971cd6100407b841f1ce214444d390d91cf2201c2548a1f1ce905460a880cf091e125473b8e7502aa39ac11283ef206a2434738846f258a53e41b78407183508963248151091e39dc0aa849b1cf216f424a8e75198e0894324867d0de61c8c2388c03192e316c380857f0886409a112c72b0cf905560a8848f28e90546108806b000a16740a88e6b047a090c7338e65009e078401a8397074659220a8c59d0422055403580490202457469f91571cd20acc733809103be2bdc737806702a239840d2841705e239dc11280f70f16305a2cec21100921674733862d1cd604048ab462d919251d22cec21102aa140473c81a70c5a39bc32a8e6b01ea167483c46558a0239e43168e6f0e02122c108815500d60124080915d1cd243043c887d90ca918b62458211009232b473582b31a7d1676033821100d600143d487a50f16492c10f93791cea0764732839f009e00d2125c24b031105be00290791cde39b40b790e6862b0a7423d84010bfa33ec40390d90f160c5228bc499056a34fa289c5bd0ca1144623d83fb23610fb623d849f1cf2342c2de8cfa872739cc733829d00d203dc23b8b971cf6126424f8e751cf2024c1ca8dd7034e42ba1c4ce6b01ea08b40f081e91cca39a4121919886c706c40d98ca6863f331427e96651cd90c4e024821322ad092e198923e843705946894213a28e041473b81eb9cda0bbc18383011cc235dc737417983d60c3c119414d82e6057427f850b2ae9051e039871c82470ac431640bda162589a05bc04900de58a473487450f5a1cf43f180630422038c8ab82bf057a39ac73d8e6f01ea091c242924b029e0d8c4ef4083820a084a009cd9f0026020c6de40138422012400982b510ad020e03780b71ccd004e6cf8e6b002611dc02480e3016e399c0418e6f0246372c92882ef0716367c00980c108ee012466285b7017a398c88c87650fae4654734863326960bf473641239b3e004c0b288f8817b331409140839b3e02dc7338013198a1c5405e8083024737e473a84811ce6182c288822c8107012438a8013256e398c041833119b60e2205ec04924a102de4338eeb05de4d74737408381823d7c2a2888f0285004e15f82c11cce3bac7374005998a001473980131cc6048409180830912121c240847b1cf639e473a8e770c621abc38885c51bf1020e0098e63029a39843b881090046) (q (ReplayFast.packedGroup 6 0x9d20d6c21f1cd202640a78e77000e39cc0388081009207b40d683f72576038c73782bb1b3506b63c580671b3e018c04080f5028a02dc733829d000e39cc24a8e7501261d4c3b4823b01c2087c7348049035a39bc11286ff070e42ec177833106920874731800f051a0602112c081016e399c14e80f500ce367c0318145000e39cc24a8e7501261d6c3ec849d0ca639ea0d6c081016e399c14e80f500ce367c03180071ce6125473a823b093639e496881ac843f053c73b8145000e39cc04080b71cce0a740338d9f047603d403180490122077c66692db21ba17dc3cc882d0e8205bc738839703da4dcc1fb8e7b01c2425c127865306be471473741ed80ce367c04080b71cce08ec0a78e770e8205bc7388007082239ca0b7c03f081234020a7c145000e39cc0388081016e399c14e80671b3e08ec07a80630092123c0a7821101c60aec734809102de437466687410bee48ec8188e7082df053c0038e7300e2123c024821101c60b040f6414f82de39d40498e7b000e39cc2478145010202dc733829d00ce367c11d80f500c601242fd8cb51cde07b498b924b21860d843d2814e83db39bc0edc1af036632a20b7c0071ce607b42fb80b7000e39cc0408e7b02de39bc0a28e67053a03d46cc8dc082df001c739848f009232d20a2c0071ce601c40248cb11cf6051473c847d090639dc73a8415219e19944a04145800e05120b4cdcd000f05a4060800682d3019c6cf808101ea02dc7338151853a08ec2fe8150800f05bc03681690902121c73a80071cf105a604080b71cce0a740338d9f047603d40ad400782d239dc24880671b3e0124867800707f20ffc6978cbd0999001e04080b71cce0a740338d9f047603d49598e7b057617f473490c10f2242d43f8873d07d2001c558416f82d239dc04080b71cce0a740338d9f047603d4730816f0bee076c73d8151090e004a0edc081016e399c14e80f503b505be04080b71cce0a7407a816f1cf6076e24484de82df39840b48e77010202dc73380671b3e08ec2fe840504ea3ebc8718013802639e20b4c081016e399c14e80671b3e08ec07a840308f6595a0a3c06323a502de0a382bf010251cc0a3808100ce367c05b8247056e39a415e8e6f02d205bc0d6c7a520f105be04880f500ce367c0318d2c82d30afc73d82bd1cde019c6cf84891ce6103c738923b0e8a1eb483c40b7828e0adc734808101ea019c6cf8247016e466473240b78102051c15f8e7b00ce367c12382b700de00140f080b72c6239c420595bb12822b2c2fc8e72816f078404080671b3e051c15b82bf05320384069806f000a39d405b923b1ce2017401a839d0c81051e0378049028e39dc8678e7502de05a4739416f828e39dc0378049091e05ba0b4c1471cee01bc02481691cf212440b7c21101c505a60a38e7700de02040338d9f0092084407184931cf617e415090ef017b02f4736414780de020416180490422038c1c4808109420b0c0a38e730c161a020a3c5f700ce367c2068081172e39ec24f84991cf239d428691428103020473540bd9baa06c47304085855e4e3a041c4031a0102060338d9f042202042fb816f0106399c18992e1010a399401e81471ce617e42028e7b00f6126439e80bd1ce9051e158831e8107020410880490bf617f473d8e73056a469a040c0671b3e02040378e67047e23c40338d9f010201bc733823f0106051c0368e6100ce367c0b28888828f1b54038806f0fa201b418e93d51ce6019c6cf831902d1020e040808300e201bc9ea80d900924d749a783868107019c6cf806f1cce08fc03681471cc200140248e6f2c0606bc6b088c0810308440338d9f000a01246628083035a08fc122816f1cce39947369157211e078418490bd08ee0bf40a38d151ce2102c0408e73043648c2040ce711cde39ec24d8495091e0fbc73c871f08de020457041ad810639ec10880670092076c10f8e6727aa06b48ae80e31cd21c741598091218239bc3c5850119624b3c73c421f83b6020c10880671b3e01248ab847707ea39cca4982251cee12342488ce71cea39e411c908f1cca051c10f423980ce367c049840506c603bc398422580ce367c2028211000a331407b821f1cca423c0f086d51a2a39c4288803f0fe21d1c68041db8422019c6cf81db1cce0c4c15892e11cca021410f831f1ce50886841822c843f019c6cf8405007a11dc92241db810639ec0338d9f00920aac0d6915d1cd21c7486090b50e7a076c739848902a1076e0338d9f1b3a019c6cf807b007e39c41cb841107ed06b6155821100ce367c02480e108ee02140a88e7310d6126c24a8e771cf239d42068c9f1b6606b40d981df1cc639bc73483492592076c7324151880a1cb2042c0670e39020e10880671b3e012404182b51cee038c07b8477093a126424f8e731cea39e48a180930fde436484d815102de492401e8e6525c2399c337808482df019c6cf823f048a399c9708e6482a3012410880831cee019c6cf84991cea127473991430fe21d1c3f7909b21b2024c24f8e7908ee103407b82b50ce60214733860902a236946d3807882a3019c6cf8005198a000c01f803d1ce2399484781e11a2a0bbc1878dc8810b019c6cf8049259e0884a028e6e80cf0124035821102a239ec042821f00ce39ac15a866301c5019e10f80850bee019c73981511cf6) (ReplayFast.packedGroup 6 0x39840338d9f02ca001c072800f1cca44943a3880d00060a8c73482a91cde0aac73d80c91a4239dc0618cc50c66103486984b11cf216e49ae8f5f05f64d2a007c003055239bc14e8e6b054639a41558e7b000e03246908e770016020473080671b3e059407280cd00924b241a48e630cb60e1c20682ef00fe427c897400b800e033c06680c70ff6000c0618007018e019c6cf804902d239bc14f8dad1cd639dc0f5800e8013000c14f8e6f053639a41508e7b053a399c66d901a8007000c0b78e6b00ce367c11d800b1ccd000e004806702de001c08380131cea050473980811cc2367c0a28e6700061cf43ae90b5099225042fb8d430285004e0408e6100ce121424180128007051473380811cc2019c6cf816502de001c0838e6b018200240a08e7301ca01dc05e80031ce240c42fb82272bed05160608007019a33a40408e6100ce367c0b2816f1cd6030400380e5019a0124b2d873d0e8a1e4c3d681ad1cd23d840a28e6e835b1d143d6873d0fc605bc73580c1001205047398007201a406c2fb8e7b20f239bcaa386ff0c9d002e0b78e6b0012019c6cf800b173105be0048007020a06b473b40c180120bbc0608e67035a0204730800700ce367c73b810510ce39aa060c2ef01820204730800701ca019c6cf816f1cca06b473b81051cd605949be965a835b0504739847d195d05be00380cd028239cc0f0836b045905060408e6100ce11ec24484871cee004e0098e7a8017078400380cd00ce367c116800b048e39aa005c007019a0124082847f1cee39ec23d860b1ce50026004800b1cce05040b4ccdb00ce367c8488dda8283002c73380090282057c7368301064905060408e61034605020a2c1dd1abd0506004800b1cce05040408e61000e03940338d9f00c64254001803d218e3994177816e82830014048808f0281002e0408e6100ce367c0b2800a8283398c9668e688017002c00480811cc2001c07280671b3e068c3c782ef028202440478cc8828302047308007034603940338d9f00c65022005c007019e0334063851480130204730800701ca019c6cf8e6f035e05940048e67047e2302004c00b1cd60024737800f80ce367c8478e65007a001c0408e6102ca041473b81af01ca018cb238e691a4e1d046dc400b8012019c6cf800b048208ec0a28e6503c2399a005c00701ca019c6cf80630102398473781af001643743c590cd0282399c1788169001e4d6a0a0c00900ce367c0a0803d1cca05be0f08007019a08aa0a0c0090102398473781af00ce367c031800701ca002c00280491ac2425205ec0671b3e00fc0a0400b801239bc0408e61000e03340488001001639a405e8e6503c605140a0873d216a05a48c58e6682d30bc410e4145800e03340338d9f047608ac7334141800e03940338d9f000a01246b08076817b00240408e611cde019c6cf8241017a399c17888ca817b3744004c0811cc239bc0d7800701ca03240338d9f000a0bbc05e8e6702d2024404980091cd239d40f4816f1ce258c473281451cee041473581650281051600280911cd207a40498e75000e0324b188e650012000417780811cc2051473581ad0e7a1d749ad41ad80ce367c120800701ca103403d41418282427cb2d416f82d2002400082ef010239840d7800701ca019c6cf816f1cd6041473b840902ca4b8c03c416f82d2023c731800905de020473081af00ce367c002804902ca05043b287d7049505a617780811cc206bc00380e500ce367c031883521ba1cf4866816f028a05a43b58e6a82df0204730800701ca019c6cf8063000a012473b81051cd644bc694923682d3020473081af00ce367c00380e50192031c0028cc5028a39ac73682fd0612053c732803d0482103489b414f83c234520a2c06703d6367a05ec0070102398410a8e6f01ca001402486d7126e0c8473182db031102de294832e8103001c07280671b3e018c0028049017a041473b8145216202dc0408d61043639b473383030a1239bc73981a50552100c7fe40b7800e2d0405e40818102399c0338d9f047e0204733814f02a60bbc0a290b5000e02f40828e7701ca019c6cf8063016e222c84c87411cd210ac73781a50552305c41a8e7b08f208c20adc5bd0b35053e05e800700ce367c0ad8e6704261b4c0a7415b9b9a05148588007017a041473b80671b3e100c23d85fd07d5053e0a290b1000e02f40828e77019a019c6cf8cc5042617dc9b3850f1ce62d0489d4145800e02f40338d9f198a051473382130da613fc84191011a32051639e80671b3e08fc05bc007017a041473b80e500ce367c28485051ce639e4201847b034e01fc05b815f055239b43f48e6e817b373473580811cce194414e80671b3e08ec24381a7016f001c072815a810300140248b7519e60572003c0071ce6020405b849b017a39e205bc0b71cde02040038e7300e201240b48e61035206c47318e79012e40fc65a8e7a816f020400381db1ce502060a78e77028a001c7398071010202dc733829d00ce367c11d80f5000a012410f8e69035a39c401f840902de44dc652873d0126002c2fb90b51cea250410e849505de4aec73782f11cc214ac0ae41ad843e39a404c814f1cee05140038e7300e2020405b8e67053a019c6cf80f500c601241cb81ad21ba024c73a84952576038c73782bb1cf6366c05b8e670bf6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd5c3f4851d27721bec8ac876306ae1fa43d783d1078a0f5c28e84db0df21fec28c86af02421ea23fdc6fb0a361ebc27b83570fd2147428f808709b6577c36986d7113a20b4017832907a21fec2f882872bc636fc26e8a04905b0f141eb94b900691ebe37d851d06ae147c26d84f90a3614843f487ae90170cbc11047af89b61be42fa85ef050e414c35185d1065e4d241109105084f13744b44087884e1ebc29091ff084e1ebc27b83d72bae1bd437d83570a3e14743eb86f90fd2021c19786d709b6577caa995a92ae61744110408786ae0e0419480871b7e003c79a8ef11c6a3cf401d80ef20921d0c0cc80791d5610343af8fda8ff7403411982bf2c390dbe0fa836e8feb3b3c17547af86ae109c21f87af0ba61fd23fbc35f10ed1fd637a85f10bde0a1c87847ed89b616bc7a086cf0e3650fc0db89208fd71fa49a347af8ba617c43fe898e884f190c3d784270a4e29a437685250a460d5c37a87eb26022edc3e889d113d51fae63b8bcb0fd6310a213c7af0c861bd421387d10fda1fd40978bf08feb190c09787ef83a231ba3f6c6430dda27ac32183570f562744228cc9103a2302a213c7af09b614b409b864314d210fc29483d90d921bd437083ef084e25a4228828712663b841228dc288a31bd43428eed2016091c6e144278dea1b8421f86f908a20e240018e330516109c33f82bf119e0bf445847eb875e05a23f4c505244e45623f3c85f11b91f8e13e867e8f5f0d5c37d86f50f5d1f660be929e8f5f146c28e85210f5e301c3ebc5af2d9a2c7c36792270cd64d1a3e8c65b2d991ebe28f85210a3a146c32187af0d721f5c3e8858d22b205f4321927f10b61f1c3ec95c1039a28ca3ecc64327b11f5e5e195e914ed1f4632186ed10ee49fc43088330fa253141af8bda8fa3190c3768ba5298a2f0a3d7cc0b1922074c54047ab976e51e45e547a98d5601c41ee959b03ca17c21cec39d0acd1e7e2b788a68f33068c88c47978ade25da3c9c6b511b110ce21996e08f1f0d5cb3d478d81225a3a3c5c0f12cd1185630a87c28f1315f4938478789024f22214c441085119ce20686728ee311ec65f476f8e4649620f6c6d303d9002e0ba800a8edb162ca9c45dd8bb25a5212cc5dd04b11dae07396548ecb00e4b3a47638b0649d2121c421048516ce36785b28ebf03fcb5a475980d657ca3aac2df2b01127e24f91268ea7190c9a043e38afa0f8a39ac6452835185630a952e8e631614ac3472f8dae5542396c56f25ed1c7e31294468e3b22a47844713928213f4306954a8e23016483d416f80da02640f1811300b200d483181bb068a05bc8d646bb80ae0e6423283dc8ce700f41228d008ce308b497095c48cdf41bc2df46678ae605fca8442258d6a089232bc72b0b12520232ac513201a0d32328c12f130d193e1ec83df00ae40f2320d12102b918b60978bf684f302842bf901f04f1182633592388c070f242f745db812242aa2e5c05b0fe916767b48ef48a2f0b5c175422186360c7415e82208a2b3c7c0b28e0a8a270af411945118d860bd2274c5af09bf136c94944a9945e5a24515449b817a1aa4b1d449390f61ecc3e387db032256ba23fd30d24fd11be5fa805f147d110e26a883688571edc31f43ef8fee0c9a1f6c41f07b10fa694e960887cf11ec91743d38cee1bf21d2c6ab05be0b74a8140b38ba602f42fa934500aa0a0c05943a1a10221ec3e3881b2a6e0cda1cec189031e06e42b0438987122b5496f8389075e2b221c9c05b23cd0e2672892de870b04bc0948a6a86df15f49e7436b89d21b6a1b1d1b50e350c7e1ae836717c10c661ab82572daa512a18ad6a123050c4e02980ae861f2b3c3138c448613196c17dc6cf2a590b26aae8b8a856f18fc14a849926dd0a46019825f0576371a146c43723f9093e294851f0ff9092e2f080bc848705d447d4239809e021a11bc6e724a908c667595ba8457095c1ab8294844f1cac80e42258e56276210fcfcb00ba47fa10ed6772b76171c9bf421b8cb25842109c65f23d507ae1e9888083d307a40f589c50d765a6464041e983d607a48b141eb83d21ae40f58c890c4e2bb20f6c5db07e6183a0f5c6b90d76322c2e88aed0d6e183c1f8862b186d07a632d86b90d76196464541dd8a120c720edc129208506be0188db4835b55bc31d416f8bbe542a0a7c06f029d05a62be812f271a13ba0aac6470b95051632380a10afe51920a0c2710f3e0b9a091c6492c39041e3da94d08193097499e91fe8183095c31f40bd886e18fa059c0ad01fe4182040c57d0af231ca033c6f308da44ac2394049822a062a009c0f502a9003e397873506c20d9c513400b809a4832004c0f72415001e02b959a800b11840594003800a0bbc0078e670102398400180070012423c73282371b61002600282ef001e399c0338d9f000639ac150829b001239ec7348e73201a0e14304937f1ce900160408e6100ce367c0b28003000e0394002800b1cd60a6c14f80091cd239bc73984052cd24b3439e91a11cc5002e0078e67000602047308007002639bc0058e69046e39940f081228017004c737800f1cce002c0408e6100ce367c0b2800701ca00140f492cd1cc645e401b803d1cca09ec1044013800e041473b800f1cce002c0408e6100ce367c0b28003018602fc07282ad19fa39ec03b873d10ca4f7a007ce6d0102) (ReplayFast.packedGroup 6 0xb5c37388af0fee1f5a18ac52906291fde0948a3f03a2299a3ebc2d72086093c2bc866f8396299a256c865276d124e80a92ca886714b4a9d43158a4a147c36484db0df6577c1ab86f9252658ec21b85b1124206244b086af0036174c8f39345050a02a4109863c855715f409792f8849f15f4a414087849e14a4219824f0926167c2c6835705560bcc36b8315010e136c37d95df0cde52e43eb852b0f5e52ec36d885b0f6612b45c7939114791f5e9a192ff270a0b7c99e466f849e0aac36b866f07e259dc9bf95ba8cdf093c29584330926167c1ab82f3062a021c37687d70f5e52ec33744ad895a1fea337c5e50c320e149f844ad8fee1fb2219c24f097a1bd4342828b086e3ad2127c4ad049e124c2d8831509b610ca256c4ad0926167c04380210f5d12b646483150926167c12783570b621634179808709b60d5c37a84ad08671bec1ab84332bbe10dc1ce802300360f7c9a2828b106d12b637684ad29761b6c43088330fda036c3fb86490cde2eba464c31509261bec1ab858d05560bcc04384db0df21764ab3934b073a0b4c21b84ad0fda1ae43fb9321025e2eb244ec9270cfd093e24986fb06ae0aac1798315010e1be4127889d09b610dc2e9956707392306a3c8bf6913b167c3d784ad113a167c2c688c10ba252ec36d8859202a4f340e88c5e9183136cab387fd07392276a3c8bac8fdb51e4629424f8df60d5c26d87ed00621754219824f07391fb6249859f12c21bec15584db2bbe1be43f185d32b511f8e1038fca895b51e45f144938926136c37d856105560d5c8ac922725520e7c03886d72bbe12b40a4831b062e007449080dd0fc60fc411647e3895a0aac36b84db06ae1bec8ac92272552124c18b93470c161f8a3f4d2532b811f8e37a87e32d0912b624982ab09b60d5c37d9159244e4aa436b84ad0a524d1c49d82fd0fd112b625684db0df6158421b835722b2489c95486d70dea4d1c32c95bb0fd209f44908683065e149ca8747e98df2183419047d794d231849808c4e89270d5c37d915905e61bd4854943b058219fa1b1c62d24fe080a179c4db0df61be437a85af2d9a1fb4318856085570d5c37d86f5055616bc1b18f4085570c54376835704c20bcc3eb82ab06ba0d7c44c812f26020b242968525180d0aae1308357010e0c5417982d70fae0e0437d87e90a8a1bd424985b91ba6488c2cf85250a4e17340be8329026e58244178f351fba3bc43e481f303461c740cc885d01763aac93f82ab08c22da2249c7d704c20d5c18a82f30926229c44e8b6d0fb2072c63988a98a5a299a453c1d118e9124e3eb86ed0926301c296812f03a24c0464c44938fae09841ab831505e61bec0e8849285571f1c3ee87cd10fe1f243e0906528de25b482e943305d20e3478482ab046a435a249c2d70dda151445384930b1a069c8ac817d2c261f243e690650f8221fc174896d28660584245871c914f04bc0e59301144214b45c0489d83a21f5a3ecc6c106ce1bec43b86db0b1a216c8ac87c72c0d1f5e1308357062a0bcc37684db0df61f5c3ec942316951f5e3eb889d16aa1b2437a953a913b09841ab831505e622a445385251826557444e48a78df622a48ac817d062a1f5c130835705e60e043f48c0706ce1b0442687cd10fe1c143248137064a20bc4538ef691530c543eb813704c20d5c17983810df61fa42cf8325180e0d9c4178ef1114f04bc51f488187020ca45248c132aba20ba3ebc26106ae0c5417982d70a5a22046098b550406557444e858d0fad227618a820316aa0b5c37d915902fa4fecb29488184c20d5c18a82f30df6136c3ec947916951f6635e86db263e216c42c862d0f8e40541b3884d0fb2212a179c6fb0fd21bb41798b9d16762e44360812f110214b4980903691030b5451395e7206e14940e68b9485e71bb417986ed110214b4416812f2602223e0e88bc691132ef4a3c8bd09103072c435c1d114610bce1c085250a4e0ca41798b3f168e219498042f3826e0b544328ec11de20bcc1b0932117a121960978129145920b60e88bb489270b6424993768faf537442544a9a7e61dda18ac51f09524d6437d83570a3a136c37c86f5105a0c542d78b1f0fda489c96092a8862b20b41ab885f2aa61be437d84a908661f5c36b84db2bbe219418a81eb0fd200d4ab98149063a0494114943a862b1bec1ab84a909b610dc18a48678c1a0c72432c82d06ae217c37c86fb0952147436b84db0fd24d1c11085b1124258ea42fc521065d20de37a86850cfe1314109482d864e0d5c37a883709521bec21b83810a3a136cb5185610ace22042908501244e217c6df800f105a3f6479a8fd71c6a11a424080ef245e3f6a42fd37520563ad241bc5af163e0d8e367871b036e0d8a417cef102c23cd2416c381001e3bc40cc8eaa8faf1b5c26d82dd21061fa418e44a98a3a1bd428f808709b60d5c37d87d70a36148425484f9024e1ebc603927f10b61ecc3ed8b8f0ff707445d744a989521bec1ab87fb0a42021c28f87e909ee0e641ee8051065e36fc52f8a610c4e28123fdc4db062a0e74b2784f88f5f2fac0e88c5c8953148425447a985520a947cc44a9810e1ebc1e886f50df60d5c28f851d0fae136c2a286f90a361ea42c685b10a06174c35782d3124212a460387fb03962faa3fdc6b92bcd12a651e8a6309521fdc53047a98df6)) (q (ReplayFast.packedGroup 6 0x2f6c0bf861924ae2f74275c2492b7511be313862b17b5116ea618aba87d349e410385f4874352e4a814385825e4fda1b4d60d16750c5e36c8326862b05fc2b983a08083149c02042f388de2ff410181c88293034cab9814885cb04bc59f4231825e07220a4c6d7216e0522073c0e7122d076e094812f14c9067e22284790ec101060cf80410a4a146c04383570396076c155812f10ca1fa40bf8a6483b7076c53689d11459076e2be930114e628dc4dc82d702fe203c87095ae833f010428d85230a4a021c1ab86f5033e15f4097930103b61b3c2d3871b06b6072c5398a37137205fc1f441db83962a1a0cfc19f06b648140e58a6e833f072c5328a6d145a29bc527817f0b4e58243e49065033e1f6a0e4d38d1371067e30f934f0709010628d8525010e0d5c13080410a361bd40cf947917da28fc5fb8b9102521b3c2d3871b05ae05fc3ed835b275d070e2c6926e833f146c29286f517fa2fd41558c13206e26e436785a70e3605fc407835b2dd901061ab82610dc601045fe8bf5055640dc4b88a490ade05fc268879f250a203c40b81c303922064870877b0f76153c2a596090f12145c241836908924c0a020c6ff0dc61ae40cf8a41113628fc513856f02fe134409784eb250a203c40b9015103243843bd87bb0a9e152c2a896090f12145c2cb8369089201040748760833f04a4118931f0dda066e9808b90810f0d5c1308087062a066c0cf81db0a360bcc118c2e5046215f451f8b9117ea04a44e842318dc6214483293b504610b965fb8867149615f444641db8a4e066a0cfc19b0a4e0d5c28d8dd302fa0bcc0cf81db039607cc3f4886483b7067c0cd852706ae0bcc043851b1ba605f40e593f50afa29bc3f48a2c833f0c5437d83570336146c29385231ba6489c2cf82f3010e136c433819f0dae4aa49a3832f03b50aae09496c283b704dc91382e51242032c0db83170c163bdc0448dbf2d85067e09b83810652557477896c3244e20ba0cdc19b08b609841ab8087062a076c3fb82aa8337116c1308357010e0c540cf86d703b60aac35b819b0fb22e520cdd55912de066c24ac1cb0a4228c20cdc23703361f6c3d881952c65116e1308357010e0c540cf81db05561b4c179845b192e147430f8c3e88b7067c36b835705e6021c18a81db04c20aac0e88b9d16ae15e437390fe85570bcc25682ab180a0b260e5883285571b8c0e890370af20b5c8218129296d076e0cf86d70da61adc18a8357010e098415582f303b61b8c17986fb0af20e0c870845b0e0e16348ac817d29ca0b2222dc6e329ca5572155c19f0dae0d5caac8315010e0bcc36981db0dc622bc0cf83150da631cc638862115b9076e0ed8bc918ea556437388ae83b7219c0ed86e71111076e2bc94e4833f0c541ab82f3010e067c0ed886705e6116c5e482ab18e9116e44486e724fa07445fb41db833e0d5c1798880833f067c18a845b092a1fec24a86fb062a0d5c04382610e3a136c2b1858d06be14840ed8579039629ea0edc6e30e0e1a2c0e881db14f51fee60285ad8a42073452444958df6136c24a8562846308c481b449586ae021c18a858d04c21b8c040871d092a0d7c383868903a2514463944958dc6020442890650461116e22d86b9010e1b8c998445b8df6136c0cf85630b1a23a42d885ad2bbe116c06d419f86ae021c26d86fb2bbe05f40cf858d0b5a16c4715855d0312008c24a87fb0dc62184421887b27ae116e324845a90c31ae41ab82f30af215f42bf8861172a2fbc16b85212bce290a430c89d2dc62ebc958886101b618643249239178922769e691072b811fee1ab82f30ff615e42be888118e91fee24a8357062a0bcc04387fb111214844468a388ff712541ab82f30ff6301c29088c08ff70d5c17980870ff622062908c068ff71b9c16b88af114d12561ab831505e61254256cc9903a2304a24ac357033e38ac2c6922702fa0c54043826105e61bd425685210e3a1fec4408c050af20b5c24a47fb86be1b8cb0487c90f9a4194377819b0fb512b63718081108621441c1887b20ca4384256871d8ff62f1a256c23106be56e4ad7423184061f6a0cfc35702fa0c5417980870dea067c118851d0a561c7404088670dc6125416b84ad1775219e5e88c7d05571b9c155471d86ae08c4295851d02fa0bcc0438c07276a5b8c3f4824e892b1b8c1c190e1208622bc09484952b8228dc2908bba892b2924290846e84630d5c37c84db244e146437d93470bb214d449092932a1e1584118860b251d0b9637c8866833f136c37d8357244e146418a82f30a8a1be424a819f03061c749a385d90a6a0b9496e95ba8e3b0e0428e852b082a106409b83291b7e003c7ed8ef11e6a3f7423e85bd0e3921865e18c010fd2324a3ecc7d9169d20de63988338a4229ea164c833168e0b24b0448338ff62134b098c128ff7074481b47f78af24ed224ac4db0df615841ab92270a321be449086af092a01c426d86fb2bbe18c422d462d8af231d222dc6f511390c561ab852505e60d5c04383150c5a116c1ab851f105a2e4222dc51f0c5a5b8c3fb8b8f173a2e54371845b0a522e323fbc51f0c5a04bcb7193b70dc607445e4462d8dea18b23ebcbe5075e2f6222dc3af094e11540cc845a8c5b147c3eb805f05ae1b9c45794630706410c87087f7169618b40c8884c8fef229c0c895c08faf) (q (ReplayFast.packedGroup 6 0xd5c0e1851f29460274130804319022efc5738c692bda1ec43de960516ee017c0e58a708087147c1b186f502fe010c63882310252299c02f8b6d2c261f2456e87c12c0908c637a84eb16da071e02f866e808705fc268812f2bda07143d887b9103243843bc8815249e152cae0878909da120c22380431626166c4128748813b066c020808706ae1becb6c81c7172a2fe4602817f0a3e2fbc29495ed025e13443d887b910321de440a924f0f1213b4212809d075611cc3eb41c78462021c0cd81c717f908c6179819b046216b45fa42f38462147c0e68494846309841ab80870336139437a823106d2057c02f82f3206d0da61b488170f7604bc3ed871c86d304bc4dc423184621e7c1b485519d9e26e22a6c65b28f5116e3e48813137107a626886e72509070e0cd81c304c207a481b808717fa05fc0208c0508b6304c32c968524720924212925720d24a2a22dc19b038609840f49037010e2ff40bf8041298e1b4c37a87c306b658243e5866b0e2e48e42c6842524c507a61ab81c3033607a4020888e889317643c941e988b607a4020819b010e070c0e88c830a421122275d31920e2584a22dc1e90082066c04381c3298e1b4c1ab888f0dea1f6c3d8881921c20d940bf81d119050d96b0495c103a20d6c64c8c8329d253d20f4c0410336070c097812903a220da0e1c1e9038601041b2845b025e04a428f84958a5a28fa22dc45b0a3e07245f7445b8a5a07240e6851f147d0d960e181e900820d940e8852d08931f6c0bf87b121c2570460381cb11750d96020812f0252147c0e888a883d301041ab81e903a20d8e29687d883d32e54296871c8387010404381c317f2071e29681cd1481070e0e58041010e14b40cfc1d114e1066e04381c3033e066c0e381e907f20b5c30f862b157a2adc0bf82110dea234422d93e92bde07d41438ac105d619fc3d886492a4107a60e1819f008218ac55c41c3833e187c37a8087038e066c0e887db0f76218c3d890e110320b5c020931f24fe1a2435b81e90ae605fc19b854b06b6163438d87e9192d067e0e181d1033d070e0cd81c70082021cb6c81c30fb64c043d890e106c614745f68bf102fe186492b84eb17e50d8e3ed87b121c215420e1c041010e5b640cf819b038e1bd40e1851d039a148451d41c3a6021f6c3d890e110320b5c5f681c302fe1b5c1b141c38fb61ee440a82d7137241fc5a5419f83360b5c0e38041010e098424a819f2db22f645fc895f0a3a05fc5f784d103862d3c3ed87b10f7220648708779102a493c2a58337033a13b424181b306ca03a491941c380822594474882d1806188455c419f83360b5c0e38087033e05fc0f49320833f067c0e3819b0fb61ec48709613092a01044748087185e27145bb882d292e32020cfc1c703361f6c3d890e105ae0cdc1ad95c124ae1ee43bc8819092a1b9c02086f50ae6410c0ce819f0a3a1f4c224924f0a9a070c63a419f849230fc367871b0b1a067c2a647d3838e066c3ed87b121c20b5c19b835b2b82206402086f50a3a1f5462687ed09a21b3ca7a449583360b5c0e38041010e1bd424a8c01187231fc2b9817f0fb61ec440c90e1066e584cae0835b16fa324c36b871b0b1a152c268851d18dd12560209529038e066c3ed87b121c212543218041010e1bd43f4817f185e1f4c62a47e989d6495a3e9c65928fd12560cd82d70dce071c02080872086528c28e8573185d066e3e983570082066c24a8b948fb3072c51847d5879247fa3e9c04106ae071c0cd80872dba4c045da419b83a21f4c043835700825b740e3819a8fa70d5c0e885210e3b073451345a791e62eaa251d573006a17849a641c78e3a049c04383570df61fa443081c709a613e4290851d2b7a0f5c2d3894d094604a450d45a782522282251c4d32ae64d3497f92790b4e063406f81b907ee556a1b1d60906760d6c3fd88650a99071e3f4871d025e2d2c36b8087025228fc4ac895510c20d5c37c81c7099e174c1b185ef0d5e0e64ab98ef92c72171c9564363931e3f2a0e3c7e9025204bc51f871d1696054c36b87d9010e2fb40bf804117de2184b6c83570df21bd42e995670bde063c433883110b60d8c37f81c70f9620842a5858d24ed0db612491e2838f05fc4a9895705ae582419d835b054a21942df80f7038e06641b687d30faa43348b6886d094611e473e8be308ca3c2a1b1c6d906c5219e3e3881b2c12152c1ad88658b1a163c38d8bf690c304bc3f488610a4252cc3f485210a3a18940948a3a90c31fa4419cbf1105f189c55a47e980821fa428e812f105e0744637862715b920be09780410fd2147438e882f03a2010447489b315ba20b43108c70905f04bc0e88b6c905b1be4a5c93430ba255a23f4c1d1025e01043f4852129125af23fdc249033f10948f140ed81da067a3f4c1d10fb20104043812914e2294c0bf87e914fa22ec30f8a788fb301041ab87d90a421fec0948a308ff70d5c0e8879e8fb304bc1ab879f008220b238ec12f06ae1c743cf8041025221ac1ab871d0f3e0104290882c8f3f04bc0948b910a42289a38ec12f0e390c562c783148e3b01041ab82ef0e3a0d6c1b3879f0a420c24603479f86b60c2444c471da022216c3e381912ca51c1e24c843c8ccb08a4332954a87d30fa42f741f3825207ca345c2510c79169e355941088df11bc22d455197ae) (ReplayFast.packedGroup 6 0x2846678cf119ba339424482ad0ca606ac422876903010d2600b85d3086e18fc12e834909c20f548ff4349802e10dc2e9863f04ba58ec1b2842d06860f541e196d685e3154c37186e5186e136c2a986e30dca30dc4338c21016a174c359818d0ad2155c2ac91e32ada030412e825b06960d2458e888110ca028466e86c90dc61b942a98c370b021bec05a85d30d66063429a95650a162d9432a8ccb05e2334a2b4c0b50ba61ff42a986e30dca30dc43386fb184230b405a85d30d6606340608569163a0284440888d069e0b8c09787870005223628189ba90cf154c37186e5186e136c05a85d310ce1ff42a986e3031a02d43598be123c60d0c951875290cf1b8c2a980b50ba61b9461b87fd0acd20de1ab8866816b1b8c2a980b517c2311441b95bb1892186462585310ea520de3718553031a1b9461b80b50b062f8426a8c450d221ba4346824904ae2c7410094b10f3a09cc56746379c5a06fc2c184d50ace1ad412d83450c6e1bae9a58386816b154c37186e5186e136c37185530dca30dc05a8c2d188a26740c692932c76061c1b2878f085a2b3c1058ba703fe04bc67c442d802e58ec0c29293086e161490d9061098a20dc109825b0c790d9600b963b030e4a4c21b8349085618f481f84c5014e3ad205ac5530dc630b462286e5186e0f641b280b509b610b205ac5530dc630841da86e5186e063437d86eb0ab202d4444c257297e0302375c5530dc61bec0c686eb0d221ba41a88257025e2c74a2a9328885b154c3718c2d18420ed40c6842d0f1e02d658e80a119c202d4029812f1a0910b6371855319462f843728c370ac21094216875383a230fa216c6e30aa60634375868d0e5649b458e80a104021d4a1b2c5530dc61b9461b84db06ca0084216436587b2154c3718c2d188a30841da86e5186e063444486fb06ca10ec2ac842d111a007444786ab0c6e0d4a447cca3031a529444795bb0d8e513a447c6e30aa62d9462485132b26353a446c0170aa61b8c610899d031a0b849508b1d016a0284670442d87b2154c3718c2d188a30841da8ca3031a312c30c8c490bb256ec369944e86cb005c6c786e30aa61b9461b899d031a59dc2b48d89030e0d24241842b0c7a007c9b98d87072a0d9421648898dc6154c3728c37031a158c19f8349121656ec6258619189113e61eb935309f1221605a933900a613e2440c0b5267201542fa45538aa621b639187d0906330ac8be8c428fdb005c270963500691ede2c085a30d521a8c2b086310b7d1c960e88a528d0f005c3db45bf8b461c9219ec585086e18f419e86fc8aa7005c372865b130a1fb40c6454d81423362259c5df2c710c5e2d793ba831b1b9c5c686e7062e2e7c348818d0f664fba0c6c6e709662e8c2a9818d17521c8437587dd106215342c685bf0942196c835835b293e0e322a6c6e70aa606342a68ba889671b9c0c6852517510c5e373818d0a3e2ea20c6c6e70d221a1ca3c818d2bce28a20c6c6e70a422e7a09cc6e5204903661a4818c81af1caca3340b7820a455a038c391076d01be0fa93c680db38fc2de8e3c804b160495140238b064ad200bc0170396009200bc017004602dc451406b88f60f92013c5450879008e295801700460c8ca1e802711ae01ac310898c80d701c403785d92b8d008e013806b004614b44c9406b802e15041934023862e005e00b802300d601b4455406b8a5601aa011c06b004614ac27293508047035c03580170a56148c46194db11d1005e0af8023002e4e94036c51d00d701ac09380d7287a008c00b80d9130201b409c40d9804e146c290939680db4c042ba852711d101ae036806b02f636fc45140d7a73a14a406c80d720be0e1c012905f00e201bc013891913320d8439386e10d8e30444c6402590da25ac2598017004a4f6c10744b3896601bc035870311a121b62fb955712e61c9c259960f0dc121ae72c86a9252512ce259894c90cf095c95083510d421aac16d81bf0dfa1c3c93248658d5e0d2cb31486190c2219464d8629188d2196311861d188521865668af90c362bf242bc6ab0d4e1ab43099517292520de25b84c512550ba6a2a82e90d221a5ca0f482d8c92546a3fac6b329b2505a2ebc5d703c217c21bec37d02751fb636783770e460bec33e867f0e2e0de442b47e98de219f2328d3e907bd06f6328812f0fe90036477800d0379156e2ad84972b211f661ab834c8faf136427c47d3aa16576a3cfc79f1e92120c7a6479f890e12047a9433386662e6a3c9c6af09c3138c27080348f0f3bd45d385f28e93030424c92648e630154107471d8dc61b9c5e845e18822250212ac5e104aa18ea38dc35704ae0a4a344c57d025e3bca337c099248d0d1e0db8347124116b60788247274e48ea2cdc6b523e9152e80890172865115e371845689d715f4a2f4305aae60c121dec3bd0e61125601d80ef02ce01da239c091053643721f4d45505d10da63c38365a2be589a1b1c72b0b121304342847101fa0272179c7232c350b261f494b92679070e12b961c83371a9c3558610813b11c4442846c810f021c63086471669021e32286431645010e322864315190106020819b010e010c04e835703862f1ca6382f3059231ca179cc8302fe1bd4272812f2bda13ac3d88b811032438436b836484631afc2c790748087010c0e1c1d10139010e04380410dea)))) (q (q (ReplayFast.packedGroup 6 0x1ef417b815f0bb6130c16c884d2cfa4bec17c82f50352077c15182670ad21af436d885b016a093c993824d21fa46aa2edc75317c10bde2a1810f846e04e4293810e84cf49fc43187e110ee5444245885b016a309c5ed9671071a099c0e785da821f1af40f4860924fe21dca88885b10b2218c24587c70f7a1f8431b82d9109a59f417b82f5011e043c15186532212072c463465382fa05fc6e98bd68c6f2e340e58a288c132f840e58a5a846f04e40f48b6516be2cf45a48b5b0d7221dc2be858d046e07443218b5d0cae2d622d3c43b0c7115a616c901113e6152c4ae885b10c6122c3e387e12cfa56bc884829b0ad10d9e1b3901521c2212c2c685a72ca516be2c793ac8b4f05f4716431f86ce05fc18f85e5109d15a607a911a863f05fc2b9831e8707591caa5431f8706438442641e983d22d240f4831f171907a62d3835d11e62d9209cc1390a3e07a20c0c2b9030107a62b48c4303d218242d7864506ae2c6a304c1e90ad2310c09c80b50a3630f42bc86ef0f76182458d947116c61b441ba876e8c131c8c1ab96870b360cf20f4c56918861c8c09c81e90c6e19143218b1b0c12307a31bcba9016a30f42bc86ef0f764f0c56645af8e4604e42cd96870b5e0cf427a45af8e4604e4b43859b1836191c58b833d8d9e0cf22b4c5690a4204e22b4c5690b5e2952304c0410b3516be3138a028aeb1884620456983d2072c0e68bd8867b1c8c3294125824a07ac01a43058b5e15a2152c1bb0a3107a628d813991ca07a45ea82a5027207a46138c2b067a216c18280b5182a18dcb72433da02218645ad9541185107a633386c50d62114c304894f17b61c8c09c80b50aea2f4c30a8bdd1566196c3b7833d06ea2f5c5a484d103d115d65ec8575016a190c1da812f08a9199e304947917bd182633384530e461f4409c87230c12229c32281d1162a1f5cb5e835704ae205ca6987bb26322d72453c57d016a214440981d10fad182661c8e53186226e440b87bb03a64c643048a548faf30bcb5e89b8802f005c3eb466f802e19ba3c9c0170f25138600b84e08fa7005c3e947f5802e1fd2251c01709451c4600b87108593005c1644149802e05221d0c017074110ae00b842a8193005c06443a5802e0e92109c0170425228e00b90ce800f005c00348a1802e58c244ec0172dbd094e00b82529137005caaf4899802e5b5a447c01724f1223600b892a9103005ca0b4867802e5ab2336c0170cd9217600b94e690a7005c93d4845802e566a41bc0172b5112d600b84b48ff3005c4c447eb802e55ca170c01705c11f0e00b94e28f6f005c99e4795802e45723c3c01725751da600b89268e67005c92846eb802e47c2071c01701c500d600b803489b3005c26c466788a651e432ac1d11879194e32d825703021c5a31bc72309ea196c1b5825724ca060435187168b4719142d1460980be2d7a2dfc3b51499168e10086888ae3196c21b828d1cb2589435182b90edd13d632284f48ad31b3c3f5413990da04e21b5c65b0b4616fc3db91810d4a1b44b0c928d21d10bc60e98a5483d307fc2e782d50e66506209cc1390d8a0bc46118b9f184e05fc56281ff03d2213a178c13906d60bc4391856917b2073402f8a3a8ad31c8c0e881cb00be294a178c13906d6130c17884a109a215a45ed8bdd169204bc16b85cf0d8605fc22d83372a0e214a2b4c17f0a9a584c3e48553a0ca58322a6c1d116b9130e5c681d117450bc600b95ef0ff21f0a0f4c35b0edd04e609c81e917aa0c14152c1d1184907a6152836b05e2528c0f484a197ae074461741e9816a134426181e917be2c2c32286670b1a12820f4c1e90c8a13e60e88b1483d313e490181e889f3134430c81d1016a30eca79866689872f6c259c1d118710bc609c872309660bc402086fc8967005c977865b0e461a6c34e80150ede1c5cb0c94590d0606fc15c913889434d3c30c8bdc85e3196c391949505e1114e32d916286d704e4182c4c105e71c8c92d42a5a8f22ea209cc8e5027106068fe84b32c3104e609c8181183e306c30c8c1c8357196c17981ab0cf906363138619159504e605a81391862308c61a84c30c8615ec428885d10260daa09cc2a50c8615c40c680b5060a30ac37787cd0c3230a49a796770f8656ec2c6842506b6092409c869706690c1615283b50cb6190c2b88723016a19f425082f1084a114a178c0170cb61c8c33e82f325de36a431c91f10d461dba152cc43054a060462042a58c422b220d5c0170da24dac8f88716831b2e945d08b9f076a190c7724181a6e2171c30440b5802e1b8c37286e7031a154c4cb899d133630dc05a86b30ba60d2461082f109aa160c27c8181030e06140d584390876157417080350d5e076412e904d2c3a084c07283050fb22c7444080a119da335466e8ce503660a942438794860b005c3718553016a06343728c370302061c4ce834905e2160c2e984d509f206ac21d803504ba587432f86b305c2061437541ab802e061c2c185d309aa13e48f1825d2bae00d20c0c0170dc6154c0c680b50d661b9461b899d06920bc42c185d309aa13e46108e2d0ace20dc21d8b1d05c206041aa961d26ba0c14440854c8303005c37186e50aa630dc0c6899d016a0d24178858309aa159c21c843b0d66174c27c82e10d5e41347168837163a3084373825d0c6a18dc01a88810212) (ReplayFast.packedGroup 6 0x260d38008808b069c0ad401d803a011244cc8cd1131219e373930e84e719141394253adde094a06ac0d510cd19b6b69866c90bb538442e48f98e5649b2479c3b307622972478c5732db50a2646094fd29ed02c614480b085530aa490c48ef8afa5212474c52b2b39237616a88768e1f06dc38748d98c321d3246bc5b5235d23460c288570aca1ab4ad94857830a159a3a6c74d13c9214e350885685f71c8cb4b885305f5183e2be860e82770de409d48cf810a2dfc30c8b7c8ca7194c464c6190c4e2af2461c57d0af22db2431c57f0af22b4a2a5d01110c61f842a594752a7d23063699334917715fc5f348ab8af215f463748a98afa15e456e43e985aa04bc1da83e8914f1af4b0548778afa04bca48485989a6547a397d3e31c7a10147f5470589a6160c2b08567097216c449046db8d721c12362c57d28a119a69e38aa68ccb13840c18f3e8cc70d5c330c859051d15a6395915289e31af416a812d2641118e35985ed09e10c36054847085ef17b417b41ab89fe0c32042c1ab01090dee1bd86692a550fd61e885ee87e713842b041538066054a164c5ed0fa5054e018801f0ad1021616485230592146c0a982c90e560fd4a5c846307e61a1416786db040e0214362905b108a478a1f9c2c907ea054c23183f30e560e6c10884cb0cc219fc8ff91b90e5e084a330c2c90996054c33c8661010a5872330c2c9097608441fa876902a6118c1f9839b0bea40c439743f382a60e6c39585d10cc2198c1f986848cc7054c9a183971d4a198c108872f0ed1118e39586b322a616247e5828725450fd60a982c907ea21dc23180330cc9118e0a982c907ea118c43bc5050cad199600f82092ba9118e2e9866087eb054c16483f523fe3f2c02e872b0cca1b5c3598209210e55dc1ed81e708c6173627d85cc8ccb130425d839b0b8a4aa41fb903125210fd6395816b07e7174433286d707ea084426084cb0736198407183f30e5d1fa635985d32acd193e5f18647161906b697481ac8ad30844211c7b7111e17ba18dc65d26d90b262b487e90db2054c3278211074a1b5c197831b02b2142427f82c910ee421c2118893883647fa211c6b30422079c3ac87b7084521de10885f52b8a1eda405c22d2ade4cfa2b4c7e902a6193c9a193e904220e9436c85688fd314ac32747d18396074453c46618bde47a42f844f189e21aba327c64f0cc21f4440581cb0fd1202e31589688ccf06dc8b246618a42193c330866702a61b6c2e9880a90b35184149480b8db2054c1cd85ef0ffa01741ed83972aca163406d86490c711fa69d18ab28faf1fac9a646eb8d561baa3a9c2110ea51f463e886210c56295a3e8ca030f57187c5064753806a223c38fc3c30bdd1baea8a85f08cc31bac32786d902a61acc108854307a2134c95886d70bea17bc02c9053111e0564405431b863a198418d46eb8422054c36283c307aa1fac32786d70d66199c36d85ed05ee50a42eb958f06b6048ca8846db9f96054a36ac2b12cc91b4626284b701c51b168ff81528ccf56ac55446618bae5632327c6d902a64d0c9f4805d0ba21acc108864f0a86575c269889a8c9f14840a9864f0ba24d0c47b956c8ad3174436a86b304224bfcab3814f0ad25512327c21126864fa402e83c30fd6174436a86b30422559c29a814f270506ae3918211035518de2c086fc8aeb0b0c8d4415382a615d4291818c8aeb054c32786610c6e15d40e986528cc318643139529141a074c55e46539812188455d464f82a614ac0c6460f8afe313a304c6090c1d15d62ba8aee8c6f282c3108a7e8c1f2bec3108c9c8c1318643138afe8aeb1884647418d8e3e063438f857515910fd633183f50c1d176e35485608b4b136c2d8955a8987032c06785b689731ad426a86ae894312e426480e286e30dc41b980e282a719640a9430b8de21a120a9c30b02a511be32c830b87e20c2a188c6eb0cf90c3e2c28eb50ac2029c27042f1851e1cc414942298976038a0a9c1530a42054c28d82f082a7054c2c6830f0c92198406d8228861f054c280830b8bb236ba178c46f12d2189c31582f1187108a6114830e82a719640a942298c560c420a9d34f045211bc36a86d90a86054c25086050c1e13f41fa84c30c1a0b4c16d830b24fe216c3d987c72b760924ab196e30f564ed42f282e689871fa410886f10cfe09fc05b44a18daa23d2188c62515f50c2ea3c84c284cf1304327921a845319642d783d90a4e54f436c8211065e182411485db0712267c7f382670b4a16a428085050b8a038c7ef8f370d023f8c07284891a7e48bc71b42678c121b5425083110616099c302c6a90c0a14622d7c72b28f912861ec85db0712224c25084c30b5e2b6a304c6d527aa066c0ee45db8c4e18ac52a8c1b184e16be2bd8ee28ad31aa428795c6898730b43128c7889432a0c3128a5a84f3191c13c4367a1e627dc88442f982260c7217bc7eb0fa50b661ab95fe854750cca50953e84cf14d46d741c9821e2f7c32a810f02d32f7c0e58a59175214cc615920302d207241d58831186a10dc90d424d85aa1af4af285af10f617949e242378afa15e461241a98da60872087c13903d2043c0d482370a3649fc261885b10b21f1c1b3965302fe128211bc13917c21d4c299860883532d240e581d1143a14cc5ae410f827207a411b86bd021e1b6c42d88590f8e)) (q (ReplayFast.packedGroup 6 0x233a3c2c9a70a5e51e45b8468b8c4e1864b3b8aa28c1f1f34324860e8d0710c431e40ab86ae095c4da822b086a025405582e110ba510c44e40a9886e161403a84db26b2460c94981b90d0611c4054888d04261a2a341c6750d161b4213ec4c10e561964add8683002a09f4113442b8082089c00a8568850b095c4c44183a60e13043958589086e0d94830847100ae02a414582850d06126c215818304251d5eadd83410891176e09c809f8cb6027a229c58500ea0a8a1b2c585086e41b434f869d0ac23cfc72c81b90cbe084c186c6d106190a8e21b80c111121aa41b240438bc6073c22982a30c3218942ed87850af21d5c3128043043611bc087478588de30622edc5db17d10a8e22981cf03ea2a74a3787b10f6640543ee820b153a189430c86d90ff20a8c32c821b13350a8e3958be9183a319426382a28eaf07d49304453839e07d4321857f24c1073e7e581cf03022f9c22981d118b1114e0c08fcb039e1d5c2298c628eaf3f2c0e7818117ce3f2c3ab808516cd1d5e3ab93190f621ecc80a87dd0e5624823abc12f0a36313a37fc425049218fa307c87f2865060643481810c1e07440e581cf1f96148453b460f8a360602278c041044906060c08869039e3f2c29384f08b4351e45b744f1a8f21fba194c9b50b4200540124181839e3f2c3078a6927ea21847e581cf14d204dc36c8085065233fc434864709e2010401285a10dfe06046448c7915061d5c5e645a18b425b44355801f0fad13c650a8b2709e22c0a37fc6ff0f0a0e0477848699176148443448bb9f96073c52288a7010a2d42434cfcb039e22ec434487580820d62434d42317e1194e1da84ec839f02140e745db83a2316a2d0c22b2da24a8492f89b5113a006c0db818b2d061d242d084390bb5177e92f9487136914de09782ed0bd2278a1f4c7b3122d073e31381cf0c32189456b846f1585073e10886190c4a177c7e58653039e18540e88af0839f190c30c86250bbe3f2c329857f039e1af416a83e910d22b9456795e70a6e28422efcfcb0c86189430c857f0db21fe42ef81ce8ca7194c2378ab290d3074447388eb0389177e2ef86e321fd177e30489a7159d073e54d846f154507163718361204e07140e7886910ea0a84245931487d315fc32183e88b7f23cc2df4349ada60d22068c01b01a110d62ef8434863f1b9418f412589ae0492331c0cb0cc50c3e063830e8ccb03dc6e740d181a219923f6c3f30fd9116e097845a913b03f444e4a018daa0c823fcc2110cb6185406b818c8f1f095c3c7922a8faf03043a4843c8f070d143fc43838bb20e0a33dcdfb07fe3e1a277c78321a50fce04b809b0ac90f5e42283f284430564110431b8ba618fc18d961c83b713bc33d81da878b0f5c1e287d693fb1acc41b489984ba22624fbc65b2c390ade1ab8257056d27ce88680e693e35b4402b822a93d715fc22c49e58372038a4efc6d311012766547864715a1269e32c80d6917b05cc28c470d92824dcc31e466195b20284549446b8e1a169a058c0550161060632d87230d9e0c2404181810e2d0b3606682cd05721984149846b0d0508be2eb822e906331cc1da8c5c8bf312d481e406780ce57842fc476f85822552352c6a30d4a269c4aa43af875e20c215ec2bd05f5020e391865b01061dba289d395274108ce11985131179274631d863d0bbe10f21aeca3706ba288a4e2d6d100a608aa041d1f70e2d00f601e80829377084c31d4955a87657342b14687806a10ec21545a792aa026434385a70069269e16082b90c7518b62be862c933f584c4cb900e933b160c28e830493371b6431280d70391266632186ee932f09240be849a93130d341c38839869a06dc1a945bf949e16fc52a44cb89961a122fcd3610069124e249880e89cf17ec2fc8fac88ab215422a92f11072139a148c5df052210d227ac4f51836191c58b43af93120ebc63b49938afa15cc635498f8dc61b9c66e898d9766028458443af875e0ecc630498987620ecc6284987839a072c60248d98fce23642e1498594f6074452447258e4a28ea4c0d57b0c7125fe3e88a4692fb14ec3e94435886a18fa4bbc4392451143e287831c92e70ffc7c94971ab7625024b7ca5114b6163c529496b8a061aba4b2c4871199209e41393bf07fe3a3c00181931da925864a093732531257e7418f2904ca3cc21efc03107bd0e0e32c83832b7525764ae8e0a85970b2c70885f91c31117e33e845f0c7125767d184031f4d255631d863d01361a1a4a9c05b07bd24265018a570c42296203bc29d00ed117e22f95c8859717ec484407781e208ec165912300ed253e7008e0507f637fa4a6c03b0072000a49bc0ef03ad022608180888faf223c3eb49338ae63202495d5c103221f6a45ec2bf0e311a4e0fa88bc86ef1a4c2764017917a0f44b678207002d04ee020813b052b026404a82948277010436785b302760ddc3b496b901c5249e9ab8e0a924350cc87d953e923315e42be8a66922f07fca374861a88a4f6460046058d461812087c6d9021d06360c68860808b11f4022401d83c200721f3c0ef07cd03660db80d8921b130481c488986ae222206ac0cf01a91db609c8c448e3f175438f44d789ae1db2470c57d11c10ade15b863a91f7018c84a41558afe055244ec0951139233620296588ce30ac433840c9813203220adc0f51a59) (q (ReplayFast.packedGroup 6 0x1b4340942b0c6217c42f787fd0c6a148427b823923a217c42f7805d10ba1a1439392270d021964336406d82a2003c340942b06121a1431885f10bde0d546fc863523a2017442e86f304a6046408d85f10bde1a1439391d11ed20c9c14993d11c6601b2129c9db0d0a1c9c2f885ef064e23a402e8ba703124f4406590b300db36fc26e893e801f50ac04d86b3001e157c7e5806d2686174402e889b211e1964aa541d9960e191c5d840b1840e081401a406d9f96003c2ac86b300da0a1c13d82b480db3f2c007806d22623da40c4406d84a63f2c97080b1001e15642af8355061237e4a15815101361acca2b81851dea273421c85d323fe56940718d3f0d5e1ff402e884501ca03240ec82f900da14ac13cc3250d960cba036c3f9079e36fc13c806d116a0b4213ccdbf07f2253413c8747101a104415442f9a3fe21140ec83f90ba6026c359866102be17840a682f905a2253413c8747101a0aa627c90d31f523f741548fec89f33f6c7d38feb0f524862168ce351c7e36ac71e87a9011a199213cc94d00f1094e7e581f5001e15642af8355061237e4161942b02a2026c35994ab05a20b84a2b8253111e00d42f789db0d5e078c498870d04f21b2442f872e84f3155427c80b504f2074460c4555816a2c2c13c8bd285a33f2c168828706b10b467e592c9001e156435982b587a65872137c6a30d562804ae9400f8ba617c42e9800f0dea1bec137915882af38d411f8f9e81434f0459680a118a5003e2aa867709325a1c3fe826f0136003c1d0876902ae0702007c5550cee50acb4387fd056a02c42f7805d0f860c24168913102023da402e809b0d66003c2958661906e0572007cba7013614ac41b83251b7e003c7464555a856174c8ff863b00ba1f0c964426f8aba15547e581510cfa4f7431a828704dd156e2c0855d27fd0d560a8872b0cfa18c424c85ef26da18d439586850be21acc01282870b024ffc2ae826f86b227341aa41518ba647fc0a884c70a3623da0a8d1ff083647fc7e5805d073212349b685d301361f5c0a889fd231505467e5848d23fe4db42e981510d66017404d8399106d08f61378247047a3842137ce2f047e3e720a8d1ff0732123435985d31f964db447b84d50ab638b42d8904d0d6e1334082810301fe0394364873303b2078c102832709ba05443d4826f1c7e3ea47f68eaf0072250c90c426f8f5206cc1378e291f9225947cd426f85f21eac2438661011a09bc81146619d4223346d5426f90c60994330826f1ab249523d5cfbd238e3ab20a8cfdd1c6a3f5c7e38f9f090e0542399c6b30ba647fc7e5848d26da23dc26a855b1c5a16c436486d3099a041408188a10a42045408d866d865613746df89090f56283a2d8c6af03ce0484450455b891a026c2e985b111261ccc266810323fe3f2c02e86b3091a4db404d83990ba616c4399883711261f5c01088f70cda156c281852110920cbc21348498d664d9a399c72b0ada1cca40ec0ef00fd16c624691ff0b624db23e8c2bf2cca22c417e885288b701a4049848121b90b1e07a826d03960b1a1f0ca8b109207ec587436d82be1f440e68c0286770b5c0bf83e108b610941b6833a8a2f0ed447043e1825e05fc28b881d249d0a161ab86b30546174c0e182571df210d442e82e105824a841f082852026553243cc1fd154921a602091fb052d0dfe06680cb06fd03ae075847282a303c40a8483b88f2110486a47f98eba42c424388791ddd1fbe54b8a9887bf006c1ef47d7819a47e217cc06300d238e20d7c1af02661fac17c467b8cf63e123e9d6ab142d1e167d184871f511cb61628278879f4f442f74149879e0efc0a487b6845b4ba4ac6834c84431acc35485d50dae1fac1108034829305641b2814904590d9636b83648dcf10dcabb468fa58e26ea087c12f021e419c4dc468da5124a62345c05d0069118e3f584628d13174c72c45e583c206b22edc5ef0be201743e945bb87860f543f5454b842619f225ecb010c3a328222ac57915e5100e0978ae2879704bc59543c78af215f4592431f87660c7a1dec20103fe27fa1b2c2df2bb902a602080a906c90d8e16d925e863f1154346868f107617aa18acf8d1f1e100c4a74229820a08a2126c1e7006907160199402821f05fc396409f8c8a080437186888087189402185e30bb6027c021810f0cb2086c2d7846f0086176472c8625016a552c10a81c50a9a093458e88f12999093616a905d0f7e07443d994711629071605a8b4916165b64a66410f813e189c30c82110086232408784bd049a2a8c2a581c528f2147463d41c583a21b8c30c82751266275418a81c5058617944168680849b12f42c2843705460ef48308471013a0f2c066954701fa0b848e888991311043e04f88c90c321894108804318922d8405a8361021e30cc2b9824d062a30ec1618568821f02d421b82a306c62c6461d85bb2999027e31285e3021e11bc04f431586c2476c2f29026813f010c31285e3021e027c18a86190db2236446483c70a961a2c18f81d1192d0c7e30c831f03a23202345cbcf178209345e2454b897a14bc29e93f90a9607ca1e3c619086e0f1c95588ef0d161b9c4cf87c90f9a419437785e521e51a2ea3c8bb88c1f267c3078e58862b18942f1810f0086027c02186190c4a178c087868b086e1e1423786d911b22e245a28b7b062a) (ReplayFast.packedGroup 6 0x28c7d380d9007a0a0cabb820c807b382c9c5803d1ee903661ca80a31f4e11f407393aa817f18d47d5400981463e9c23e80e701ca12c403480a31f4e11f40738807100643640b78ffb001100067d4800101b23e9405f8ea102df03f40b740bf9f52000406c8fa5017e382c080816f9f360a8414d82c71f5502fe06c8fa5017e028c7d3847d01ce03940b7873d0e8e2094406841c82df01cc073816e81b3028c7d3847d01ce06ac40388050e821fcc3a580d91f3603f40808ea11c1605be25a876a81b3039c0518fa71a920a7c150829b1f3e3eac7cc816f1d4211146f48f7503c603647d0805d0362382c1bf83c681b3386c2a2854701b23d721bfc0cf018e0e5c209803507ee4134300954e8363091c3b2416f9f320b0c07380a31f4e352407d8e0b09ba1e2c339849502be14547ba8ee9050605ba0d5c0e701463e9c07284ab088a3a8407e8cfb1f3500060518fa71f5211f40758ea101f6040c70580a31f4e039c07284b500c6201c40187410012000403c410381ce028c7d380e5096103ae0518fa71f5211f407380e5011a142478f8065036220d406288030a8a12ac21f84450205039e1fc80a31f4e033c0638d4901ce10342038e0b1f42040407d8051072e14047cd8ea107ee142427e8fa90b7a069c78f806503560a7c150829b1f3e3eac7cc8601243e0d1444d80ea8357028c7d3847d011a039445b80c5087e11142a281038b8e3e92075c29f1f3e19ac84940e781463e9c2008fa28147041407f81031f363a8470581ab0146091c07340a381463eac0818e0b01fe3a840638d4901d60fe40cc8ee906fe0e3c207c40b1f410e3e27b9031072e016c30386010ca213f4274437f9c1610147d142c78c6a3e62075c105020606ac20780eb082a137450185210a5a0aa65629479159903ae7d1873d0eba06ac0518fab0206382c03180ff1d4204147cd80eb09021e147d285051e3e46ac8728f5d02121292075c73d21621d040758f9903e3589c31a8fa48357040c705806301fe3a8401c808d020a3e6c06580c71a92057c28a816706923ba408985090a0a3e8c3c28fa9034e0b1c154873d0e8242c40ad80eb23da0f947cf8f991f420e3c0d581f100b600d2163c1031c1614540af81671dd21424089908d266d0aa6072824700f5028e0818e0b01fe3a8401c80e506fe0aa47d482c7266e028c03c84898a0a1452051c2c71f4612241548fa9020a3e6c15081031c16018c07f8ea1011a039439e80a3106a06847ae42c7855214047d442a981fe3a841e381a701fe3a8404681031c16122c07281051f360a841bf8fa100c64da43a0864921b20aa499b84bf058e031c6a480590a123c7c27e8507118e079c0848035073e3e9491a8261210d12fe08184b58a121452154ce0b0ed6145428482a91f45111e0c98f5c81471cfc3a5873d06fe3e840828f9b0542040c705806301fe3a8401c808d01ca12d40ad88351f3e068c78f811b0146111cb118fa48147028c13292cd1f3112d606580cd018e12242428fa31f4a4d7c2ae84b5097e130c2ee894089d3553c38842c7811a382c03188350f4a00e47cd938b1eea0b1c47d437f86fe103e0d381a31f52141478f437f86fe3e8c24481051f360a840818e0b00c603fc7508039011a039406593690e82103c47d849502be14541a48ee902b24232207c1031c1604141238f9a878f0664774437f820a3e6c15081031c1603fc7508039011a039406780c71a92103c1cb904d0a02142427e8fa91e3e145424581a711f6231c9c5810903ce1a2a1a4ce0b0a2a059c8d68ee8846f0dfc3c340819152020411b88ab0c3a0e0c477424f83ea3f2a11bc2370c5a020446194632946093c2e9860f06925b8a11bd46309d2528a040c56b046e242c0428080846f0f1c47788a9046e18744554237878e23bc4549463234a188c11b43c7849e157c02083c68abf22a437a855f04c20d6416d86f9294617449a5455f9156189c040805f039624622aac129140d0db61b6897e8a6f058c4f94431886245ec94c44f9abda1ec440c90e1249e1fec92b4439981e072c54281d10a4e3252213c6ab06120d14b0c43eb8e56010431b4377830e1a1a175c2eb107a1ee42f5881506ed0f3e323885086ab1b8ca5442f9825e2dca168c55d2c710ade0b38ec8856b021402142a9a3da0fac7f385ff1f410a768ff820c80cf00d48cb80668527532c57c81fb1669094e75a85f9098508e6b0e92990b8e185a0f4d2690f1107662e982570bea0adc05e89f082a31b0417a887d1095046640887b32ce215f429b40f98f761f34495406d86ae095c8f9400f82a250ac007843d23fe3f2c07080cf09320c6c9c78680801f054400786810c6217c432c85e502a2003c34286f30e4e474434086310bde03e41e6942b0c6a1964386806d023217c402e885d0c920d5418481d905260c9c9ab8521084d0766716858d079a13540fa888503d208e4384887b2a222214a5687b3131e210c87981d8847308e47518eb31d6210042fe8c48847326340c9884e83d307a43a6861f0b8503e61848151001e1a04a1586350d0a1c9c31885ef0cb217c48e8805d10ba04641ed832701f2107c26e87ee81f33f1c7cf8fdb0bc2107c14e80f91fae38d423d88cc8233026c0a8800f0d0218c42f885ef00ba50ac4fe406d82a2003c34086310be217bc359855f0b621a9c9a58151001e))))) (q (q (q (ReplayFast.packedGroup 6 0x14470580a3002101460288fa300163ba403980c50e7a42c40cc8ea12c3e1d7c2ae8fa1266e01c2062c0ef00163ba401d8fa30012101403c40518016014477440a380160f1a03fd62b1e3d01460c88f5c808b57e4896883a807b00241fc84131c1603cc02488070e8201fc01e84dc8017002c2938044809310fc2328051095500467198ea080170044295800a807b428c381400b801604da008c01100165082008c0491f42002c004854302ea05b47058f1f01de00fc01e807900221cf43ae879902860bbc08481111a96010c77a8c2b1eea17a4362403d8016150c0ba8e0b0092103a008c03f01de002400080790e7a1cfc3a390b10eba1f94406814300220ee421f803d1f4e475cab88fa300e31e148f6403d807a434c7d440498092002c5d3404d9e1e3a82024c1131e3e04547ae800b20b60f7c0248fa3009a150c0ba8e0b07ce3e9c23480ea809b00240008d490a5a1b24af8954f1c1617b438184051405012602d800b1a92466c5d3811700921744a0a4049872e2582005c51d00923e9c005851f0a420132005c52100923e9c27b8fa100161394004800114a657c4705803f2bf21cf439f875d0fca01c41db83bb1f4600442f181390a02296c2848fa90b26439478f400b80020fec2048fa30016382a026c4f71f42049c004844b089e113475093751c1610249fa8a5880930024000804909ee013428e91d7099a55c47d4876304864cdc29085b312dd01360248001091a14742664049887e139427b8fa10486382c20580ef007e002403c873d0e7e1d743f28071076e3e8c008850902863c7a022c51b026d00260af80010012382c0228f1f02c24524774404582be0024705804520163e9a022c50923ba14147d18fa11f520ff42868770801301cc28a850900e6059c77485150226057c0048f5d0266014c075400980e612243c280091f52069c0b38ee90a2a044c077806302be000404b81b52b3a19040228ea1011a0734a128189259a15141b88f99018a1664153882b1f5620248c884991f4e25747d284450955011604b813d00920dc49ac8312801301cc28a80091d42011416d8193244e3d72022c0091d4201cc28a815f2b3a111a004c07302ce3ba402985150226057c0994001818e032c00086a700123a8407d8e0b008a057c0b383491dd2014c0d7404580123a8407d8e0b01fa3e6c06c8fa901463e9c073804d1f320114141938b103a085c3a3404d80c6024414d8664808b002475080fb1c16018c07e8f9b01b23ea40d380a31f4e16f423e80010d561a9c35680e5019a35240f7825f10ca0d147ae8f9f011e0e2c3be400983323ba402280cb03260022022c0451eba0134075c1931d41013606c8001008a38b47ae81911dd2045c590404581463e9c06c8fa908fa00040658121068e06247cf834b05b606cc7cc80451d4203ec07e8e0b1f361e342de838b0f0224dc0af8348808b00041a38f9f0242032c0c4834b0f523e6406c8fa90366028c7d3847d01ca01347cd81011c1616f403180eb1a4e01147d1404d80020484065818906963e6404883471f3e1ea406c8fa90366028c7d380e5058609940768e0b0b7a04941c5819903ae3ba40af804d239103b60518fa701b23ea423e80010d561a9c35680e701ca352403980630072211c076876127163e9422785b11f41049606c8fa901463e9c07384ee81b3028c7d380d91f42058c0928e0b2bf21cf485887710205058e2448125820603647d080fb024a3a8206cc0a31f4e036423d81038a023e8a06cc00101463e9c06c85010a0a3e8c78f8163034a382c9c09049020506960b18fa30002039c07280cb02023e6c0d1800d05420a6c7d58f990e2a0d1485d416382be47740af80011c16058c77481172119040e8d583471eb903667cf80e701ca069406c8e0b02023e6c14f85010a0a3e8c78f800d02be477206cc0a31f4e00f6280803d1f45014623c8fa4801301247ae4001800200247d180d91d42040c0288fa1024b028c080868100d2028c7d3847b089e06ac7cf80e701ca04947af85b902df05bc25541ab82023e6c04680e701463e9c072829f034a1d42092c0a31f4e113c073854503263d742ae83691f49014608180d91d42028c7d3800100a2107c092843f088a3e941cc82d107b63d7427b81911dd1049608181011f36036475080a31f4e00247d1847b01ce03940928f750e9e37a2092c1030002039c06780cb018e352420f80510a06141427d957f232e0c743ac86af0bda04e48f383dd0b96146c092851f0b6e061c0e4410380123e8c081800082df201c86c87708207382c051803d1f4d03660518fa7000200247d180fb1c1600f628283e71e3d0026280800181463e9c7d485bd1f5200047d180091d42023403480a31f4e039c332803d01463e9c23e80e701b2382c0808f9b05363e64081880721b207c206cc1a701463e9c23e80e701ca033c0228807105212ac21f8445089e3e947d0822326d9011603980e701463e9c86c87410ed6057c28a81671dd2044c3b8908d1f4100f67d5806901ce028c7d3803d21a6201c40180d9104a193402240d981ce4364677403d811a028c7d380e70cc900260008fa31f5200247d280fb1c16028c7d38fa901b200f47d040d9907620143f98428807b3e941ca81a701fa3e6c03480a31f4e11f407380e5007a3e644418472807b015c7d280fd01f6) (ReplayFast.packedGroup 6 0x136c216404d809a015c2c280510e561c8c03a86f5086e01ac468847104b61b42026c04d00a21cac2c2872300ea1bc4035809d04ba1384b1d81870696140c03340a3906e551a04ec58500a21cac39180750dea10dc035886b11a2097433a830f04250146028806a80ff59ac5448201154101f6364843280f32a5457d81fb166d00461de801080e32cc40e883e080d7161421b92f50936092c146863f0c7a0ddc0c286a90cbe084c3688561014e094a032c8791709014621b858500a21bf41a1918280a3161434f88570ac201440328eb480a31a7c2c2856110ae0144032c4b7098a1e54337867e80a301342c2913d013901362c28357009a4f7498e82a2809b1cac3918452809716042b092930ff901262e980c1040a081cb6a843b0069000610c8000808f003c2718954808b45448988794807b1624a1b4037806e00f40238bee806f0e0c0228c6f16da2b7401b83e90f7d00de5f78b6d006e2c9456e8c712c0a2ed416a804b2aaa0d6c63a842724bd011601e872717de2db401b8b2515ba01240fa946f0f621ef40268c71008a58141ab8bb4809b00f439386c70865012e63895990a21012601e872716da4fa4acc96a707de0002022cbef18e22b7401b8b2516da1b0cacc82d528de1ec43de960505ea55545da835b0f1e31d201ec03d009231ba01ec045007a31cc01b8b2500962b743108c712cee003c10d8380809731cc8ff83c92915011663989b3008a2b72024cc73007a010a01bcbef006e31cc56e80490c8a191c6378c4d0ba6180c3158c2480932b74162803718e601245b689b301020d5463a80458c421854638403795ba01240228037184a0e0c3118c70808b2b74022804916da020408340458dc60112024c03d008f1c9c0e3404591ca31d201ec08518e500de322864718de1f546264011942a07ec505400b801623047e580090a521acc1fc82ef06ca0004b69803d010a054c21c85fd002201240238ea71b563ab484c8045216a00d439e803700b201f428e8003025a2b8a024c00b000214a44608085087217f4b6980090dae08fc71c83a503b9011e0058009010a000417785e307f2011c70e90990f2221043174047810a178c1fc86cc808b1b5c0f2850f03cd00f60058fcb2da60d9436b86b300aa223c1d090870fd655ac18e4011801623047e596d303c605248ff400da37a1d92005c2110d66002c2e88fcb03c20a24ab387b72685002e7e5910525b2034c0f081490bde3f2c88292d901a6078484592e10d56574c110815900aa016406e956f2b6208b40c489e68013107c8ff40018002028c75080091f42002c21f8f0e8017002c78f80110a1200f402380a31d423e8c006895d02e24dd2006c00d1f4a0e5486c804700d63e9a008c04700223e9c2de80f7001a3e94403903a8017002c7748011008e3e9c2de80f7001a3e9424184af0096201a004c03d008e028c75080111f4e16f40068fa500120114493403d8022011c7d385bd001a3e9400480491f4600f47d080450832382a01ec0491f46011c0518ea100223e9c2de8001007a3c3a024c3f9008e028c75080111f4e16f407b800d1f4a00041ca804d1f4201ac86c8048809b00347d283950022011c7d385bd01ee120c22084ab100e43640354049900e0122023c011034e00347d2800b1dd200240268fa1008e02e402883f9084210547058fa301de01e43a0845a80a3002c77480bf0172013400881a7001a3e940058ee900ca3e8c038845b018e4334028933680cb02e40068fa50022120c0d380930a1201fc78f904900ca03148b640c7817200440d3800d1f4a01c4494845a80a3393c02840c581de249a05cc0b900163ba40268fa1008e00347d28009018a3c7c06c8e0b0a123e8c99b80c681b3031478f80d91f3603947cc82a70cf23eaa072c0c51e3e03647cd800b1dd20664b5f8ea081b3000414f829b05423e7c7cc8fab01324642062c04d1f42002c77480111e7a031470580a31d424d5c0058ee9021600347d2848300120fe420b80d91f4503168248743017201347d08009223d0136005804d1dd101260248f0e809b1d7c05f40119f5214040268011018a028c072895c81cf41e40ad87a4818b00447d4804d0a02002c77480c5266e0664072d3571d4103167d48491009a171400084cd00163ba423480bf83323a82008c0111f5101c607480ef124e3a82008c5011f4600347d2800b00223ba2026c5011f4600347d2800b1dd20fe4008c5052c4e039478f400d80e200442308fa7001a3ea42de847d01ee10fc0629186801b040c00884611f4e10fc0268fa1001a3d7404781a101da03ac073809b00020a6407181bf1f3e0ab405f87a881db0fec23d80692a69003607580e7002211847d3804d1f420fec23d80f70136002400081b901c60a642828f1f03460032075c01108c23e9c0268fa107f611ec07b843f1f5216f40b740e7802211847d3804d1f420fec23d80f7087e002c7748009092e10bc7d485bd095606444018f5d0ff2509478f40e5a0963cf2008c0111f4e01347d080091c66382cafc80c50e7900460268fa100163ba40048001002210542e3894123ae008c9a185270b7e29a2062c04d1f4242c43ae8771018a3e8a06cceef0ece1fc48f640c7ad8201e2062c5011f5201fe0058ee90012142403f404d818a0004051804c818b1194038c0a31d41014679e8f1e8023)) (q (ReplayFast.packedGroup 6 0x1c9c83689512d0e255c371808f011a01244b3864307c5008e0e881af0d62023c046802312c61ca42c0926d125e4a043e587790f1214c44ab40238dc606bc04580eb06ae0a8c02481ef134a274c321857f011e024c04688550dde1ffc3bd8459033a0eac1da8127004600da0f7c581286d03ae0d780eb0a4a0072075c08f01220ce43e587790f9241940d7808f011a072c3c481ef009603ac45c41ef835e07bc4e9853f117d07be9e188eb03db14940d7c975035e07444ee41af83da07bc4e5836b13f61b8c02589e9011e02341f181af0c8a243a0f7c975011e02340f788230ef6072c46285330f1226f20f7c08f0126493c0f6c51b137903f607e804483d74194a6888d283cb017c44b41dd855e51a20ebc461110d07260df888c838f493c411877b037302343c441b1a54e4a020d7c08f011a1e241f1877321c24a044a2804d135a190c02489e88357256c4bc836b12c5063e391865b0b6621b418488d713a20cf411b41498d6a150a098c0070a36148409841338caa2f7a098c1a500862182029c1d115dd013e18a894f081225ca00cc2dd05be07b401a40078a4206ac16f80070266001c35a805b00b2014c00c858b10d211d200cc51f000e01640e781310a360692003c4d30a3606bc0f580070a3e1484a558148800f001c0d586ab09a606bc0f585c70c72127400f86d70a3a08741fb4007835606bc35584d303d6007c28d85210a3e001c0d8801905060174027851d031e0214018418f85b60b7c0c78826836318ec383863e803306bc269851b0a4207ac0d8400783560b6c0d7801905be0b7435586d70082160c38285a5004625dca5580070ed20a5a0d7c1ab05ba0b7c02081af052a00d426b851b0a4206c628f8148835f06ac355853b035606bc8ff82dd041d06be0d582dd05be0f1410741ab8a3e14749a685d3089206320a4c1cf034900c60a481cd187900a6018801b005200bc35982f683532afc0e88af2834b261c4c241a38d6616ec1644193832647fc2d9886d26da275a0d0c5d50751064eb69837b06fa1b44179418b99fe1bf20c4c1e10e6106062bd81ff02eb190c1da82ea82e31f6c00e415185aa54741b0939b046a05420adc15b0a4a05620b7c3ab06dd05660ac8a330096056a0b1d2990702003a0acc159146d056e00e81d1144d056630c8625146a11bc0a4415587a247fa0a4c14901e6012c39241499476055452c814901d2056a0a4c14902aa296439385e30272296c0ac8a290436056e52b861d028505661af836721e650c416187b104924054add8a5721f24b2a0aac6270285054e81388670dde0b0c0fa87cd2b6e0a3a0a4c1ff028504ae0958554828705245078143056a282a0a4c1490a4a28220a4c5b912d1050e0258968827b154498c4049ada60122096c57b0ca504960268570800b03fc0024117822e3bd208ac56f2b9d005e439801681a300bc0684111917a150a085c6f308bd04261f983d6820f2acc08381d1158d041e292810382062b1c566804b056a03ca081c5b905522b1c55981d30a42280a07bc0f31692012c2a640f397b603cc5af80f7020503ce084858d0eda0d840838c2701e62c5c05a857d021613d4a538ac88217195c25941098eda03cc58b95011591041e5ed851b096503ce0798bda8203197c16640f381e62e940808b5f15921db41b082d504363104aaa87c1020e1f7c83e410784ae0d5c4da82f103ea20b412a410197b60404081c085188504060798ba505b60d5c358872703a230e401e86370652095c950944d01f7445c0c540f381e62f6c07bc1cb0a5a2952079c331188602140e440c18ba65b4c06088a1050a5b52076c37106c5011eadd82510cb20954b3b85d9043618549a180570ffa1edc3798047035103ae29c803681d319642ec872702d603a433f40e1828a1bfc0aa40cf8ba656241d3843d01c2033c06f868e809301240ec40e9ab4a51a200ec0e9155a03ac0798bc70c4e2f0c00e95fd006d00760758aad01e62f1c3138bc326861744074942701da1394144801d266503ce29480e881d72ab40748bc50a5203aa076c0e9010a14a45e340e981e603dc07680fb178a03a49f440fb9746188c55640178b16005a07bc51f01e72f1c5d1862b155903b65d18bc30c522ab2075c621178d03a6040803703ea14a42968ba3146204b49e083ab26862ab43118bc480cb019458240e583fe283a037c06f1f95038e21f818081b30f348ff40d38b1249b2063c0f90ddd031626a839a817f0b9417640b98172120c24590048173400c2429008815b567c2f840a787163fda04ed4690cf9019e35f9398809702742e9872b00961acc2c486fd00ce0a2c85180fd0be60f5405640678096195c260872b0ba6570c2c496d30862019c2d480e280cf012c486809d059e012c1e183d50ba61acc2c4872b0dfa1304b69806705c20d6204ec569009501d62bf83ce80d705fc27c404b8ba6012c03585d300ea569402596d3013a374c0c282290ab50276b69872b0172033c06f84bb0a9501d602585d30e56516403a809d014e02e6a15843c814f174cb6986b3004a374c0c283431375027639584ca80eb012c2e9806b818255da033c72b27fe17344b5404b8ba617bc2e985f10a46174c033859f0a36136c02540678e56174c2b686b306364b2414088d480af568c99240518dae53c2026c04d00a21cac2c2872300ea) (q (ReplayFast.packedGroup 6 0xadc02d85cb00324bfa048c48f09fa40c46918397209a147c0488f230c1a3cec17e8324812302246ef8d23042a08fc308819b028617441c982b6811b0fe4044840b1bbd01d624184871eaa25047a7403d87560452011ca49011a056401180752a92298453986e5007a56ecb3b8659043609242e38a170c8e1bbc3d18091150209cc5074091a68640a4a36403d8872050c01e861d1501023601180752a9229840468a810c860394433408d8ba6008c539817f049e4fac9fe8a870492586203ac03d00ea0234543865b0126056c16b802314e605fc04882c30f8a0cda049c35b2a560d72048c72321ea0692046c07502b6008c539835f02fe4fac4fa87d3034a13c4155407580ea29b42c586b5004629cc2b986e5011a285c01e88591501023647c81a481175134a5785df222e01b203ac12f004629cc09e89b91446205c16d87e10f760bb40fa85df00ea285a011c023150e0dac0d2407583f6283a011c03d004605640268a610dc62a043218075142e15fc42888130a2e04c453640759502008c0ac804d14c21b8c100808b05da080432182ab00ea160c221408b809a298483280748047283c1af82d713de285c0118a6103060692011c0230c862a0401ec04b0349008e1af82d713de285c01e857b00461ad4536403d8dc6031a011c57707d629ea00bc6e30e590016002808501d6232c00b885b2022001200bc005010a005c0fa8023007a00140e7804f827602aa01ec0fd002e07d43e380051f96010c0274017800a00f407480230f6603f4046801701150236a37891c807b02143e387b325020232011c79b0046024c0488141024a051401e8fca812707d47e581f500460014071812481231ecc002946f010a23f2046d46f1221008e0498005056a008c7e581f50f661e6ca37808502aa0242011c08d0045024e1128359012606743ab8274833b012c002861f0a5e03ca049c00500860b6c30c844904e9024648d814111f9023ea5e832c811b07444e9401783b207d417682e7024e0b4c00b8049063100f6049808f1036493c0fa87c70f36008c046809104e20b1446d88e32502013401e41458f36008c0468091120a09c416288de824b1e6c011808d024a03a4482933b11bd049640d87c70046023c0498091136e26a492789c7024a01344f683391279050604680910b8103f6042800481d70014310838304e903a63ba808f0371022e002804328de2492027d281127900f647f881b0f661e6c0478093011a02440fa827705ce1bb43238697126a153cac484371271008e0028085000a010c48a806f12cd00160028023113e06bc29281cd12c5008e00280230a420672011c005007a2454011890103d61dda01ec1af064627240d74005800a008c01e81d1120d00f60028023035e072c29f8890800b00140e881cb11d6022c445400583f60b14002808f011a024413887a10ef207440e58789007a248c44a85331239001600281f51f96001410081fb11d9001601181af01d603a4011820b012602340488275000a3a5474d92e91d2618d42fd8e9c800b008c10581410126024439b8145000a3dec97481cb1eee222c07e8e30800b008c39b8005009d051629481ae809f023404886bb1282013c45280f302521cd20a0c1af0046024c0468539064654942a08d371f123a644a086bb0e6e19ec4c185a301e503ae07581af058a2724025832312d103ae047808d012209c40a0879d0f421a448328779028a0bb40e88789024e453c02592b1006d00f616a808d01220b140fd8140804706bc28f81ed004600f40d580eb1386256c0e988b2807b06bc01e872100be07b401181ab011e02343c480eb0eee154c48f41ab806e07444ab419d811e02343c48956811714fc0d7403d8046023c049808d007a273c0d581b1138100f6045803d0046067401b81ab8a3e06ba0cec9c301d7023c04981c6807b012c011922d011e0244075895b138e00f41ab893906721f2483293c311c500f601181af0e521ac437e803d0b0e268c0f889b081d706bc3948023245a1ac40478093011a06ac075819d00821bf42c389b70363493c411877b0f1106762b98093011a190c0f8886f1002010422c86fd03960ec42c388ad0a7a260a075c08f012602344b3819d0c86493c1da80eb103d06ae0d888230ef60104047808d0f1206aa0d8c08f0126493c02081ab835e1ca435886fd007a161c4d0419d835e147c4ab408b811607444bc408b83a2008c0d7808f012602344ad928b10461dec0454023835606bc047808d0362008c390819d125e0d5cb4389570f1204bc254419d83a206bc011872106d606c40d5808f011a00741ab81e50f721de43c48037041e166c991819c83cb0dac98c960d041e00da011c02303c906c601181b103cb25e40f281d113c107960d5802312920d5c0f781ae836306ac0d7836b036200744918375062d06c60d78721035606c4497891103a607920d8c1af0e421ac41ab926d0362074448a41b1a9aa155ca2941ab804606bc0d581e9036214c44f041b18362083e1b581290a7222e20f4c1ab011e0234107836b03d200da107c023011e02340f489c08357008c0e88545035e023c04681ab25021f2c3bc808b8f1207344ab8539113d008e0118041035e023c04687272d0e255c045892f03d307a494041f18126023432183b5291a03ae3ff89ea8117008c0d786b10082) (ReplayFast.packedGroup 6 0x364c0b9826109fe142c28f80391f8218cc15d808f2cc500e66c9826104ca098c75b8f91012a4674b3f871127c900b601d802d003e00cc26c85091b26142c28d851d00723f04319814d07520f04a87403b806614246c9817304c213fc28580391f8218ccabc814d2ad60ea4065834108363c04266854308ce1b7c37e4039803e364c130826504c63adc7c8919d03424702006c019007e0034243858d012600e4243848b0a123fbc2848fd3008a3c0c01d816700ee3ed404681911ee1011613096791d7609b489a8f948073122c243803f003216340498059001a02ec13082c3020a01747f78173016e02640618f032cf25a3475d8fb50b9200e48988045157a05747e282ef237e587430d8aba80bb142400c40598a12365a00cc487091601647a784831eaa00fc20a84fd08ee0e7c82680751a4609842c685d90e2656ec96e805d00e656848108f331e4608ec0488019020d01ce12d834b068a0704451405d9a460984066810501fe131443296631e663a142e38f1105c609b47168f1b1dea06447644059807e016413084770b1a1e7c24186791e5e091c02e4059807e121c02c80c70cf23cb202cc03f082a1f3a01fc483090e11f424580bb00b23ce47a88f571e960e7c0398ec7013601ec01c803f1d063d14232841109ee57aa04dc177073e026c68f89410a0e13f428e86312a9e1c4478c95191d0609a4075407b82ee347c2fb86070c02182caa78f21047e03f485a873d00f6102c8468f4480e711f42458f57090e3d2c2418f511a3e01cc318853480e7049c23e848b1eae121c7a584831ea201cc2c680a70a2602e44a085e10a4614a42958023010a010c8ff834714fe29dc8c086210b22284205cc5f70c163c8411f8495213a03f2053c1911e190166284848708fa122c7f59007200236540b980a716863dbc318956b023a18d47e180590a3e02e40c88efe81734afca8c80b880b301647f540a785fe029a05cceb904d23e4a053cd9500b718c4ab5405982e60caa006c48708fa122c00680e3001a039402c8487091602ec130805b07f2105420d8fef1ffe05cc01f807b0e7a42d404c90e7014e3f4c08280b88187059c0a140b99b2e5a347da80b905de42640228fc4817305cc294832c8133121c2c680b90916006c08981d71e06066475d405b890e163402d80938a1202e202dc4870916098428480931d76467406e805a8127122c24385091fde05cc6cb809b04c20664781811301264afc2798279210e1c42049c2611f2a09b41348fd303ba3f1202dcfff1f2a17d49734059801a0394241848709163d547a7841500b2016a048c48709163d3c2418f55082a3cec23b81770a4e3b240cc8e8501fe1184266405b9282041c00c8fcb00b50166243848b1e9e120c7aa841509fa0e7c23b904d1282098402c8f33020a0114add405984c20374742809b04ca3cac02c820d0ba21fd4ada405980b20664764400d81ca120c243847d0b1a030c074800d01223cbc31a8092812311dc13080910f3e017602e8e81233a3d0c20a840b020d017620a8d1d04c209b41328f171e4e078c04c86332af2046c02e811482370a7432c81d4822b0e5c826888081230244063c0c70c6a3c92063c26104ca098c73f80dd1e29024620a839f2426413430588f4801b03a40618483090e00347f480c70c6a024428488708123026c07f91910a12024206ec05503ad003607480c301ca120c243800d02e61424319863104c23f3c7e0809104ca439c75b801b2255003608d8483090e003428480911ad255ac17f885281230e2c08a8ff2801b142408d8483090e00347e7838b1fe5003608d8487022a35a4ab580911ec635a46b5817305fe0474196814d0a52147c29280dd0102543c0bc863508ba11847ce8fbb1f9a3aa4135840b032e53ec00641158716045208dc1730606439c8db811d2ad5045613081151d62075c02a86351f16098c7df411584ca18d47df40e981860394241848708fa03a42848feb200236547e8817309fe142c31886af023a439c1c58ff481d33ce47a88f4b0cb2347c79882610bc225047a283f90a5214ac28384fd24760cb43a28085107e18bc2f185e71e3218d48e0805512bd030e0728483090e11f405d80c304c219e40748f391ea23d2c68f84fd023617844a086d51e8a0fe4294852b1e4200fc196811500f60bbc907411b8cf213f4283839f1a3e01cc2fb860b07e23c84083840b1e8a03f485a873d02363c6489293e90b96144a08dc1e72a2504560ef80ea81fb4304075c6351e5103a633c848708fa03a42848fea81d309840b986792262050c0b3848708fa14248008d951dfe044c318814c81cb120c243847d04c20b1412280b701ca19e40748feb1e963e4c11f8da31f6103a623e823f0a123c64790860b25c103960728f310a123f42072c0e51e5e3cb420a89410c1608fc78e40e580e614247e48d6909fe1f4411e40b7848a121c24580b71e6614247e940b7890e11f424584772b5a44c411f80b71eae3fc47cb8da31f6d02de05b8f230a123ed2071cf570a12401a063c5091f91024e7988f2f1e5a10544b84091823606d40a685091ad102361838b42811312444f2405b87f2102c2068f471eae14841ec845d2471006600c8f5700b6101c7a3405b80323d5c1fc95e3081a377a00cc3f90112377c0468f47072e40c410884fd01223cec19580850046)))) (q (q (ReplayFast.packedGroup 6 0x360068487048e01646be91ed227e48ea02cc48701e206cc14f8074801b03c40318d851afe48ec0d9829f0e8216b4006805880d30c0c4899190800b016c03980691af201bc26480111ac6018c37884150cfe35cc1088247090e46440028d6e80df01a402d80730d661ad4009806f09820f646b883ff0a1235ca037c0130dee1acc37c86f10d621ad40a4816d0a12062c6b983ff1ae20f640cc806e80d301cc3bf84150026016c20580730efe105402d80110dee1acc37c86f10d6a345c6b18d7113f20e5c1ec949919ae254c21f8d3503160904136853680b7016c039877f082a018600886f10cfe196435986b10319016e6608011196601cc37886b10d6a07dc2848cbb00d2121c030854307f2132420d867f197208448f691910fe232dc14f81b301ea016a030c6b30d6a131c260801307b2018202ec0110366017402c829f1a8d01ce008830a80e3004435986f903c20bc4105406f9ae211a466b406180c234ac65d406187fa101465c40178d661a8437c86b11ade35e4ad980158b86010c3f340118022005413f86b1064e1acc1058d3507c201fc03d954300f20d846b7401184fe1a6c35086b100220acc15894f080230054a3495ad22a234fc0088527002e1acc105910f00c233440bb819919ed018629386b300e1005e359820b00e234d2008c6b304161bdc358832f1ab624b41f0801102ca074c68b8b310a0a4ffa009c0130a4a005c0488012802f005c5ee81d11875012642186ef10f60182018c6ef0f76210c43d87bf0d7e173c39d9433263225b41aa810d0c9a192c0b08072802f041c009861d005203ca009c017002603cc3138102802f004c04280130bc601bc07b4013802e30d405a8133009603cc0098b1b0c8a08042b985a31de630ac09485330045004e00b813300620d5c1128c2b009604e4079801317be02d408c87dd06ae012c16d82570115004e5b1803101720d5c03e8139189603cc00b8c3513222f7c083815103fe16342c785970b2a5614a8d91db187a004c11290cd0cae30ac79e804881732d8c03e813918962c6c5ef836105aa27bc08140a9a972076406091fe806301f400b8139189605a461e8ba9186a043c0618030809300e460f401780922c6c05a80a9009630f400b8b6305aa02e40268c1f0c8e073401188af0187148461540b9802e2d8c054804b187a15e40248b1b016a02e460f86470f6a0b5458d94d7020502e600b8b63015202e43d893192c1a51bc0938693185502e65d4801716c6438405c8c4b2cfa265c42640b98b0a265430a8304802f2f7c0248b1b0152064c08381fb18960b1400b8367183e01345d440a980922c6c05a80f30b4630ac26a85832a3e15e42bf8c3d183e1cac02683590b350126024807d809604ca024c04900fa307c2bf8ba9016a04e40798c4b133203e45ef404980fa0124079821b08721874081407d80fa01dc09c407d932a4aac054407b8d9e196c977809a80cf18843158b18805300a429480208053174c05c80290e4e01f402f86cb2b5a272437580c300ee031c025851f01020b0c35985ef26960eacab5832106b60acc03d864906da301c033808d0926076a063c6b30ba214d430940c38d660c1c33885d70c0a176a05cc52900521c9c34293b30dba01f405c91ff08ba55da05cc02901861bac3598fcb23fe087c05c92148187007c84395d70e3e5752014c5d3005102ee352800e805301f44e483230a3e17c42f780ad297200a43a985ef0e4e02b4a5c86b30a524754997832512fa008417f940c81735b4c23140b786be01040a940a7954a2afca8d8b00813b515c084409b8e4619fc38c83110e2d0266b698284812b0b3cb5c40938ba65b5412b91e307421ff2030d43326ee122c1b082d50fc21eec39c838d28de417407a81a700c101f6393807c811f0134024408d811a2fd40478bf30c422ad2046c0930a5a023451f40938a4a024c5fa408f81222fd40478093809620ca047c9592b7659dc2ec809117ea023c10d825d056a2fc435983a7015a277a048c5d92cee56ec32c86b10e4e252c49d941d02d6591c17e84150e25023e5c896770cb202044ac8bf5105e2fc49a193e92b4607d4340845d008e193c433408d839a00da041c5b5054a5a5a03dc09d0cfd01de32d89f70ba61c8c35986cf0612064c38b82b901060d1427d943e800b00140734013800a004a03ac005028d0186002806080e70014463405d800a4b3a02dc0050eb5016600290dc80ab001485f40459b7e05ec011403f856a218201dd1df003900e61da81ff0c86060434a86970bd650b4096402d8da608e200dc01b039a072c5fc401b833e290200cc01b0032323200dc01b28f231b200dc01b0a3a30da00dcaed003218ac6464019803214b40258c8514ea074c5ff40199912006457685290c5230da00cc2b51919003601f8019001a19e4241848708ee098400d85090c6a00b46ae8d690072098c06e8d3c805b121c23b848300361424016803b05fe016a01dc48708ee120c00d8509005a05cc192403999c635741328d68805b18d47e482611f7a21c413180dd1f0d006e7f485091f9e00b400d811d023e142c6c982610d5e18cc7e0826522563ada016c5091f9e00b401c85091f9e364c13084ff0a1600ec7e0826504c63adc7c8809500aa093201dc50b09fe05cc2848d930c660aec4328f6d026e064477e40398a12) (q (ReplayFast.packedGroup 6 0x4406085d3017600aca5e80bc811f030400880d90179004606080bb013a023c060809d0176004400b858f0386192406d409d8d72030406180c71f9607d4a3c93f1013a2762063c0c1018b021404440c38fee004205dc0bb01830ad400a8085154102ee05d8085005502f603d947915c902ee28e807b017602147e581f508fe19a205dd479155502e62c680b589be005a04ec1290a42050a008c085002102263ea802a80230044044804b1571022604480110ba601dc025802b1f9602a43018af5153e07d44168162811300442e98077009600ac7e586030bde2bd454881f515a60eac0444011856a2aec0088aa080d3027403440a383a2023204ec07110e9026e1098682812f158400b408b9c5a005a044c6e301c10016354800480770eb401d40838106008c0e58c0a8107149c228407f825e27d203ec3d50be901e67f28fe10a8e3d9a03ac12b13150016002826e80e7001437e4025800a0092038c00511f101be002822680d300149514063800a0f4a030c005029d0176002966280b700143ac4059800a559a024c0051e01010e00286ae8067161400b402b80661b641c1802a8067010c016c02d002a2d42016c0150066146c016403383a22df2016c0150b4100ae009804b0056187c31181a880573f2c0fa80130872021431593c71545006e7e586e7210e55dc00291ff0ba602b41ed80772da6003c00d80a3240d006e87891fe8017002c00d84db0059006e002800b0d9e1bcc2e980ad2da600bc3c981211e81002e00d85d3001618e400796d3005647fc7e585d3001618ec0f187b7077e0ae4018d6d30ba602b427086f50de647fc4aa809d030e0b84ad987e91355002e018802b0dea1bcc2e980ad23fe3f2c26d800b0ede1c3c9ae9059013900c600291ff0056006c37985d3015a3f2cb69800f23c6078c27087b70ace158409085030f2500ae00d8031297255dc00780050de6006c06280490ac600c4a14961d006600ac01685d3015a5b4c0db82c1106e0e1a024c00500623f2ca5c9577003603140f3802b005a1bd4379855d20b202ea018c0050036031401586f50de6174c05691ff108a1fb42d391e30ace0e74966834b0a06537a016c6f30ba602b4016846b0fd900b60028fcb2852079c385961c8057006c2e991ff0de602b4017905b005602744ce801b018a174c379802b0ac247fc2b180ad005e02743f4800f0cce058a015cfcb1ed21c8c00d80c523fe416c015802f10161bcc002808f0ba6003c3528755070100ae37985d30ace048428184b880371bcc2e980ad1f965b4c38f84370d1202f415d81e309c200d4b1d929301a2061c337830d130100663718018802f005c025802b0092006c29f8c868037005c0158049003614fc575401b803607fc016802b0092005c299853d132631ac18f8012805b00ac00b802d0a7e012400b8b2f0c8a00c2016c0050092005c00d802d190e190c62b8041044d00ae024802b002e149401140538766004a024c085002e012c02940318096321a016c04b002d00ae015851b002d00ae00d802b03962ff2015c8a7010a00aa00dc525002d00660188048802f006c296801717fa006415a8bfa803351e404680770ba600647e581f508fe4f1c5c994bd1699005e00b807b0031005e0e88c8300b2016c00980170ba63f2c0fa808516ee187ca8d83f519021924016405b81b2005a02cd479006d014e00a804316f100fe00280d2805751e45b540178a4200fa00ac01105de010c16a86bd28f2579c04685211489004603d8011002a17dc30440158022005410882ef0086327432d86cf0135004617780430022005c16181d1005619fc3958383191d00ae17780430022074400b82c30db219640c691a9191d005ea9f92730fbd0056177838280230bbc00885f70db2063406b86490c3e004c1b086bd0aea4e62008c0430c42014a006c3b5208900160308005084201ca002c00d00c2001400886f70de21a1433f80d52352132402d400d802a003435086b100a2016200ac6a1002e1be41a7869b001a001437b802b1e82141419080148057004403091a90de219fc35080170df20d3c00680050056127c00a402b80c2004437886850992084417d401780c2148c00b800500f637e200bc017012e018400280110de21a1433f84c90576022200bc69d0c7d003600b805d00c201cc264800d0d3a1a6c378869f01065a74119802b057a128200bc05d00c201cc26384c9000a12442c680110dee1bc4295867f057e016c44691b7002d005635986b10029017600886f10cfe017432c92e880bb1bdc00280730922018426384c900b60afc00886b30d421be43588071069a0a3c108808501120a4c6928d331a6234e41c5833280b71c5416081c880b30c9c6b7400d8a020016006800500e61acc34d86b10d6a1a7c02c83d908ba1304088967720610166002800d0026016c039840b00221acc34d86b10d6a1a7c6b38059098204442a1850902be05dc68d8d031e7a41243a181990296437c66f8d3b0312353202cc69b0d621ad434f80590222150c8eb817701fe5b2c68140598d6256fa006c00500b601cc00886f10992105420d867f001a35b46c6923b048e1d143d6877f002235b403490791b05003600886f10cfe106c20a84c907f21dfc09f8069001a359c6b48d650722121c1f290d901de06cc03180111a4e01746aa83072c8d) (ReplayFast.packedGroup 6 0x6419d81fb019900662e98018803f43cc05882ec803301f4017400f800605c2003c0072dde003c1ab825706c6222416c925f06a2197435686a705c6009c00f8019036a026c055843500b6011200cc2d90cba5bbc109876900321c6a00fc65d04ae0d5c147804f04560b3c031801f0129009e003836324be009c02789c4804f02cc08b401f815e007c013401984ae1f64171835706a2222406580a52cbe0264170400f8166003600683630151002e059800b001e012c041802b007a006432280c50396047200cc4c10096020c03d80250032030c04e80d505d2168c1d586e50065006616a80250dc6006442880c501d24194994403d8096020c03d80b30086033c04f80a08057003c025808300f6002c01280b3010e00ac01e8119019e028403283b50dc605d434a9044807b009416a803f0032030c04e80d5007900fe01280c501d2023401ec20102e900ae06b80bd007e115a007c00b001e03040e880d0801f01ec05982d5001e03f407480d506c227bc08a400f80f60434059806d263201e43d8901520ca009437186c129f60f3c3228111010604f405a400b81be00ac059804b018e0bb43dc881500da002c2fa803d001d002e06f802b0ba625ec7b480df018e0bb43d987dd0f72205401582db0dae0094059800b0bde133c1d5806109da014400a80c912060232063c0df0056012c03c81fb022501e603c80c68057009401540338066028c236402b820e020c05980391de61914015861d012611bc084403980f61b8c37280390206028cb3b40df816603bc08a80df010614ac04940df8166012c00181d101d102d605a80a30b1a1a3206ac12f013902ce28f851b0a42043a058c12f00ed02b6012942e815707140134097819207ec00a402f814600cc4c080ab012e00bcb28400f8ba601f4005800f0052012c045c52b021d002e36b800a801f02a42e985ef015a17c403d957704121bac88980a329de5874007865f13124d7419f808a802f00cc05180168027188c00940178aca005a055c567002d028e21b80168137061400b40998876005a04ac559002d02062c0801680fb136c00b404d840e01f2012c0250a360202012c0950102046c02681fd004a15f4064402581ea02040208024809b026407880f5009a15f403b80e7032a213a04cc08101ea0dac2be809c812b15f400a4081812a0394071808107a202ca04ac083010203fc28e80938c52004a03cc1d10189016602f900a807f080406a4007801a04c400380a8801b00fc12b95bb021200340ec80830c3a044a006c059001a0dd40c74071894e004a006c05904ae00fc00696d3012500360388083001a190c08840718dc60432006d5bb0212020c2e781f5010201c4069800d011901c6add81090b9e07d4040904503a203e202cc05904ae0d5c3ea931d00e2025409d80ab06e6026c076407186ae01643ea931d04ae10d403886ad0d4e1aac16d82e3022e109c31d87492a8e016c1609209008b0c9c022407186ae1f54026883901f60d4a02cc07101061c7c7e596d30ba6026402c80b080e3004c12b95bb0c360422036c0a3006d00e606680bd0072027201fc06d00f20d5c3958071020200fca2e87830d0901e6036872b007e095c331406d86ae009400b82250e5600fc025806d01be0dcc0dd81b7037e0c9c09080f700f245dc5d383ed008903de29180f682430d5c012872b007e012c21e81c5065101b609083570e5601c4080806c8243012c1ab837902424c743b441218d9e16aa036c357004a1cac01f804b00da445c194411f8c86020a08ec5270045046e02580828007000cb58403b800600ea041c0030105029e00180a6808b000c022411980060be208ac0030805008e00180228227000c0d4411180061eba032c00300c9043e00181a4821b000c2564109800610e2083c0030525040e00184bc81ff000c22a40fd80060f2a07cc003106103de00183ae81eb000c4c940f380061c72078c00309d5021e001808681df000c15540eb8006170a074c0030405039e001958281cb000ca6340e3800652b2070c003135d037600189be81b7000c5cd40d98006314206bc00316d103560018b2281a7000c5f540d180062d52067c00316e503360018b008193000c59540c780062cca062c0031621030e0018b388183000c5c040bf8006304a05ec00318cd02ee0018bd08143000c5c5409d800631f2047c003176102260018b06810b000c5a3407780062eea033c003128d010e0018b04805b000c557402b80062a4a00dc003154900560018ae28023186c009400b85b6010a001c08500560044310800b2da6036400a80030126073c10285d30fc6108c03b808f0bca004436c87e9064e0e043a6800902ad0056062800b856a02140164003811e004415a8003010a188400a8b828007031400596d3039e033c8438f6900060364a5584a30055000e0258081039e1674005958928ee01dc008806703f6174c042802b0bde003c1d5816306b6192400d87b1202a1b6c29581f30142000a00dd46f21e602fa005c0850db20c9c2e9808f011200ac0e785ef01b23da4064831b0016006a033c08f0022188403380d928f22ca2047c0850705015e13e95bb0cb21cacad090f4806b162439584c10b9900c62ec80ad2da64d0cb3b839927d256ec0f180350cb201dc0e1825104f6015c340845d205200c40074011811e))) (q (ReplayFast.packedGroup 5 0x663938000802f1b840004009802e00040148afb0032050c393852900be002200cc1cb1581005e0598ae4802b00040148ade801f0104039400d8a5a0002005c02900010026553805311b9001e2928000800714a4000c0b30006000400480c5000e036c07480ac8013000c130807b017e1b8c0468001004a1bbc3dd95ed0016036a001c009001a0744001400d801a0024025810701060094097800100723bca001c0250002000ca17800b003900360e5802303a200dc00a804b010614f4049400983a201ec00380f3004a000400480ad016e0352004c07b01e6009400080b1003a2144025906501060bb40ff802c800300040048647001a021c025807880130034000808700960442000c00d000e0024000808f002e01da004c0e12da6047a000c00f001a00047e580088003003c00680010013020c3218111010201a2000c019001a01ec00385d3008e47fc2f28001003e416c3f4800901d60e0419381570035007e16b91ff075608142e981f5114218fc1249431037a027200cc00d01a6023400bc64301063f2c0b791fe80030bbc006807b000e5b4c0238fcb02c608bc08481f5064e192400080a6801f003403d86ed000e003c04780db017601dc03386430106012c2e991ff003a0eac016858f02a202143f483a100e241da007c00d00f6003c05e80170139003e007800d000e036406e80e70c86020c02580471f9600dc08481f520e608c2007c00d001e005e321806b0105003e069835f004d0036015807b0032003404182d7001e02740298876801f00ac16b802f0662003404186ed002e003c08495bb2cee092421280a300760cd42c787cb0f9a208443f94410a91005e015801905ae0cc400680830dda039c1af805301d25242007c6bf00560cc400680830c8a003c00b907510f621fc3d987c70fc2007c3ed91e101d20e340fc81ff0f4d005e0be858d02fe005a007c6bf00560b5c0178331066e1f243e6906510fe003c11880b920e900be015833100f6006400680830c8a10ac06480c30522099c05184d10106014c19886ed0dd200bc08485cf0d7e0b5c34c402f8da656ec02b8259006a0172015c02b00de010400680830c8a00ba015c00d01061914015802f80160222015c00701b6074400e402782fe01fa00cc00d0106191400c800b10ea01bc03c4019808201bc045400d8096022c00c94b90e3e01ec006804d2da6174c01891ff1f9606b40848961034603ac1c08327182100660058019004e002c025802b00ee0074058858f0f2e26e4212880f2cee4a6480a8135021100ae013800b009601ac01b809702fe007c9fe87b10492048ca904027801601ec061809d0176) (q (ReplayFast.packedGroup 3 0x140a1400180162aec00083852865003e05980150007000c008400583962aea000c017003217dc324867f0002009c9748029000a18ea000c003004219242fb802b003219fc33e8105002e0004009801d003e192c3268fb30e02139c00d9207004a003c28c86a9021500962fb802b0596006433f867d001600942d7804907120f6403a8137050e3b0c02a8edc8027000c009402b803219f4247894107ee0e8c31c401787de005a014c307002d007e00f8016804f0c0400b401b8606005e00d8019002d002603d80088003016400040258a620002011c091000100860108000803f0c8c000401d8d96000200dc6c90001) (ReplayFast.packedGroup 0 0x8c003800d06da004c001800f0012002c0008aa1003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37177 : (runProg 6 (evenMask 217) (s37177,get4 s37177 0) p37177).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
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
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 46] [60] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6607 := (m.poolC false [33, 36] [60] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6619 := (m.poolC false [33, 46] [60] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h30 h52 h64 h78 h84 h90 h96 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s37177 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3677,Z7818,(R u1 Z4 1)⟩,⟨(R u26 Z882 26),(R (R Z4755 u84 84) u96 96),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u52 Z1824 52),(R Z5632 u96 96),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2651,Z6799,Z2651,Z2651⟩⟩,⟨⟨(R Z188 u84 84),(R Z3923 u96 96),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1107,Z4892,Z1107,Z1107⟩,⟨(R u7 Z1990 7),Z5818,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),Z6911,(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4203 u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1372,(R Z5192 u84 84),Z1372,Z1372⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6134,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3231,Z7155,Z3231,Z3231⟩⟩,⟨⟨Z625,Z4474,Z625,Z625⟩,⟨(R Z1601 u96 96),Z5492,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u126 Z2377 126),Z6582,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3472,Z7515,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3739,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z941,Z4806,Z941,Z941⟩,⟨(R u108 Z1862 108),Z5662,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u52 Z2675 52),Z6822,(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨(R u14 Z267 14),(R Z4000 u96 96),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u7 Z1139 7),(R Z5096 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2030,Z5868,Z2030,Z2030⟩,⟨(R u121 Z2953 121),(R Z6961 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4340,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1393,Z5263,Z1393,Z1393⟩,⟨(R u108 (R u107 Z2272 107) 108),Z6222,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨(R u126 Z3291 126),Z7222,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z4515,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨(R u65 Z1700 65),Z5524,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2429,Z6714,Z2429,Z2429⟩,⟨Z3533,(R Z7589 u28 28),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3800,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z982,(R Z4830 u96 96),Z982,Z982⟩,⟨Z1925,Z5693,Z1925,Z1925⟩,⟨(R (R u117 Z2771 117) u125 125),Z6848,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z315 7),Z4030,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1175 71),(R (R Z5126 u84 84) u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u120 Z2070 120),Z6018,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u57 Z3031 57),(R Z7043 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z514,Z4403,Z514,Z514⟩,⟨Z1478,Z5424,Z1478,Z1478⟩,⟨(R u108 Z2288 108),Z6382,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3353,Z7265,Z3353,Z3353⟩⟩,⟨⟨(R Z754 u80 80),Z4587,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1743,Z5561,Z1743,Z1743⟩,⟨(R u108 Z2481 108),Z6739,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3575,Z7667,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z88,Z3863,Z88,Z88⟩,⟨Z1076,Z4857,Z1076,Z1076⟩,⟨Z1954,Z5741,Z1954,Z1954⟩,⟨(R u120 Z2856 120),Z6884,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4152 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1279 121),(R Z5152 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2126 121),Z6071,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3119 u116 116),Z7087,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u16 Z547 16),(R Z4442 u96 96),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨Z1560,Z5449,Z1560,Z1560⟩,⟨(R Z2342 u125 125),Z6490,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3425,Z7336,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z840 65),Z4671,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1763,(R Z5597 u96 96),Z1763,Z1763⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6765,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3619,(R Z7742 u28 28),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3692,Z7831,(R u1 Z12 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4761 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1831,(R Z5638 u96 96),Z1831,Z1831⟩,⟨Z2657,Z6807,Z2657,Z2657⟩⟩,⟨⟨(R Z192 u84 84),(R Z3978 u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1114,(R Z5058 u84 84),Z1114,Z1114⟩,⟨(R u7 Z1996 7),Z5827,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2940 57),Z6920,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z387,Z4232,Z387,Z387⟩,⟨Z1376,Z5234,Z1376,Z1376⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6150,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R Z3235 u64 64),Z7181,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z646 u78 78),Z4490,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1605,Z5502,Z1605,Z1605⟩,⟨(R u126 Z2388 126),Z6607,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3500,(R Z7525 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3753,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z961,Z4814,Z961,Z961⟩,⟨(R Z1894 u53 53),Z5667,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u52 Z2682 52),(R Z6829 u28 28),(R u52 Z2682 52),(R u52 Z2682 52)⟩⟩,⟨⟨Z289,Z4006,Z289,Z289⟩,⟨(R u7 Z1146 7),(R (R Z5102 u84 84) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2048,Z5962,Z2048,Z2048⟩,⟨(R u121 Z2961 121),Z6985,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u26 (R u14 Z452 14) 26),Z4352,(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,⟨(R (R Z1443 u90 90) u96 96),Z5272,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6262,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨(R u126 Z3302 126),Z7233,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4531,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1706,Z5530,Z1706,Z1706⟩,⟨(R u107 Z2434 107),Z6720,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3547,(R Z7594 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3823,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1023,(R Z4836 u96 96),Z1023,Z1023⟩,⟨Z1934,Z5701,Z1934,Z1934⟩,⟨Z2825,Z6853,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z319 71),(R Z4124 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1205 u56 56),(R Z5132 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u120 Z2075 120),Z6034,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7052,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z520,Z4419,Z520,Z520⟩,⟨Z1487,(R Z5431 u96 96),Z1487,Z1487⟩,⟨Z2316,(R Z6410 u28 28),Z2316,Z2316⟩,⟨Z3372,Z7272,Z3372,Z3372⟩⟩,⟨⟨(R u16 (R u14 Z769 14) 16),Z4631,(R u16 (R u14 Z769 14) 16),(R u16 (R u14 Z769 14) 16)⟩,⟨Z1750,Z5571,Z1750,Z1750⟩,⟨(R u108 Z2491 108),Z6743,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3593,(R Z7690 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3873,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1082,Z4862,Z1082,Z1082⟩,⟨Z1963,Z5761,Z1963,Z1963⟩,⟨(R u120 Z2860 120),Z6889,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z4162 u84 84),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5167 u84 84),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2157 u44 44) u58 58),Z6082,(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨(R u62 Z3181 62),(R Z7097 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z574,(R Z4448 u96 96),Z574,Z574⟩,⟨Z1568,Z5462,Z1568,Z1568⟩,⟨(R Z2347 u125 125),Z6506,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3443,Z7367,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z849 65),Z4687,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1789 u43 43),(R Z5603 u96 96),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2579,(R Z6769 u28 28),Z2579,Z2579⟩,⟨Z3644,(R Z7748 u28 28),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3708,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z915 u90 90),(R Z4767 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u108 Z1846 108),(R Z5646 u96 96),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2661 u116 116),Z6811,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3983,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1125 u118 118),(R Z5066 u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2012 71),Z5841,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2944 57),Z6925,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4315,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1384,(R Z5245 u96 96),Z1384,Z1384⟩,⟨(R u107 Z2232 107),Z6178,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3254,Z7187,Z3254,Z3254⟩⟩,⟨⟨(R u16 (R u14 Z653 14) 16),Z4505,(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨(R u1 Z1663 1),(R Z5511 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2409,Z6626,Z2409,Z2409⟩,⟨Z3506,Z7546,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z968 u84 84),Z4819,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u117 Z1900 117),Z5681,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2757 117),Z6833,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z296,Z4018,Z296,Z296⟩,⟨(R u71 Z1161 71),(R Z5114 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2055 u56 56),Z5982,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7002,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z481,(R Z4372 u96 96),Z481,Z481⟩,⟨Z1447,Z5292,Z1447,Z1447⟩,⟨(R u108 Z2280 108),Z6354,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3322,Z7243,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z723 7),Z4559,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1724,Z5540,Z1724,Z1724⟩,⟨(R u107 Z2440 107),Z6724,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3563,Z7613,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3833,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u117 Z1053 117),Z4841,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1943,Z5715,Z1943,Z1943⟩,⟨(R (R Z2848 u53 53) u56 56),Z6860,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4138 u84 84) u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5138 u84 84),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u57 Z2089 57),Z6046,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3057 121),(R Z7058 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u107 Z526 107),(R Z4427 u96 96),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R Z1497 u125 125),(R Z5437 u96 96),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2321,Z6422,Z2321,Z2321⟩,⟨Z3382,Z7278,Z3382,Z3382⟩⟩,⟨⟨(R u16 (R u14 Z774 14) 16),Z4650,(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨Z1755,Z5586,Z1755,Z1755⟩,⟨(R u121 Z2535 121),Z6752,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3608,Z7713,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3877,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1097 u30 30),Z4876,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z1974 u118 118),Z5769,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u117 Z2866 117),Z6893,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4170 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1358,(R Z5173 u84 84),Z1358,Z1358⟩,⟨(R u108 Z2164 108),Z6099,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 Z3200 126),(R Z7128 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u108 Z581 108),(R Z4461 u96 96),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1590,Z5468,Z1590,Z1590⟩,⟨(R u62 Z2356 62),(R Z6538 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3449,Z7382,Z3449,Z3449⟩⟩,⟨⟨(R u65 Z856 65),Z4702,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u107 Z1799 107),(R Z5611 u96 96),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R Z2608 u116 116) u118 118),Z6773,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3651,(R Z7762 u28 28),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z926,Z4799,Z926,Z926⟩,⟨(R u108 Z1853 108),Z5656,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u52 Z2668 52),Z6817,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3996,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1129,(R (R Z5089 u84 84) u96 96),Z1129,Z1129⟩,⟨(R u71 Z2019 71),Z5852,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6949 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u65 Z422 65),Z4322,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1389,Z5253,Z1389,Z1389⟩,⟨(R u107 Z2241 107),Z6198,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3259 u125 125),Z7210,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u16 (R u14 Z663 14) 16),Z4510,(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨(R u65 Z1692 65),(R Z5516 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2423 u43 43),Z6654,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3524,(R Z7568 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3780,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u52 Z974 52),Z4825,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u117 Z1911 117),Z5687,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z6841 u28 28),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z305 7),Z4023,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1169 71),(R (R Z5120 u84 84) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u120 Z2062 120),Z5998,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z3019 57),Z7017,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z490 u90 90),Z4391,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1471 u30 30),Z5312,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u108 Z2284 108),Z6366,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3339,(R Z7252 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z746 71),Z4570,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1735,Z5546,Z1735,Z1735⟩,⟨Z2454,Z6732,Z2454,Z2454⟩,⟨Z3569,Z7631,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3858,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u117 Z1062 117),Z4847,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1949,Z5732,Z1949,Z1949⟩,⟨(R u120 (R u117 Z2852 117) 120),Z6866,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4144 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1248 57),(R Z5146 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2119 121),(R Z6063 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3071,Z7062,Z3071,Z3071⟩⟩,⟨⟨(R u107 Z535 107),(R Z4432 u96 96),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),Z5443,(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨Z2330,(R Z6455 u28 28),Z2330,Z2330⟩,⟨Z3388,Z7309,Z3388,Z3388⟩⟩,⟨⟨Z811,Z4655,Z811,Z811⟩,⟨Z1759,(R Z5591 u96 96),Z1759,Z1759⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6758,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3613,(R Z7735 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z163,Z3881,Z163,Z163⟩,⟨(R Z1102 u30 30),Z4884,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1981 7),Z5778,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 Z2914 120),Z6898,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4187 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1365 u28 28),(R Z5181 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2187,Z6115,Z2187,Z2187⟩,⟨(R u126 Z3206 126),(R Z7136 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u108 Z592 108),(R Z4467 u96 96),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1595,Z5482,Z1595,Z1595⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z6558 u28 28),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3456,Z7501,Z3456,Z3456⟩⟩,⟨⟨(R u26 Z873 26),Z4708,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1818,(R Z5625 u96 96),Z1818,Z1818⟩,⟨(R u52 Z2619 52),Z6795,(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3668,Z7797,Z3668,Z3668⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3689,Z7820,(R u1 Z5 1)⟩,⟨Z887,(R Z4756 u84 84),Z887,Z887⟩,⟨Z1825,(R Z5633 u96 96),Z1825,Z1825⟩,⟨Z2652,Z6800,Z2652,Z2652⟩⟩,⟨⟨Z189,Z3931,Z189,Z189⟩,⟨Z1108,Z4893,Z1108,Z1108⟩,⟨(R u7 Z1992 7),Z5821,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 (R Z2928 u118 118) 120),Z6912,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨(R u71 Z367 71),Z4208,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1373,Z5216,Z1373,Z1373⟩,⟨(R u108 (R u107 Z2221 107) 108),Z6138,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R Z3232 u64 64),Z7157,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z638,Z4475,Z638,Z638⟩,⟨(R Z1602 u96 96),Z5494,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u126 Z2380 126),Z6590,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3475,Z7516,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3741,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z942,Z4811,Z942,Z942⟩,⟨(R Z1867 u116 116),Z5664,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u52 Z2676 52),Z6823,(R u52 Z2676 52),(R u52 Z2676 52)⟩⟩,⟨⟨Z270,Z4002,Z270,Z270⟩,⟨(R u7 Z1141 7),(R Z5097 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2032,Z5923,Z2032,Z2032⟩,⟨(R u121 Z2955 121),Z6962,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4343,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1430,Z5266,Z1430,Z1430⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6230,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z7226,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z4523,(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨(R u65 Z1701 65),Z5525,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2430,Z6715,Z2430,Z2430⟩,⟨Z3534,(R Z7590 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3818,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u52 Z983 52),(R Z4831 u96 96),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z1927,Z5696,Z1927,Z1927⟩,⟨(R u62 Z2789 62),Z6849,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z316 7),Z4042,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1182,(R Z5127 u84 84),Z1182,Z1182⟩,⟨Z2071,Z6026,Z2071,Z2071⟩,⟨(R u57 Z3033 57),Z7045,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z515 u43 43),Z4404,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1481,Z5425,Z1481,Z1481⟩,⟨(R u108 Z2294 108),Z6390,(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z3355,Z7266,Z3355,Z3355⟩⟩,⟨⟨(R u16 (R u14 Z759 14) 16),Z4623,(R u16 (R u14 Z759 14) 16),(R u16 (R u14 Z759 14) 16)⟩,⟨Z1744,Z5566,Z1744,Z1744⟩,⟨Z2482,Z6740,Z2482,Z2482⟩,⟨Z3579,Z7668,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3864,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1077,Z4858,Z1077,Z1077⟩,⟨Z1955,Z5742,Z1955,Z1955⟩,⟨(R u120 Z2857 120),Z6885,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4159 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1280 121),(R Z5155 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2128 121),Z6074,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7088,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z548,(R Z4443 u96 96),Z548,Z548⟩,⟨Z1563,Z5452,Z1563,Z1563⟩,⟨(R Z2344 u125 125),(R Z6494 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3427,Z7346,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z843 65),Z4674,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1764,(R Z5598 u96 96),Z1764,Z1764⟩,⟨Z2560,Z6766,Z2560,Z2560⟩,⟨Z3620,(R Z7743 u28 28),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3694,Z7834,(R u1 Z13 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4762 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u52 Z1834 52),(R Z5641 u96 96),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2658,(R Z6808 u28 28),Z2658,Z2658⟩⟩,⟨⟨Z194,(R Z3979 u84 84),Z194,Z194⟩,⟨Z1116,(R (R Z5060 u84 84) u96 96),Z1116,Z1116⟩,⟨(R u7 Z1997 7),Z5831,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2941 57),(R Z6922 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4235,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1378,(R Z5235 u96 96),Z1378,Z1378⟩,⟨(R u108 (R u107 Z2225 107) 108),Z6158,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3242,Z7182,Z3242,Z3242⟩⟩,⟨⟨(R Z647 u78 78),Z4491,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u16 Z1614 16),Z5508,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u126 Z2391 126),Z6610,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3501,Z7532,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3754,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z964 u84 84),Z4815,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1895 u53 53),Z5670,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u52 Z2686 52),Z6830,(R u52 Z2686 52),(R u52 Z2686 52)⟩⟩,⟨⟨Z292,Z4010,Z292,Z292⟩,⟨(R u7 Z1148 7),(R Z5105 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2052,Z5966,Z2052,Z2052⟩,⟨(R u121 Z2962 121),(R Z6992 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u14 Z453 14),Z4364,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5275,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u108 (R u107 Z2277 107) 108),Z6266,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z7237,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4535,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1712,Z5531,Z1712,Z1712⟩,⟨Z2435,(R Z6721 u28 28),Z2435,Z2435⟩,⟨Z3548,(R Z7596 u28 28),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3824,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1044,(R Z4837 u96 96),Z1044,Z1044⟩,⟨Z1935,Z5707,Z1935,Z1935⟩,⟨Z2842,Z6856,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z320 71),(R Z4131 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1207 u56 56),(R Z5133 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u120 Z2076 120),Z6035,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z3048 121),Z7054,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z522,Z4420,Z522,Z522⟩,⟨Z1490,(R Z5433 u96 96),Z1490,Z1490⟩,⟨Z2318,(R Z6411 u28 28),Z2318,Z2318⟩,⟨Z3373,Z7273,Z3373,Z3373⟩⟩,⟨⟨(R u16 (R u14 Z770 14) 16),Z4643,(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨Z1751,Z5575,Z1751,Z1751⟩,⟨(R u108 Z2497 108),Z6745,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3595,Z7698,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3874,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1086,Z4863,Z1086,Z1086⟩,⟨Z1965,Z5766,Z1965,Z1965⟩,⟨(R u117 Z2862 117),Z6890,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4163 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5170 u84 84),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R (R Z2159 u44 44) u58 58),Z6090,(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨(R u62 Z3182 62),Z7100,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z575,(R Z4450 u96 96),Z575,Z575⟩,⟨Z1574,Z5465,Z1574,Z1574⟩,⟨Z2348,Z6507,Z2348,Z2348⟩,⟨Z3445,Z7370,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z851 65),Z4688,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1790 u43 43),(R Z5606 u96 96),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2585 u58 58),Z6770,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3645,(R Z7749 u28 28),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3710,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z4772,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1848,(R Z5652 u96 96),Z1848,Z1848⟩,⟨(R Z2663 u116 116),Z6812,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3984,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1126 u118 118),(R Z5071 u84 84),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2013 71),Z5842,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2945 57),Z6946,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4316,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1385,Z5247,Z1385,Z1385⟩,⟨(R u107 Z2233 107),Z6182,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3255,Z7204,Z3255,Z3255⟩⟩,⟨⟨(R u16 (R u14 Z654 14) 16),Z4506,(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨(R u1 Z1666 1),(R Z5513 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2411,Z6630,Z2411,Z2411⟩,⟨Z3517,Z7547,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3762,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z969,Z4820,Z969,Z969⟩,⟨Z1902,Z5682,Z1902,Z1902⟩,⟨(R u117 Z2758 117),Z6834,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R Z297 u78 78),Z4019,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u71 Z1163 71),(R (R Z5115 u84 84) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2056 u56 56),Z5986,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7004,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4376,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1461,Z5296,Z1461,Z1461⟩,⟨(R u108 Z2281 108),Z6358,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3323,Z7247,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z725 7),Z4564,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1726,Z5541,Z1726,Z1726⟩,⟨(R u107 Z2444 107),Z6725,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3564,Z7615,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3837,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1054,Z4842,Z1054,Z1054⟩,⟨Z1945,Z5716,Z1945,Z1945⟩,⟨(R (R Z2849 u53 53) u56 56),Z6862,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4139 u84 84) u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1235,(R Z5141 u84 84),Z1235,Z1235⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6051,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7059,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u107 Z529 107),(R Z4429 u96 96),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R Z1498 u125 125),(R Z5438 u96 96),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2322,Z6446,Z2322,Z2322⟩,⟨Z3384,Z7280,Z3384,Z3384⟩⟩,⟨⟨(R u16 Z777 16),Z4651,(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1756,(R Z5587 u96 96),Z1756,Z1756⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6754 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3609,Z7717,Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z141,Z3878,Z141,Z141⟩,⟨(R Z1098 u30 30),Z4881,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1975 u118 118),Z5772,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2868,Z6894,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z341 7),(R Z4172 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1360,(R Z5176 u84 84),Z1360,Z1360⟩,⟨(R u108 Z2166 108),Z6102,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u126 Z3202 126),(R Z7130 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u108 Z582 108),(R Z4462 u96 96),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1591,Z5471,Z1591,Z1591⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z6542 u28 28),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3451,Z7490,Z3451,Z3451⟩⟩,⟨⟨Z859,Z4703,Z859,Z859⟩,⟨(R u107 Z1805 107),(R Z5612 u96 96),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2611 u118 118),Z6774,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3663,Z7776,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z935,(R Z4800 u96 96),Z935,Z935⟩,⟨(R u108 Z1855 108),Z5657,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u52 Z2669 52),Z6818,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3997 u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5090 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2021 71),Z5855,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2949 121),Z6953,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4327,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1390,Z5256,Z1390,Z1390⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6202,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R Z3260 u125 125),Z7214,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u16 (R u14 Z665 14) 16),Z4511,(R u16 (R u14 Z665 14) 16),(R u16 (R u14 Z665 14) 16)⟩,⟨(R u65 Z1694 65),(R Z5519 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2426 u43 43),Z6678,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3528,(R Z7578 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3782,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z976,(R Z4826 u96 96),Z976,Z976⟩,⟨(R u117 Z1914 117),Z5688,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z6842 u28 28),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z306 7),Z4024,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1171 71),(R (R Z5121 u84 84) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u120 Z2064 120),Z6002,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z3020 57),Z7021,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4396,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R Z1472 u30 30),(R Z5418 u96 96),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u108 Z2285 108),Z6370,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3341,(R Z7256 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z748 71),Z4571,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1738,Z5549,Z1738,Z1738⟩,⟨(R u16 Z2458 16),Z6735,(R u16 Z2458 16),(R u16 Z2458 16)⟩,⟨Z3570,Z7636,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3859,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u117 Z1064 117),Z4848,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1950,Z5733,Z1950,Z1950⟩,⟨(R u120 (R u117 Z2853 117) 120),Z6868,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4147 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1274 121),(R Z5147 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6066,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7063,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4439 u96 96),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1553,Z5444,Z1553,Z1553⟩,⟨Z2332,Z6462,Z2332,Z2332⟩,⟨Z3390,Z7313,Z3390,Z3390⟩⟩,⟨⟨(R u1 Z814 1),Z4666,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1760,(R Z5592 u96 96),Z1760,Z1760⟩,⟨(R u121 Z2547 121),Z6759,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3614,(R Z7736 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z164,Z3882,Z164,Z164⟩,⟨Z1103,Z4887,Z1103,Z1103⟩,⟨(R u7 Z1984 7),Z5782,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 Z2924 120),Z6900,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4188 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1368,(R Z5182 u84 84),Z1368,Z1368⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6118,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u126 Z3209 126),Z7145,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z593 u80 80),(R Z4468 u96 96),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1597,Z5483,Z1597,Z1597⟩,⟨(R u62 Z2365 62),(R Z6566 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3458,Z7506,Z3458,Z3458⟩⟩,⟨⟨(R u26 Z875 26),Z4731,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1819,(R Z5626 u96 96),Z1819,Z1819⟩,⟨(R u52 Z2620 52),(R Z6796 u28 28),(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3670,Z7798,Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3690,Z7822,(R u1 Z6 1)⟩,⟨Z897,(R Z4757 u84 84),Z897,Z897⟩,⟨(R u52 Z1828 52),(R Z5636 u96 96),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2655,Z6801,Z2655,Z2655⟩⟩,⟨⟨(R Z190 u84 84),Z3935,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1110,Z4896,Z1110,Z1110⟩,⟨(R u7 Z1993 7),Z5822,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),Z6916,(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z370 71),Z4215,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1374,Z5220,Z1374,Z1374⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6139,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R Z3233 u64 64),Z7158,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z641,Z4484,Z641,Z641⟩,⟨(R Z1603 u96 96),Z5497,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u126 Z2382 126),Z6602,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3489,(R Z7523 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3750,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z943,Z4812,Z943,Z943⟩,⟨Z1871,Z5665,Z1871,Z1871⟩,⟨(R u52 Z2680 52),Z6824,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨Z285,Z4003,Z285,Z285⟩,⟨(R u7 Z1143 7),(R Z5100 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2035,Z5954,Z2035,Z2035⟩,⟨(R u121 Z2956 121),Z6964,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z436,Z4347,Z436,Z436⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),Z5270,(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6238,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R u126 Z3293 126),Z7231,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z4527,(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨(R u65 Z1703 65),Z5526,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u107 Z2432 107),Z6718,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3545,(R Z7591 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3820,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u52 Z986 52),(R Z4832 u96 96),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z1928,Z5697,Z1928,Z1928⟩,⟨(R u62 Z2790 62),Z6850,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z317 7),Z4043,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1193,(R Z5128 u84 84),Z1193,Z1193⟩,⟨(R u120 Z2072 120),Z6030,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z3045 121),Z7046,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z518 u43 43),Z4415,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1484,Z5426,Z1484,Z1484⟩,⟨Z2295,Z6398,Z2295,Z2295⟩,⟨Z3357,Z7267,Z3357,Z3357⟩⟩,⟨⟨(R u16 (R u14 Z761 14) 16),Z4624,(R u16 (R u14 Z761 14) 16),(R u16 (R u14 Z761 14) 16)⟩,⟨Z1746,Z5567,Z1746,Z1746⟩,⟨(R u108 Z2485 108),Z6741,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3589,Z7672,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3866,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1079,Z4860,Z1079,Z1079⟩,⟨Z1957,Z5746,Z1957,Z1957⟩,⟨(R u120 Z2858 120),Z6887,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z334,(R Z4160 u84 84),Z334,Z334⟩,⟨(R Z1282 u90 90),(R Z5156 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2136,Z6075,Z2136,Z2136⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7094,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u16 Z551 16),(R Z4444 u96 96),(R u16 Z551 16),(R u16 Z551 16)⟩,⟨Z1564,Z5453,Z1564,Z1564⟩,⟨(R Z2345 u125 125),Z6498,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3428,(R Z7353 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z845 65),Z4675,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1787 u43 43),(R Z5601 u96 96),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u52 Z2573 52),Z6767,(R u52 Z2573 52),(R u52 Z2573 52)⟩,⟨Z3633,(R Z7745 u28 28),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3696,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z913 u84 84),(R Z4763 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u52 Z1837 52),(R Z5642 u96 96),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2659,Z6809,Z2659,Z2659⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3980 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1119,(R Z5062 u84 84),Z1119,Z1119⟩,⟨(R u71 Z2007 71),Z5837,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2942 57),Z6923,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4236,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1379,(R Z5237 u96 96),Z1379,Z1379⟩,⟨(R u107 Z2226 107),Z6166,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3245,Z7183,Z3245,Z3245⟩⟩,⟨⟨(R Z649 u78 78),Z4494,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5509 u96 96),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2401,Z6618,Z2401,Z2401⟩,⟨Z3503,Z7539,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z966 u84 84),Z4816,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1897 u53 53),Z5671,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R u52 Z2689 52) u56 56),Z6831,(R (R u52 Z2689 52) u56 56),(R (R u52 Z2689 52) u56 56)⟩⟩,⟨⟨(R Z294 u78 78),Z4011,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u7 Z1149 7),(R Z5108 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2053 u56 56),Z5974,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2963 121),(R Z6994 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u26 Z456 26),Z4368,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R (R Z1445 u84 84) u96 96),Z5276,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6274,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3318,Z7241,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z720 7),Z4547,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1717,Z5532,Z1717,Z1717⟩,⟨(R u107 Z2438 107),Z6722,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3550,Z7598,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3825,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1046 u53 53),Z4838,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1936,Z5710,Z1936,Z1936⟩,⟨Z2843,Z6857,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z321 71),(R Z4132 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u120 Z1212 120),(R Z5136 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2078,Z6038,Z2078,Z2078⟩,⟨(R u121 Z3055 121),Z7055,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4422 u96 96),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R Z1495 u125 125),(R Z5435 u96 96),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2319,Z6418,Z2319,Z2319⟩,⟨Z3375,Z7275,Z3375,Z3375⟩⟩,⟨⟨(R u16 (R u14 Z771 14) 16),Z4644,(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨Z1752,Z5576,Z1752,Z1752⟩,⟨(R Z2504 u80 80),Z6748,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3596,Z7705,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3875,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1088,Z4866,Z1088,Z1088⟩,⟨(R Z1971 u118 118),Z5767,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u117 Z2864 117),(R Z6891 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4167 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5171 u84 84),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2161 u58 58),Z6091,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u62 Z3191 62),Z7120,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u108 Z576 108),(R Z4451 u96 96),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1578,Z5466,Z1578,Z1578⟩,⟨(R u62 Z2351 62),Z6522,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3446,Z7377,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z853 65),Z4691,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1791 u43 43),(R Z5609 u96 96),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2596,Z6771,Z2596,Z2596⟩,⟨Z3647,(R Z7751 u28 28),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3713,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z917,Z4778,Z917,Z917⟩,⟨(R u108 Z1849 108),Z5653,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2664 u116 116),Z6813,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3991,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1127 u118 118),(R Z5072 u84 84),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2016 71),Z5845,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2946 57),Z6947,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4319 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1386,Z5251,Z1386,Z1386⟩,⟨(R u107 Z2234 107),Z6186,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3257,Z7208,Z3257,Z3257⟩⟩,⟨⟨(R u16 (R u14 Z656 14) 16),Z4508,(R u16 (R u14 Z656 14) 16),(R u16 (R u14 Z656 14) 16)⟩,⟨(R u1 Z1672 1),(R Z5514 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2415,Z6634,Z2415,Z2415⟩,⟨Z3519,Z7551,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z971,Z4821,Z971,Z971⟩,⟨(R u117 Z1903 117),Z5685,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2761 117),(R Z6839 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R Z298 u78 78),Z4021,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u71 Z1165 71),(R (R Z5117 u84 84) u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2058,(R Z5990 u28 28),Z2058,Z2058⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7009,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z488 u78 78),Z4379,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1469 u30 30),Z5301,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u108 Z2282 108),(R Z6362 u28 28),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3326,(R Z7248 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z742 71),Z4566,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1729,Z5544,Z1729,Z1729⟩,⟨(R u107 Z2446 107),Z6726,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3566,Z7617,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3840,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u117 Z1056 117),Z4843,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1946,Z5725,Z1946,Z1946⟩,⟨(R Z2850 u56 56),Z6863,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4140 u84 84) u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5142 u84 84),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u121 Z2115 121),Z6055,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3059 121),Z7060,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z531,(R Z4430 u96 96),Z531,Z531⟩,⟨(R Z1499 u125 125),(R Z5441 u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2323,Z6450,Z2323,Z2323⟩,⟨Z3385,Z7282,Z3385,Z3385⟩⟩,⟨⟨(R u16 Z778 16),Z4653,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1757,(R Z5588 u96 96),Z1757,Z1757⟩,⟨(R u121 Z2541 121),Z6756,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3610,(R Z7733 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z161,Z3879,Z161,Z161⟩,⟨(R Z1100 u30 30),Z4882,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z1976 u118 118),Z5773,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u120 Z2912 120),Z6895,(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R Z4182 u84 84),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R Z1363 u28 28),(R Z5177 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2173 108),Z6106,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u126 Z3203 126),(R Z7132 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u108 Z587 108),(R Z4463 u96 96),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1592,Z5472,Z1592,Z1592⟩,⟨(R u62 Z2360 62),(R Z6546 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3452,(R Z7491 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z864,Z4704,Z864,Z864⟩,⟨(R u107 Z1808 107),(R Z5615 u96 96),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R Z2612 u116 116) u118 118),Z6793,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3665,Z7777,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3737,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z938,Z4801,Z938,Z938⟩,⟨Z1857,Z5658,Z1857,Z1857⟩,⟨(R u52 Z2670 52),(R Z6819 u28 28),(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨Z247,(R Z3998 u96 96),Z247,Z247⟩,⟨(R u7 Z1135 7),(R Z5091 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2022 71),Z5856,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2951 121),Z6958,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4331,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1391,Z5257,Z1391,Z1391⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6210,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨(R Z3261 u125 125),Z7216,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4512,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R u65 Z1695 65),(R Z5520 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2427 u43 43),Z6686,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3530,Z7581,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3783,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u52 Z977 52),(R Z4827 u96 96),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z1919,Z5691,Z1919,Z1919⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z6843 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z309 7),Z4026,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1172 71),(R (R Z5122 u84 84) u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u120 Z2068 120),Z6006,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z3022 57),Z7037,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4399,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1475,Z5419,Z1475,Z1475⟩,⟨(R u108 Z2286 108),Z6374,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3351,Z7258,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z749 71),Z4583,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1739,Z5550,Z1739,Z1739⟩,⟨(R u16 Z2463 16),Z6737,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3572,(R Z7645 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3860,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u117 Z1067 117),Z4849,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1951,Z5736,Z1951,Z1951⟩,⟨(R u120 (R u117 Z2854 117) 120),Z6869,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4150 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1276 121),(R Z5150 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6067,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u108 Z3107 108),Z7082,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z540,(R Z4440 u96 96),Z540,Z540⟩,⟨Z1554,Z5447,Z1554,Z1554⟩,⟨Z2336,Z6466,Z2336,Z2336⟩,⟨Z3422,(R Z7322 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u1 Z817 1),Z4667,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1761,(R Z5593 u96 96),Z1761,Z1761⟩,⟨(R u121 Z2548 121),Z6761,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3615,(R Z7738 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z165,Z3883,Z165,Z165⟩,⟨Z1104,Z4888,Z1104,Z1104⟩,⟨(R u7 Z1986 7),Z5788,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),Z6901,(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z363 71),Z4195,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1369,(R Z5185 u84 84),Z1369,Z1369⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6122,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z7152,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨Z599,Z4470,Z599,Z599⟩,⟨Z1598,Z5488,Z1598,Z1598⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6570,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3469,(R Z7512 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z877,Z4732,Z877,Z877⟩,⟨(R u52 Z1821 52),(R Z5630 u96 96),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2623 52),Z6797,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3672,Z7800,Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3691,Z7826,(R u1 Z7 1)⟩,⟨Z909,(R Z4758 u84 84),Z909,Z909⟩,⟨(R u52 Z1830 52),(R Z5637 u96 96),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2656,Z6806,Z2656,Z2656⟩⟩,⟨⟨(R Z191 u84 84),Z3955,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1113,Z4903,Z1113,Z1113⟩,⟨(R u7 Z1995 7),Z5826,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2938 57),Z6919,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z386 u80 80),Z4227,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1375,Z5233,Z1375,Z1375⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6146,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R Z3234 u64 64),Z7179,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z644,Z4486,Z644,Z644⟩,⟨(R Z1604 u96 96),Z5498,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u126 Z2386 126),Z6603,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3498,(R Z7524 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3752,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z958,(R Z4813 u96 96),Z958,Z958⟩,⟨Z1893,Z5666,Z1893,Z1893⟩,⟨(R u52 Z2681 52),Z6826,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨Z286,Z4004,Z286,Z286⟩,⟨(R u7 Z1145 7),(R Z5101 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2041,Z5958,Z2041,Z2041⟩,⟨(R u121 Z2957 121),(R Z6972 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z440,Z4351,Z440,Z440⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),Z5271,(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u108 (R u107 Z2275 107) 108),(R Z6254 u28 28),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7232,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z4530,(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨(R u65 Z1704 65),Z5527,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u107 Z2433 107),Z6719,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3546,(R Z7592 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3821,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u52 Z989 52),(R Z4833 u96 96),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z1931,Z5700,Z1931,Z1931⟩,⟨(R u62 Z2792 62),Z6851,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z318 71),Z4046,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1203,(R Z5131 u84 84),Z1203,Z1203⟩,⟨(R u120 Z2073 120),Z6031,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z3046 121),Z7048,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z519 u43 43),Z4416,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1485,Z5429,Z1485,Z1485⟩,⟨Z2310,Z6406,Z2310,Z2310⟩,⟨Z3359,Z7271,Z3359,Z3359⟩⟩,⟨⟨(R u16 (R u14 Z762 14) 16),Z4627,(R u16 (R u14 Z762 14) 16),(R u16 (R u14 Z762 14) 16)⟩,⟨Z1749,Z5570,Z1749,Z1749⟩,⟨Z2488,Z6742,Z2488,Z2488⟩,⟨Z3591,(R Z7688 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3868,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1080,Z4861,Z1080,Z1080⟩,⟨Z1961,Z5752,Z1961,Z1961⟩,⟨(R u120 Z2859 120),Z6888,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4161 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5165 u84 84),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2145,Z6078,Z2145,Z2145⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7096,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u16 Z557 16),(R Z4447 u96 96),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨Z1566,Z5458,Z1566,Z1566⟩,⟨(R Z2346 u125 125),Z6502,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3430,(R Z7354 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z847 65),Z4676,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1788,(R Z5602 u96 96),Z1788,Z1788⟩,⟨(R u52 Z2576 52),Z6768,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3642,(R Z7747 u28 28),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3707,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4766 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1845,(R Z5645 u96 96),Z1845,Z1845⟩,⟨(R Z2660 u116 116),Z6810,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3982,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1124 u118 118),(R Z5063 u84 84),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2010 71),Z5838,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2943 57),Z6924,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4247,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1381,(R Z5241 u96 96),Z1381,Z1381⟩,⟨(R u107 Z2230 107),Z6170,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3246,Z7185,Z3246,Z3246⟩⟩,⟨⟨(R Z650 u78 78),Z4495,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1659,(R Z5510 u96 96),Z1659,Z1659⟩,⟨Z2404,Z6619,Z2404,Z2404⟩,⟨Z3505,Z7541,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3757,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z967 u84 84),Z4818,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1899,Z5680,Z1899,Z1899⟩,⟨(R (R u52 Z2692 52) u56 56),Z6832,(R (R u52 Z2692 52) u56 56),(R (R u52 Z2692 52) u56 56)⟩⟩,⟨⟨(R Z295 u78 78),Z4012,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u71 Z1158 71),(R Z5113 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2054 u56 56),Z5978,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6998 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u26 (R u14 Z459 14) 26),(R Z4371 u96 96),(R u26 (R u14 Z459 14) 26),(R u26 (R u14 Z459 14) 26)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),Z5290,(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R u108 Z2279 108),Z6350,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3319,Z7242,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z722 7),Z4548,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1723,Z5535,Z1723,Z1723⟩,⟨(R u107 Z2439 107),Z6723,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3551,Z7605,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1049 u53 53),Z4839,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1937,Z5711,Z1937,Z1937⟩,⟨(R (R Z2847 u53 53) u56 56),Z6858,(R (R Z2847 u53 53) u56 56),(R (R Z2847 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4136 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u120 Z1224 120),(R Z5137 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2083,Z6039,Z2083,Z2083⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7056,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z525,(R Z4424 u96 96),Z525,Z525⟩,⟨(R Z1496 u125 125),(R Z5436 u96 96),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2320,Z6419,Z2320,Z2320⟩,⟨Z3380,Z7277,Z3380,Z3380⟩⟩,⟨⟨(R u16 (R u14 Z772 14) 16),Z4647,(R u16 (R u14 Z772 14) 16),(R u16 (R u14 Z772 14) 16)⟩,⟨Z1754,Z5580,Z1754,Z1754⟩,⟨(R u57 Z2509 57),Z6751,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3606,Z7712,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3876,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1092,Z4867,Z1092,Z1092⟩,⟨(R Z1973 u118 118),Z5768,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u117 Z2865 117),Z6892,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R Z4168 u84 84),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨Z1341,(R Z5172 u84 84),Z1341,Z1341⟩,⟨(R (R Z2162 u44 44) u58 58),Z6098,(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z7121,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨Z580,(R Z4452 u96 96),Z580,Z580⟩,⟨Z1579,Z5467,Z1579,Z1579⟩,⟨(R u62 Z2354 62),(R Z6534 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3447,Z7378,Z3447,Z3447⟩⟩,⟨⟨(R u65 Z854 65),Z4692,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1797,(R Z5610 u96 96),Z1797,Z1797⟩,⟨(R (R Z2607 u116 116) u118 118),Z6772,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3649,(R Z7753 u28 28),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3715,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z924,Z4782,Z924,Z924⟩,⟨Z1851,Z5655,Z1851,Z1851⟩,⟨Z2665,Z6815,Z2665,Z2665⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3995,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1128 u118 118),(R Z5088 u84 84),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2018 71),Z5846,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2947 57),Z6948,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4320 u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1388,Z5252,Z1388,Z1388⟩,⟨(R u107 Z2235 107),(R Z6194 u28 28),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3258 u125 125),Z7209,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u14 Z657 14),Z4509,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u65 Z1689 65),(R Z5515 u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2417,Z6650,Z2417,Z2417⟩,⟨Z3521,Z7560,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z35,Z3778,Z35,Z35⟩,⟨Z973,Z4824,Z973,Z973⟩,⟨(R u117 Z1905 117),Z5686,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2764 117),(R Z6840 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z304 7),Z4022,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1167 71),(R (R Z5119 u84 84) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u120 Z2059 120),Z5994,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3018,Z7016,Z3018,Z3018⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4384,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R Z1470 u30 30),Z5302,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u108 Z2283 108),(R Z6363 u28 28),(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3328,(R Z7249 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z745 71),Z4567,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1734,Z5545,Z1734,Z1734⟩,⟨Z2451,Z6728,Z2451,Z2451⟩,⟨Z3568,Z7626,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u117 Z1058 117),Z4844,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1948,Z5730,Z1948,Z1948⟩,⟨(R Z2851 u53 53),Z6864,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4142 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5143 u84 84),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u121 Z2117 121),(R Z6062 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7061,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u107 Z532 107),(R Z4431 u96 96),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u126 Z1535 126),(R Z5442 u96 96),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2325,(R Z6454 u28 28),Z2325,Z2325⟩,⟨Z3386,Z7286,Z3386,Z3386⟩⟩,⟨⟨(R u16 Z783 16),Z4654,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1758,(R Z5590 u96 96),Z1758,Z1758⟩,⟨(R u121 Z2542 121),Z6757,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3611,(R Z7734 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z162,Z3880,Z162,Z162⟩,⟨(R Z1101 u30 30),Z4883,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1977,Z5777,Z1977,Z1977⟩,⟨(R u120 Z2913 120),Z6896,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R Z4184 u84 84),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R Z1364 u28 28),(R Z5178 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2177 108),Z6114,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 Z3205 126),(R Z7134 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u108 Z588 108),(R Z4464 u96 96),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1594,Z5481,Z1594,Z1594⟩,⟨(R u62 Z2362 62),(R Z6550 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3454,Z7495,Z3454,Z3454⟩⟩,⟨⟨(R u26 Z866 26),Z4707,(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1814,(R Z5616 u96 96),Z1814,Z1814⟩,⟨Z2613,Z6794,Z2613,Z2613⟩,⟨Z3666,Z7781,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3738,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z940,Z4803,Z940,Z940⟩,⟨(R u108 Z1859 108),Z5661,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u52 Z2674 52),Z6821,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u14 Z261 14),(R Z3999 u96 96),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u7 Z1137 7),(R Z5095 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2023 71),Z5862,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2952 121),Z6960,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4339,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1392,Z5262,Z1392,Z1392⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6214,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨(R Z3263 u125 125),(R Z7217 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z705,Z4514,Z705,Z705⟩,⟨(R u65 Z1698 65),Z5522,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u107 Z2428 107),Z6713,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3531,(R Z7588 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3799,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u52 Z980 52),(R Z4828 u96 96),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z1924,Z5692,Z1924,Z1924⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z6845 u28 28),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z314 7),Z4027,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1174 71),(R (R Z5125 u84 84) u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2069,Z6010,Z2069,Z2069⟩,⟨(R u57 Z3029 57),Z7042,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z493,Z4400,Z493,Z493⟩,⟨Z1476,Z5421,Z1476,Z1476⟩,⟨(R u108 Z2287 108),Z6378,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3352,Z7262,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z751 71),Z4584,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1741,Z5559,Z1741,Z1741⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z6738 u28 28),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3574,Z7653,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z87,Z3861,Z87,Z87⟩,⟨Z1070,Z4853,Z1070,Z1070⟩,⟨Z1952,Z5737,Z1952,Z1952⟩,⟨(R u120 (R u117 Z2855 117) 120),Z6871,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4151 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1277 121),(R Z5151 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6070,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u108 Z3116 108),Z7084,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z546,(R Z4441 u96 96),Z546,Z546⟩,⟨Z1557,Z5448,Z1557,Z1557⟩,⟨Z2339,Z6482,Z2339,Z2339⟩,⟨Z3424,Z7325,Z3424,Z3424⟩⟩,⟨⟨(R u1 Z823 1),Z4668,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1762,(R Z5596 u96 96),Z1762,Z1762⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6763,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3616,(R Z7741 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z166,Z3886,Z166,Z166⟩,⟨Z1105,Z4889,Z1105,Z1105⟩,⟨(R u7 Z1987 7),Z5817,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z6910,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z364 71),Z4199,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1370,(R Z5186 u84 84),Z1370,Z1370⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z6130 u28 28),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3211,Z7153,Z3211,Z3211⟩⟩,⟨⟨(R u14 Z609 14),Z4472,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R Z1600 u96 96),Z5489,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6574,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3471,Z7513,Z3471,Z3471⟩⟩,⟨⟨(R u26 Z879 26),(R Z4751 u84 84),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1822,(R Z5631 u96 96),Z1822,Z1822⟩,⟨Z2632,Z6798,Z2632,Z2632⟩,⟨Z3675,Z7802,Z3675,Z3675⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37177 ok37177)
